(* ========================================================================= *)
(* Wiles's numerical criterion: the commutative algebra. This file holds the *)
(* cotangent module of a pointed algebra, the two inequalities between its   *)
(* length and the congruence ideal, the nonvanishing of the congruence ideal *)
(* of a reduced algebra, Tate's lemma and the equality of the two lengths    *)
(* for a complete intersection, the level bounds for the cotangent module,   *)
(* kernel bounds by determinants, completeness and Nakayama facts, the       *)
(* numerical criterion itself (A6), its module forms with the level change   *)
(* (A7) and the algebraic ladder (LA).                                       *)
(*                                                                           *)
(* Setting: a ring l (O, later a complete DVR) and a ring r (R) with a       *)
(* structure map h : l -> r and an O-point x0 : r -> l. Write I = ker x0.    *)
(* The cotangent module Phi_R = I/I^2 is an l-module through h               *)
(* (cotangent_module l (r,h) x0, the one new constant). The congruence ideal *)
(* eta_R = x0(Ann_R(I)) stays an expression:                                 *)
(*   IMAGE x0 {a | a IN ring_carrier r /\                                    *)
(*                 !b. b IN ring_kernel(r,l) x0 ==> ring_mul r a b = 0}.     *)
(*                                                                           *)
(* - MODULE_COTANGENT_MODULE, COTANGENT_MODULE_CLAUSES: Phi_R is an          *)
(*   l-module; its elements are the cosets b + I^2 (b in I), with            *)
(*   c.(b + I^2) = h(c) b + I^2. FINITELY_GENERATED_COTANGENT_MODULE: Phi_R  *)
(*   is finitely generated when I is.                                        *)
(* - COTANGENT_MODULE_MAP, COTANGENT_MODULE_EPIMORPHISM: a ring map          *)
(*   u : r -> t compatible with the structure maps and the points induces a  *)
(*   module map Phi_R -> Phi_T, onto when u is onto.                         *)
(* - LENGTH_COTANGENT_MODULE_LE and CONGRUENCE_IDEAL_SUBSET.                 *)
(* - LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT(_SURJECTIVE): for O a PID *)
(*   that is not a field, x0 o h = id and I finitely generated,              *)
(*   length(O/eta) <= length(Phi). Phi is the direct sum of cyclic modules   *)
(*   O/(q_j) (PID_TORSION_CYCLIC_INTERNAL). Lifts b_j of the generators,     *)
(*   with generators a_i of I corrected by combinations of the b_j, satisfy  *)
(*   diagonal relations modulo I^2, so the determinant trick                 *)
(*   (RING_PRODUCT_IN_CONGRUENCE_IDEAL) puts q_1 ... q_m in eta, and length  *)
(*   O/(q_1 ... q_m) = length Phi. Phi is assumed to have finite length.     *)
(* - CONGRUENCE_IDEAL_NONZERO, for t Noetherian, reduced and integral over   *)
(*   the domain l.                                                           *)
(* - B2: LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS. O is a local PID that is not a *)
(*   field, with maximal ideal m, and th : R' -> R is a surjection of        *)
(*   pointed O-algebras with R' Noetherian. K is the kernel of Phi_R' ->     *)
(*   Phi_R, written as the set of cosets a + I'^2, I' = ker(x0 o th), with   *)
(*   th(a) in I^2. If Phi_R has finite length and for every n the quotient   *)
(*   of Hom(Phi_R', O/m^(n+1)) by the maps vanishing on K has length at most *)
(*   b, then Phi_R' has finite length and length Phi_R' <= length Phi_R + b. *)
(*   The finiteness of Phi_R' is a conclusion, since the users of the        *)
(*   theorem get the finiteness of the larger cotangent module only from it. *)
(*   The proof is a chain of annihilators, with the Krull intersection       *)
(*   theorem:                                                                *)
(*   - for I a nonzero ideal of a PID, l/I is injective for modules killed   *)
(*     by I: QUOTIENT_RING_MODULE_PID_BAER and _ANNIHILATED;                 *)
(*     _EXTENSION extends maps to l/I that vanish on I M from submodules     *)
(*     containing I M, for M finitely generated (one step is                 *)
(*     MODULE_HOMOMORPHISM_EXTEND_CYCLIC); _SEPARATION detects a point       *)
(*     outside c + I M by a map M -> l/I vanishing on c;                     *)
(*   - LENGTH_SUBMODULE_LE_HOM_RESTRICTION: a chain of submodules of K gives *)
(*     a chain of the same length in that quotient, at a level n where       *)
(*     KRULL_INTERSECTION_LOCAL_SUBMODULE keeps its steps apart; the maps    *)
(*     vanishing on a set form a submodule (SUBMODULE_HOM_MODULE_VANISHING). *)
(* - A4 (Tate's lemma): POWSER_QUOTIENT_ANNIHILATOR_KERNEL_DET. P =          *)
(*   l[[X_0..X_(n-1)]], f_i = sum_j g_ij X_j, Q = P/(f) finite over l, and   *)
(*   the point of Q given by the constant coefficient: the annihilator of    *)
(*   its kernel is (det g), and its image, the congruence ideal, is (det     *)
(*   g(0)). X and f are weakly regular (POWSER_DVR_WEAKLY_REGULAR_KRULL_DIM: *)
(*   w, X is a regular sequence and P/(X), P/(f) have dimension 1), so       *)
(*   WIEBE_COLON_IDEALS (koszul.ml) gives ((f) : (X)) = (f) + (det g). O = l *)
(*   is a DVR here (a local PID, not a field, with maximal ideal (w)).       *)
(* - A4: LENGTH_COTANGENT_EQ_OF_PRESENTATION. For O = l a complete DVR, t    *)
(*   finite over l with an O-point x0, and an l-algebra isomorphism k from   *)
(*   P/(f_0..f_(n-1)) onto t, Phi_t and l/eta_t have the same length, and    *)
(*   both are finite if one is. The translation X_i                          *)
(*   -> X_i - x0(k X_i) (POWSER_RING_TRANSLATION_AUTOMORPHISM; x0(k X_i)     *)
(*   lies in m by POWSER_RING_POINT_VAR_IN_MAXIMAL_IDEAL) moves the point to *)
(*   the constant coefficient, and isomorphic pointed algebras have the same *)
(*   lengths and congruence ideals (COTANGENT_CONGRUENCE_RING_ISOMORPHISM).  *)
(*   In the normalized case, POWSER_QUOTIENT_LENGTH_COTANGENT_EQ, Phi is     *)
(*   spanned by the classes of the X_j with the relations g(0), since sum_j  *)
(*   g_ij(0) X_j = f_i - sum_j (g_ij - g_ij(0)) X_j lies in (f) + (X)^2; so  *)
(*   length Phi <= length l/(det g(0)) = length l/eta                        *)
(*   (MODULE_LENGTH_RELATIONS_DET_LE), and A1 gives the other inequality.    *)
(* - A5: ADICALLY_COMPLETE_EPIMORPHIC_IMAGE, _QUOTIENT_RING and              *)
(*   _FINITE_LOCAL_ALGEBRA, and RING_HOMOMORPHISM_KERNEL_TRIVIAL_PROJECTIVE  *)
(*   (a surjection onto a projective l-algebra whose kernel lies in m R is   *)
(*   injective).                                                             *)
(*                                                                           *)
(* - A1: DIAGONAL_RELATIONS_SYZYGY_MATRIX is the matrix behind the           *)
(*   determinant trick (from relations h(d_i) g_i in I^2 for generators g_i  *)
(*   of I, a matrix V with V g = 0, x0(det V) = prod d_i and det V killing   *)
(*   I), and COTANGENT_DIAGONAL_GENERATORS gives such g_i and d_i with       *)
(*   length O/(prod d_i) = length Phi. RING_PRODUCT_IN_CONGRUENCE_IDEAL and  *)
(*   LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT are their corollaries,    *)
(*   and A6 uses both lemmas through COTANGENT_SYZYGY_MATRIX(_LT).           *)
(* - A6: ISOMORPHISM_AND_PRESENTATION_OF_LENGTH_COTANGENT_LE. O = l is a     *)
(*   complete DVR (a local PID, not a field, adically complete for its       *)
(*   maximal ideal m) with finite residue field; R = r is a complete local   *)
(*   Noetherian O-algebra with an O-point x0; T = t is a local finite        *)
(*   O-algebra, O-torsion-free, with an O-point y0; u : R -> T is onto and   *)
(*   compatible with the structure maps and the points. If Phi_R has finite  *)
(*   length and length Phi_R <= length O/eta_T, then u is an isomorphism and *)
(*   T is O[[X_0..X_(n-1)]]/(f_0..f_(n-1)) as an O-algebra.                  *)
(*   FINITE(ring_carrier(quotient_ring l m)) is assumed. It is used only in  *)
(*   POWSER_DVR_QUOTIENT_POWERS_ARTINIAN.                                    *)
(*   COTANGENT_SYZYGY_MATRIX_LT gives generators a_i of                      *)
(*   I and a syzygy matrix W whose determinant D kills I, with length O/(x0  *)
(*   D) = length Phi_R; the length hypothesis keeps u(D) out of m T          *)
(*   (CONGRUENCE_ELEMENT_NOT_IN_EXTENDED_MAXIMAL). Let P = O[[X_0..X_(n-1)]] *)
(*   map onto R by X_i -> a_i (POWSER_EXTEND_SURJECTIVE_GEN), with kernels   *)
(*   J_R and J_T of P -> R and P -> T. Modulo w, J_T contains a power of (X) *)
(*   (POWSER_QUOTIENT_FINITE_ALGEBRA_NILPOTENT), so it contains relations    *)
(*   X_i^(N+1) - R_i with R_i of low degree, related to the rows of W        *)
(*   (POWSER_TRUNCATED_RELATIONS). The quotient of P by w and these          *)
(*   relations is Artinian (POWSER_DVR_QUOTIENT_POWERS_ARTINIAN), and its    *)
(*   socle is generated by a determinant that avoids J_T + (w)               *)
(*   (POWSER_DVR_QUOTIENT_DET_SOCLE); so w and the relations generate J_T +  *)
(*   (w). As T is O-torsion-free, NAKAYAMA_KERNEL_TORSION_FREE_LIFT lifts    *)
(*   this twice: J_T lies in J_R, so u is injective, and n lifts f_i of the  *)
(*   relations generate J_T.                                                 *)
(* - A7, the module forms. The shapes:                                       *)
(*   - O = l is a local PID.                                                 *)
(*   - T = t is finite free over O through ht: ?s. FINITE s /\ module_basis  *)
(*     l (algebra_module (l,t) ht) s.                                        *)
(*   - M = (G,smT) is a t-module, finite free over O by restriction of       *)
(*     scalars: ?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s.         *)
(*   - The bijective O-bilinear forms with B (t m) n = B m (t n) are five    *)
(*     clauses: each B m and each \m. B m n is O-linear, the adjointness, B  *)
(*     m = 0 only for m = 0, and every O-linear functional is some B m. The  *)
(*     O-algebra pairing C on T is the same with ring_mul.                   *)
(*   - The torsion submodules P = M[ker y0] and Q = M[Ann(ker y0)] and the   *)
(*     annihilator Ann(ker y0) stay set expressions. P + Q is group_setmul G *)
(*     P Q, Ann.M is module_ideal_product t (G,smT) Ann (group_carrier G),   *)
(*     and finrank is module_dimension.                                      *)
(*   - The lengths are numbers, so the cotangent modules carry               *)
(*     finite_length_module hypotheses.                                      *)
(* - G1: MODULE_LENGTH_QUOTIENT_TORSION_SUP. Let T be O-torsion-free with a  *)
(*   point y0 and eta = y0(Ann ker y0) nonzero. Then P has a finite O-basis, *)
(*   and O/eta and M/(P+Q) have finite length. Moreover length M/(P+Q) <=    *)
(*   rank P * length O/eta, with equality iff P = Ann.M. The congruence      *)
(*   ideal is principal: eta = (y0 x0) with Ann = O.x0                       *)
(*   (CONGRUENCE_IDEAL_GENERATOR). Multiplication by x0 maps M into P with   *)
(*   kernel Q, and acts on P as y0(x0).                                      *)
(* - G2: MODULE_LENGTH_QUOTIENT_TORSION_SUP_LEVEL_CHANGE. Two levels T and   *)
(*   T' carry perfect pairings B and B', with O-linear maps i : M -> M' and  *)
(*   j : M' -> M such that B (j m') m = B' m' (i m), j o i is multiplication *)
(*   by dl with y0(dl) nonzero, and i(P) = P'. Then rank P' = rank P and     *)
(*   length M'/(P'+Q') = length M/(P+Q) + rank P * length O/(y0 dl).         *)
(*   Coordinates on a basis of P (TORSION_PAIRING_COORDINATE_EPIMORPHISM)    *)
(*   turn the two quotients into F/S and F/y0(dl)S, where F = free_module l  *)
(*   bP (ISOMORPHIC_QUOTIENT_MODULE_EPIMORPHIC_IMAGE).                       *)
(*   MODULE_LENGTH_QUOTIENT_SMUL_SUBMODULE then adds rank * length O/(c).    *)
(*   Level T' needs no torsion-free hypothesis.                              *)
(* - F1: ISOMORPHISM_AND_TORSION_EQ_SMUL_OF_LENGTH_LE. Take A6's setting     *)
(*   with T finite free over O and M finite free over O. Assume P is         *)
(*   nonzero, Phi_R has finite length and rank P * length Phi_R <= length    *)
(*   M/(P+Q). Then u is an isomorphism, T is a complete intersection and P = *)
(*   Ann.M. The proof uses G1, A1                                            *)
(*   (LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT_SURJECTIVE) and A6.      *)
(* - F2: ISOMORPHISM_AND_FREE_OF_LENGTH_LE. F1, with a perfect pairing B and *)
(*   rank M = rank P * rank T, also gives that M is free over T. This uses   *)
(*   the Gorenstein pairing GORENSTEIN_PAIRING_OF_PRESENTATION and Diamond's *)
(*   freeness criterion FREE_OF_TORSION_EQ_ANNIHILATOR_SMUL.                 *)
(* - F3: ISOMORPHISM_AND_FREE_OF_LENGTH_LE_LEVEL_CHANGE, from G2 and F2. The *)
(*   old level needs only T O-torsion-free and rank P * length Phi_R0 <=     *)
(*   length M/(P+Q), for a pointed algebra R0 with no hypotheses. The new    *)
(*   level is F2's setting without F2's length bound. That bound follows     *)
(*   from length Phi_R' <= length Phi_R0 + length O/(y0 dl).                 *)
(* - F4: LENGTH_COTANGENT_MUL_EQ_LENGTH_QUOTIENT_OF_FREE. Let u : R -> T be  *)
(*   an isomorphism, T a complete intersection and M free over T. Then Phi_R *)
(*   has finite length and rank P * length Phi_R = length M/(P+Q). The proof *)
(*   uses LENGTH_COTANGENT_EQ_OF_PRESENTATION, LENGTH_COTANGENT_MODULE_LE in *)
(*   both directions, G1, and TORSION_BY_SET_EQ_ANNIHILATOR_PRODUCT_OF_FREE  *)
(*   (M[p] = Ann(p).M for M finite free over T).                             *)
(* - LA: ISOMORPHISM_AND_FREE_OF_LADDER. Its hypotheses:                     *)
(*   - At every level k <= n: R k is complete local Noetherian. T k is local *)
(*     and finite free over O. u k : R k -> T k is onto and compatible with  *)
(*     the structure maps. The point y0 k has eta nonzero. M k has a perfect *)
(*     T k-adjoint pairing. The torsion M k[ker y0 k] is nonzero, and rank M *)
(*     k = rank M k[ker] * rank T k.                                         *)
(*   - At every rung k < n: cst k (in O, nonzero) and i k, j k, dl k with    *)
(*     (y0(k+1) dl k) = (cst k). Phi of R k at y0 k o u k has finite length. *)
(*     The bound length Phi_R(k) <= length Phi_R(k+1) + length O/(cst k), at *)
(*     the points y0 k o u k.                                                *)
(*   - At n: u n is an isomorphism, T n is a complete intersection and M n   *)
(*     is free over T n. This is the conclusion form of                      *)
(*     TAYLOR_WILES_R_EQ_T_QBAR.                                             *)
(*   The conclusion holds at every k <= n: u k is an isomorphism, T k is a   *)
(*   complete intersection and M k is free over T k. At k = 0 this is R_0 =  *)
(*   T_0, and there is no patching datum. The proof is a decreasing          *)
(*   induction: F4 at k+1, then F3. LA has one ring per level and no maps    *)
(*   between the R k, because its rung bound is stated at the points y0 k o  *)
(*   u k. The Galois form in levelladder.ml supplies the chain of            *)
(*   surjections and the rung bounds.                                        *)
(*                                                                           *)
(*                                                                           *)
(* The generic facts about module_length of the section "Lengths of          *)
(* modules." (epimorphisms, with the exact formula through the kernel,       *)
(* isomorphisms, kernel and cokernel of an endomorphism, products, finite    *)
(* sums, trivial modules, finite length implies torsion over a domain that   *)
(* is not a field, the lengths of O/(a b) and O/(prod q_j), O/(d) and O/J    *)
(* through the coset map, MODULE_LENGTH_QUOTIENT_LE_KERNEL,                  *)
(* MODULE_LENGTH_QUOTIENT_CYCLIC_LE, the B4 torsion bound                    *)
(* QUOTIENT_RING_TORSION_LENGTH_LE and QUOTIENT_ZERO_FINITE_LENGTH_FIELD)    *)
(* are in Algebra/artinian.ml. The section keeps the cokernel bound          *)
(* MODULE_LENGTH_RELATIONS_DET_LE with MODULE_LENGTH_RELATIONS_DET_STEP and  *)
(* the B4 kernel bound MODULE_LENGTH_KERNEL_LE_DET, which need the A4 lemmas *)
(* below (DET_STEP also needs Library/linear_algebra.ml). B4's consumers are *)
(* the inertia families of levelbounds.ml                                    *)
(* (MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE and _LEIBNIZ).                *)
(*                                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 54 theorems of this file are kept.  *)

needs "Algebra/completelocal.ml";;
needs "Algebra/cohenmacaulay.ml";;
needs "FLT/patching.ml";;
needs "FLT/koszul.ml";;
needs "Library/ringtheory_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The cotangent module of a pointed algebra.                                *)
(* ------------------------------------------------------------------------- *)

let cotangent_module = new_definition
 `cotangent_module (l:L ring) (r:A ring,h:L->A) (x0:A->L) =
        quotient_module
         (subgroup_generated (ring_additive_group r) (ring_kernel(r,l) x0),
          \c x. ring_mul r (h c) x)
         (ideal_pow r (ring_kernel(r,l) x0) 2)`;;

let SUBMODULE_ALGEBRA_MODULE_RING_IDEAL = prove
 (`!(l:L ring) (r:A ring) h j.
        ring_homomorphism(l,r) h /\ ring_ideal r j
        ==> submodule l (ring_additive_group r,\c x. ring_mul r (h c) x) j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_ideal]) THEN
    SIMP_TAC[] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let MODULE_POINTED_KERNEL = prove
 (`!(l:L ring) (r:A ring) h x0.
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0
        ==> module l (subgroup_generated (ring_additive_group r)
                                         (ring_kernel(r,l) x0),
                      \c x. ring_mul r (h c) x) /\
            submodule l (subgroup_generated (ring_additive_group r)
                                            (ring_kernel(r,l) x0),
                         \c x. ring_mul r (h c) x)
                      (ideal_pow r (ring_kernel(r,l) x0) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module (l:L ring)
           (ring_additive_group (r:A ring),\c x. ring_mul r ((h:L->A) c) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`] MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN
    ASM_SIMP_TAC[SUBMODULE_ALGEBRA_MODULE_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[submodule] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RING_IDEAL_IMP_SUBGROUP; RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_kernel(r,l) (x0:A->L)`; `1:num`; `2:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET; ARITH];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_IDEAL_IDEAL_POW]]);;

let MODULE_COTANGENT_MODULE = prove
 (`!(l:L ring) (r:A ring) h x0.
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0
        ==> module l (cotangent_module l (r,h) x0)`,
  SIMP_TAC[cotangent_module; MODULE_QUOTIENT_MODULE; MODULE_POINTED_KERNEL]);;

let COTANGENT_MODULE_CLAUSES = prove
 (`!(l:L ring) (r:A ring) h x0.
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0
        ==> group_carrier(FST(cotangent_module l (r,h) x0)) =
              {right_coset (subgroup_generated (ring_additive_group r)
                                               (ring_kernel(r,l) x0))
                           (ideal_pow r (ring_kernel(r,l) x0) 2) y |y|
               y IN ring_kernel(r,l) x0} /\
            group_id(FST(cotangent_module l (r,h) x0)) =
              ideal_pow r (ring_kernel(r,l) x0) 2 /\
            (!y z. y IN ring_kernel(r,l) x0 /\ z IN ring_kernel(r,l) x0
                   ==> group_mul (FST(cotangent_module l (r,h) x0))
                         (right_coset
                           (subgroup_generated (ring_additive_group r)
                                               (ring_kernel(r,l) x0))
                           (ideal_pow r (ring_kernel(r,l) x0) 2) y)
                         (right_coset
                           (subgroup_generated (ring_additive_group r)
                                               (ring_kernel(r,l) x0))
                           (ideal_pow r (ring_kernel(r,l) x0) 2) z) =
                       right_coset (subgroup_generated (ring_additive_group r)
                                                       (ring_kernel(r,l) x0))
                                   (ideal_pow r (ring_kernel(r,l) x0) 2)
                                   (ring_add r y z)) /\
            (!c y. c IN ring_carrier l /\ y IN ring_kernel(r,l) x0
                   ==> SND(cotangent_module l (r,h) x0) c
                         (right_coset
                           (subgroup_generated (ring_additive_group r)
                                               (ring_kernel(r,l) x0))
                           (ideal_pow r (ring_kernel(r,l) x0) 2) y) =
                       right_coset (subgroup_generated (ring_additive_group r)
                                                       (ring_kernel(r,l) x0))
                                   (ideal_pow r (ring_kernel(r,l) x0) 2)
                                   (ring_mul r (h c) y)) /\
            (!y. y IN ring_kernel(r,l) x0
                 ==> (right_coset (subgroup_generated (ring_additive_group r)
                                                      (ring_kernel(r,l) x0))
                                  (ideal_pow r (ring_kernel(r,l) x0) 2) y =
                      ideal_pow r (ring_kernel(r,l) x0) 2 <=>
                      y IN ideal_pow r (ring_kernel(r,l) x0) 2)) /\
            (!y z. y IN ring_kernel(r,l) x0 /\ z IN ring_kernel(r,l) x0
                   ==> (right_coset (subgroup_generated (ring_additive_group r)
                                                        (ring_kernel(r,l) x0))
                                    (ideal_pow r (ring_kernel(r,l) x0) 2) y =
                        right_coset (subgroup_generated (ring_additive_group r)
                                                        (ring_kernel(r,l) x0))
                                    (ideal_pow r (ring_kernel(r,l) x0) 2) z <=>
                        ring_sub r y z IN
                        ideal_pow r (ring_kernel(r,l) x0) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    MODULE_POINTED_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (ring_additive_group r)
                                     (ring_kernel(r,l) (x0:A->L))) =
    ring_kernel(r,l) x0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC RING_IDEAL_IMP_SUBGROUP THEN
    ASM_MESON_TAC[RING_IDEAL_RING_KERNEL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ideal_pow r (ring_kernel(r,l) (x0:A->L)) 2) subgroup_of
    subgroup_generated (ring_additive_group r) (ring_kernel(r,l) x0) /\
    (ideal_pow r (ring_kernel(r,l) x0) 2) normal_subgroup_of
    subgroup_generated (ring_additive_group r) (ring_kernel(r,l) x0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[cotangent_module; QUOTIENT_MODULE_ALT; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_MUL; RIGHT_COSET_EQ_SUBGROUP;
               RIGHT_COSET_EQ] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; RING_ADDITIVE_GROUP; group_div; ring_sub] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`;
                 `subgroup_generated (ring_additive_group r)
                                     (ring_kernel(r,l) (x0:A->L))`;
                 `\c x. ring_mul r ((h:L->A) c) x`;
                 `ideal_pow r (ring_kernel(r,l) (x0:A->L)) 2`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[]);;

let COTANGENT_MODULE_GROUP_SUM = prove
 (`!(l:L ring) (r:A ring) h x0 k (g:K->A).
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\ FINITE k /\
        (!i. i IN k ==> g i IN ring_kernel(r,l) x0)
        ==> group_sum (FST(cotangent_module l (r,h) x0)) k
              (\i. right_coset (subgroup_generated (ring_additive_group r)
                                                   (ring_kernel(r,l) x0))
                               (ideal_pow r (ring_kernel(r,l) x0) 2) (g i)) =
            right_coset (subgroup_generated (ring_additive_group r)
                                            (ring_kernel(r,l) x0))
                        (ideal_pow r (ring_kernel(r,l) x0) 2) (ring_sum r k g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(FST(cotangent_module l (r,h) (x0:A->L)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `FST(cotangent_module l (r,h) (x0:A->L))`;
                   `SND(cotangent_module l (r,h) (x0:A->L))`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_SIMP_TAC[PAIR; MODULE_COTANGENT_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN k ==> (g:K->A) i IN ring_kernel(r,l) (x0:A->L)` THEN
  UNDISCH_TAC `FINITE(k:K->bool)` THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS);
                RING_SUM_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o lhand o rand) th o lhand o snd)) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_SUM] THEN
  SUBGOAL_THEN `ring_sum r s (g:K->A) IN ring_kernel(r,l) (x0:A->L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:K->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let COTANGENT_MODULE_MAP = prove
 (`!(l:L ring) (r:A ring) h x0 (t:B ring) k y0 (u:A->B).
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        ring_homomorphism(l,t) k /\ ring_homomorphism(t,l) y0 /\
        ring_homomorphism(r,t) u /\
        (!c. c IN ring_carrier l ==> u(h c) = k c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a)
        ==> ?g. module_homomorphism l
                  (cotangent_module l (r,h) x0,cotangent_module l (t,k) y0) g /\
                (!a. a IN ring_kernel(r,l) x0
                     ==> g(right_coset
                            (subgroup_generated (ring_additive_group r)
                                                (ring_kernel(r,l) x0))
                            (ideal_pow r (ring_kernel(r,l) x0) 2) a) =
                         right_coset
                            (subgroup_generated (ring_additive_group t)
                                                (ring_kernel(t,l) y0))
                            (ideal_pow t (ring_kernel(t,l) y0) 2) (u a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    MODULE_POINTED_KERNEL) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:B ring`; `k:L->B`; `y0:B->L`]
    MODULE_POINTED_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L)) /\
                ring_ideal t (ring_kernel(t,l) (y0:B->L))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (u:A->B) (ring_kernel(r,l) (x0:A->L)) SUBSET
    ring_kernel(t,l) (y0:B->L)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (ring_additive_group r)
                                     (ring_kernel(r,l) (x0:A->L))) =
    ring_kernel(r,l) x0 /\
    group_carrier(subgroup_generated (ring_additive_group t)
                                     (ring_kernel(t,l) (y0:B->L))) =
    ring_kernel(t,l) y0 /\
    ideal_pow r (ring_kernel(r,l) x0) 2 SUBSET ring_kernel(r,l) x0 /\
    IMAGE (u:A->B) (ideal_pow r (ring_kernel(r,l) x0) 2) SUBSET
    ideal_pow t (ring_kernel(t,l) y0) 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 RING_IDEAL_IMP_SUBGROUP] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_kernel(r,l) (x0:A->L)`; `1:num`; `2:num`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET; ARITH];
      MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ideal_pow t (ring_kernel(t,l) (y0:B->L)) 2) normal_subgroup_of
    subgroup_generated (ring_additive_group t) (ring_kernel(t,l) y0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `subgroup_generated (ring_additive_group r) (ring_kernel(r,l) (x0:A->L))`;
    `\c x. ring_mul r ((h:L->A) c) x`;
    `ideal_pow r (ring_kernel(r,l) (x0:A->L)) 2`;
    `quotient_group
      (subgroup_generated (ring_additive_group t) (ring_kernel(t,l) (y0:B->L)))
      (ideal_pow t (ring_kernel(t,l) y0) 2)`;
    `SND(quotient_module
          (subgroup_generated (ring_additive_group t)
                              (ring_kernel(t,l) (y0:B->L)),
           \c x. ring_mul t ((k:L->B) c) x)
          (ideal_pow t (ring_kernel(t,l) y0) 2))`;
    `\a. right_coset
          (subgroup_generated (ring_additive_group t)
                              (ring_kernel(t,l) (y0:B->L)))
          (ideal_pow t (ring_kernel(t,l) y0) 2) ((u:A->B) a)`]
   QUOTIENT_MODULE_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(quotient_group
          (subgroup_generated (ring_additive_group t)
                              (ring_kernel(t,l) (y0:B->L)))
          (ideal_pow t (ring_kernel(t,l) y0) 2),
         SND(quotient_module
              (subgroup_generated (ring_additive_group t)
                                  (ring_kernel(t,l) y0),
               \c x. ring_mul t ((k:L->B) c) x)
              (ideal_pow t (ring_kernel(t,l) y0) 2))) =
        quotient_module
         (subgroup_generated (ring_additive_group t) (ring_kernel(t,l) y0),
          \c x. ring_mul t (k c) x)
         (ideal_pow t (ring_kernel(t,l) y0) 2)`
      SUBST1_TAC THENL [REWRITE_TAC[quotient_module]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\a. right_coset
              (subgroup_generated (ring_additive_group t)
                                  (ring_kernel(t,l) (y0:B->L)))
              (ideal_pow t (ring_kernel(t,l) y0) 2) ((u:A->B) a)) =
        right_coset
         (subgroup_generated (ring_additive_group t) (ring_kernel(t,l) y0))
         (ideal_pow t (ring_kernel(t,l) y0) 2) o u`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(subgroup_generated (ring_additive_group t)
                            (ring_kernel(t,l) (y0:B->L)),
         \c x. ring_mul t ((k:L->B) c) x)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                       RING_IDEAL_IMP_SUBGROUP] THEN
          MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
          MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`c:L`; `x:A`] THEN
          REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `u:A->B`]
            RING_HOMOMORPHISM_MUL) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o SPECL [`(h:L->A) c`; `x:A`]) THEN
          ANTS_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
            DISCH_THEN SUBST1_TAC] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        MP_TAC(ISPECL
         [`l:L ring`;
          `subgroup_generated (ring_additive_group t)
                              (ring_kernel(t,l) (y0:B->L))`;
          `\c x. ring_mul t ((k:L->B) c) x`;
          `ideal_pow t (ring_kernel(t,l) (y0:B->L)) 2`]
         MODULE_EPIMORPHISM_RIGHT_COSET) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[quotient_module; module_epimorphism] THEN SIMP_TAC[]];
      REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ASM SET_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM SET_TAC[]]];
    REWRITE_TAC[cotangent_module; quotient_module] THEN ASM_REWRITE_TAC[]]);;

let COTANGENT_MODULE_EPIMORPHISM = prove
 (`!(l:L ring) (r:A ring) h x0 (t:B ring) k y0 (u:A->B).
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        ring_homomorphism(l,t) k /\ ring_homomorphism(t,l) y0 /\
        ring_homomorphism(r,t) u /\ IMAGE u (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> u(h c) = k c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a)
        ==> ?g. module_epimorphism l
                  (cotangent_module l (r,h) x0,cotangent_module l (t,k) y0) g /\
                (!a. a IN ring_kernel(r,l) x0
                     ==> g(right_coset
                            (subgroup_generated (ring_additive_group r)
                                                (ring_kernel(r,l) x0))
                            (ideal_pow r (ring_kernel(r,l) x0) 2) a) =
                         right_coset
                            (subgroup_generated (ring_additive_group t)
                                                (ring_kernel(t,l) y0))
                            (ideal_pow t (ring_kernel(t,l) y0) 2) (u a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `t:B ring`;
                 `k:L->B`; `y0:B->L`; `u:A->B`] COTANGENT_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:(A->bool)->(B->bool)` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  ASM_SIMP_TAC[COTANGENT_MODULE_CLAUSES; SIMPLE_IMAGE; GSYM IMAGE_o] THEN
  SUBGOAL_THEN
   `ring_kernel(t,l) (y0:B->L) = IMAGE (u:A->B) (ring_kernel(r,l) (x0:A->L))`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[ring_kernel; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `b:B` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(b:B) IN IMAGE (u:A->B) (ring_carrier r)` MP_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
      ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    ASM_SIMP_TAC[o_THM]]);;

let FINITELY_GENERATED_COTANGENT_MODULE = prove
 (`!(l:L ring) (r:A ring) h x0.
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        finitely_generated_ideal r (ring_kernel(r,l) x0)
        ==> finitely_generated_module l (cotangent_module l (r,h) x0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_ideal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    MODULE_COTANGENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET ring_kernel(r,l) (x0:A->L)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_INC; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `P = cotangent_module l (r,h) (x0:A->L)` THEN
  ABBREV_TAC
   `cs = right_coset (subgroup_generated (ring_additive_group r)
                                         (ring_kernel(r,l) (x0:A->L)))
                     (ideal_pow r (ring_kernel(r,l) x0) 2)` THEN
  SUBGOAL_THEN `module l (FST(P:(A->bool)group#(L->(A->bool)->A->bool)),SND P)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `IMAGE (cs:A->A->bool) s` THEN
  SUBGOAL_THEN
   `IMAGE (cs:A->A->bool) s SUBSET
    group_carrier(FST(P:(A->bool)group#(L->(A->bool)->A->bool)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  MP_TAC(MATCH_MP SUBMODULE_MODULE_SPAN
    (REWRITE_RULE[PAIR] (ASSUME
      `module l (FST(P:(A->bool)group#(L->(A->bool)->A->bool)),SND P)`))) THEN
  DISCH_THEN(ASSUME_TAC o SPEC `IMAGE (cs:A->A->bool) s`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cs:A->A->bool) s SUBSET
    module_span l (P:(A->bool)group#(L->(A->bool)->A->bool)) (IMAGE cs s)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `FST(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                   `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                   `IMAGE (cs:A->A->bool) s`] MODULE_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?c. (!i. i IN s ==> (c:A->A) i IN ring_carrier r) /\
        a = ring_sum r s (\i. ring_mul r (c i) i)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A) IN ring_kernel(r,l) (x0:A->L)` THEN
    UNDISCH_TAC `ideal_generated r s = ring_kernel(r,l) (x0:A->L)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_FINITE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `s:A->bool`;
                 `\i. ring_mul r ((c:A->A) i) i`]
    COTANGENT_MODULE_GROUP_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(i:A) IN ring_kernel(r,l) (x0:A->L) /\ (c:A->A) i IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(i:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A->L)((c:A->A) i) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(cs:A->A->bool) (ring_mul r ((c:A->A) i) i) =
    SND(P:(A->bool)group#(L->(A->bool)->A->bool)) ((x0:A->L)(c i)) (cs i)`
  SUBST1_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term ((=) `module_span:L ring->(A->bool)group#
                            (L->(A->bool)->A->bool)->((A->bool)->bool)->
                            (A->bool)->bool`)) (concl th) &&
      not (is_forall (concl th)))) THEN
    ASM SET_TAC[]] THEN
  SUBGOAL_THEN `(h:L->A)((x0:A->L)((c:A->A) i)) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r ((c:A->A) i) i IN ring_kernel(r,l) (x0:A->L) /\
    ring_mul r ((h:L->A)(x0(c i))) i IN ring_kernel(r,l) x0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r ((c:A->A) i) i)
               (ring_mul r ((h:L->A)((x0:A->L)(c i))) i) =
    ring_mul r (ring_sub r (c i) (h(x0(c i)))) i`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(i:A) IN ring_carrier r`; `(c:A->A) i IN ring_carrier r`;
      `(h:L->A)((x0:A->L)((c:A->A) i)) IN ring_carrier r`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SIMP_TAC[num_CONV `2`; IDEAL_POW_SUC; IDEAL_POW_1;
           ASSUME `ring_ideal r (ring_kernel(r,l) (x0:A->L))`] THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
    (ASSUME `ring_homomorphism(r:A ring,l:L ring) x0`)] THEN
  ASM_SIMP_TAC[RING_SUB_REFL]);;

let COTANGENT_MODULE_SPAN_GENERATORS = prove
 (`!(l:L ring) (r:A ring) h x0 s.
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        FINITE s /\ s SUBSET ring_carrier r /\
        ideal_generated r s = ring_kernel(r,l) x0
        ==> module_span l (cotangent_module l (r,h) x0)
              (IMAGE (right_coset (subgroup_generated (ring_additive_group r)
                                                      (ring_kernel(r,l) x0))
                                  (ideal_pow r (ring_kernel(r,l) x0) 2)) s) =
            group_carrier(FST(cotangent_module l (r,h) x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    MODULE_COTANGENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET ring_kernel(r,l) (x0:A->L)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_INC; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `P = cotangent_module l (r,h) (x0:A->L)` THEN
  ABBREV_TAC
   `cs = right_coset (subgroup_generated (ring_additive_group r)
                                         (ring_kernel(r,l) (x0:A->L)))
                     (ideal_pow r (ring_kernel(r,l) x0) 2)` THEN
  SUBGOAL_THEN `module l (FST(P:(A->bool)group#(L->(A->bool)->A->bool)),SND P)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PAIR] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN
   `IMAGE (cs:A->A->bool) s SUBSET
    group_carrier(FST(P:(A->bool)group#(L->(A->bool)->A->bool)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  MP_TAC(MATCH_MP SUBMODULE_MODULE_SPAN
    (REWRITE_RULE[PAIR] (ASSUME
      `module l (FST(P:(A->bool)group#(L->(A->bool)->A->bool)),SND P)`))) THEN
  DISCH_THEN(ASSUME_TAC o SPEC `IMAGE (cs:A->A->bool) s`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cs:A->A->bool) s SUBSET
    module_span l (P:(A->bool)group#(L->(A->bool)->A->bool)) (IMAGE cs s)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `FST(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                   `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                   `IMAGE (cs:A->A->bool) s`] MODULE_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?c. (!i. i IN s ==> (c:A->A) i IN ring_carrier r) /\
        a = ring_sum r s (\i. ring_mul r (c i) i)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A) IN ring_kernel(r,l) (x0:A->L)` THEN
    UNDISCH_TAC `ideal_generated r s = ring_kernel(r,l) (x0:A->L)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_FINITE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `s:A->bool`;
                 `\i. ring_mul r ((c:A->A) i) i`]
    COTANGENT_MODULE_GROUP_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(i:A) IN ring_kernel(r,l) (x0:A->L) /\ (c:A->A) i IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(i:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A->L)((c:A->A) i) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(cs:A->A->bool) (ring_mul r ((c:A->A) i) i) =
    SND(P:(A->bool)group#(L->(A->bool)->A->bool)) ((x0:A->L)(c i)) (cs i)`
  SUBST1_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term ((=) `module_span:L ring->(A->bool)group#
                            (L->(A->bool)->A->bool)->((A->bool)->bool)->
                            (A->bool)->bool`)) (concl th) &&
      not (is_forall (concl th)))) THEN
    ASM SET_TAC[]] THEN
  SUBGOAL_THEN `(h:L->A)((x0:A->L)((c:A->A) i)) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r ((c:A->A) i) i IN ring_kernel(r,l) (x0:A->L) /\
    ring_mul r ((h:L->A)(x0(c i))) i IN ring_kernel(r,l) x0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r ((c:A->A) i) i)
               (ring_mul r ((h:L->A)((x0:A->L)(c i))) i) =
    ring_mul r (ring_sub r (c i) (h(x0(c i)))) i`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(i:A) IN ring_carrier r`; `(c:A->A) i IN ring_carrier r`;
      `(h:L->A)((x0:A->L)((c:A->A) i)) IN ring_carrier r`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SIMP_TAC[num_CONV `2`; IDEAL_POW_SUC; IDEAL_POW_1;
           ASSUME `ring_ideal r (ring_kernel(r,l) (x0:A->L))`] THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
    (ASSUME `ring_homomorphism(r:A ring,l:L ring) x0`)] THEN
  ASM_SIMP_TAC[RING_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Lengths of modules.                                                       *)
(* ------------------------------------------------------------------------- *)

(* A module spanned by m_j (j in s) with relations sum_j v_ij m_j = 0 of     *)
(* nonzero determinant, over a local PID: its length is at most that of     *)
(* l/(det v) (MODULE_LENGTH_RELATIONS_DET_LE). Induction on s: the entry of  *)
(* least valuation in column c = min s divides that column; after a row     *)
(* swap, row operations with fixed pivot row clear the column, the          *)
(* determinant splits block-triangularly, the span of the other m_j gets the *)
(* induction hypothesis and the cyclic quotient is killed by the pivot      *)
(* (MODULE_LENGTH_QUOTIENT_CYCLIC_LE).                                      *)

let PID_LOCAL_RING_DIVIDES_MINIMAL = prove
 (`!(r:A ring) (h:K->A) s.
        PID r /\ local_ring r /\ FINITE s /\ ~(s = {}) /\
        (!i. i IN s ==> h i IN ring_carrier r)
        ==> ?k. k IN s /\ !i. i IN s ==> ring_divides r (h k) (h i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r /\ s /\ t ==> u <=>
                    p /\ q ==> r ==> s /\ t ==> u`] THEN
  STRIP_TAC THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `t:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT; EXISTS_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `t:K->bool = {}` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; RING_DIVIDES_REFL];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(h:K->A) x`; `(h:K->A) k`]
    PID_LOCAL_RING_DIVIDES_TOTAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(h:K->A) k` THEN
    ASM_SIMP_TAC[];
    DISJ2_TAC THEN EXISTS_TAC `k:K` THEN ASM_SIMP_TAC[]]);;

let MODULE_LENGTH_RELATIONS_DET_STEP = prove
 (`!(l:L ring) G (e:L->B->B) s (m:num->B) (w:num->num->L) c.
        PID l /\ local_ring l /\ module l (G,e) /\ FINITE s /\
        c IN s /\ (!i. i IN s ==> c <= i) /\
        (!j. j IN s ==> m j IN group_carrier G) /\
        module_span l (G,e) (IMAGE m s) = group_carrier G /\
        (!i j. i IN s /\ j IN s ==> w i j IN ring_carrier l) /\
        (!i. i IN s ==> group_sum G s (\j. e (w i j) (m j)) = group_id G) /\
        ~(ring_det l s w = ring_0 l) /\
        finite_length_module l
          (quotient_module (ring_module l) (ideal_generated l {ring_det l s
            w})) /\
        (!i. i IN s ==> ring_divides l (w c c) (w i c)) /\
        (!G' (e':L->B->B) (m':num->B) (w':num->num->L).
            module l (G',e') /\
            (!j. j IN s DELETE c ==> m' j IN group_carrier G') /\
            module_span l (G',e') (IMAGE m' (s DELETE c)) = group_carrier G' /\
            (!i j. i IN s DELETE c /\ j IN s DELETE c
                   ==> w' i j IN ring_carrier l) /\
            (!i. i IN s DELETE c
                 ==> group_sum G' (s DELETE c) (\j. e' (w' i j) (m' j)) =
                     group_id G') /\
            ~(ring_det l (s DELETE c) w' = ring_0 l) /\
            finite_length_module l
              (quotient_module (ring_module l)
                 (ideal_generated l {ring_det l (s DELETE c) w'}))
            ==> finite_length_module l (G',e') /\
                module_length l (G',e') <=
                module_length l
                  (quotient_module (ring_module l)
                     (ideal_generated l {ring_det l (s DELETE c) w'})))
        ==> finite_length_module l (G,e) /\
            module_length l (G,e) <=
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l {ring_det l s w}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rel")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "piv") (LABEL_TAC "ih")))))))))))))) THEN
  SUBGOAL_THEN `integral_domain(l:L ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t
    (ASSUME `module (l:L ring) (G:B group,(e:L->B->B))`)))
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_0_SMUL; MODULE_SMUL_ID] THEN
  SUBGOAL_THEN
   `FINITE((s:num->bool) DELETE c) /\ ~(c IN s DELETE c) /\
    s DELETE c SUBSET s /\ c INSERT (s DELETE c) = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; DELETE_SUBSET; INSERT_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((w:num->num->L) c c = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_det (l:L ring) s (w:num->num->L) = ring_0 l)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_DET_ZERO_COLUMN THEN
    EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "piv" (MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[ASSUME `i:num IN s`;
                ASSUME `(w:num->num->L) c c = ring_0 l`; RING_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. !i. i IN s ==> (q:num->L) i IN ring_carrier l /\
                       ring_mul l ((w:num->num->L) c c) (q i) = w i c`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "piv" (MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[ASSUME `i:num IN s`; ring_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w2 = \i j. if i IN (s:num->bool) DELETE c
               then ring_add l ((w:num->num->L) i j)
                      (ring_mul l (ring_neg l ((q:num->L) i)) (w c j))
               else w i j` THEN
  SUBGOAL_THEN
   `(!i j. i IN s /\ j IN s ==> (w2:num->num->L) i j IN ring_carrier l) /\
    (!i. i IN s DELETE c ==> w2 i c = ring_0 l) /\
    (!j. w2 c j = (w:num->num->L) c j) /\
    ring_det l s w2 = ring_det l s w`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "w2" THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_NEG THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]];
      EXPAND_TAC "w2" THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[ASSUME `i IN (s:num->bool) DELETE c`] THEN
      SUBGOAL_THEN `i IN (s:num->bool)` ASSUME_TAC THENL
       [UNDISCH_TAC `i IN (s:num->bool) DELETE c` THEN SIMP_TAC[IN_DELETE];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        can (find_term ((=) `q:num->L`)) (concl th) && is_forall (concl th)))
          THEN
      REWRITE_TAC[ASSUME `i IN (s:num->bool)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC(RING_RULE
       `(a:L) IN ring_carrier l /\ b IN ring_carrier l
        ==> ring_add l (ring_mul l a b) (ring_mul l (ring_neg l b) a) =
            ring_0 l`) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "w2" THEN ASM_REWRITE_TAC[IN_DELETE];
      EXPAND_TAC "w2" THEN
      MP_TAC(ISPECL [`l:L ring`; `s:num->bool`; `w:num->num->L`; `c:num`;
                     `\i. ring_neg l ((q:num->L) i)`; `(s:num->bool) DELETE c`]
        RING_DET_ROW_OPERATIONS_FIXED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_DELETE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_NEG THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> group_sum G s (\j. (e:L->B->B) ((w2:num->num->L) i j) (m j)) =
            group_id G`
  (LABEL_TAC "rel2") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num = c` THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "rel" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(q:num->L) i IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_neg l ((q:num->L) i) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j IN s
          ==> (e:L->B->B) ((w:num->num->L) i j) (m j) IN group_carrier G /\
              e (w c j) (m j) IN group_carrier G /\
              e (ring_neg l ((q:num->L) i)) (e (w c j) (m j)) IN
              group_carrier G`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(e:L->B->B) ((w:num->num->L) c j) (m j) IN group_carrier G`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G s
        (\j. group_mul G ((e:L->B->B) ((w:num->num->L) i j) (m j))
                         (e (ring_neg l ((q:num->L) i)) (e (w c j) (m j))))`
                           THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      BETA_TAC THEN EXPAND_TAC "w2" THEN
      ASM_REWRITE_TAC[IN_DELETE] THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`G:B group`; `s:num->bool`;
                   `\j. (e:L->B->B) ((w:num->num->L) i j) (m j)`;
                   `\j. (e:L->B->B) (ring_neg l ((q:num->L) i))
                                    (e ((w:num->num->L) c j) (m j))`]
      ABELIAN_GROUP_SUM_MUL)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`;
                   `(e:L->B->B) (ring_neg l ((q:num->L) i))`; `s:num->bool`;
                   `\j. (e:L->B->B) ((w:num->num->L) c j) (m j)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      MATCH_MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`;
                           `G:B group`; `e:L->B->B`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_SIMP_TAC[RING_NEG];
      REWRITE_TAC[o_DEF] THEN BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "rel" (fun th -> REWRITE_TAC[MP (SPEC `i:num` th)
      (ASSUME `i:num IN s`)]) THEN
    USE_THEN "rel" (fun th -> REWRITE_TAC[MP (SPEC `c:num` th)
      (ASSUME `c:num IN s`)]) THEN
    ASM_SIMP_TAC[RING_NEG; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det l s (w:num->num->L) =
    ring_mul l (ring_det l (s DELETE c) (w2:num->num->L)) (w c c)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_det l s (w2:num->num->L) = ring_det l s
        (w:num->num->L)`)) THEN
    MP_TAC(ISPECL [`l:L ring`; `(s:num->bool) DELETE c`; `{c:num}`;
                   `w2:num->num->L`] RING_DET_BLOCK_TRIANGULAR) THEN
    REWRITE_TAC[FINITE_SING; IN_SING; ASSUME `FINITE((s:num->bool) DELETE c)`;
                SET_RULE `DISJOINT ((s:num->bool) DELETE c) {c}`] THEN
    SUBGOAL_THEN `(s:num->bool) DELETE c UNION {c} = s` SUBST1_TAC THENL
     [UNDISCH_TAC `c IN (s:num->bool)` THEN SET_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `c:num`; `w2:num->num->L`] RING_DET_SING) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `M1 = module_span l (G,(e:L->B->B)) (IMAGE (m:num->B) (s DELETE c))` THEN
  SUBGOAL_THEN
   `submodule l (G,(e:L->B->B)) M1 /\ M1 subgroup_of (G:B group) /\
    M1 SUBSET group_carrier G /\ IMAGE (m:num->B) (s DELETE c) SUBSET M1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `submodule l (G,(e:L->B->B)) M1` ASSUME_TAC THENL
     [EXPAND_TAC "M1" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
    EXPAND_TAC "M1" THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s DELETE c
        ==> group_sum G (s DELETE c)
              (\j. (e:L->B->B) ((w2:num->num->L) i j) (m j)) = group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i IN (s:num->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `i IN (s:num->bool) DELETE c` THEN SIMP_TAC[IN_DELETE];
      ALL_TAC] THEN
    USE_THEN "rel2" (MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[ASSUME `i IN (s:num->bool)`] THEN
    MP_TAC(ISPECL [`G:B group`; `c:num`; `(s:num->bool) DELETE c`;
                   `\j. (e:L->B->B) ((w2:num->num->L) i j) (m j)`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(e:L->B->B) ((w2:num->num->L) i c) (m c) = group_id G` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det l (s DELETE c) (w2:num->num->L) = ring_0 l) /\
    ring_det l (s DELETE c) w2 IN ring_carrier l /\
    (w:num->num->L) c c IN ring_carrier l /\
    finite_length_module l
      (quotient_module (ring_module l)
         (ideal_generated l {ring_det l (s DELETE c) w2})) /\
    finite_length_module l
      (quotient_module (ring_module l) (ideal_generated l {w c c}))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_det l (s DELETE c) (w2:num->num->L) IN ring_carrier l /\
      (w:num->num->L) c c IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_det (l:L ring) s (w:num->num->L) = ring_0 l)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `ring_det l (s DELETE c) (w2:num->num->L)`;
                   `(w:num->num->L) c c`] MODULE_LENGTH_QUOTIENT_RING_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `ring_det l s (w:num->num->L)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPECL
   [`subgroup_generated G (M1:B->bool)`; `e:L->B->B`; `m:num->B`;
    `w2:num->num->L`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
        check (fun th -> concl th =
          `IMAGE (m:num->B) (s DELETE c) SUBSET M1`)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `M1:B->bool`;
                     `IMAGE (m:num->B) (s DELETE c)`]
        MODULE_SPAN_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[SUBGROUP_GENERATED] THEN
      MP_TAC(ISPECL [`G:B group`; `M1:B->bool`; `(s:num->bool) DELETE c`;
                     `\j. (e:L->B->B) ((w2:num->num->L) i j) (m j)`]
        GROUP_SUM_SUBGROUP_GENERATED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [submodule] o check (fun th ->
          concl th = `submodule l (G,(e:L->B->B)) M1`)) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `i IN (s:num->bool) DELETE c` THEN
          UNDISCH_TAC `j IN (s:num->bool) DELETE c` THEN
          REWRITE_TAC[IN_DELETE] THEN ASM_SIMP_TAC[];
          UNDISCH_TAC `IMAGE (m:num->B) (s DELETE c) SUBSET M1` THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(e:L->B->B) ((w:num->num->L) c c) (m c) IN M1` ASSUME_TAC THENL
   [ABBREV_TAC
     `y = group_sum G (s DELETE c) (\j. (e:L->B->B) ((w:num->num->L) c j) (m
       j))` THEN
    SUBGOAL_THEN `(y:B) IN M1` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [submodule] o check (fun th ->
        concl th = `submodule l (G,(e:L->B->B)) M1`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN CONJ_TAC THENL
       [UNDISCH_TAC `j IN (s:num->bool) DELETE c` THEN REWRITE_TAC[IN_DELETE]
         THEN
        ASM_SIMP_TAC[];
        UNDISCH_TAC `IMAGE (m:num->B) (s DELETE c) SUBSET M1` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G /\
                  (e:L->B->B) ((w:num->num->L) c c) (m c) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((e:L->B->B) ((w:num->num->L) c c) (m c)) y = group_id G`
    ASSUME_TAC THENL
     [USE_THEN "rel" (MP_TAC o SPEC `c:num`) THEN
      REWRITE_TAC[ASSUME `c:num IN s`] THEN
      MP_TAC(ISPECL [`G:B group`; `c:num`; `(s:num->bool) DELETE c`;
                     `\j. (e:L->B->B) ((w:num->num->L) c j) (m j)`]
        ABELIAN_GROUP_SUM_CLAUSES) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_inv G ((e:L->B->B) ((w:num->num->L) c c) (m c)) = y`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_LINV_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:L->B->B) ((w:num->num->L) c c) (m c) = group_inv G y` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_INV_INV];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of] o check (fun th ->
      concl th = `M1 subgroup_of (G:B group)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `M1:B->bool`;
                 `(m:num->B) c`; `(w:num->num->L) c c`]
    MODULE_LENGTH_QUOTIENT_CYCLIC_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_SPAN_SUBSET];
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `module_span l (G,(e:L->B->B)) (IMAGE (m:num->B)
            s)`)) THEN
      MATCH_MP_TAC MODULE_SPAN_MONO THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INSERT] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `j:num = c` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      UNDISCH_TAC `IMAGE (m:num->B) (s DELETE c) SUBSET M1` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_DELETE]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`; `M1:B->bool`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `ring_det l (s DELETE c) (w2:num->num->L)`;
                 `(w:num->num->L) c c`] MODULE_LENGTH_QUOTIENT_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ring_det l s (w:num->num->L)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `finite_length_module l (G:B group,(e:L->B->B))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `finite_length_module l (G:B group,(e:L->B->B))`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC);;

let MODULE_LENGTH_RELATIONS_DET_LE = prove
 (`!(l:L ring) G (e:L->B->B) s (m:num->B) (v:num->num->L).
        PID l /\ local_ring l /\ module l (G,e) /\ FINITE s /\
        (!j. j IN s ==> m j IN group_carrier G) /\
        module_span l (G,e) (IMAGE m s) = group_carrier G /\
        (!i j. i IN s /\ j IN s ==> v i j IN ring_carrier l) /\
        (!i. i IN s ==> group_sum G s (\j. e (v i j) (m j)) = group_id G) /\
        ~(ring_det l s v = ring_0 l) /\
        finite_length_module l
          (quotient_module (ring_module l) (ideal_generated l {ring_det l s v}))
        ==> finite_length_module l (G,e) /\
            module_length l (G,e) <=
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l {ring_det l s v}))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!n G (e:L->B->B) s (m:num->B) (v:num->num->L).
        s HAS_SIZE n /\
        PID l /\ local_ring l /\ module l (G,e) /\
        (!j. j IN s ==> m j IN group_carrier G) /\
        module_span l (G,e) (IMAGE m s) = group_carrier G /\
        (!i j. i IN s /\ j IN s ==> v i j IN ring_carrier l) /\
        (!i. i IN s ==> group_sum G s (\j. e (v i j) (m j)) = group_id G) /\
        ~(ring_det l s v = ring_0 l) /\
        finite_length_module l
          (quotient_module (ring_module l) (ideal_generated l {ring_det l s v}))
        ==> finite_length_module l (G,e) /\
            module_length l (G,e) <=
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l {ring_det l s v}))`
  (fun th -> REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
             MAP_EVERY EXISTS_TAC [`CARD(s:num->bool)`; `m:num->B`] THEN
             ASM_REWRITE_TAC[HAS_SIZE]) THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE_0] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `s:num->bool = {}`)) THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`]
      MODULE_LENGTH_TRIVIAL) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[LE_0]] THEN
    ASM_REWRITE_TAC[FST] THEN REWRITE_TAC[trivial_group] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "module_span"))
            (lhs(concl th)))) THEN
      REWRITE_TAC[IMAGE_CLAUSES] THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
      REWRITE_TAC[SING_SUBSET; GROUP_ID]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:num->bool) /\ ~(s = {})` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(s:num->bool) HAS_SIZE SUC n`) THEN
    MESON_TAC[HAS_SIZE; HAS_SIZE_SUC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c:num. c IN (s:num->bool) /\ !i. i IN s ==> c <= i`
  (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPEC `\x:num. x IN s` num_WOP) THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [MP_TAC(ASSUME `~((s:num->bool) = {})`) THEN MESON_TAC[MEMBER_NOT_EMPTY];
      ALL_TAC] THEN
    MESON_TAC[NOT_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `\i. (v:num->num->L) i c`; `s:num->bool`]
    PID_LOCAL_RING_DIVIDES_MINIMAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i IN s ==> swap(k,c) i IN (s:num->bool)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[swap] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated l {ring_det l s (\i j. (v:num->num->L) (swap(k,c) i) j)} =
    ideal_generated l {ring_det l s v}`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `k:num = c` THENL
     [ASM_REWRITE_TAC[SWAP_REFL; I_THM; ETA_AX];
      MP_TAC(ISPECL [`l:L ring`; `s:num->bool`; `v:num->num->L`; `k:num`;
                     `c:num`] RING_DET_SWAP_ROWS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IDEAL_GENERATED_SING_NEG THEN REWRITE_TAC[RING_DET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det l s (\i j. (v:num->num->L) (swap(k,c) i) j) = ring_0 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ideal_generated l {ring_det l s (\i j. (v:num->num->L) (swap(k,c) i) j)} =
      ideal_generated l {ring_det l s v}` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\t:L->bool. ring_det l s (v:num->num->L) IN
      t`) THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SELF; RING_DET] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_0; IN_ELIM_THM; RING_DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `s:num->bool`;
                 `m:num->B`; `\i j. (v:num->num->L) (swap(k,c) i) j`; `c:num`]
    MODULE_LENGTH_RELATIONS_DET_STEP) THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "swap"))
        (lhs(concl th)))) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `swap(k,c) c = (k:num)` SUBST1_TAC THENL
     [REWRITE_TAC[swap] THEN MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) =
        "ring_divides"))
          (concl th) && is_forall(concl th))) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "swap"))
          (concl th) && is_forall(concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "HAS_SIZE"))
          (concl th))) THEN
    EXISTS_TAC `m':num->B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `(s:num->bool) HAS_SIZE SUC n`) THEN
    REWRITE_TAC[HAS_SIZE_SUC] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* A kernel bound for B4: for an endomorphism f of a finite-length module    *)
(* given on a spanning family by a matrix v, length(ker f) <= length O/(det  *)
(* v) (MODULE_LENGTH_KERNEL_LE_DET: ker and coker have the same length,      *)
(* MODULE_LENGTH_KERNEL_COKERNEL of Algebra/artinian.ml, and the cokernel    *)
(* has the relations v). The c-torsion bound QUOTIENT_RING_TORSION_LENGTH_LE *)
(* is in Algebra/artinian.ml.                                                *)

let MODULE_LENGTH_KERNEL_LE_DET = prove
 (`!(l:L ring) G (e:L->B->B) f s (m:num->B) (v:num->num->L).
        PID l /\ local_ring l /\ module l (G,e) /\ finite_length_module l (G,e)
          /\
        module_homomorphism l ((G,e),(G,e)) f /\
        FINITE s /\ (!j. j IN s ==> m j IN group_carrier G) /\
        module_span l (G,e) (IMAGE m s) = group_carrier G /\
        (!i j. i IN s /\ j IN s ==> v i j IN ring_carrier l) /\
        (!i. i IN s ==> f (m i) = group_sum G s (\j. e (v i j) (m j))) /\
        ~(ring_det l s v = ring_0 l) /\
        finite_length_module l
          (quotient_module (ring_module l) (ideal_generated l {ring_det l s v}))
        ==> finite_length_module l (subgroup_generated G (group_kernel (G,G)
          f),e) /\
            module_length l (subgroup_generated G (group_kernel (G,G) f),e) <=
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l {ring_det l s v}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = group_image (G:B group,G) f` THEN
  SUBGOAL_THEN `submodule (l:L ring) (G,(e:L->B->B)) (n:B->bool)` ASSUME_TAC
    THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN
    EXISTS_TAC `e:L->B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`]
      SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `n:B->bool`] ABELIAN_GROUP_NORMAL_SUBGROUP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`]
        SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `f:B->B`]
    MODULE_LENGTH_KERNEL_COKERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `n:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism (l:L ring) ((G,(e:L->B->B)),quotient_module (G,e) n)
      (right_coset G (n:B->bool)) /\
    group_homomorphism (G,FST(quotient_module (G,(e:L->B->B)) n))
      (right_coset G (n:B->bool)) /\
    IMAGE (right_coset G n) (group_carrier G) =
    group_carrier(FST(quotient_module (G,(e:L->B->B)) n)) /\
    abelian_group (FST(quotient_module (G,(e:L->B->B)) n)) /\
    abelian_group G /\
    module l (quotient_module (G,(e:L->B->B)) n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_epimorphism (l:L ring) ((G,(e:L->B->B)),quotient_module (G,e) n)
        (right_coset G (n:B->bool))` THEN
    REWRITE_TAC[QUOTIENT_MODULE_ALT; FST; SND; module_epimorphism;
                group_epimorphism] THEN
    SIMP_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`; `n:B->bool`]
        MODULE_QUOTIENT_MODULE) THEN
      ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; FST; SND]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `FST(quotient_module (G:B group,(e:L->B->B)) n)`;
    `SND(quotient_module (G:B group,(e:L->B->B)) n)`; `s:num->bool`;
    `\j. right_coset G (n:B->bool) ((m:num->B) j)`; `v:num->num->L`]
    MODULE_LENGTH_RELATIONS_DET_LE) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `right_coset G (n:B->bool)`)) (lhs(concl th)) &&
      is_comb(lhs(concl th)) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
       with _ -> false))) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`;
                   `FST(quotient_module (G:B group,(e:L->B->B)) n)`;
                   `SND(quotient_module (G:B group,(e:L->B->B)) n)`;
                   `right_coset G (n:B->bool)`; `IMAGE (m:num->B) s`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `FST(quotient_module (G:B group,(e:L->B->B))
      n)`;
                   `right_coset G (n:B->bool)`; `s:num->bool`;
                   `\j. (e:L->B->B) ((v:num->num->L) i j) ((m:num->B) j)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(MP (ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`]
        MODULE_SMUL)
        (ASSUME `module (l:L ring) (G,(e:L->B->B))`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `group_sum (FST(quotient_module (G:B group,(e:L->B->B)) n)) s
          (\j. SND(quotient_module (G,e) n) ((v:num->num->L) i j)
                  (right_coset G n ((m:num->B) j))) =
        group_sum (FST(quotient_module (G,e) n)) s
          (right_coset G n o (\j. e (v i j) (m j)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN
        MP_TAC(ASSUME
         `module_homomorphism (l:L ring) ((G,(e:L->B->B)),quotient_module (G,e)
           n)
            (right_coset G (n:B->bool))`) THEN
        REWRITE_TAC[QUOTIENT_MODULE_ALT; FST; SND; module_homomorphism] THEN
        DISCH_THEN(MP_TAC o SPECL [`(v:num->num->L) i j`; `(m:num->B) j`] o
          CONJUNCT2) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
        REWRITE_TAC[GSYM th]]) THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term ((=) `f:B->B`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_sum" with _ ->
          false)) (concl th)
      then REWRITE_TAC[GSYM(MP (SPEC `i:num` th) (ASSUME `i:num IN s`))] THEN
        ASSUME_TAC th
      else failwith "no") THEN
    SUBGOAL_THEN `(f:B->B) (m(i:num)) IN group_carrier G /\ (f:B->B) (m i) IN n`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if is_forall(concl th) &&
            can (find_term ((=) `f:B->B`)) (concl th) &&
            can (find_term (fun t -> try fst(dest_const t) = "group_sum"
                                     with _ -> false)) (concl th)
          then REWRITE_TAC[MP (SPEC `i:num` th) (ASSUME `i:num IN s`)]
          else failwith "no") THEN
        REWRITE_TAC[GROUP_SUM];
        EXPAND_TAC "n" THEN REWRITE_TAC[group_image] THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
    MP_TAC(ISPECL [`G:B group`; `n:B->bool`] QUOTIENT_GROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(f:B->B)(m(i:num))`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent module under a surjection, and the congruence ideal.        *)
(* Isomorphic l-algebras with corresponding points have the same cotangent   *)
(* length (LENGTH_COTANGENT_MODULE_ISOMORPHISMS, LENGTH_COTANGENT_MODULE_LE  *)
(* both ways).                                                               *)
(* ------------------------------------------------------------------------- *)

let LENGTH_COTANGENT_MODULE_LE = prove
 (`!(l:L ring) (r:A ring) h x0 (t:B ring) k y0 (u:A->B).
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        ring_homomorphism(l,t) k /\ ring_homomorphism(t,l) y0 /\
        ring_homomorphism(r,t) u /\ IMAGE u (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> u(h c) = k c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a) /\
        finite_length_module l (cotangent_module l (r,h) x0)
        ==> finite_length_module l (cotangent_module l (t,k) y0) /\
            module_length l (cotangent_module l (t,k) y0) <=
            module_length l (cotangent_module l (r,h) x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `t:B ring`;
                 `k:L->B`; `y0:B->L`; `u:A->B`]
    COTANGENT_MODULE_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_LENGTH_EPIMORPHISM THEN
  EXISTS_TAC `g:(A->bool)->(B->bool)` THEN
  ASM_SIMP_TAC[MODULE_COTANGENT_MODULE]);;

let CONGRUENCE_IDEAL_SUBSET = prove
 (`!(l:L ring) (r:A ring) x0 (t:B ring) y0 (u:A->B).
        ring_homomorphism(r,l) x0 /\ ring_homomorphism(t,l) y0 /\
        ring_homomorphism(r,t) u /\ IMAGE u (ring_carrier r) = ring_carrier t /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a)
        ==> IMAGE x0 {a | a IN ring_carrier r /\
                          !b. b IN ring_kernel(r,l) x0
                              ==> ring_mul r a b = ring_0 r}
            SUBSET
            IMAGE y0 {a | a IN ring_carrier t /\
                          !b. b IN ring_kernel(t,l) y0
                              ==> ring_mul t a b = ring_0 t}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN EXISTS_TAC `(u:A->B) a` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `b:B` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B) IN IMAGE (u:A->B) (ring_carrier r)` MP_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a':A`) THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_0]);;

let COTANGENT_CONGRUENCE_RING_ISOMORPHISM = prove
 (`!(l:L ring) (r:A ring) h x0 (t:B ring) k y0 u.
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        ring_homomorphism(l,t) k /\ ring_homomorphism(t,l) y0 /\
        ring_isomorphism(r,t) u /\
        (!c. c IN ring_carrier l ==> u(h c) = k c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a)
        ==> (finite_length_module l (cotangent_module l (r,h) x0) <=>
             finite_length_module l (cotangent_module l (t,k) y0)) /\
            (finite_length_module l (cotangent_module l (r,h) x0)
             ==> module_length l (cotangent_module l (r,h) x0) =
                 module_length l (cotangent_module l (t,k) y0)) /\
            IMAGE x0 {a | a IN ring_carrier r /\
                          !b. b IN ring_kernel(r,l) x0
                              ==> ring_mul r a b = ring_0 r} =
            IMAGE y0 {a | a IN ring_carrier t /\
                          !b. b IN ring_kernel(t,l) y0
                              ==> ring_mul t a b = ring_0 t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u':B->A` STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_isomorphism; ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `IMAGE (u:A->B) (ring_carrier r) = ring_carrier t /\
    IMAGE (u':B->A) (ring_carrier t) = ring_carrier r /\
    (!c. c IN ring_carrier l ==> u'((k:L->B) c) = (h:L->A) c) /\
    (!b. b IN ring_carrier t ==> (x0:A->L)(u' b) = (y0:B->L) b)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `t:B ring`;
                 `k:L->B`; `y0:B->L`; `u:A->B`] LENGTH_COTANGENT_MODULE_LE) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:B ring`; `k:L->B`; `y0:B->L`; `r:A ring`;
                 `h:L->A`; `x0:A->L`; `u':B->A`] LENGTH_COTANGENT_MODULE_LE)
                   THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `x0:A->L`; `t:B ring`; `y0:B->L`;
                 `u:A->B`] CONGRUENCE_IDEAL_SUBSET) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:B ring`; `y0:B->L`; `r:A ring`; `x0:A->L`;
                 `u':B->A`] CONGRUENCE_IDEAL_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[SUBSET_ANTISYM; LE_ANTISYM]);;

(* ------------------------------------------------------------------------- *)
(* The length of O/eta is at most the length of the cotangent module.        *)
(* ------------------------------------------------------------------------- *)

let DIAGONAL_RELATIONS_SYZYGY_MATRIX = prove
 (`!(l:L ring) (r:A ring) h x0 k (g:K->A) (d:K->L).
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        FINITE k /\
        (!i. i IN k
             ==> g i IN ring_kernel(r,l) x0 /\ d i IN ring_carrier l /\
                 ring_mul r (h(d i)) (g i) IN
                 ideal_pow r (ring_kernel(r,l) x0) 2) /\
        ideal_generated r (IMAGE g k) = ring_kernel(r,l) x0
        ==> ?V. (!i j. i IN k /\ j IN k ==> V i j IN ring_carrier r) /\
                (!i. i IN k
                     ==> ring_sum r k (\j. ring_mul r (V i j) (g j)) =
                         ring_0 r) /\
                x0(ring_det r k V) = ring_product l k d /\
                (!b. b IN ring_kernel(r,l) x0
                     ==> ring_mul r (ring_det r k V) b = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ?u. (!j. j IN k ==> (u:K->A) j IN ring_kernel(r,l) (x0:A->L)) /\
                ring_mul r ((h:L->A)(d i)) (g i) =
                ring_sum r k (\j. ring_mul r ((g:K->A) j) (u j))`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:(A group#(A->A->A))`;
                   `k:K->bool`; `g:K->A`; `ring_kernel(r,l) (x0:A->L)`;
                   `ring_mul r ((h:L->A)((d:K->L) i)) ((g:K->A) i)`]
      MODULE_IDEAL_PRODUCT_GENERATED_REPRESENTATION) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE; RING_MODULE_FST_SND;
                 GROUP_SUM_RING_ADDITIVE_GROUP;
                 MODULE_IDEAL_PRODUCT_RING_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[num_CONV `2:num`; IDEAL_POW_SUC; IDEAL_POW_1;
             ASSUME `ring_ideal r (ring_kernel(r,l) (x0:A->L))`];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `u:K->K->A`) THEN
  SUBGOAL_THEN
   `!i j. i IN k /\ j IN k ==> (u:K->K->A) i j IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN k ==> (g:K->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `V = \i j. ring_sub r (if i = j then (h:L->A)((d:K->L) i) else ring_0 r)
                        ((u:K->K->A) i j)` THEN
  SUBGOAL_THEN `!i j. i IN k /\ j IN k ==> (V:K->K->A) i j IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ring_sum r k (\j. ring_mul r ((V:K->K->A) i j) ((g:K->A) j)) =
            ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXPAND_TAC "V" THEN
    ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_SUM_SUB] THEN
    SUBGOAL_THEN `(h:L->A)((d:K->L) i) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum r k (\j. ring_mul r
         (ring_sub r (if i = j then (h:L->A)((d:K->L) j) else ring_0 r)
                     ((u:K->K->A) i j)) ((g:K->A) j)) =
      ring_sum r k (\j. ring_sub r
         (if j = i then ring_mul r (h(d i)) (g i) else ring_0 r)
         (ring_mul r (g j) (u i j)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `i:K = j` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `(x:A) IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
          ==> ring_mul r (ring_sub r x y) z =
              ring_sub r (ring_mul r x z) (ring_mul r z y)`) THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `(y:A) IN ring_carrier r /\ z IN ring_carrier r
          ==> ring_mul r (ring_sub r (ring_0 r) y) z =
              ring_sub r (ring_0 r) (ring_mul r z y)`) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (is_forall o concl) o
      check (can (find_term ((=) `ring_sum:A ring->(K->bool)->(K->A)->A`)) o
             concl)) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM];
    ALL_TAC] THEN
  EXISTS_TAC `V:K->K->A` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `l:L ring`; `x0:A->L`; `k:K->bool`;
                   `V:K->K->A`] RING_DET_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_det l k (\i j. if i = j then (d:K->L) i else ring_0 l)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_DET_DIAGONAL] THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
      SIMP_TAC[];
      MATCH_MP_TAC RING_DET_EQ THEN MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN
      STRIP_TAC THEN EXPAND_TAC "V" THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `l:L ring`; `x0:A->L`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        W(MP_TAC o PART_MATCH (lhand o rand) th o rand o snd)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
        ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `(x0:A->L)((u:K->K->A) i j) = ring_0 l` SUBST1_TAC THENL
       [SUBGOAL_THEN `(u:K->K->A) i j IN ring_kernel(r,l) (x0:A->L)`
        MP_TAC THENL
         [ASM_SIMP_TAC[]; SIMP_TAC[ring_kernel; IN_ELIM_THM]];
        ALL_TAC] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
                     (ASSUME `ring_homomorphism(r:A ring,l:L ring) x0`);
                   RING_SUB_RZERO; RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel(r,l) (x0:A->L) SUBSET
    element_annihilator r (ring_module r) (ring_det r k (V:K->K->A))`
  MP_TAC THENL
   [UNDISCH_TAC
     `ideal_generated r (IMAGE (g:K->A) k) = ring_kernel(r,l) (x0:A->L)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    SIMP_TAC[RING_IDEAL_ELEMENT_ANNIHILATOR; MODULE_RING_MODULE;
             RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; RING_DET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; element_annihilator; IN_ELIM_THM;
                RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_DET_DEPENDENT_COLUMNS_MUL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; element_annihilator; IN_ELIM_THM; RING_MODULE_FST_SND;
                RING_ADDITIVE_GROUP] THEN
    MESON_TAC[RING_MUL_SYM; RING_DET]]);;

let RING_PRODUCT_IN_CONGRUENCE_IDEAL = prove
 (`!(l:L ring) (r:A ring) h x0 k (g:K->A) (d:K->L).
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        FINITE k /\
        (!i. i IN k
             ==> g i IN ring_kernel(r,l) x0 /\ d i IN ring_carrier l /\
                 ring_mul r (h(d i)) (g i) IN
                 ideal_pow r (ring_kernel(r,l) x0) 2) /\
        ideal_generated r (IMAGE g k) = ring_kernel(r,l) x0
        ==> ring_product l k d IN
            IMAGE x0 {a | a IN ring_carrier r /\
                          !b. b IN ring_kernel(r,l) x0
                              ==> ring_mul r a b = ring_0 r}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `V:K->K->A` STRIP_ASSUME_TAC o
    MATCH_MP DIAGONAL_RELATIONS_SYZYGY_MATRIX) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `ring_det r k (V:K->K->A)` THEN ASM_REWRITE_TAC[RING_DET]);;

let RING_IDEAL_CONGRUENCE_IDEAL = prove
 (`!(l:L ring) (r:A ring) x0.
        ring_homomorphism(r,l) x0 /\ IMAGE x0 (ring_carrier r) = ring_carrier l
        ==> ring_ideal l
              (IMAGE x0 {a | a IN ring_carrier r /\
                             !b. b IN ring_kernel(r,l) x0
                                 ==> ring_mul r a b = ring_0 r})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[ring_epimorphism] THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!b:A. b IN ring_kernel(r,l) (x0:A->L) ==> b IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(X_GEN_TAC `z:A` THEN DISCH_TAC) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LNEG; RING_NEG_0; RING_ADD_RDISTRIB;
               RING_ADD_LZERO; GSYM RING_MUL_ASSOC; RING_MUL_RZERO; RING_0]);;

let COTANGENT_DIAGONAL_GENERATORS = prove
 (`!(l:L ring) (r:A ring) h x0.
        PID l /\ ~field l /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        (?s. FINITE s /\ s SUBSET ring_carrier r /\
             ideal_generated r s = ring_kernel(r,l) x0) /\
        finite_length_module l (cotangent_module l (r,h) x0)
        ==> ?n (g:num->A) (d:num->L).
              (!i. i IN 1..n
                   ==> g i IN ring_kernel(r,l) x0 /\ d i IN ring_carrier l /\
                       ring_mul r (h(d i)) (g i) IN
                       ideal_pow r (ring_kernel(r,l) x0) 2) /\
              ideal_generated r (IMAGE g (1..n)) = ring_kernel(r,l) x0 /\
              ~(ring_product l (1..n) d = ring_0 l) /\
              finite_length_module l
                (quotient_module (ring_module l)
                   (ideal_generated l {ring_product l (1..n) d})) /\
              module_length l
                (quotient_module (ring_module l)
                   (ideal_generated l {ring_product l (1..n) d})) =
              module_length l (cotangent_module l (r,h) x0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  SUBGOAL_THEN `integral_domain(l:L ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) (x0:A->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    MODULE_COTANGENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `P = cotangent_module l (r,h) (x0:A->L)` THEN
  SUBGOAL_THEN `module (l:L ring)
                 (FST(P:(A->bool)group#(L->(A->bool)->A->bool)),SND P)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_length_module (l:L ring)
                 (FST(P:(A->bool)group#(L->(A->bool)->A->bool)),SND P)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `FST(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                 `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`]
    MODULE_TORSION_FINITE_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `FST(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                 `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`]
    PID_TORSION_CYCLIC_INTERNAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->A->bool`
   (X_CHOOSE_THEN `p:num->L` (X_CHOOSE_THEN `kx:num->num`
     STRIP_ASSUME_TAC)))) THEN
  POP_ASSUM(fun th1 -> POP_ASSUM(fun th2 -> POP_ASSUM(fun th3 ->
    LABEL_TAC "xj" th3 THEN LABEL_TAC "span" th2 THEN
    LABEL_TAC "indep" th1))) THEN
  SUBGOAL_THEN
   `?b. !j. 1 <= j /\ j <= m
            ==> (b:num->A) j IN ring_kernel(r,l) (x0:A->L) /\
                (x:num->A->bool) j =
                right_coset (subgroup_generated (ring_additive_group r)
                                                (ring_kernel(r,l) x0))
                            (ideal_pow r (ring_kernel(r,l) x0) 2) (b j)`
  (X_CHOOSE_THEN `b:num->A` (LABEL_TAC "b")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "xj" (MP_TAC o CONJUNCT1 o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o
                   SPEC `j:num`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= m
        ==> ring_pow l ((p:num->L) j) (kx j) IN ring_carrier l /\
            ~(ring_pow l (p j) (kx j) = ring_0 l) /\
            (x:num->A->bool) j IN
            group_carrier(FST(P:(A->bool)group#(L->(A->bool)->A->bool))) /\
            {c | c IN ring_carrier l /\
                 SND P c (x j) = group_id(FST P)} =
            ideal_generated l {ring_pow l (p j) (kx j)}`
  (LABEL_TAC "q") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "xj" (STRIP_ASSUME_TAC o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o
                   SPEC `j:num`) THEN
    SUBGOAL_THEN `(p:num->L) j IN ring_carrier l /\ ~(p j = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_prime]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    USE_THEN "b" (MP_TAC o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o
                  SPEC `j:num`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:L` THEN ASM_CASES_TAC `(c:L) IN ring_carrier l` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `c:L` o check (is_forall o concl) o
        check (can (find_term ((=) `ring_divides:L ring->L->L->bool`)) o
               concl)) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "b" (MP_TAC o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o
                    SPEC `j:num`) THEN
      SIMP_TAC[];
      ASM_SMT_TAC[RING_DIVIDES_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= m
        ==> submodule l (P:(A->bool)group#(L->(A->bool)->A->bool))
                      (module_span l P {(x:num->A->bool) j}) /\
            module l (subgroup_generated (FST P) (module_span l P {x j}),
                      SND P) /\
            finite_length_module l
              (subgroup_generated (FST P) (module_span l P {x j}),SND P) /\
            finite_length_module l
              (quotient_module (ring_module l)
                 (ideal_generated l {ring_pow l ((p:num->L) j) (kx j)})) /\
            module_length l
              (subgroup_generated (FST P) (module_span l P {x j}),SND P) =
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l {ring_pow l (p j) (kx j)}))`
  (LABEL_TAC "len") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "q" (STRIP_ASSUME_TAC o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o
                  SPEC `j:num`) THEN
    SUBGOAL_THEN `submodule l (P:(A->bool)group#(L->(A->bool)->A->bool))
                        (module_span l P {(x:num->A->bool) j})` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module l (subgroup_generated
                  (FST(P:(A->bool)group#(L->(A->bool)->A->bool)))
                  (module_span l P {(x:num->A->bool) j}),SND P)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `P:(A->bool)group#(L->(A->bool)->A->bool)`;
                   `module_span l (P:(A->bool)group#(L->(A->bool)->A->bool))
                      {(x:num->A->bool) j}`]
      MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `FST(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                   `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                   `(x:num->A->bool) j`; `ring_pow l ((p:num->L) j) (kx j)`]
      ISOMORPHIC_MODULE_CYCLIC_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `quotient_module (ring_module l)
                      (ideal_generated l {ring_pow l ((p:num->L) j) (kx j)})`;
                   `(subgroup_generated
                      (FST(P:(A->bool)group#(L->(A->bool)->A->bool)))
                      (module_span l P {(x:num->A->bool) j}),SND P)`]
      MODULE_LENGTH_ISOMORPHIC) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_length l (P:(A->bool)group#(L->(A->bool)->A->bool)) =
    nsum (1..m) (\j. module_length l
                       (quotient_module (ring_module l)
                          (ideal_generated l
                             {ring_pow l ((p:num->L) j) (kx j)})))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `FST(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                   `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`; `1..m`;
                   `\j. module_span l (P:(A->bool)group#(L->(A->bool)->A->bool))
                          {(x:num->A->bool) j}`]
      MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_NUMSEG; PAIR; FINITE_NUMSEG] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_SMT_TAC[];
        X_GEN_TAC `z:A->bool` THEN DISCH_TAC THEN
        USE_THEN "span" MATCH_MP_TAC THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) =
          `group_carrier(FST(P:(A->bool)group#(L->(A->bool)->A->bool)))`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) =
          `group_id(FST(P:(A->bool)group#(L->(A->bool)->A->bool)))`)) THEN
        X_GEN_TAC `y:num->A->bool` THEN STRIP_TAC THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        USE_THEN "indep" (MP_TAC o SPEC `y:num->A->bool`) THEN
        REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `sum_module (1..m)
                      (\i. subgroup_generated
                             (FST(P:(A->bool)group#(L->(A->bool)->A->bool)))
                             (module_span l P {(x:num->A->bool) i}),SND P)`;
                   `P:(A->bool)group#(L->(A->bool)->A->bool)`]
      MODULE_LENGTH_ISOMORPHIC) THEN
    MP_TAC(ISPECL [`l:L ring`; `1..m`;
                   `\i. subgroup_generated
                          (FST(P:(A->bool)group#(L->(A->bool)->A->bool)))
                          (module_span l P {(x:num->A->bool) i}),SND P`]
      MODULE_LENGTH_SUM_MODULE) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SUM_MODULE THEN REWRITE_TAC[IN_NUMSEG] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `1..m`; `\j. ring_pow l ((p:num->L) j) (kx j)`]
    MODULE_LENGTH_QUOTIENT_RING_PRODUCT) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) =
    `module_length l (P:(A->bool)group#(L->(A->bool)->A->bool))`)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `s:A->bool` FINITE_INDEX_NUMSEG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (STRIP_ASSUME_TAC o GSYM)) THEN
  ABBREV_TAC `N = CARD(s:A->bool)` THEN
  SUBGOAL_THEN
   `?beta. !i. 1 <= i /\ i <= N
               ==> (!j. 1 <= j /\ j <= m
                        ==> (beta:num->num->L) i j IN ring_carrier l) /\
                   ring_sub r ((a:num->A) i)
                     (ring_sum r (1..m)
                        (\j. ring_mul r ((h:L->A)(beta i j)) ((b:num->A) j)))
                   IN ideal_pow r (ring_kernel(r,l) (x0:A->L)) 2`
  (X_CHOOSE_THEN `beta:num->num->L` (LABEL_TAC "beta")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:num->A) i IN ring_kernel(r,l) (x0:A->L)` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `ring_kernel(r,l) (x0:A->L)`)) THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `s:A->bool`)) THEN
      REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "span" (MP_TAC o SPEC
     `right_coset (subgroup_generated (ring_additive_group r)
                                      (ring_kernel(r,l) (x0:A->L)))
                  (ideal_pow r (ring_kernel(r,l) x0) 2) ((a:num->A) i)`) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?be. !j. 1 <= j /\ j <= m
               ==> (be:num->L) j IN ring_carrier l /\
                   (y:num->A->bool) j =
                   SND(P:(A->bool)group#(L->(A->bool)->A->bool)) (be j)
                      ((x:num->A->bool) j)`
    (X_CHOOSE_TAC `be:num->L`) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        can (find_term ((=) `module_span:L ring->(A->bool)group#
                               (L->(A->bool)->A->bool)->
                               ((A->bool)->bool)->(A->bool)->bool`))
            (concl th) &&
        is_forall (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`;
                     `FST(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                     `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`;
                     `(x:num->A->bool) j`] MODULE_SPAN_SING) THEN
      USE_THEN "q" (MP_TAC o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o
                    SPEC `j:num`) THEN
      REWRITE_TAC[PAIR] THEN STRIP_TAC THEN ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `be:num->L` THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j <= m
          ==> ring_mul r ((h:L->A)((be:num->L) j)) ((b:num->A) j) IN
              ring_kernel(r,l) (x0:A->L)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum r (1..m)
        (\j. ring_mul r ((h:L->A)((be:num->L) j)) ((b:num->A) j))
      IN ring_kernel(r,l) (x0:A->L)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[IN_NUMSEG];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`(a:num->A) i`;
      `ring_sum r (1..m)
         (\j. ring_mul r ((h:L->A)((be:num->L) j)) ((b:num->A) j))`] o
     check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_sub:A ring->A->A->A`)) (concl th) &&
      can (find_term ((=) `right_coset:(A)group->(A->bool)->A->A->bool`))
          (concl th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `1..m`;
                   `\j. ring_mul r ((h:L->A)((be:num->L) j)) ((b:num->A) j)`]
      COTANGENT_MODULE_GROUP_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) =
      `group_sum (FST(P:(A->bool)group#(L->(A->bool)->A->bool))) (1..m)
                 (y:num->A->bool)`)) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o SPEC `j:num` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `be:num->L`)) (concl th) &&
        can (find_term ((=) `y:num->A->bool`)) (concl th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "b" (MP_TAC o C MP (ASSUME `1 <= (j:num) /\ j <= m`) o
                  SPEC `j:num`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `SND(P:(A->bool)group#(L->(A->bool)->A->bool))`))
          (concl th) &&
      can (find_term ((=) `h:L->A`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= N ==> (a:num->A) i IN ring_kernel(r,l) (x0:A->L)`
  (LABEL_TAC "aI") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_kernel(r,l) (x0:A->L)` &&
      can (find_term ((=) `s:A->bool`)) (concl th))) THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `s:A->bool`)) THEN
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= N
        ==> ring_sum r (1..m)
              (\j. ring_mul r ((h:L->A)((beta:num->num->L) i j))
                              ((b:num->A) j))
            IN ring_kernel(r,l) (x0:A->L)`
  (LABEL_TAC "sumI") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = \k. if k <= m then (b:num->A) k
            else ring_sub r ((a:num->A)(k - m))
                   (ring_sum r (1..m)
                      (\j. ring_mul r
                             ((h:L->A)((beta:num->num->L) (k - m) j))
                             (b j)))` THEN
  ABBREV_TAC
   `d = \k. if k <= m then ring_pow l ((p:num->L) k) (kx k)
            else ring_1 l` THEN
  SUBGOAL_THEN
   `ring_product l (1..m) (\j. ring_pow l ((p:num->L) j) (kx j)) =
    ring_product l (1..m+N) (d:num->L)`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_product l (1..m) (d:num->L)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN EXPAND_TAC "d" THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
      STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC RING_PRODUCT_EQ THEN EXPAND_TAC "d" THEN
      SIMP_TAC[IN_NUMSEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 1..m + N ==> (g:num->A) i IN ring_kernel(r,l) (x0:A->L)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    EXPAND_TAC "g" THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [USE_THEN "b" (MP_TAC o SPEC `k:num`) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "aI" MATCH_MP_TAC THEN ASM_ARITH_TAC;
        USE_THEN "sumI" MATCH_MP_TAC THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`m + N:num`; `g:num->A`; `d:num->L`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `ring_product l (1..m+N) (d:num->L)`)) THEN
  REWRITE_TAC[GSYM IN_NUMSEG] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[IN_NUMSEG] o
      check (fun th -> concl th = `k IN 1..m + N`)) THEN STRIP_TAC THEN
    EXPAND_TAC "g" THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [USE_THEN "q" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`; `{ring_pow l ((p:num->L) k) (kx k)}`;
                     `ring_pow l ((p:num->L) k) (kx k)`]
        IDEAL_GENERATED_INC) THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) =
        `ideal_generated l {ring_pow l ((p:num->L) k) (kx k)}`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "b" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      SUBGOAL_THEN
       `ring_mul r ((h:L->A)(ring_pow l ((p:num->L) k) (kx k)))
                   ((b:num->A) k) IN ring_kernel(r,l) (x0:A->L)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC
        `ring_mul r ((h:L->A)(ring_pow l ((p:num->L) k) (kx k)))
                    ((b:num->A) k)` o
        check (fun th -> try let v,bd = dest_forall(concl th) in
                             not(is_forall bd) && is_imp bd &&
                             is_iff(rand bd)
                         with Failure _ -> false)) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM(MP_TAC o
        SPECL [`ring_pow l ((p:num->L) k) (kx k)`; `(b:num->A) k`] o
        check (fun th -> try let v,bd = dest_forall(concl th) in
                             is_forall bd &&
                             can (find_term ((=) `h:L->A`)) bd &&
                             can (find_term ((=)
                               `SND(P:(A->bool)group#
                                      (L->(A->bool)->A->bool))`)) bd
                         with Failure _ -> false)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(x:num->A->bool) k`)) THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) =
        `SND(P:(A->bool)group#(L->(A->bool)->A->bool))
           (ring_pow l ((p:num->L) k) (kx k)) ((x:num->A->bool) k)`)) THEN
      FIRST_ASSUM(ACCEPT_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) =
        `group_id(FST(P:(A->bool)group#(L->(A->bool)->A->bool)))`));
      REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
                     (ASSUME `ring_homomorphism(l:L ring,r:A ring) h`)] THEN
      SUBGOAL_THEN `1 <= (k:num) - m /\ k - m <= N` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub r ((a:num->A) (k - m))
          (ring_sum r (1..m)
             (\j. ring_mul r ((h:L->A)((beta:num->num->L) (k - m) j))
                             ((b:num->A) j)))
        IN ring_carrier r`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_SUM] THEN
        USE_THEN "aI" (MP_TAC o SPEC `(k:num) - m`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LID] THEN
      USE_THEN "beta" (MP_TAC o
        C MP (ASSUME `1 <= (k:num) - m /\ k - m <= N`) o
        SPEC `(k:num) - m`) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ABBREV_TAC `J = ideal_generated r (IMAGE (g:num->A) (1..m + N))` THEN
    SUBGOAL_THEN `ring_ideal r (J:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. k IN 1..m + N ==> (g:num->A) k IN J` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "J" THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
        REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_kernel(r,l) (x0:A->L)` &&
      can (find_term ((=) `s:A->bool`)) (concl th))) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `s:A->bool`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sum r (1..m)
        (\j. ring_mul r ((h:L->A)((beta:num->num->L) i j)) ((g:num->A) j)) =
      ring_sum r (1..m) (\j. ring_mul r (h(beta i j)) ((b:num->A) j))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:num->A)(m + i) =
      ring_sub r ((a:num->A) i)
        (ring_sum r (1..m)
           (\j. ring_mul r ((h:L->A)((beta:num->num->L) i j))
                           ((b:num->A) j)))`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      REWRITE_TAC[ARITH_RULE `(m:num) + i <= m <=> i = 0`; ADD_SUB2] THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= (i:num) ==> ~(i = 0)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:num->A) i IN ring_carrier r` ASSUME_TAC THENL
     [USE_THEN "aI" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(a:num->A) i =
      ring_add r (g (m + i))
        (ring_sum r (1..m)
           (\j. ring_mul r ((h:L->A)((beta:num->num->L) i j))
                           ((g:num->A) j)))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `(x:A) IN ring_carrier r /\ y IN ring_carrier r
        ==> x = ring_add r (ring_sub r x y) y`) THEN
      ASM_REWRITE_TAC[RING_SUM];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `J:A->bool`)) (concl th))) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[IN_NUMSEG]] THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
         [USE_THEN "beta" (MP_TAC o
            C MP (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= N`)) o
            SPEC `i:num`) THEN
          DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
          ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
            can (find_term ((=) `J:A->bool`)) (concl th))) THEN
          REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `1..m`; `\j. ring_pow l ((p:num->L) j) (kx j)`]
    INTEGRAL_DOMAIN_PRODUCT_EQ_0) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[]);;

let LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT = prove
 (`!(l:L ring) (r:A ring) h x0.
        PID l /\ ~field l /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        (?s. FINITE s /\ s SUBSET ring_carrier r /\
             ideal_generated r s = ring_kernel(r,l) x0) /\
        finite_length_module l (cotangent_module l (r,h) x0)
        ==> finite_length_module l
              (quotient_module (ring_module l)
                (IMAGE x0 {a | a IN ring_carrier r /\
                               !b. b IN ring_kernel(r,l) x0
                                   ==> ring_mul r a b = ring_0 r})) /\
            module_length l
              (quotient_module (ring_module l)
                (IMAGE x0 {a | a IN ring_carrier r /\
                               !b. b IN ring_kernel(r,l) x0
                                   ==> ring_mul r a b = ring_0 r})) <=
            module_length l (cotangent_module l (r,h) x0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COTANGENT_DIAGONAL_GENERATORS) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `g:num->A`
    (X_CHOOSE_THEN `d:num->L` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `1..n`;
                 `g:num->A`; `d:num->L`] RING_PRODUCT_IN_CONGRUENCE_IDEAL) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_ideal l (IMAGE (x0:A->L)
      {a | a IN ring_carrier r /\
           !b. b IN ring_kernel(r,l) x0 ==> ring_mul r a b = ring_0 r})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_CONGRUENCE_IDEAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    EXISTS_TAC `(h:L->A) c` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `ideal_generated l {ring_product l (1..n) (d:num->L)}`;
    `IMAGE (x0:A->L) {a | a IN ring_carrier r /\
                          !b. b IN ring_kernel(r,l) x0
                              ==> ring_mul r a b = ring_0 r}`]
   MODULE_LENGTH_QUOTIENT_RING_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]);;

let LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT_SURJECTIVE = prove
 (`!(l:L ring) (r:A ring) h x0 (t:B ring) y0 (u:A->B).
        PID l /\ ~field l /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        ring_homomorphism(t,l) y0 /\ ring_homomorphism(r,t) u /\
        IMAGE u (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a) /\
        (?s. FINITE s /\ s SUBSET ring_carrier r /\
             ideal_generated r s = ring_kernel(r,l) x0) /\
        finite_length_module l (cotangent_module l (r,h) x0)
        ==> finite_length_module l
              (quotient_module (ring_module l)
                (IMAGE y0 {a | a IN ring_carrier t /\
                               !b. b IN ring_kernel(t,l) y0
                                   ==> ring_mul t a b = ring_0 t})) /\
            module_length l
              (quotient_module (ring_module l)
                (IMAGE y0 {a | a IN ring_carrier t /\
                               !b. b IN ring_kernel(t,l) y0
                                   ==> ring_mul t a b = ring_0 t})) <=
            module_length l (cotangent_module l (r,h) x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `x0:A->L`; `t:B ring`; `y0:B->L`;
                 `u:A->B`] CONGRUENCE_IDEAL_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `IMAGE (x0:A->L) {a | a IN ring_carrier r /\
                          !b. b IN ring_kernel(r,l) x0
                              ==> ring_mul r a b = ring_0 r}`;
    `IMAGE (y0:B->L) {a | a IN ring_carrier t /\
                          !b. b IN ring_kernel(t,l) y0
                              ==> ring_mul t a b = ring_0 t}`]
   MODULE_LENGTH_QUOTIENT_RING_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_IDEAL_CONGRUENCE_IDEAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    (CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM]; ALL_TAC]) THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `c:L` THEN DISCH_TAC THENL
     [EXISTS_TAC `(h:L->A) c` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      EXISTS_TAC `(u:A->B)((h:L->A) c)` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ASM_SMT_TAC[LE_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* Tate's lemma and the length of the cotangent module of a complete        *)
(* intersection (A4).                                                       *)
(* ------------------------------------------------------------------------- *)

let POWSER_DVR_WEAKLY_REGULAR_KRULL_DIM = prove
 (`!(l:L ring) w n (h:num->(num->num)->L) k.
        PID l /\ local_ring l /\ ~field l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        (!i. i < k
             ==> h i IN ring_carrier(powser_ring l {i:num | i < n}) /\
                 h i monomial_1 IN ideal_generated l {w}) /\
        krull_dim (quotient_ring (powser_ring l {i:num | i < n})
                     (ideal_generated (powser_ring l {i:num | i < n})
                        {h i | i | i < k})) + k = n + 1
        ==> module_weakly_regular (powser_ring l {i:num | i < n})
              (ring_module (powser_ring l {i:num | i < n})) (list_of_seq h k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `n:num`; `w:L`] POWSER_RING_DVR_REGULAR_SEQUENCE)
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`; `ideal_generated l {w:L}`;
                 `{w:L}`] POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; SING_SUBSET; IDEAL_GENERATED_INC; IN_SING] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC `P = powser_ring (l:L ring) {i:num | i < n}` THEN
  ABBREV_TAC
   `M = {p | p IN ring_carrier P /\
             (p:(num->num)->L) monomial_1 IN ideal_generated l {w:L}}` THEN
  SUBGOAL_THEN `noetherian_ring (P:((num->num)->L) ring) /\ local_ring P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[regular_local_ring]; ALL_TAC] THEN
  REWRITE_TAC[module_weakly_regular; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]
    THEN
  REWRITE_TAC[ring_module] THEN
  MATCH_MP_TAC MODULE_WEAKLY_REGULAR_FROM_KRULL_DIM THEN
  MAP_EVERY EXISTS_TAC
   [`M:((num->num)->L)->bool`;
    `CONS (poly_const l (w:L)) (list_of_seq (poly_var l) n):
       ((num->num)->L) list`] THEN
  ASM_REWRITE_TAC[GSYM ring_module] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (poly_var l i:(num->num)->L) IN ring_carrier P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(poly_const l (w:L):(num->num)->L) IN ring_carrier P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_krull_dim (P:((num->num)->L) ring)
      (quotient_module (ring_module P) {ring_0 P}) = n + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((num->num)->L) ring`;
                   `ring_module P:((num->num)->L) group#
                      (((num->num)->L)->((num->num)->L)->(num->num)->L)`]
      MODULE_KRULL_DIM_QUOTIENT_ZERO) THEN
    REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]
      THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[MODULE_KRULL_DIM_RING_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE;
              SUBMODULE_RING_MODULE; RING_IDEAL_0] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MP_TAC(ISPEC `P:((num->num)->L) ring` LOCAL_IMP_NONTRIVIAL_RING) THEN
    ASM_REWRITE_TAC[trivial_ring] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `module_regular_sequence:((num->num)->L) ring->
         ((num->num)->L) group#(((num->num)->L)->((num->num)->L)->
         (num->num)->L)->((num->num)->L) list->bool`)) (concl th))) THEN
    REWRITE_TAC[module_regular_sequence; module_weakly_regular;
                RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    EXPAND_TAC "M" THEN
    REWRITE_TAC[ALL; GSYM ALL_MEM; GSYM IN_SET_OF_LIST;
                SET_OF_LIST_LIST_OF_SEQ] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[poly_const] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_VAR_MONOMIAL_1] THEN
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
    ASM_REWRITE_TAC[LENGTH; LENGTH_LIST_OF_SEQ] THEN ARITH_TAC;
    EXPAND_TAC "M" THEN
    REWRITE_TAC[GSYM ALL_MEM; GSYM IN_SET_OF_LIST; SET_OF_LIST_LIST_OF_SEQ] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    SUBGOAL_THEN
     `module_seq_span (ring_module P) {ring_0 P}
        (list_of_seq (h:num->(num->num)->L) k) =
      ideal_generated P {h i | i | i < k}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MODULE_SEQ_SPAN_RING_MODULE_LIST_OF_SEQ THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[MODULE_KRULL_DIM_QUOTIENT_RING_MODULE;
             RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ]]);;

let POWSER_QUOTIENT_ANNIHILATOR_KERNEL_DET = prove
 (`!(l:L ring) w n (g:num->num->(num->num)->L) f P J
    (ev:(((num->num)->L)->bool)->L).
        PID l /\ local_ring l /\ ~field l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        P = powser_ring l {i:num | i < n} /\
        (!i j. i < n /\ j < n ==> g i j IN ring_carrier P) /\
        (!i. i < n
             ==> f i = ring_sum P {j | j < n}
                         (\j. ring_mul P (g i j) (poly_var l j))) /\
        J = ideal_generated P {f i | i | i < n} /\
        finite_algebra (l,quotient_ring P J) (ring_coset P J o poly_const l) /\
        ring_homomorphism(quotient_ring P J,l) ev /\
        (!p. p IN ring_carrier P ==> ev(ring_coset P J p) = p monomial_1)
        ==> {a | a IN ring_carrier(quotient_ring P J) /\
                 !b. b IN ring_kernel(quotient_ring P J,l) ev
                     ==> ring_mul (quotient_ring P J) a b =
                         ring_0(quotient_ring P J)} =
            ideal_generated (quotient_ring P J)
              {ring_coset P J (ring_det P {i | i < n} g)} /\
            IMAGE ev
             {a | a IN ring_carrier(quotient_ring P J) /\
                  !b. b IN ring_kernel(quotient_ring P J,l) ev
                      ==> ring_mul (quotient_ring P J) a b =
                          ring_0(quotient_ring P J)} =
            ideal_generated l {ring_det l {i | i < n} (\i j. g i j
              monomial_1)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       (lhs(concl th) = `P:((num->num)->L) ring` ||
        lhs(concl th) = `J:((num->num)->L)->bool`)
    then SYM th else th) THEN
  SUBGOAL_THEN
   `ring_ideal P (J:((num->num)->L)->bool) /\
    (!i. i < n ==> (poly_var l i:(num->num)->L) IN ring_carrier P) /\
    (!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P) /\
    ideal_generated P (IMAGE (poly_var l) {i:num | i < n}) =
    {p | p IN ring_carrier P /\ (p:(num->num)->L) monomial_1 = ring_0 l} /\
    ring_homomorphism(P,l) (\p:(num->num)->L. p monomial_1) /\
    noetherian_ring l /\ krull_dim l = 1 /\ finite_krull_dim l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM];
      EXPAND_TAC "P" THEN MATCH_MP_TAC POWSER_RING_IDEAL_GENERATED_VARS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
      ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING];
      ASM_SMT_TAC[REGULAR_LOCAL_RING_PID];
      ASM_SMT_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL;
        PID_IMP_NOETHERIAN_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `n:num`; `w:L`] POWSER_RING_DVR_REGULAR_SEQUENCE)
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`; `ideal_generated l {w:L}`;
                 `{w:L}`] POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; SING_SUBSET; IDEAL_GENERATED_INC; IN_SING] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `noetherian_ring (P:((num->num)->L) ring) /\ local_ring P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[regular_local_ring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `krull_dim (quotient_ring (P:((num->num)->L) ring)
      (ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}))) = 1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{p | p IN ring_carrier P /\ (p:(num->num)->L) monomial_1 = ring_0 l} =
      ring_kernel(P,(l:L ring)) (\p:(num->num)->L. p monomial_1)`
    SUBST1_TAC THENL [REWRITE_TAC[ring_kernel]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `krull_dim(l:L ring)` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC(MESON[ISOMORPHIC_RING_KRULL_DIM]
     `!(r:(((num->num)->L)->bool) ring) (r':L ring).
        r isomorphic_ring r' ==> krull_dim r = krull_dim r'`) THEN
    MATCH_MP_TAC FIRST_RING_EPIMORPHISM_THEOREM THEN
    ASM_REWRITE_TAC[ring_epimorphism] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      EXISTS_TAC `poly_const l (c:L):(num->num)->L` THEN CONJ_TAC THENL
       [REWRITE_TAC[poly_const];
        EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_CONST] THEN
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_krull_dim (P:((num->num)->L) ring)
      (quotient_module (ring_module P) {ring_0 P}) = n + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((num->num)->L) ring`;
                   `ring_module P:((num->num)->L) group#
                      (((num->num)->L)->((num->num)->L)->(num->num)->L)`]
      MODULE_KRULL_DIM_QUOTIENT_ZERO) THEN
    REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]
      THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[MODULE_KRULL_DIM_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (f:num->(num->num)->L) i monomial_1 = ring_0 l`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:num->(num->num)->L) i IN
      ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n})`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        can (find_term ((=) `f:num->(num->num)->L`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ring_sum")) (concl th)))
                                   THEN
      REWRITE_TAC[ASSUME `i:num < n`] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `g:num->num->(num->num)->L`)) (concl th) &&
          is_forall (concl th))) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
          FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
          FIRST_ASSUM ACCEPT_TAC]];
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `krull_dim (quotient_ring (P:((num->num)->L) ring) J) = 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `quotient_ring (P:((num->num)->L) ring) J`;
                     `ring_coset (P:((num->num)->L) ring) J o
                      poly_const (l:L ring)`]
        KRULL_DIM_INTEGRAL_EXTENSION_LE) THEN
      ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`list_of_seq (f:num->(num->num)->L) n`;
                   `P:((num->num)->L) ring`;
                   `{p | p IN ring_carrier P /\
                         (p:(num->num)->L) monomial_1 IN
                         ideal_generated l {w:L}}`;
                   `ring_additive_group (P:((num->num)->L) ring)`;
                   `ring_mul (P:((num->num)->L) ring)`;
                   `{ring_0 (P:((num->num)->L) ring)}`]
      MODULE_KRULL_DIM_QUOTIENT_SEQ_SPAN) THEN
    REWRITE_TAC[GSYM ring_module; RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN
     `module_seq_span (ring_module P) {ring_0 P}
        (list_of_seq (f:num->(num->num)->L) n) = J`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `J:((num->num)->L)->bool`)) THEN
      MATCH_MP_TAC MODULE_SEQ_SPAN_RING_MODULE_LIST_OF_SEQ THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_KRULL_DIM_QUOTIENT_RING_MODULE; LENGTH_LIST_OF_SEQ] THEN
    REWRITE_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE;
                SUBMODULE_RING_MODULE; RING_IDEAL_0] THEN
    ANTS_TAC THENL [ALL_TAC; ARITH_TAC] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `P:((num->num)->L) ring` LOCAL_IMP_NONTRIVIAL_RING) THEN
      ASM_REWRITE_TAC[trivial_ring] THEN MESON_TAC[];
      REWRITE_TAC[GSYM ALL_MEM; GSYM IN_SET_OF_LIST; SET_OF_LIST_LIST_OF_SEQ]
        THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:(num->num)->L` THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
          `!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPEC `i:num` (ASSUME
         `!i. i < n ==> (f:num->(num->num)->L) i monomial_1 = ring_0 l`)) THEN
        REWRITE_TAC[ASSUME `i:num < n`] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_weakly_regular P (ring_module P)
      (list_of_seq (poly_var (l:L ring)) n) /\
    module_weakly_regular P (ring_module P)
      (list_of_seq (f:num->(num->num)->L) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`;
                     `poly_var (l:L ring):num->(num->num)->L`; `n:num`]
        POWSER_DVR_WEAKLY_REGULAR_KRULL_DIM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
            `!i. i < n ==> (poly_var (l:L ring) i:(num->num)->L) IN
                           ring_carrier P`)) THEN
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[POLY_VAR_MONOMIAL_1] THEN MATCH_MP_TAC IN_RING_IDEAL_0
            THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
        REWRITE_TAC[SET_RULE
         `{(poly_var (l:L ring) i:(num->num)->L) | i | i < n} =
          IMAGE (poly_var l) {i:num | i < n}`] THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC];
      MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`;
                     `f:num->(num->num)->L`; `n:num`]
        POWSER_DVR_WEAKLY_REGULAR_KRULL_DIM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
            `!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P`)) THEN
          FIRST_ASSUM ACCEPT_TAC;
          MP_TAC(SPEC `i:num` (ASSUME
           `!i. i < n ==> (f:num->(num->num)->L) i monomial_1 = ring_0 l`)) THEN
          REWRITE_TAC[ASSUME `i:num < n`] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC IN_RING_IDEAL_0 THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
        ASM_REWRITE_TAC[] THEN ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:((num->num)->L) ring`; `n:num`;
                 `poly_var (l:L ring):num->(num->num)->L`;
                 `f:num->(num->num)->L`; `g:num->num->(num->num)->L`]
    WIEBE_COLON_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_kernel(quotient_ring P J,l) ev =
    IMAGE (ring_coset P J)
      (ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ASSUME
     `ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}) =
      {p | p IN ring_carrier P /\ (p:(num->num)->L) monomial_1 = ring_0 l}`]
        THEN
    ASM_SIMP_TAC[ring_kernel; QUOTIENT_RING_CARRIER] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `c:((num->num)->L)->bool` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `p:(num->num)->L` STRIP_ASSUME_TAC) MP_TAC) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `p:(num->num)->L` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:(num->num)->L`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `p:(num->num)->L` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J:((num->num)->L)->bool`;
                 `ideal_generated P (IMAGE (poly_var (l:L ring))
                                       {i:num | i < n})`]
    QUOTIENT_RING_ANNIHILATOR_IMAGE) THEN
  REWRITE_TAC[IDEAL_GENERATED_SUBSET; ASSUME `ring_ideal P
    (J:((num->num)->L)->bool)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J:((num->num)->L)->bool`;
                 `IMAGE (poly_var (l:L ring)) {i:num | i < n}`]
    IDEAL_QUOTIENT_BY_IDEAL_GENERATED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ASSUME `ring_ideal P (J:((num->num)->L)->bool)`] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SET_RULE
   `IMAGE (poly_var (l:L ring)) {i:num | i < n} =
    {(poly_var l i:(num->num)->L) | i | i < n}`] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) =
      "ideal_quotient"))
        (lhs(concl th)))) THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset P J)
      (ideal_generated P
        (ring_det P {i:num | i < n} (g:num->num->(num->num)->L) INSERT
         {(f:num->(num->num)->L) i | i | i < n})) =
    ideal_generated (quotient_ring P J) {ring_coset P J (ring_det P {i | i < n}
      g)}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `quotient_ring P
     (J:((num->num)->L)->bool)`;
                   `ring_coset P (J:((num->num)->L)->bool)`;
                   `ring_det P {i:num | i < n} (g:num->num->(num->num)->L)
                     INSERT
                    {(f:num->(num->num)->L) i | i | i < n}`]
      IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; INSERT_SUBSET; RING_DET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IMAGE_CLAUSES; INSERT_SUBSET] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN REWRITE_TAC[IN_SING] THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
        EXISTS_TAC `ring_det P {i:num | i < n} (g:num->num->(num->num)->L)` THEN
        REWRITE_TAC[RING_DET];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_coset P J ((f:num->(num->num)->L) i) =
                      ring_0 (quotient_ring P J)` SUBST1_TAC THENL
         [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J:((num->num)->L)->bool`]
            QUOTIENT_RING_0) THEN
          REWRITE_TAC[ASSUME `ring_ideal P (J:((num->num)->L)->bool)`] THEN
          DISCH_THEN SUBST1_TAC THEN
          MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J:((num->num)->L)->bool`;
                         `(f:num->(num->num)->L) i`] RING_COSET_EQ_IDEAL) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[ASSUME `ring_ideal P (J:((num->num)->L)->bool)`] THEN
            FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
              `!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P`)) THEN
            FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN SUBST1_TAC] THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `J:((num->num)->L)->bool`)) THEN
          MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN CONJ_TAC THENL
           [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
              `!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P`)) THEN
            FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
            ASM_REWRITE_TAC[]];
          MATCH_MP_TAC IN_RING_IDEAL_0 THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]];
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
      REWRITE_TAC[IMAGE_CLAUSES] THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`quotient_ring P (J:((num->num)->L)->bool)`; `l:L ring`;
                 `ev:(((num->num)->L)->bool)->L`;
                 `{ring_coset P J
                     (ring_det P {i:num | i < n} (g:num->num->(num->num)->L))}`]
    IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ring_epimorphism] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `c:((num->num)->L)->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `quotient_ring P (J:((num->num)->L)->bool)` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `c:L` THEN DISCH_TAC THEN
        EXISTS_TAC `ring_coset P J (poly_const l (c:L):(num->num)->L)` THEN
        SUBGOAL_THEN `(poly_const l (c:L):(num->num)->L) IN ring_carrier P`
        ASSUME_TAC THENL
         [EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_CONST] THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        CONJ_TAC THENL
         [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
            (ASSUME `(poly_const l (c:L):(num->num)->L) IN ring_carrier P`)])
            o check (fun th -> can (find_term ((=)
              `ev:(((num->num)->L)->bool)->L`))
                      (concl th) && is_forall (concl th))) THEN
          REWRITE_TAC[poly_const];
          ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
          EXISTS_TAC `poly_const l (c:L):(num->num)->L` THEN
          ASM_REWRITE_TAC[]]];
      REWRITE_TAC[SING_SUBSET] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_det P {i:num | i < n} (g:num->num->(num->num)->L)` THEN
      REWRITE_TAC[RING_DET]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN
  SUBGOAL_THEN
   `ev(ring_coset P J (ring_det P {i:num | i < n} g)) =
    ring_det l {i:num | i < n} (\i j. (g:num->num->(num->num)->L) i j
      monomial_1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_det P {i:num | i < n} (g:num->num->(num->num)->L)
                  monomial_1` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ev:(((num->num)->L)->bool)->L`)) (concl th) &&
        is_forall (concl th))) THEN
      REWRITE_TAC[RING_DET];
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `l:L ring`;
                     `\p:(num->num)->L. p monomial_1`; `{i:num | i < n}`;
                     `g:num->num->(num->num)->L`] RING_DET_HOMOMORPHISM) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    REWRITE_TAC[]]);;

let POWSER_QUOTIENT_LENGTH_COTANGENT_EQ = prove
 (`!(l:L ring) w n (g:num->num->(num->num)->L) f P J
    (ev:(((num->num)->L)->bool)->L).
        PID l /\ local_ring l /\ ~field l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        P = powser_ring l {i:num | i < n} /\
        (!i j. i < n /\ j < n ==> g i j IN ring_carrier P) /\
        (!i. i < n
             ==> f i = ring_sum P {j | j < n}
                         (\j. ring_mul P (g i j) (poly_var l j))) /\
        J = ideal_generated P {f i | i | i < n} /\
        finite_algebra (l,quotient_ring P J) (ring_coset P J o poly_const l) /\
        ring_homomorphism(quotient_ring P J,l) ev /\
        (!p. p IN ring_carrier P ==> ev(ring_coset P J p) = p monomial_1) /\
        (finite_length_module l
           (cotangent_module l
              (quotient_ring P J,ring_coset P J o poly_const l) ev) \/
         finite_length_module l
          (quotient_module (ring_module l)
            (IMAGE ev
              {a | a IN ring_carrier(quotient_ring P J) /\
                   !b. b IN ring_kernel(quotient_ring P J,l) ev
                       ==> ring_mul (quotient_ring P J) a b =
                           ring_0(quotient_ring P J)})))
        ==> finite_length_module l
              (cotangent_module l
                 (quotient_ring P J,ring_coset P J o poly_const l) ev) /\
            finite_length_module l
             (quotient_module (ring_module l)
               (IMAGE ev
                 {a | a IN ring_carrier(quotient_ring P J) /\
                      !b. b IN ring_kernel(quotient_ring P J,l) ev
                          ==> ring_mul (quotient_ring P J) a b =
                              ring_0(quotient_ring P J)})) /\
            module_length l
              (cotangent_module l
                 (quotient_ring P J,ring_coset P J o poly_const l) ev) =
            module_length l
              (quotient_module (ring_module l)
                (IMAGE ev
                  {a | a IN ring_carrier(quotient_ring P J) /\
                       !b. b IN ring_kernel(quotient_ring P J,l) ev
                           ==> ring_mul (quotient_ring P J) a b =
                               ring_0(quotient_ring P J)}))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       (lhs(concl th) = `P:((num->num)->L) ring` ||
        lhs(concl th) = `J:((num->num)->L)->bool`)
    then SYM th else th) THEN
  MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`; `g:num->num->(num->num)->L`;
                 `f:num->(num->num)->L`; `P:((num->num)->L) ring`;
                 `J:((num->num)->L)->bool`;
                 `ev:(((num->num)->L)->bool)->L`]
    POWSER_QUOTIENT_ANNIHILATOR_KERNEL_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM((fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) o check (fun th
    ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(strip_comb(lhs(concl th))) = `IMAGE:((((num->num)->L)->bool)->L)->
       ((((num->num)->L)->bool)->bool)->L->bool`)) THEN
  ABBREV_TAC `d = ring_det l {i:num | i < n} (\i j. (g:num->num->(num->num)->L)
    i j monomial_1)` THEN
  SUBGOAL_THEN
   `ring_ideal P (J:((num->num)->L)->bool) /\
    (!i. i < n ==> (poly_var l i:(num->num)->L) IN ring_carrier P) /\
    (!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P) /\
    (!c. c IN ring_carrier l ==> (poly_const l c:(num->num)->L) IN ring_carrier
      P) /\
    ring_homomorphism(P,l) (\p:(num->num)->L. p monomial_1) /\
    ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}) =
    {p | p IN ring_carrier P /\ (p:(num->num)->L) monomial_1 = ring_0 l} /\
    integral_domain l /\
    (!i j. i < n /\ j < n
           ==> (g:num->num->(num->num)->L) i j monomial_1 IN ring_carrier l) /\
    d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `integral_domain(l:L ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(P,l) (\p:(num->num)->L. p monomial_1)`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < n /\ j < n
            ==> (g:num->num->(num->num)->L) i j monomial_1 IN ring_carrier l`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `l:L ring`;
                     `\p:(num->num)->L. p monomial_1`;
                     `(g:num->num->(num->num)->L) i j`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_CONST];
      EXPAND_TAC "P" THEN MATCH_MP_TAC POWSER_RING_IDEAL_GENERATED_VARS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      EXPAND_TAC "d" THEN REWRITE_TAC[RING_DET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism(P,quotient_ring P J) (ring_coset P
     (J:((num->num)->L)->bool)) /\
    ring_homomorphism(l,quotient_ring P J)
      (ring_coset P (J:((num->num)->L)->bool) o poly_const l) /\
    (!c. c IN ring_carrier l
         ==> ev((ring_coset P (J:((num->num)->L)->bool) o poly_const l) c) = c)
           /\
    ring_kernel(quotient_ring P J,l) ev =
    IMAGE (ring_coset P J)
      (ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_algebra];
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[poly_const];
      REWRITE_TAC[ASSUME
       `ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}) =
        {p | p IN ring_carrier P /\ (p:(num->num)->L) monomial_1 = ring_0 l}`]
          THEN
      ASM_SIMP_TAC[ring_kernel; QUOTIENT_RING_CARRIER] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `c:((num->num)->L)->bool` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
          (X_CHOOSE_THEN `p:(num->num)->L` STRIP_ASSUME_TAC) MP_TAC) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `p:(num->num)->L` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `p:(num->num)->L`
          (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
        ASM_SIMP_TAC[] THEN EXISTS_TAC `p:(num->num)->L` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_ring P (J:((num->num)->L)->bool)` THEN
  ABBREV_TAC `h = ring_coset P (J:((num->num)->L)->bool) o poly_const (l:L
    ring)` THEN
  SUBGOAL_THEN
   `ring_kernel(Q,l) ev =
    ideal_generated Q (IMAGE (\j. ring_coset P (J:((num->num)->L)->bool)
                                    (poly_var (l:L ring) j)) {i:num | i < n}) /\
    (!j. j < n ==> ring_coset P J (poly_var l j) IN ring_kernel(Q,l) ev) /\
    IMAGE (\j. ring_coset P (J:((num->num)->L)->bool) (poly_var (l:L ring) j))
          {i:num | i < n} SUBSET ring_carrier Q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `Q:(((num->num)->L)->bool) ring`;
                   `ring_coset P (J:((num->num)->L)->bool)`;
                   `IMAGE (poly_var (l:L ring)) {i:num | i < n}`]
      IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[POLY_VAR_MONOMIAL_1];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      EXPAND_TAC "Q" THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      EXISTS_TAC `poly_var (l:L ring) j:(num->num)->L` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
     let c = concl th in is_eq c &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) = "ring_kernel" with _ ->
       false) &&
     (try fst(dest_const(fst(strip_comb(rhs c)))) = "ideal_generated" with _ ->
       false))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     let c = concl th in is_eq c &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) = "ring_kernel" with _ ->
       false) &&
     (try fst(dest_const(fst(strip_comb(rhs c)))) = "IMAGE" with _ -> false)))
       THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset P (J:((num->num)->L)->bool))
      (ideal_pow P (ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i <
        n})) 2)
    SUBSET ideal_pow Q (ring_kernel(Q,l) (ev:(((num->num)->L)->bool)->L)) 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_EPIMORPHISM_IMP_HOMOMORPHISM THEN FIRST_ASSUM
       ACCEPT_TAC;
      MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) o check (fun
        th ->
        let c = concl th in is_eq c &&
        (try fst(dest_const(fst(strip_comb(lhs c)))) = "ring_kernel" with _ ->
          false))) THEN
      REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     let c = concl th in is_eq c &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) = "ring_kernel" with _ ->
       false) &&
     (try fst(dest_const(fst(strip_comb(rhs c)))) = "IMAGE" with _ -> false)))
       THEN
  SUBGOAL_THEN
   `ring_ideal Q (ring_kernel(Q,l) (ev:(((num->num)->L)->bool)->L)) /\
    ring_homomorphism(P,Q) (ring_coset P (J:((num->num)->L)->bool)) /\
    module l (cotangent_module l (Q,h) ev) /\
    (!j. j < n
         ==> right_coset (subgroup_generated (ring_additive_group Q)
                                             (ring_kernel(Q,l) ev))
                         (ideal_pow Q (ring_kernel(Q,l) ev) 2)
                         (ring_coset P J (poly_var l j)) IN
             group_carrier(FST(cotangent_module l (Q,h) ev))) /\
    module_span l (cotangent_module l (Q,h) ev)
      (IMAGE (\j. right_coset (subgroup_generated (ring_additive_group Q)
                                                  (ring_kernel(Q,l) ev))
                              (ideal_pow Q (ring_kernel(Q,l) ev) 2)
                              (ring_coset P J (poly_var l j))) {i:num | i < n})
                                =
    group_carrier(FST(cotangent_module l (Q,h) ev))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_ideal Q (ring_kernel(Q,l)
     (ev:(((num->num)->L)->bool)->L))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_homomorphism(P,Q) (ring_coset P
      (J:((num->num)->L)->bool))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_EPIMORPHISM_IMP_HOMOMORPHISM THEN FIRST_ASSUM
       ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_COTANGENT_MODULE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `Q:(((num->num)->L)->bool) ring`;
                     `h:L->((num->num)->L)->bool`;
                     `ev:(((num->num)->L)->bool)->L`] COTANGENT_MODULE_CLAUSES)
                       THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `ring_coset P (J:((num->num)->L)->bool) (poly_var (l:L ring)
        j)` THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`l:L ring`; `Q:(((num->num)->L)->bool) ring`;
                     `h:L->((num->num)->L)->bool`;
                     `ev:(((num->num)->L)->bool)->L`;
                     `IMAGE (\j. ring_coset P (J:((num->num)->L)->bool)
                                   (poly_var (l:L ring) j)) {i:num | i < n}`]
        COTANGENT_MODULE_SPAN_GENERATORS) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[GSYM IMAGE_o; o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_length_module l
      (quotient_module (ring_module l) (ideal_generated l {d:L}))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [MP_TAC(ISPECL [`l:L ring`; `Q:(((num->num)->L)->bool) ring`;
                     `h:L->((num->num)->L)->bool`;
                     `ev:(((num->num)->L)->bool)->L`]
        LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `IMAGE (\j. ring_coset P (J:((num->num)->L)->bool)
                                 (poly_var (l:L ring) j)) {i:num | i < n}` THEN
        ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:L = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~field(l:L ring)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC QUOTIENT_ZERO_FINITE_LENGTH_FIELD THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 l:L`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
    GEN_REWRITE_RULE I [EXTENSION] o check (fun th ->
     let c = concl th in is_eq c &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) = "ideal_generated" with _ ->
       false) &&
     (try fst(dest_const(fst(strip_comb(rhs c)))) = "GSPEC" with _ -> false)))
       THEN
  SUBGOAL_THEN `!c. c IN ring_carrier l ==> (poly_const l c:(num->num)->L)
    monomial_1 = (c:L)`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_const] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_coset P (J:((num->num)->L)->bool)
              (ring_sum P {j:num | j < n}
                 (\j. ring_mul P
                        (poly_const l ((g:num->num->(num->num)->L) i j
                          monomial_1))
                        (poly_var (l:L ring) j))) IN
            ideal_pow Q (ring_kernel(Q,l) (ev:(((num->num)->L)->bool)->L)) 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ABBREV_TAC
     `u = ring_sum P {j:num | j < n}
            (\j. ring_mul P
                   (poly_const l ((g:num->num->(num->num)->L) i j monomial_1))
                   (poly_var (l:L ring) j))` THEN
    SUBGOAL_THEN `(u:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:num->(num->num)->L) i IN ring_carrier P` ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME
       `!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:num->(num->num)->L) i IN J` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset P J (u:(num->num)->L) =
      ring_coset P (J:((num->num)->L)->bool)
        (ring_neg P (ring_sub P ((f:num->(num->num)->L) i) u))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J:((num->num)->L)->bool`;
                     `u:(num->num)->L`;
                     `ring_neg P (ring_sub P ((f:num->(num->num)->L) i) u)`]
        RING_COSET_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_NEG THEN
        MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `u:(num->num)->L`;
                     `(f:num->(num->num)->L) i`]
        (RING_RULE `!(r:A ring) a b. a IN ring_carrier r /\ b IN ring_carrier r
                    ==> ring_sub r a (ring_neg r (ring_sub r b a)) = b`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      check (fun th ->
        let c = concl th in
        (try fst(dest_const(fst(strip_comb c))) = "SUBSET" with _ -> false) &&
        (try fst(dest_const(fst(strip_comb(rand c)))) = "ideal_pow"
         with _ -> false))) THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    SUBGOAL_THEN
     `(f:num->(num->num)->L) i =
      ring_sum P {j:num | j < n}
        (\j. ring_mul P ((g:num->num->(num->num)->L) i j) (poly_var (l:L ring)
          j))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "u" THEN
    MP_TAC(BETA_RULE(ISPECL
      [`P:((num->num)->L) ring`;
       `\j. ring_mul P ((g:num->num->(num->num)->L) i j) (poly_var (l:L ring)
         j)`;
       `\j. ring_mul P (poly_const l ((g:num->num->(num->num)->L) i j
         monomial_1))
                       (poly_var (l:L ring) j)`;
       `{j:num | j < n}`] RING_SUM_SUB)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:num->num->(num->num)->L) i j monomial_1 IN ring_carrier
        l`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:num->num->(num->num)->L) i j monomial_1 IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_const l ((g:num->num->(num->num)->L) i j monomial_1) IN ring_carrier
       P /\
      (g:num->num->(num->num)->L) i j IN ring_carrier P /\
      poly_var (l:L ring) j IN ring_carrier P`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `(g:num->num->(num->num)->L) i j`;
                   `(poly_const l ((g:num->num->(num->num)->L) i j
                     monomial_1):(num->num)->L)`;
                   `poly_var (l:L ring) j:(num->num)->L`] RING_SUB_RDISTRIB)
                     THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[num_CONV `2`; IDEAL_POW_SUC] THEN
    SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
    SUBGOAL_THEN
     `ring_sub P ((g:num->num->(num->num)->L) i j)
                 (poly_const l (g i j monomial_1)) IN ring_carrier P`
    ASSUME_TAC THENL [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `l:L ring`;
                   `\p:(num->num)->L. p monomial_1`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(g:num->num->(num->num)->L) i j`;
      `(poly_const l ((g:num->num->(num->num)->L) i j
        monomial_1):(num->num)->L)`]) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l ==> (h:L->((num->num)->L)->bool) c IN ring_carrier
     Q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `Q:(((num->num)->L)->bool) ring`;
                   `h:L->((num->num)->L)->bool`; `c:L`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> group_sum (FST(cotangent_module l (Q,h)
                              (ev:(((num->num)->L)->bool)->L))) {j:num | j < n}
              (\j. SND(cotangent_module l (Q,h) ev)
                     ((g:num->num->(num->num)->L) i j monomial_1)
                     (right_coset (subgroup_generated (ring_additive_group Q)
                                                      (ring_kernel(Q,l) ev))
                                  (ideal_pow Q (ring_kernel(Q,l) ev) 2)
                                  (ring_coset P (J:((num->num)->L)->bool)
                                     (poly_var (l:L ring) j)))) =
            group_id(FST(cotangent_module l (Q,h) ev))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> (g:num->num->(num->num)->L) i j monomial_1 IN ring_carrier l /\
              (h:L->((num->num)->L)->bool) (g i j monomial_1) IN ring_carrier Q
                /\
              (poly_const l (g i j monomial_1):(num->num)->L) IN ring_carrier P
                /\
              ring_mul Q (h (g i j monomial_1))
                (ring_coset P (J:((num->num)->L)->bool) (poly_var (l:L ring)
                  j)) IN
              ring_kernel(Q,l) (ev:(((num->num)->L)->bool)->L)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:num->num->(num->num)->L) i j monomial_1 IN ring_carrier
        l`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `Q:(((num->num)->L)->bool) ring`;
                   `h:L->((num->num)->L)->bool`;
                   `ev:(((num->num)->L)->bool)->L`] COTANGENT_MODULE_CLAUSES)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let cl = CONJUNCTS th in
      let c2 = el 1 cl and c4 = el 3 cl and c5 = el 4 cl in
      TRANS_TAC EQ_TRANS
       `group_sum (FST(cotangent_module l (Q,h)
                         (ev:(((num->num)->L)->bool)->L))) {j:num | j < n}
          (\j. right_coset (subgroup_generated (ring_additive_group Q)
                                               (ring_kernel(Q,l) ev))
                           (ideal_pow Q (ring_kernel(Q,l) ev) 2)
                           (ring_mul Q (h((g:num->num->(num->num)->L) i j
                             monomial_1))
                              (ring_coset P (J:((num->num)->L)->bool)
                                 (poly_var (l:L ring) j))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC c4 THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
        [`l:L ring`; `Q:(((num->num)->L)->bool) ring`;
         `h:L->((num->num)->L)->bool`; `ev:(((num->num)->L)->bool)->L`;
         `{j:num | j < n}`;
         `\j. ring_mul Q (h((g:num->num->(num->num)->L) i j monomial_1))
                (ring_coset P (J:((num->num)->L)->bool) (poly_var (l:L ring)
                  j))`]
        COTANGENT_MODULE_GROUP_SUM)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[c2] THEN
      W(fun (asl,w) -> MP_TAC(SPEC (rand(lhs w)) c5)) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC]) THEN
    SUBGOAL_THEN
     `ring_sum Q {j:num | j < n}
        (\j. ring_mul Q ((h:L->((num->num)->L)->bool)
                           ((g:num->num->(num->num)->L) i j monomial_1))
               (ring_coset P (J:((num->num)->L)->bool) (poly_var (l:L ring)
                 j))) =
      ring_coset P J
        (ring_sum P {j:num | j < n}
           (\j. ring_mul P (poly_const l (g i j monomial_1)) (poly_var l j)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`\j. ring_mul P (poly_const l ((g:num->num->(num->num)->L) i j
         monomial_1))
                        (poly_var (l:L ring) j)`;
        `{j:num | j < n}`]
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(P,Q) (ring_coset P
           (J:((num->num)->L)->bool))`))) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN BETA_TAC THEN
      EXPAND_TAC "h" THEN REWRITE_TAC[o_THM] THEN EXPAND_TAC "Q" THEN
      MATCH_MP_TAC QUOTIENT_RING_MUL THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `FST(cotangent_module l (Q,h) (ev:(((num->num)->L)->bool)->L))`;
    `SND(cotangent_module l (Q,h) (ev:(((num->num)->L)->bool)->L))`;
    `{i:num | i < n}`;
    `\j. right_coset (subgroup_generated (ring_additive_group Q)
                        (ring_kernel(Q,l) (ev:(((num->num)->L)->bool)->L)))
                     (ideal_pow Q (ring_kernel(Q,l) ev) 2)
                     (ring_coset P (J:((num->num)->L)->bool) (poly_var (l:L
                       ring) j))`;
    `\i j. (g:num->num->(num->num)->L) i j monomial_1`]
   MODULE_LENGTH_RELATIONS_DET_LE) THEN
  REWRITE_TAC[PAIR] THEN BETA_TAC THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `Q:(((num->num)->L)->bool) ring`;
                 `h:L->((num->num)->L)->bool`; `ev:(((num->num)->L)->bool)->L`]
    LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `IMAGE (\j. ring_coset P (J:((num->num)->L)->bool)
                             (poly_var (l:L ring) j)) {i:num | i < n}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `module_length l (cotangent_module l (Q,h) (ev:(((num->num)->L)->bool)->L))
     <=
    module_length l (quotient_module (ring_module l) (ideal_generated l
      {d:L}))` THEN
  ARITH_TAC);;

let LENGTH_COTANGENT_EQ_OF_PRESENTATION = prove
 (`!(l:L ring) m (t:T ring) h x0 n (f:num->(num->num)->L) k.
     PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
     adically_complete l m /\
     finite_algebra (l,t) h /\
     ring_homomorphism(t,l) x0 /\ (!c. c IN ring_carrier l ==> x0(h c) = c) /\
     (!i. i < n ==> f i IN ring_carrier(powser_ring l {i:num | i < n})) /\
     ring_isomorphism
       (quotient_ring (powser_ring l {i:num | i < n})
          (ideal_generated (powser_ring l {i:num | i < n})
             {f i | i | i < n}),t) k /\
     (!c. c IN ring_carrier l
          ==> k(ring_coset (powser_ring l {i:num | i < n})
                  (ideal_generated (powser_ring l {i:num | i < n})
                     {f i | i | i < n})
                  (poly_const l c)) = h c) /\
     (finite_length_module l (cotangent_module l (t,h) x0) \/
      finite_length_module l
        (quotient_module (ring_module l)
          (IMAGE x0 {a | a IN ring_carrier t /\
                         !b. b IN ring_kernel(t,l) x0
                             ==> ring_mul t a b = ring_0 t})))
     ==> finite_length_module l (cotangent_module l (t,h) x0) /\
         finite_length_module l
           (quotient_module (ring_module l)
             (IMAGE x0 {a | a IN ring_carrier t /\
                            !b. b IN ring_kernel(t,l) x0
                                ==> ring_mul t a b = ring_0 t})) /\
         module_length l (cotangent_module l (t,h) x0) =
         module_length l
           (quotient_module (ring_module l)
             (IMAGE x0 {a | a IN ring_carrier t /\
                            !b. b IN ring_kernel(t,l) x0
                                ==> ring_mul t a b = ring_0 t}))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  ABBREV_TAC `P = powser_ring (l:L ring) {i:num | i < n}` THEN
  ABBREV_TAC `J = ideal_generated P {(f:num->(num->num)->L) i | i | i < n}` THEN
  SUBGOAL_THEN `ring_homomorphism(l,t) (h:L->T)` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `?w:L. w IN ring_carrier l /\ ideal_generated l {w} = m`
  (X_CHOOSE_THEN `w:L` STRIP_ASSUME_TAC) THENL
   [ASM_SMT_TAC[PID; principal_ideal; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal P (J:((num->num)->L)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k':T->((num->num)->L)->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_isomorphism; ring_isomorphisms] o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "ring_isomorphism"
      with _ -> false)) THEN
  SUBGOAL_THEN
   `integral_domain(l:L ring) /\ ring_ideal l (m:L->bool) /\
    FINITE {i:num | i < n} /\
    ring_epimorphism(P,quotient_ring P J) (ring_coset P
      (J:((num->num)->L)->bool)) /\
    ring_homomorphism(P,quotient_ring P J) (ring_coset P
      (J:((num->num)->L)->bool)) /\
    (!i. i < n ==> (poly_var l i:(num->num)->L) IN ring_carrier P) /\
    (!c. c IN ring_carrier l ==> (poly_const l c:(num->num)->L) IN ring_carrier
      P) /\
    ring_homomorphism(l,P) (poly_const l:L->(num->num)->L) /\
    ring_homomorphism(P,l) (\p:(num->num)->L. p monomial_1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_HOMOMORPHISM_RING_COSET;
                 MAXIMAL_IMP_RING_IDEAL; FINITE_NUMSEG_LT] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PID];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_CONST];
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(P,l) ((x0:T->L) o k o ring_coset P
     (J:((num->num)->L)->bool)) /\
    (!c. c IN ring_carrier l
         ==> (x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool) (poly_const l
           c))) = c) /\
    (!i. i < n
         ==> (x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool) (poly_var l
           i))) IN m)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:T ring` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quotient_ring P (J:((num->num)->L)->bool)` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`; `m:L->bool`;
                     `(x0:T->L) o k o ring_coset P (J:((num->num)->L)->bool)`;
                     `i:num`] POWSER_RING_POINT_VAR_IN_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; o_THM]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:L ring`; `m:L->bool`; `{i:num | i < n}`;
    `\i. (x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool) (poly_var l i)))`]
   POWSER_RING_TRANSLATION_AUTOMORPHISM)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `tf:((num->num)->L)->(num->num)->L`
   (X_CHOOSE_THEN `tb:((num->num)->L)->(num->num)->L` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms] o check (fun
    th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "ring_isomorphisms"
    with _ -> false)) THEN
  ABBREV_TAC
   `J' = ideal_generated P
          {(tb:((num->num)->L)->(num->num)->L)((f:num->(num->num)->L) i) |
           i | i < n}` THEN
  SUBGOAL_THEN
   `(!i. i < n ==> (f:num->(num->num)->L) i IN J) /\
    J SUBSET ring_carrier P /\
    ring_epimorphism(P,P) (tb:((num->num)->L)->(num->num)->L) /\
    ring_isomorphism(P,P) (tf:((num->num)->L)->(num->num)->L)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "J" THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME
         `!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P`) THEN
        FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[ring_epimorphism] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MATCH_MP_TAC RING_ISOMORPHISMS_IMP_ISOMORPHISM THEN
      EXISTS_TAC `tb:((num->num)->L)->(num->num)->L` THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (tb:((num->num)->L)->(num->num)->L) J = J' /\
    IMAGE (tf:((num->num)->L)->(num->num)->L) J' = J /\
    ring_ideal P (J':((num->num)->L)->bool)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
     [EXPAND_TAC "J'" THEN EXPAND_TAC "J" THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `P:((num->num)->L) ring`;
                     `tb:((num->num)->L)->(num->num)->L`;
                     `{(f:num->(num->num)->L) i | i | i < n}`]
        IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(ASSUME
         `!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P`) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN(fun th -> CONJ_TAC THENL [SUBST1_TAC(SYM th); ALL_TAC]) THENL
       [UNDISCH_TAC `J SUBSET ring_carrier (P:((num->num)->L) ring)` THEN
        UNDISCH_TAC
         `!y. y IN ring_carrier P
              ==> (tf:((num->num)->L)->(num->num)->L) (tb y) = y` THEN
        REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE] THEN MESON_TAC[];
        EXPAND_TAC "J'" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:((num->num)->L) ring`; `P:((num->num)->L) ring`;
                 `tf:((num->num)->L)->(num->num)->L`;
                 `J':((num->num)->L)->bool`]
    RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:(((num->num)->L)->bool)->((num->num)->L)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_isomorphism(quotient_ring P J',t)
      ((k:(((num->num)->L)->bool)->T) o g0) /\
    (!p. p IN ring_carrier P
         ==> ((k:(((num->num)->L)->bool)->T) o g0) (ring_coset P J' p) =
             k(ring_coset P J ((tf:((num->num)->L)->(num->num)->L) p)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring P (J:((num->num)->L)->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC `k':T->((num->num)->L)->bool` THEN
    ASM_REWRITE_TAC[ring_isomorphisms];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(P,l)
      (((x0:T->L) o k o ring_coset P (J:((num->num)->L)->bool)) o
       (tf:((num->num)->L)->(num->num)->L)) /\
    (!c. c IN ring_carrier l
         ==> (x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool)
               ((tf:((num->num)->L)->(num->num)->L) (poly_const l c)))) = c) /\
    (!v. v < n
         ==> (x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool)
               ((tf:((num->num)->L)->(num->num)->L) (poly_var l v)))) = ring_0
                 l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `P:((num->num)->L) ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool) (poly_var l v))) IN
        ring_carrier l`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:L ring`; `m:L->bool`] RING_IDEAL_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `l:L ring`;
                     `(x0:T->L) o k o ring_coset P (J:((num->num)->L)->bool)`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[o_THM] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`poly_var l v:(num->num)->L`;
        `poly_const l ((x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool)
                        (poly_var l v)))):(num->num)->L`]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier P
        ==> (x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool)
              ((tf:((num->num)->L)->(num->num)->L) p))) = p monomial_1`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(num->num)->L` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `powser_extend (l,l) (m:L->bool) (\x:L. x) (\v:num. ring_0 l)
        (p:(num->num)->L)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `l:L ring`; `m:L->bool`; `\x:L. x`;
                     `{i:num | i < n}`; `\v:num. ring_0 l:L`;
                     `((x0:T->L) o k o ring_coset P (J:((num->num)->L)->bool)) o
                      (tf:((num->num)->L)->(num->num)->L)`;
                     `p:(num->num)->L`] POWSER_EXTEND_UNIQUE) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; IN_RING_IDEAL_0; IN_ELIM_THM];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`l:L ring`; `l:L ring`; `m:L->bool`; `\x:L. x`;
                     `{i:num | i < n}`; `\v:num. ring_0 l:L`;
                     `\p:(num->num)->L. p monomial_1`;
                     `p:(num->num)->L`] POWSER_EXTEND_UNIQUE) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; IN_RING_IDEAL_0; IN_ELIM_THM;
                   POLY_VAR_MONOMIAL_1] THEN
      REWRITE_TAC[poly_const]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. (!i j. i < n /\ j < n
               ==> (g:num->num->(num->num)->L) i j IN ring_carrier P) /\
        (!i. i < n
             ==> (tb:((num->num)->L)->(num->num)->L)((f:num->(num->num)->L) i) =
                 ring_sum P {j:num | j < n}
                   (\j. ring_mul P (g i j) (poly_var (l:L ring) j)))`
  (X_CHOOSE_THEN `g:num->num->(num->num)->L` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `!i. i < n
          ==> ?c. (!j. j IN {j:num | j < n} ==> c j IN ring_carrier P) /\
                  (tb:((num->num)->L)->(num->num)->L)((f:num->(num->num)->L) i)
                    =
                  ring_sum P {j:num | j < n}
                    (\j. ring_mul P (c j) (poly_var (l:L ring) j))`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(f:num->(num->num)->L) i IN ring_carrier P /\ f i IN J`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(tb:((num->num)->L)->(num->num)->L)((f:num->(num->num)->L) i) IN
        ideal_generated P (IMAGE (poly_var (l:L ring)) {j:num | j < n})`
      MP_TAC THENL
       [EXPAND_TAC "P" THEN
        SIMP_TAC[POWSER_RING_IDEAL_GENERATED_VARS; FINITE_NUMSEG_LT] THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `P:((num->num)->L) ring`;
                         `tb:((num->num)->L)->(num->num)->L`;
                         `(f:num->(num->num)->L) i`]
            RING_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPEC
           `(tb:((num->num)->L)->(num->num)->L)((f:num->(num->num)->L) i)`
           (ASSUME `!p. p IN ring_carrier P
                        ==> (x0:T->L)(k(ring_coset P (J:((num->num)->L)->bool)
                              ((tf:((num->num)->L)->(num->num)->L) p))) =
                            p monomial_1`)) THEN
          ANTS_TAC THENL
           [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `P:((num->num)->L) ring`;
                           `tb:((num->num)->L)->(num->num)->L`;
                           `(f:num->(num->num)->L) i`]
              RING_HOMOMORPHISM_IN_CARRIER) THEN
            ASM_REWRITE_TAC[];
            DISCH_THEN(SUBST1_TAC o SYM)] THEN
          ASM_SIMP_TAC[] THEN
          SUBGOAL_THEN
           `ring_coset P J ((f:num->(num->num)->L) i) =
            ring_0(quotient_ring P (J:((num->num)->L)->bool))`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
          MP_TAC(ISPECL [`quotient_ring P (J:((num->num)->L)->bool)`; `t:T
            ring`;
                         `k:(((num->num)->L)->bool)->T`] RING_HOMOMORPHISM_0)
                           THEN
          MP_TAC(ISPECL [`t:T ring`; `l:L ring`; `x0:T->L`]
            RING_HOMOMORPHISM_0) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `{j:num | j < n}`;
                     `poly_var (l:L ring):num->(num->num)->L`]
        IDEAL_GENERATED_FINITE_IMAGE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,quotient_ring P J')
      (ring_coset P (J':((num->num)->L)->bool) o poly_const l) /\
    ring_homomorphism(quotient_ring P J',l)
      ((x0:T->L) o (k:(((num->num)->L)->bool)->T) o g0) /\
    (!c. c IN ring_carrier l
         ==> ((k:(((num->num)->L)->bool)->T) o g0)
               ((ring_coset P (J':((num->num)->L)->bool) o poly_const l) c) =
             (h:L->T) c) /\
    finite_algebra (l,quotient_ring P J')
      (ring_coset P (J':((num->num)->L)->bool) o poly_const l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p /\ q /\ r ==> s) ==> p /\ q /\ r /\
     s`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `P:((num->num)->L) ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:T ring` THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "o" with _ -> false))
            (concl th) &&
        can (find_term ((=) `J':((num->num)->L)->bool`)) (concl th))) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o SPEC `poly_const l
        c:(num->num)->L`) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN
      FIRST_ASSUM(X_CHOOSE_TAC `kk:T->((num->num)->L)->bool` o
        REWRITE_RULE[ring_isomorphism] o check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) = "ring_isomorphism" &&
              can (find_term ((=) `t:T ring`)) (concl th)
          with _ -> false)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [RING_ISOMORPHISMS_ISOMORPHISM] o check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) = "ring_isomorphisms"
          with _ -> false)) THEN
      MATCH_MP_TAC(ISPECL
       [`l:L ring`; `t:T ring`; `quotient_ring P (J':((num->num)->L)->bool)`;
        `h:L->T`; `ring_coset P (J':((num->num)->L)->bool) o poly_const l`;
        `kk:T->((num->num)->L)->bool`] FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[algebra_homomorphism; RING_ISOMORPHISM_IMP_EPIMORPHISM;
                   RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(h:L->T) c =
        ((k:(((num->num)->L)->bool)->T) o g0)
          ((ring_coset P (J':((num->num)->L)->bool) o poly_const l) c)`
      SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `quotient_ring P (J':((num->num)->L)->bool)`;
                     `ring_coset P (J':((num->num)->L)->bool) o poly_const l`;
                     `c:L`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `quotient_ring P (J':((num->num)->L)->bool)`;
    `ring_coset P (J':((num->num)->L)->bool) o poly_const l`;
    `(x0:T->L) o (k:(((num->num)->L)->bool)->T) o
      (g0:(((num->num)->L)->bool)->((num->num)->L)->bool)`;
    `t:T ring`; `h:L->T`; `x0:T->L`;
    `(k:(((num->num)->L)->bool)->T) o
      (g0:(((num->num)->L)->bool)->((num->num)->L)->bool)`]
   COTANGENT_CONGRUENCE_RING_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(fun cth ->
    let c1,c23 = CONJ_PAIR cth in
    let c2,c3 = CONJ_PAIR c23 in
    MP_TAC(ISPECL
     [`l:L ring`; `w:L`; `n:num`; `g:num->num->(num->num)->L`;
      `\i. (tb:((num->num)->L)->(num->num)->L)((f:num->(num->num)->L) i)`;
      `P:((num->num)->L) ring`; `J':((num->num)->L)->bool`;
      `(x0:T->L) o (k:(((num->num)->L)->bool)->T) o
        (g0:(((num->num)->L)->bool)->((num->num)->L)->bool)`]
     POWSER_QUOTIENT_LENGTH_COTANGENT_EQ) THEN
    REWRITE_TAC[c1; c3] THEN BETA_TAC THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[o_THM];
      DISCH_THEN(fun kth ->
        let k1,k23 = CONJ_PAIR kth in
        let k2,k3 = CONJ_PAIR k23 in
        REWRITE_TAC[k1; k2; SYM(MP c2 (EQ_MP (SYM c1) k1)); k3])]));;

(* ------------------------------------------------------------------------- *)
(* The level bounds (B2).                                                    *)
(* For a nonzero ideal I of a PID l, l/I is injective for the l-modules      *)
(* killed by I. With the Krull intersection theorem this turns a chain of    *)
(* submodules of the kernel K of Phi_R' -> Phi_R into a chain of the same    *)
(* length among the restrictions of maps Phi_R' -> l/m^(n+1) to K, for a     *)
(* single level n.                                                           *)
(* ------------------------------------------------------------------------- *)

let LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS = prove
 (`!(l:L ring) (r:A ring) (t:B ring) h k th x0 m b.
        PID l /\ local_ring l /\ maximal_ideal l m /\ ~field l /\
        noetherian_ring r /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(l,t) k /\
        ring_homomorphism(r,t) th /\ ring_homomorphism(t,l) x0 /\
        IMAGE th (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> th(h c) = k c) /\
        (!c. c IN ring_carrier l ==> x0(k c) = c) /\
        finite_length_module l (cotangent_module l (t,k) x0) /\
        (!n. finite_length_module l
                (quotient_module
                  (hom_module l
                    (cotangent_module l (r,h) (x0 o th),
                     quotient_module (ring_module l) (ideal_pow l m (SUC n))))
                  {f | f IN group_carrier
                             (FST(hom_module l
                               (cotangent_module l (r,h) (x0 o th),
                                quotient_module (ring_module l)
                                  (ideal_pow l m (SUC n))))) /\
                       !z. z IN
                           {right_coset
                             (subgroup_generated (ring_additive_group r)
                                (ring_kernel(r,l) (x0 o th)))
                             (ideal_pow r (ring_kernel(r,l) (x0 o th)) 2) a |a|
                            a IN ring_kernel(r,l) (x0 o th) /\
                            th a IN ideal_pow t (ring_kernel(t,l) x0) 2}
                           ==> f z =
                               group_id(FST(quotient_module (ring_module l)
                                              (ideal_pow l m (SUC n))))}) /\
             module_length l
                (quotient_module
                  (hom_module l
                    (cotangent_module l (r,h) (x0 o th),
                     quotient_module (ring_module l) (ideal_pow l m (SUC n))))
                  {f | f IN group_carrier
                             (FST(hom_module l
                               (cotangent_module l (r,h) (x0 o th),
                                quotient_module (ring_module l)
                                  (ideal_pow l m (SUC n))))) /\
                       !z. z IN
                           {right_coset
                             (subgroup_generated (ring_additive_group r)
                                (ring_kernel(r,l) (x0 o th)))
                             (ideal_pow r (ring_kernel(r,l) (x0 o th)) 2) a |a|
                            a IN ring_kernel(r,l) (x0 o th) /\
                            th a IN ideal_pow t (ring_kernel(t,l) x0) 2}
                           ==> f z =
                               group_id(FST(quotient_module (ring_module l)
                                              (ideal_pow l m (SUC n))))})
             <= b)
        ==> finite_length_module l (cotangent_module l (r,h) (x0 o th)) /\
            module_length l (cotangent_module l (r,h) (x0 o th)) <=
            module_length l (cotangent_module l (t,k) x0) + b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r:A ring,l:L ring) ((x0:B->L) o (th:A->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l ==> ((x0:B->L) o (th:A->B)) ((h:L->A) c) = c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `(x0:B->L) o (th:A->B)`;
                 `t:B ring`; `k:L->B`; `x0:B->L`; `th:A->B`]
    COTANGENT_MODULE_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `(x0:B->L) o (th:A->B)`]
    MODULE_COTANGENT_MODULE) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:B ring`; `k:L->B`; `x0:B->L`]
    MODULE_COTANGENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_module l
    (cotangent_module l (r,h) ((x0:B->L) o (th:A->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITELY_GENERATED_COTANGENT_MODULE THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [noetherian_ring]) THEN
    ASM_SMT_TAC[RING_IDEAL_RING_KERNEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel(r,l) ((x0:B->L) o (th:A->B))) /\
                ring_ideal t (ring_kernel(t,l) (x0:B->L))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_kernel(r,l) ((x0:B->L) o (th:A->B))
        ==> th a IN ring_kernel(t,l) x0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `(x0:B->L) o (th:A->B)`]
    COTANGENT_MODULE_CLAUSES) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:B ring`; `k:L->B`; `x0:B->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{right_coset (subgroup_generated (ring_additive_group r)
                    (ring_kernel(r,l) ((x0:B->L) o (th:A->B))))
                 (ideal_pow r (ring_kernel(r,l) (x0 o th)) 2) a |a|
     a IN ring_kernel(r,l) (x0 o th) /\
     th a IN ideal_pow t (ring_kernel(t,l) x0) 2} =
    group_kernel (FST(cotangent_module l (r,h) (x0 o th)),
                  FST(cotangent_module l (t,k) x0))
                 (g:(A->bool)->(B->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel] THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:A->bool` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `a:A` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if is_eq tm &&
       can (find_term
         (fun t -> is_const t && fst(dest_const t) = "group_kernel"))
           (rhs tm)
    then MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`;
      `FST(cotangent_module l (r,h) ((x0:B->L) o (th:A->B)))`;
      `SND(cotangent_module l (r,h) ((x0:B->L) o (th:A->B)))`;
      lhs tm; `b:num`] LENGTH_SUBMODULE_LE_HOM_RESTRICTION)
    else failwith "kernel equation") THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`;
                 `FST(cotangent_module l (r,h) ((x0:B->L) o (th:A->B)))`;
                 `SND(cotangent_module l (r,h) ((x0:B->L) o (th:A->B)))`;
                 `FST(cotangent_module l (t,k) (x0:B->L))`;
                 `SND(cotangent_module l (t,k) (x0:B->L))`;
                 `g:(A->bool)->(B->bool)`] SUBMODULE_GROUP_KERNEL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[MODULE_EPIMORPHISM_GEN];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `cotangent_module l (r,h) ((x0:B->L) o (th:A->B))`;
                 `cotangent_module l (t,k) (x0:B->L)`; `g:(A->bool)->(B->bool)`]
    MODULE_LENGTH_EPIMORPHISM_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Completeness of quotients and of finite local algebras, and the Nakayama  *)
(* argument for injectivity (A5).                                            *)
(* For the last,                                                             *)
(* the target is projective over l, so a section s splits                    *)
(* r = s(t) + ker f as l-modules; x - s(f x) maps m r into m ker f, so       *)
(* ker f = (m r) ker f, and Nakayama over the local ring gives ker f = 0.    *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_EPIMORPHIC_IMAGE = prove
 (`!(r:A ring) (s:B ring) f j.
        noetherian_ring r /\ ring_ideal r j /\ adically_complete r j /\
        ring_epimorphism(r,s) f
        ==> adically_complete s (ideal_generated s (IMAGE f j))`,
  MESON_TAC[ADICALLY_COMPLETE_FINITE_ALGEBRA; FINITE_ALGEBRA_EPIMORPHISM]);;

let ADICALLY_COMPLETE_FINITE_LOCAL_ALGEBRA = prove
 (`!(l:L ring) (t:B ring) k m.
        noetherian_ring l /\ maximal_ideal l m /\ adically_complete l m /\
        finite_algebra (l,t) k /\ local_ring t
        ==> adically_complete t {x | x IN ring_carrier t /\ ~ring_unit t x}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = {x | x IN ring_carrier t /\ ~ring_unit (t:B ring) x}` THEN
  SUBGOAL_THEN `maximal_ideal t (n:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  SUBGOAL_THEN `noetherian_ring(t:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_FINITE_TYPE_ALGEBRA;
                  FINITE_IMP_FINITE_TYPE_ALGEBRA];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,t) (k:L->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `{a | a IN ring_carrier l /\ (k:L->B) a IN n} = m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_FINITE_ALGEBRA_COMPLETE_LOCAL]; ALL_TAC] THEN
  ABBREV_TAC `j = ideal_generated t (IMAGE (k:L->B) m)` THEN
  SUBGOAL_THEN `ring_ideal t (j:B->bool) /\ j SUBSET n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adically_complete t (j:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN MATCH_MP_TAC ADICALLY_COMPLETE_FINITE_ALGEBRA THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime_ideal t p /\ (j:B->bool) SUBSET p ==> p = n`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `m SUBSET {a | a IN ring_carrier l /\ (k:L->B) a IN p}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        UNDISCH_TAC `(j:B->bool) SUBSET p` THEN EXPAND_TAC "j" THEN
        MATCH_MP_TAC(SET_RULE `(x:B) IN s ==> s SUBSET t ==> x IN t`) THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
        ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; MAXIMAL_IMP_RING_IDEAL;
                      RING_IDEAL_IMP_SUBSET; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `{a | a IN ring_carrier l /\ (k:L->B) a IN p} = m`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `t:B ring`; `k:L->B`; `p:B->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `maximal_ideal l (m:L->bool)` THEN
      REWRITE_TAC[maximal_ideal; PSUBSET] THEN
      ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `maximal_ideal t (p:B->bool)` MP_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IDEAL_FINITE_ALGEBRA_COMPLETE_LOCAL]; ALL_TAC] THEN
    ASM_SMT_TAC[local_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN `proper_ideal t (j:B->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `maximal_ideal t (n:B->bool)` THEN
    REWRITE_TAC[maximal_ideal; proper_ideal; PSUBSET] THEN
    ASM_SMT_TAC[SUBSET_ANTISYM; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `radical t (j:B->bool) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RADICAL_SUBSET_PRIME_IDEAL_EQ; MAXIMAL_IMP_PRIME_IDEAL;
                    RING_IDEAL_IMP_SUBSET];
      ASM_SIMP_TAC[RADICAL_EQ_INTERS_MINIMAL_PRIMES] THEN
      REWRITE_TAC[SUBSET_INTERS; IN_ELIM_THM; minimal_prime_over] THEN
      ASM_SMT_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:B ring`; `j:B->bool`]
    NOETHERIAN_RING_RADICAL_POW_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_SUPERIDEAL THEN
  MAP_EVERY EXISTS_TAC [`j:B->bool`; `SUC e`] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; NOT_SUC] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ideal_pow t (n:B->bool) e` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_POW_SUC_SUBSET THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The numerical criterion (A6): a surjection of pointed O-algebras R -> T,  *)
(* with R complete local Noetherian and T finite and O-torsion-free, is an   *)
(* isomorphism onto a complete intersection as soon as length Phi_R <=       *)
(* length O/eta_T. The syzygy determinant, the socle of the Artinian fibre   *)
(* and two Nakayama lifts; see the header.                                   *)
(* ------------------------------------------------------------------------- *)


let COTANGENT_SYZYGY_MATRIX = prove
 (`!(l:L ring) (r:A ring) h x0.
        PID l /\ ~field l /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        (?s. FINITE s /\ s SUBSET ring_carrier r /\
             ideal_generated r s = ring_kernel(r,l) x0) /\
        finite_length_module l (cotangent_module l (r,h) x0)
        ==> ?n (g:num->A) (V:num->num->A).
              (!i. i IN 1..n ==> g i IN ring_kernel(r,l) x0) /\
              ideal_generated r (IMAGE g (1..n)) = ring_kernel(r,l) x0 /\
              (!i j. i IN 1..n /\ j IN 1..n ==> V i j IN ring_carrier r) /\
              (!i. i IN 1..n
                   ==> ring_sum r (1..n) (\j. ring_mul r (V i j) (g j)) =
                       ring_0 r) /\
              (!b. b IN ring_kernel(r,l) x0
                   ==> ring_mul r (ring_det r (1..n) V) b = ring_0 r) /\
              ~(x0(ring_det r (1..n) V) = ring_0 l) /\
              finite_length_module l
                (quotient_module (ring_module l)
                   (ideal_generated l {x0(ring_det r (1..n) V)})) /\
              module_length l
                (quotient_module (ring_module l)
                   (ideal_generated l {x0(ring_det r (1..n) V)})) =
              module_length l (cotangent_module l (r,h) x0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COTANGENT_DIAGONAL_GENERATORS) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `g:num->A`
    (X_CHOOSE_THEN `d:num->L` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `1..n`;
                 `g:num->A`; `d:num->L`] DIAGONAL_RELATIONS_SYZYGY_MATRIX) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->num->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `g:num->A`; `V:num->num->A`] THEN
  ASM_SIMP_TAC[]);;

let CONGRUENCE_ELEMENT_NOT_IN_EXTENDED_MAXIMAL = prove
 (`!(l:L ring) m (r:A ring) x0 (t:B ring) ht y0 (u:A->B) D.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        local_ring t /\
        ring_homomorphism(r,l) x0 /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        ring_homomorphism(r,t) u /\ IMAGE u (ring_carrier r) = ring_carrier t /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a) /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
               ring_mul t (ht c) x = ring_0 t
               ==> x = ring_0 t) /\
        D IN ring_carrier r /\
        (!b. b IN ring_kernel(r,l) x0 ==> ring_mul r D b = ring_0 r) /\
        ~(x0 D = ring_0 l) /\
        finite_length_module l
          (quotient_module (ring_module l) (ideal_generated l {x0 D})) /\
        module_length l
          (quotient_module (ring_module l) (ideal_generated l {x0 D})) <=
        module_length l
          (quotient_module (ring_module l)
            (IMAGE y0 {a | a IN ring_carrier t /\
                           !b. b IN ring_kernel(t,l) y0
                               ==> ring_mul t a b = ring_0 t}))
        ==> ~(u D IN ideal_generated t (IMAGE ht m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `etaT = IMAGE (y0:B->L)
            {a | a IN ring_carrier t /\
                 !b. b IN ring_kernel(t,l) y0
                     ==> ring_mul t a b = ring_0 t}` THEN
  ABBREV_TAC `dl = (x0:A->L) D` THEN
  ABBREV_TAC `d = (u:A->B) D` THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier t /\ (dl:L) IN ring_carrier l /\
                (y0:B->L) d = dl`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "dl"] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal t (ring_kernel(t,l) (y0:B->L))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_kernel(t,l) (y0:B->L) ==> ring_mul t d y = ring_0 t`
  (LABEL_TAC "dann") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier t /\ (y0:B->L) y = ring_0 l`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:B) IN ring_kernel(t,l) (y0:B->L)` THEN
      SIMP_TAC[ring_kernel; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x. x IN ring_carrier r /\ (u:A->B) x = y`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (u:A->B) (ring_carrier r) = ring_carrier t` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN ring_kernel(r,l) (x0:A->L)` ASSUME_TAC THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r D (x:A) = ring_0 r` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `D:A`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `u:A->B`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`D:A`; `x:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dl:L) IN etaT` ASSUME_TAC THENL
   [EXPAND_TAC "etaT" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `d:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal l (etaT:L->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "etaT" THEN MATCH_MP_TAC RING_IDEAL_CONGRUENCE_IDEAL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    EXISTS_TAC `(ht:L->B) c` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `etaT = ideal_generated l {dl:L}` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(ISPEC `l:L ring` MODULE_LENGTH_QUOTIENT_RING_SUBSET_EQ) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    SUBGOAL_THEN `ideal_generated l {dl:L} SUBSET etaT` ASSUME_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_generated l {dl:L}`; `etaT:L->bool`]
      MODULE_LENGTH_QUOTIENT_RING_SUBSET) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC
     `module_length l
        (quotient_module (ring_module l) (ideal_generated l {dl:L})) <=
      module_length l (quotient_module (ring_module l) etaT)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_kernel(t,l) (y0:B->L) /\
        (!b. b IN ring_kernel(t,l) y0 ==> ring_mul t x b = ring_0 t)
        ==> x = ring_0 t`
  (LABEL_TAC "C1") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier t` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `ht:L->B`)) (concl th) && is_forall(concl th))) THEN
    EXISTS_TAC `dl:L` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub t d ((ht:L->B) dl) IN ring_kernel(t,l) (y0:B->L)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      SUBGOAL_THEN `(ht:L->B) dl IN ring_carrier t` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      FIRST_ASSUM((fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
        check (fun th ->
          concl th = `ring_homomorphism(t:B ring,l:L ring) y0`)) THEN
      ASM_SIMP_TAC[RING_SUB_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul t (x:B) d = ring_0 t /\
                  ring_mul t x (ring_sub t d ((ht:L->B) dl)) = ring_0 t`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`t:B ring`; `x:B`; `d:B`] RING_MUL_SYM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        USE_THEN "dann" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ht:L->B) dl IN ring_carrier t` MP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `(x:B) IN ring_carrier t` THEN
    UNDISCH_TAC `(d:B) IN ring_carrier t` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?w:L. w IN ring_carrier l /\ ~(w = ring_0 l) /\
                      ideal_generated l {w} = m`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `m:L->bool` o CONJUNCT2 o
      GEN_REWRITE_RULE I [PID]) THEN
    ASM_REWRITE_TAC[principal_ideal] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:L` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `maximal_ideal l (m:L->bool)` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
    REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:L) IN m /\
    !c. c IN m ==> ?e. e IN ring_carrier l /\ c = ring_mul l w e`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
    MP_TAC(ISPECL [`l:L ring`; `w:L`] IDEAL_GENERATED_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
    ASM_SMT_TAC[RING_MUL_RID; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ht:L->B) w IN ring_carrier t` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ideal_generated t (IMAGE (ht:L->B) m) =
                ideal_generated t {ht w}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:L` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `?e:L. e IN ring_carrier l /\ c = ring_mul l w e`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`t:B ring`; `(ht:L->B) w`] IDEAL_GENERATED_SING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL;
                    RING_MUL];
      REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:B ring`; `(ht:L->B) w`] IDEAL_GENERATED_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!y. y IN ring_kernel(t,l) (y0:B->L) ==> ring_mul t t0 y = ring_0 t`
  (LABEL_TAC "t0ann") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier t` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `ht:L->B`)) (concl th) && is_forall(concl th))) THEN
    EXISTS_TAC `w:L` THEN ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "dann" (MP_TAC o C MP
      (ASSUME `(y:B) IN ring_kernel(t,l) (y0:B->L)`) o SPEC `y:B`) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `d = ring_mul t ((ht:L->B) w) t0`)) THEN
    UNDISCH_TAC `(y:B) IN ring_carrier t` THEN
    UNDISCH_TAC `(t0:B) IN ring_carrier t` THEN
    UNDISCH_TAC `(ht:L->B) w IN ring_carrier t` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y0:B->L) t0 IN etaT` MP_TAC THENL
   [EXPAND_TAC "etaT" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `t0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `etaT:L->bool`)) THEN
  MP_TAC(ISPECL [`l:L ring`; `dl:L`] IDEAL_GENERATED_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(ht:L->B) c IN ring_carrier t` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul t ((ht:L->B) c) d IN ring_carrier t` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul t ((ht:L->B) w) (ht c) IN ring_carrier t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul t (ring_sub t (ring_1 t) (ring_mul t ((ht:L->B) w) (ht c))) d =
    ring_0 t`
  MP_TAC THENL
   [SUBGOAL_THEN `t0 = ring_mul t ((ht:L->B) c) d` MP_TAC THENL
     [MP_TAC(ISPECL [`t:B ring`; `t0:B`; `ring_mul t ((ht:L->B) c) d`]
        RING_SUB_EQ_0) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "C1" MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        MP_TAC(ISPECL [`t:B ring`; `l:L ring`; `y0:B->L`]
          RING_HOMOMORPHISM_MUL) THEN
        MP_TAC(ISPECL [`t:B ring`; `l:L ring`; `y0:B->L`]
          RING_HOMOMORPHISM_SUB) THEN
        REWRITE_TAC[ASSUME `ring_homomorphism(t:B ring,l:L ring) y0`] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
          (ASSUME `(t0:B) IN ring_carrier t`)
          (ASSUME `ring_mul t ((ht:L->B) c) d IN ring_carrier t`))]) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
          (ASSUME `(ht:L->B) c IN ring_carrier t`)
          (ASSUME `(d:B) IN ring_carrier t`))]) THEN
        SUBGOAL_THEN `(y0:B->L) ((ht:L->B) c) = c` SUBST1_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `y0:B->L`)) (concl th) &&
            can (find_term ((=) `ht:L->B`)) (concl th))) THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[ASSUME `(y0:B->L) t0 = ring_mul l dl c`;
                    ASSUME `(y0:B->L) d = dl`] THEN
        UNDISCH_TAC `(c:L) IN ring_carrier l` THEN
        UNDISCH_TAC `(dl:L) IN ring_carrier l` THEN
        CONV_TAC RING_RULE;
        X_GEN_TAC `b:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(b:B) IN ring_carrier t` ASSUME_TAC THENL
         [UNDISCH_TAC `(b:B) IN ring_kernel(t,l) (y0:B->L)` THEN
          SIMP_TAC[ring_kernel; IN_ELIM_THM];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul t t0 (b:B) = ring_0 t /\ ring_mul t d b = ring_0 t`
        MP_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "t0ann" MATCH_MP_TAC; USE_THEN "dann" MATCH_MP_TAC] THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `(b:B) IN ring_carrier t` THEN
        UNDISCH_TAC `(t0:B) IN ring_carrier t` THEN
        UNDISCH_TAC `(d:B) IN ring_carrier t` THEN
        UNDISCH_TAC `(ht:L->B) c IN ring_carrier t` THEN
        CONV_TAC RING_RULE];
      ALL_TAC] THEN
    UNDISCH_TAC `(d:B) = ring_mul t ((ht:L->B) w) t0` THEN
    UNDISCH_TAC `(t0:B) IN ring_carrier t` THEN
    UNDISCH_TAC `(d:B) IN ring_carrier t` THEN
    UNDISCH_TAC `(ht:L->B) c IN ring_carrier t` THEN
    UNDISCH_TAC `(ht:L->B) w IN ring_carrier t` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit t (ring_sub t (ring_1 t) (ring_mul t ((ht:L->B) w) (ht c)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `~ring_unit t (ring_mul t ((ht:L->B) w) (ht c))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit l (ring_mul l w c:L)` MP_TAC THENL
       [SUBGOAL_THEN
         `ring_mul l w c = (y0:B->L) (ring_mul t ((ht:L->B) w) (ht c))`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`t:B ring`; `l:L ring`; `y0:B->L`]
            RING_HOMOMORPHISM_MUL) THEN
          REWRITE_TAC[ASSUME `ring_homomorphism(t:B ring,l:L ring) y0`] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
            (ASSUME `(ht:L->B) w IN ring_carrier t`)
            (ASSUME `(ht:L->B) c IN ring_carrier t`))]) THEN
          FIRST_ASSUM((fun th ->
            REWRITE_TAC[MATCH_MP th (ASSUME `(w:L) IN ring_carrier l`);
                        MATCH_MP th (ASSUME `(c:L) IN ring_carrier l`)]) o
            check (fun th -> is_forall(concl th) &&
                             can (find_term ((=) `y0:B->L`)) (concl th) &&
                             can (find_term ((=) `ht:L->B`)) (concl th)));
          ALL_TAC] THEN
        MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `t:B ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul l w c IN (m:L->bool)` MP_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:L ring`; `m:L->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
      ASM_REWRITE_TAC[PROPER_IDEAL_UNIT] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`t:B ring`; `ring_neg t (ring_mul t ((ht:L->B) w) (ht c))`]
      LOCAL_RING_UNIT_ADD_NONUNIT) THEN
    SIMP_TAC[RING_NEG; RING_UNIT_NEG_EQ; ring_sub;
             ASSUME `local_ring(t:B ring)`;
             ASSUME `ring_mul t ((ht:L->B) w) (ht c) IN ring_carrier t`;
             ASSUME `~ring_unit t (ring_mul t ((ht:L->B) w) (ht c))`];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d:B = ring_0 t` ASSUME_TAC THENL
   [MP_TAC(ISPECL
      [`t:B ring`;
       `ring_sub t (ring_1 t) (ring_mul t ((ht:L->B) w) (ht c))`]
      RING_MUL_LINV) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv t (ring_sub t (ring_1 t) (ring_mul t ((ht:L->B) w) (ht c))) IN
      ring_carrier t`
    MP_TAC THENL
     [MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_SUB THEN
      REWRITE_TAC[RING_1] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul t (ring_sub t (ring_1 t) (ring_mul t ((ht:L->B) w) (ht c))) d =
      ring_0 t` THEN
    UNDISCH_TAC `(d:B) IN ring_carrier t` THEN
    UNDISCH_TAC `(ht:L->B) c IN ring_carrier t` THEN
    UNDISCH_TAC `(ht:L->B) w IN ring_carrier t` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  UNDISCH_TAC `~(dl:L = ring_0 l)` THEN
  UNDISCH_TAC `(y0:B->L) d = dl` THEN
  SUBST1_TAC(ASSUME `d:B = ring_0 t`) THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
    (ASSUME `ring_homomorphism(t:B ring,l:L ring) y0`)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let POWSER_DVR_QUOTIENT_DET_SOCLE = prove
 (`!(l:L ring) w n (g:num->num->(num->num)->L) f P J.
        PID l /\ local_ring l /\ ~field l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        P = powser_ring l {i:num | i < n} /\
        (!i j. i < n /\ j < n ==> g i j IN ring_carrier P) /\
        (!i. i < n
             ==> f i = ring_sum P {j | j < n}
                         (\j. ring_mul P (g i j) (poly_var l j))) /\
        J = ideal_generated P (poly_const l w INSERT {f i | i | i < n}) /\
        artinian_ring (quotient_ring P J)
        ==> ~(ring_det P {i | i < n} g IN J) /\
            !u. ring_ideal P u /\ J SUBSET u /\ ~(u = J)
                ==> ring_det P {i | i < n} g IN u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       (lhs(concl th) = `P:((num->num)->L) ring` ||
        lhs(concl th) = `J:((num->num)->L)->bool`)
    then SYM th else th) THEN
  MP_TAC(ISPECL [`l:L ring`; `n:num`; `w:L`]
    POWSER_RING_DVR_REGULAR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`; `ideal_generated l {w:L}`;
                 `{w:L}`] POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; SING_SUBSET; IDEAL_GENERATED_INC; IN_SING] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (P:((num->num)->L) ring) /\ local_ring P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[regular_local_ring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal P (J:((num->num)->L)->bool) /\
    (!i. i < n ==> (poly_var l i:(num->num)->L) IN ring_carrier P) /\
    (poly_const l w:(num->num)->L) IN ring_carrier P /\
    (!i. i < n ==> (f:num->(num->num)->L) i IN ring_carrier P) /\
    ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}) =
    {p | p IN ring_carrier P /\ (p:(num->num)->L) monomial_1 = ring_0 l}`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[];
      EXPAND_TAC "P" THEN ASM_REWRITE_TAC[POWSER_CONST];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM];
      EXPAND_TAC "P" THEN MATCH_MP_TAC POWSER_RING_IDEAL_GENERATED_VARS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (f:num->(num->num)->L) i monomial_1 = ring_0 l`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:num->(num->num)->L) i IN
      ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n})`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        can (find_term ((=) `f:num->(num->num)->L`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ring_sum"))
            (concl th))) THEN
      REWRITE_TAC[ASSUME `i:num < n`] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `g:num->num->(num->num)->L`)) (concl th) &&
          is_forall (concl th))) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
          FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
          FIRST_ASSUM ACCEPT_TAC]];
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = {p | p IN ring_carrier P /\
             (p:(num->num)->L) monomial_1 IN ideal_generated l {w:L}}` THEN
  SUBGOAL_THEN
   `{(if i < n then poly_var l i else poly_const l w) | i | i < n + 1} =
    IMAGE (poly_const l) {w:L} UNION
    IMAGE (poly_var l:num->(num->num)->L) {i:num | i < n} /\
    {(if i < n then (f:num->(num->num)->L) i else poly_const l w) |
     i | i < n + 1} =
    poly_const l w INSERT {f i | i | i < n}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_IMAGE; IN_SING] THEN
      X_GEN_TAC `p:(num->num)->L` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `i:num`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        COND_CASES_TAC THENL
         [DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
          DISJ1_TAC THEN EXISTS_TAC `w:L` THEN REWRITE_TAC[]];
        STRIP_TAC THENL
         [EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[LT_REFL; ARITH_RULE `n:num < n + 1`];
          EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN
      X_GEN_TAC `p:(num->num)->L` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `i:num`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        COND_CASES_TAC THENL
         [DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
          DISJ1_TAC THEN REWRITE_TAC[]];
        STRIP_TAC THENL
         [EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[LT_REFL; ARITH_RULE `n:num < n + 1`];
          EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det P {i:num | i < n + 1}
      (\i j. if i < n then if j < n then (g:num->num->(num->num)->L) i j
                                    else ring_0 P
             else if j < n then ring_0 P else ring_1 P) =
    ring_det P {i | i < n} g`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `{i:num | i < n + 1} = {i | i < n} UNION {n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_BLOCK_TRIANGULAR o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; FINITE_SING; IN_UNION; IN_ELIM_THM;
                  IN_SING; SET_RULE `DISJOINT s {a:A} <=> ~(a IN s)`;
                  LT_REFL] THEN
      CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
        REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LT_REFL]];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[RING_DET_SING; RING_1; LT_REFL] THEN
    SIMP_TAC[RING_MUL_RID; RING_DET] THEN
    MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`P:((num->num)->L) ring`; `n + 1`;
    `\i. if i < n then poly_var l i else poly_const l (w:L):(num->num)->L`;
    `\i. if i < n then (f:num->(num->num)->L) i else poly_const l w`;
    `\i j. if i < n then if j < n then (g:num->num->(num->num)->L) i j
                                  else ring_0 P
           else if j < n then ring_0 P else ring_1 P`]
    WIEBE_COLON_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_1];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `{j:num | j < n + 1} = n INSERT {j | j < n}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_CASES_TAC `i:num < n` THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
                   RING_MUL; RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
                   RING_ADD_LZERO; RING_SUM] THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
        MP_TAC(ISPECL [`P:((num->num)->L) ring`;
          `\j. ring_mul P (if (j:num) < n then ring_0 P else ring_1 P)
                 (if j < n then poly_var l j else poly_const l (w:L))`;
          `{j:num | j < n}`] RING_SUM_EQ_0) THEN
        ANTS_TAC THENL
         [SIMP_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          ASM_SIMP_TAC[RING_MUL_LZERO];
          DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO]]];
      MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`;
        `\i. if i < n then poly_var l i else poly_const l (w:L):
             (num->num)->L`; `n + 1`]
        POWSER_DVR_WEAKLY_REGULAR_KRULL_DIM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[POLY_VAR_MONOMIAL_1; IN_RING_IDEAL_0;
                     RING_IDEAL_IDEAL_GENERATED] THEN
        REWRITE_TAC[poly_const] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
        MATCH_MP_TAC(ARITH_RULE `k:num = 0 ==> k + n + 1 = n + 1`) THEN
        MP_TAC(ISPECL [`P:((num->num)->L) ring`; `M:((num->num)->L)->bool`]
          FIELD_QUOTIENT_RING) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
        DISCH_THEN(MP_TAC o MATCH_MP KRULL_DIM_FIELD) THEN SIMP_TAC[]];
      MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`;
        `\i. if i < n then (f:num->(num->num)->L) i else poly_const l w`;
        `n + 1`]
        POWSER_DVR_WEAKLY_REGULAR_KRULL_DIM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED] THEN
        REWRITE_TAC[poly_const] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
        MATCH_MP_TAC(ARITH_RULE `k:num = 0 ==> k + n + 1 = n + 1`) THEN
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
          [ARTINIAN_EQ_NOETHERIAN_KRULL_DIM_0] o check (fun th ->
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "artinian_ring")) (concl th))) THEN
        SIMP_TAC[]]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `d = ring_det P {i:num | i < n} (g:num->num->(num->num)->L)` THEN
  SUBGOAL_THEN `(d:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 P IN (M:((num->num)->L)->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `M:((num->num)->L)->bool`]
      MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 P IN (M:((num->num)->L)->bool))` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `M:((num->num)->L)->bool` &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ideal_quotient")) (lhs(concl th)))) THEN
    REWRITE_TAC[ideal_quotient; IN_ELIM_THM; IN_SING; RING_1] THEN
    X_GEN_TAC `y:(num->num)->L` THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `u:((num->num)->L)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J:((num->num)->L)->bool`]
    ARTINIAN_QUOTIENT_RING_DCC) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[WF] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\v. ring_ideal P v /\ (J:((num->num)->L)->bool) SUBSET v /\
        v SUBSET u /\ ~(v = J)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXISTS_TAC `u:((num->num)->L)->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:((num->num)->L)->bool`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `ideal_prod P M v SUBSET (J:((num->num)->L)->bool)`
  ASSUME_TAC THENL
   [ABBREV_TAC
     `y = ring_setadd P (J:((num->num)->L)->bool) (ideal_prod P M v)` THEN
    SUBGOAL_THEN
     `ring_ideal P (y:((num->num)->L)->bool) /\ J SUBSET y /\ y SUBSET v /\
      ideal_prod P M v SUBSET y`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_IDEAL_SETADD THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_PROD];
        MATCH_MP_TAC RING_SETADD_SUPERSET_LEFT THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
                     RING_IDEAL_IDEAL_PROD];
        MATCH_MP_TAC RING_SETADD_SUBSET_IDEAL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IDEAL_PROD_SUBSET_RIGHT THEN
        ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; MAXIMAL_IMP_RING_IDEAL];
        MATCH_MP_TAC RING_SETADD_SUPERSET_RIGHT THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
                     RING_IDEAL_IDEAL_PROD]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y:((num->num)->L)->bool = v)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(v:((num->num)->L)->bool = J)` THEN
      REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NAKAYAMA_LEMMA_LOCAL THEN
      MAP_EVERY EXISTS_TAC
       [`P:((num->num)->L) ring`; `M:((num->num)->L)->bool`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        ASM_SMT_TAC[noetherian_ring];
        UNDISCH_TAC `y:((num->num)->L)->bool = v` THEN EXPAND_TAC "y" THEN
        SET_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "min" (MP_TAC o SPEC `y:((num->num)->L)->bool`) THEN
    ASM_REWRITE_TAC[PSUBSET] THEN
    SUBGOAL_THEN `(y:((num->num)->L)->bool) SUBSET u` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?b:(num->num)->L. b IN v /\ ~(b IN J)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:(num->num)->L) IN
    ideal_quotient P J (IMAGE (poly_const l) {w:L} UNION
                        IMAGE (poly_var l) {i:num | i < n})`
  MP_TAC THENL
   [REWRITE_TAC[ideal_quotient; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:(num->num)->L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:(num->num)->L) IN M` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `M:((num->num)->L)->bool` &&
        (let f,_ = strip_comb(lhs(concl th)) in
         is_const f && fst(dest_const f) = "ideal_generated"))) THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_SING;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; MAXIMAL_IMP_RING_IDEAL; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `b:(num->num)->L`;
                   `x:(num->num)->L`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_comb(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ideal_prod")) (concl th))) THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ISPECL
   [`P:((num->num)->L) ring`;
    `poly_const l (w:L) INSERT {(f:num->(num->num)->L) i | i | i < n}`;
    `d:(num->num)->L`] IDEAL_GENERATED_INSERT] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?p y:(num->num)->L.
        p IN ring_carrier P /\ y IN J /\ b = ring_add P (ring_mul P d p) y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(b:(num->num)->L) IN ring_setadd P (ideal_generated P {d}) J` THEN
    ASM_SIMP_TAC[ring_setadd; IN_ELIM_THM; IDEAL_GENERATED_SING;
                 ring_divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul P d (p:(num->num)->L) IN J)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((b:(num->num)->L) IN J)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit P (p:(num->num)->L)` ASSUME_TAC THENL
   [SUBGOAL_THEN `~((p:(num->num)->L) IN M)` MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_mul P d (p:(num->num)->L) IN J)` THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:(num->num)->L) IN M` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `M:((num->num)->L)->bool` &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ideal_quotient")) (lhs(concl th)))) THEN
      REWRITE_TAC[ideal_quotient; IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `d:(num->num)->L`;
                     `p:(num->num)->L`] RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `M:((num->num)->L)->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d:(num->num)->L = ring_mul P (ring_inv P p) (ring_sub P b y)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `b:(num->num)->L`)) THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `p:(num->num)->L`]
      RING_MUL_LINV) THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `p:(num->num)->L`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(d:(num->num)->L) IN ring_carrier P` THEN
    UNDISCH_TAC `(p:(num->num)->L) IN ring_carrier P` THEN
    UNDISCH_TAC `(y:(num->num)->L) IN ring_carrier P` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `(b:(num->num)->L) IN v` THEN
      UNDISCH_TAC `(v:((num->num)->L)->bool) SUBSET u` THEN SET_TAC[];
      UNDISCH_TAC `(y:(num->num)->L) IN J` THEN
      UNDISCH_TAC `(J:((num->num)->L)->bool) SUBSET u` THEN SET_TAC[]]]);;

let POWSER_QUOTIENT_POWERS_REDUCE = prove
 (`!(l:L ring) n M (r:num->(num->num)->L) P J.
        1 <= M /\
        P = powser_ring l {i:num | i < n} /\
        (!i. i < n
             ==> r i IN ring_carrier P /\
                 !m. ~(r i m = ring_0 l) ==> monomial_deg m < M) /\
        ring_ideal P J /\
        (!i. i < n ==> ring_sub P (ring_pow P (poly_var l i) M) (r i) IN J)
        ==> !d p. p IN ring_carrier P /\
                  (!m. ~(p m = ring_0 l) ==> monomial_deg m < d)
                  ==> ?c. c IN ring_carrier P /\
                          (!m. ~(c m = ring_0 l) ==> !i. m i < M) /\
                          ring_sub P p c IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `P:((num->num)->L) ring`)) THEN
  SUBGOAL_THEN
   `(!g. monomial {i:num | i < n} g
         ==> (\m. if m = g then ring_1 l else ring_0 l) IN ring_carrier P) /\
    (!p m. p IN ring_carrier P ==> (p:(num->num)->L) m IN ring_carrier l) /\
    (!p m. p IN ring_carrier P /\ ~((p:(num->num)->L) m = ring_0 l)
           ==> monomial {i:num | i < n} m) /\
    (!a p m. a IN ring_carrier l /\ p IN ring_carrier P
             ==> ring_mul P (poly_const l a) p m =
                 ring_mul l a ((p:(num->num)->L) m)) /\
    (!p q m. ring_add P p q m =
             ring_add l ((p:(num->num)->L) m) (q m)) /\
    (!a. a IN ring_carrier l ==> poly_const l a IN ring_carrier P) /\
    (!i. i < n ==> poly_var l i IN ring_carrier P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REPEAT CONJ_TAC THENL
     [MESON_TAC[POWSER_INDICATOR_IN_CARRIER];
      MESON_TAC[POWSER_MONOMIAL_IN_CARRIER];
      REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN MESON_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_RING_CLAUSES] THEN
      MP_TAC(ISPECL [`l:L ring`; `a:L`; `p:(num->num)->L`]
        POWSER_MUL_CONST) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `(p:(num->num)->L) IN ring_carrier(powser_ring l {i:num | i < n})` THEN
        SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      REWRITE_TAC[POWSER_RING_CLAUSES; poly_add];
      REWRITE_TAC[POWSER_CONST];
      REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_pow P (poly_var l i) M IN ring_carrier(P:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `p:(num->num)->L` THEN STRIP_TAC THEN
    EXISTS_TAC `p:(num->num)->L` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0] THEN
    ASM_SMT_TAC[LT];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ihd") THEN
  SUBGOAL_THEN
   `!g. monomial {i:num | i < n} g /\ monomial_deg g = d
        ==> ?c:(num->num)->L.
                c IN ring_carrier P /\
                (!m. ~(c m = ring_0 l) ==> !i. m i < M) /\
                ring_sub P (\m. if m = g then ring_1 l else ring_0 l) c IN J`
  (LABEL_TAC "mon") THENL
   [X_GEN_TAC `g:num->num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `!i. (g:num->num) i < M` THENL
     [EXISTS_TAC
       `\m. if m = (g:num->num) then ring_1 l else ring_0 (l:L ring)` THEN
      ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `j:num` o
      REWRITE_RULE[NOT_FORALL_THM; NOT_LT]) THEN
    SUBGOAL_THEN `j:num < n` ASSUME_TAC THENL
     [UNDISCH_TAC `monomial {i:num | i < n} g` THEN
      REWRITE_TAC[monomial; SUBSET; monomial_vars; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `e = \i:num. if i = j then M else 0` THEN
    SUBGOAL_THEN `monomial_divides (e:num->num) g` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[monomial_divides] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0];
      ALL_TAC] THEN
    ABBREV_TAC `h = monomial_div (g:num->num) e` THEN
    SUBGOAL_THEN `monomial_mul e h = (g:num->num)` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC MONOMIAL_DIV_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `monomial {i:num | i < n} (h:num->num) /\
                  monomial {i:num | i < n} (e:num->num)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MONOMIAL_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `monomial_deg (e:num->num) = M` ASSUME_TAC THENL
     [REWRITE_TAC[monomial_deg] THEN
      SUBGOAL_THEN `monomial_vars (e:num->num) = {j}` SUBST1_TAC THENL
       [EXPAND_TAC "e" THEN
        REWRITE_TAC[monomial_vars; EXTENSION; IN_ELIM_THM; IN_SING] THEN
        GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[NSUM_SING] THEN EXPAND_TAC "e" THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `monomial_deg (g:num->num) = M + monomial_deg (h:num->num)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `monomial_mul e h = (g:num->num)`)) THEN
      MP_TAC(ISPECL [`e:num->num`; `h:num->num`] MONOMIAL_DEG_MUL) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[MONOMIAL_UNIV]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\m. if m = (g:num->num) then ring_1 l else ring_0 l) =
      ring_mul P (ring_pow P (poly_var l j) M)
                 (\m. if m = h then ring_1 l else ring_0 (l:L ring))`
    SUBST1_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[POWSER_VAR_POW_INDICATOR; POWSER_RING_CLAUSES] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) POWSER_INDICATOR_MUL_INDICATOR o
        rand o snd) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `monomial {i:num | i < n} (h:num->num)` THEN
        SIMP_TAC[monomial];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\m. if m = (h:num->num) then ring_1 l else ring_0 (l:L ring)) IN
      ring_carrier P /\
      (r:num->(num->num)->L) j IN ring_carrier P`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?c. c IN ring_carrier P /\
          (!m. ~(c m = ring_0 l) ==> !i. m i < M) /\
          ring_sub P
            (ring_mul P (\m. if m = (h:num->num) then ring_1 l
                             else ring_0 (l:L ring))
               ((r:num->(num->num)->L) j)) c IN J`
    MP_TAC THENL
     [REMOVE_THEN "ihd" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_powerseries l ((r:num->(num->num)->L) j)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(r:num->(num->num)->L) j IN ring_carrier P` THEN
        EXPAND_TAC "P" THEN SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
        ALL_TAC] THEN
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_RING_CLAUSES] THEN
      ASM_SIMP_TAC[POWSER_INDICATOR_MUL] THEN
      X_GEN_TAC `m:num->num` THEN
      ASM_CASES_TAC `monomial_divides (h:num->num) m` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `monomial_deg(monomial_div m (h:num->num)) < M`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `r:num->(num->num)->L`)) (concl th) &&
          can (find_term ((=) `monomial_deg:(num->num)->num`)) (concl th))) THEN
        REWRITE_TAC[ASSUME `j:num < n`] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `monomial {i:num | i < n} (monomial_div m (h:num->num))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          is_imp(snd(strip_forall(concl th))) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "monomial"))
            (rand(snd(strip_forall(concl th)))))) THEN
        EXISTS_TAC `(r:num->(num->num)->L) j` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP MONOMIAL_DIV_LMUL o
        check (fun th -> concl th = `monomial_divides (h:num->num) m`)) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) MONOMIAL_DEG_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[MONOMIAL_UNIV]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->num)->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:(num->num)->L` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub P
        (ring_mul P (ring_pow P (poly_var l j) M)
           (\m. if m = (h:num->num) then ring_1 l else ring_0 (l:L ring)))
        (c:(num->num)->L) =
      ring_add P
        (ring_mul P
           (ring_sub P (ring_pow P (poly_var l j) M)
              ((r:num->(num->num)->L) j))
           (\m. if m = h then ring_1 l else ring_0 l))
        (ring_sub P
           (ring_mul P (\m. if m = h then ring_1 l else ring_0 l) (r j)) c)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_pow P (poly_var l (j:num)) M IN
        ring_carrier(P:((num->num)->L) ring)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(r:num->(num->num)->L) j IN ring_carrier P` THEN
      UNDISCH_TAC `(c:(num->num)->L) IN ring_carrier P` THEN
      UNDISCH_TAC
       `(\m. if m = (h:num->num) then ring_1 l else ring_0 (l:L ring)) IN
        ring_carrier P` THEN
      SPEC_TAC(`\m. if m = (h:num->num) then ring_1 l else ring_0 (l:L ring)`,
               `q:(num->num)->L`) THEN
      SPEC_TAC(`ring_pow P (poly_var l (j:num)) M:(num->num)->L`,
               `x:(num->num)->L`) THEN
      SPEC_TAC(`(r:num->(num->num)->L) j`,`y:(num->num)->L`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!tt. FINITE tt
         ==> !p:(num->num)->L.
                 p IN ring_carrier P /\
                 (!m. m IN tt
                      ==> monomial {i:num | i < n} m /\ monomial_deg m = d) /\
                 (!m. ~(p m = ring_0 l) ==> monomial_deg m < d \/ m IN tt)
                 ==> ?c. c IN ring_carrier P /\
                         (!m. ~(c m = ring_0 l) ==> !i. m i < M) /\
                         ring_sub P p c IN J`
  (LABEL_TAC "tcl") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY] THEN X_GEN_TAC `p:(num->num)->L` THEN
      STRIP_TAC THEN REMOVE_THEN "ihd" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m0:num->num`; `tt:(num->num)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iht") STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `p:(num->num)->L` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!m. (p:(num->num)->L) m IN ring_carrier l /\
                      (~monomial {i:num | i < n} m ==> p m = ring_0 l)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(p:(num->num)->L) IN ring_carrier P` THEN
      EXPAND_TAC "P" THEN
      REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `monomial {i:num | i < n} (m0:num->num) /\ monomial_deg m0 = d`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "INSERT"))
          (concl th) &&
        can (find_term ((=) `monomial_deg:(num->num)->num`)) (concl th) &&
        not(can (find_term ((=) `p:(num->num)->L`)) (concl th)))) THEN
      REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\m. if m = (m0:num->num) then ring_1 l else ring_0 (l:L ring)) IN
      ring_carrier P /\
      (\m. if m = (m0:num->num) then ring_0 l else (p:(num->num)->L) m) IN
      ring_carrier P`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "P" THEN
        REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
        CONJ_TAC THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]];
      ALL_TAC] THEN
    REMOVE_THEN "iht" (MP_TAC o SPEC
     `\m. if m = (m0:num->num) then ring_0 l else (p:(num->num)->L) m`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_SMT_TAC[IN_INSERT];
        X_GEN_TAC `m:num->num` THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `m:num->num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `p:(num->num)->L`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "INSERT")) (concl th))) THEN
        ASM_REWRITE_TAC[IN_INSERT]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:(num->num)->L` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "mon" (MP_TAC o SPEC `m0:num->num`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:(num->num)->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_add P (c1:(num->num)->L)
        (ring_mul P (poly_const l ((p:(num->num)->L) m0)) c0)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN X_GEN_TAC `m:num->num` THEN
      SUBGOAL_THEN `(c1:(num->num)->L) m IN ring_carrier l /\
                    (c0:(num->num)->L) m IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(c1:(num->num)->L) m = ring_0 l` THENL
       [ALL_TAC; ASM_SMT_TAC[]] THEN
      ASM_CASES_TAC `(c0:(num->num)->L) m = ring_0 l` THENL
       [ALL_TAC; ASM_SMT_TAC[]] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(p:(num->num)->L) =
      ring_add P (\m. if m = m0 then ring_0 l else p m)
        (ring_mul P (poly_const l (p m0))
          (\m. if m = (m0:num->num) then ring_1 l else ring_0 l))`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
      ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO;
                   RING_ADD_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q0 q1 a. q0 IN ring_carrier P /\ q1 IN ring_carrier P /\
                a IN ring_carrier P /\ c0 IN ring_carrier P /\
                c1 IN ring_carrier P
                ==> ring_sub P (ring_add P q0 (ring_mul P a q1))
                      (ring_add P c1 (ring_mul P a c0)) =
                    ring_add P (ring_sub P q0 c1)
                      (ring_mul P a (ring_sub P q1 (c0:(num->num)->L)))`
    (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THENL
     [REPEAT GEN_TAC THEN CONV_TAC RING_RULE; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(num->num)->L` THEN STRIP_TAC THEN
  REMOVE_THEN "tcl" (MP_TAC o SPEC
   `{m | ~((p:(num->num)->L) m = ring_0 l) /\ monomial_deg m = d}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m | monomial {i:num | i < n} m /\ monomial_deg m < SUC d}` THEN
    SIMP_TAC[FINITE_MONOMIALS_DEG_LT; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:num->num` THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:num->num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num->num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `p:(num->num)->L`)) (concl th) &&
      can (find_term ((=) `SUC`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let POWSER_DVR_QUOTIENT_POWERS_ARTINIAN = prove
 (`!(l:L ring) w n M (r:num->(num->num)->L) P J.
        PID l /\ local_ring l /\ ~field l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        FINITE(ring_carrier(quotient_ring l (ideal_generated l {w}))) /\
        1 <= M /\
        P = powser_ring l {i:num | i < n} /\
        (!i. i < n
             ==> r i IN ring_carrier P /\
                 !m. ~(r i m = ring_0 l) ==> monomial_deg m < M) /\
        J = ideal_generated P
              (poly_const l w INSERT
               {ring_sub P (ring_pow P (poly_var l i) M) (r i) | i | i < n})
        ==> artinian_ring (quotient_ring P J)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       (lhs(concl th) = `P:((num->num)->L) ring` ||
        lhs(concl th) = `J:((num->num)->L)->bool`)
    then SYM th else th) THEN
  MP_TAC(ISPECL [`l:L ring`; `n:num`; `w:L`]
    POWSER_RING_DVR_REGULAR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`; `ideal_generated l {w:L}`;
                 `{w:L}`] POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; SING_SUBSET; IDEAL_GENERATED_INC; IN_SING] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (P:((num->num)->L) ring) /\ local_ring P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[regular_local_ring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal P (J:((num->num)->L)->bool) /\
    (!i. i < n ==> (poly_var l i:(num->num)->L) IN ring_carrier P) /\
    (poly_const l w:(num->num)->L) IN ring_carrier P /\
    poly_const l w IN J /\
    (!i. i < n
         ==> ring_sub P (ring_pow P (poly_var l i) M)
               ((r:num->(num->num)->L) i) IN J) /\
    (!p m. p IN ring_carrier P ==> (p:(num->num)->L) m IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[];
      EXPAND_TAC "P" THEN ASM_REWRITE_TAC[POWSER_CONST];
      EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_INSERT] THEN EXPAND_TAC "P" THEN
      ASM_REWRITE_TAC[POWSER_CONST];
      REPEAT STRIP_TAC THEN EXPAND_TAC "J" THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC RING_POW THEN
        EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN DISJ2_TAC THEN
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "P" THEN MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?e. ~(e = 0) /\
                ring_pow P (poly_var l i) e IN (J:((num->num)->L)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `n:num`; `M:num`; `r:num->(num->num)->L`;
                   `P:((num->num)->L) ring`; `J:((num->num)->L)->bool`]
      POWSER_QUOTIENT_POWERS_REDUCE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!e. ?c. c IN ring_carrier P /\
              (!m. ~(c m = ring_0 l) ==> !j. m j < M) /\
              ring_sub P (ring_pow P (poly_var l i) e)
                (c:(num->num)->L) IN J`
    MP_TAC THENL
     [X_GEN_TAC `e:num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `e + 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR_POW_INDICATOR] THEN
      X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISCH_THEN(K ALL_TAC) THEN FIRST_X_ASSUM SUBST1_TAC THEN
      REWRITE_TAC[monomial_deg] THEN ASM_CASES_TAC `e = 0` THENL
       [ASM_REWRITE_TAC[COND_ID; monomial_vars; EMPTY_GSPEC; NSUM_CLAUSES] THEN
        ARITH_TAC;
        SUBGOAL_THEN
         `monomial_vars (\j:num. if j = i then e else 0) = {i}`
        SUBST1_TAC THENL
         [REWRITE_TAC[monomial_vars; EXTENSION; IN_ELIM_THM; IN_SING] THEN
          GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[NSUM_SING] THEN ARITH_TAC]];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:num->(num->num)->L` (LABEL_TAC "C")) THEN
    ABBREV_TAC
     `B = {m:num->num | monomial {i:num | i < n} m /\ !j. m j < M}` THEN
    SUBGOAL_THEN `FINITE(B:(num->num)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{m:num->num | (!j. j IN {i:num | i < n} ==> m j IN 0..M) /\
                      (!j. ~(j IN {i:num | i < n}) ==> m j = 0)}` THEN
      SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG_LT; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; monomial; monomial_vars] THEN
      X_GEN_TAC `m:num->num` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `j:num` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ARITH_TAC;
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e m. ~((C:num->(num->num)->L) e m = ring_0 l) ==> m IN B`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "B" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "C" (MP_TAC o SPEC `e:num`) THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `jw = ideal_generated l {w:L}` THEN
    SUBGOAL_THEN `ring_ideal l (jw:L->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "jw" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    ABBREV_TAC
     `R = \e m. if m IN B then ring_coset l jw ((C:num->(num->num)->L) e m)
                else ({}:L->bool)` THEN
    SUBGOAL_THEN
     `?e1 e2. e1 < e2 /\ (R:num->(num->num)->L->bool) e1 = R e2`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `FINITE(IMAGE (R:num->(num->num)->L->bool) (:num))`
      MP_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{h:(num->num)->L->bool |
             (!m. m IN B ==> h m IN ring_carrier(quotient_ring l jw)) /\
             (!m. ~(m IN B) ==> h m = {})}` THEN
        ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
        X_GEN_TAC `e:num` THEN EXPAND_TAC "R" THEN REWRITE_TAC[] THEN
        CONJ_TAC THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `(C:num->(num->num)->L) e m` THEN REWRITE_TAC[] THEN
        USE_THEN "C" (MP_TAC o SPEC `e:num`) THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPEC `R:num->(num->num)->L->bool` INFINITE_IMAGE_INJ) THEN
      ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC [`e1:num`; `e2:num`] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
        REWRITE_TAC[NOT_EXISTS_THM] THEN
        DISCH_THEN(fun th -> MP_TAC(SPECL [`e1:num`; `e2:num`] th) THEN
                             MP_TAC(SPECL [`e2:num`; `e1:num`] th)) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        DISCH_THEN(MP_TAC o SPEC `(:num)`) THEN
        REWRITE_TAC[num_INFINITE; INFINITE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. m IN B
          ==> ring_sub l ((C:num->(num->num)->L) e1 m) (C e2 m) IN jw`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
      UNDISCH_TAC `(R:num->(num->num)->L->bool) e1 = R e2` THEN
      DISCH_THEN(MP_TAC o C AP_THM `m:num->num`) THEN
      EXPAND_TAC "R" THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
      MATCH_MP_TAC RING_COSET_EQ THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "C" (fun th -> MP_TAC(SPEC `e1:num` th) THEN
                              MP_TAC(SPEC `e2:num` th)) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub P ((C:num->(num->num)->L) e1) (C e2) IN J`
    ASSUME_TAC THENL
     [ABBREV_TAC
       `D = \m. if m IN B
               then @d. d IN ring_carrier l /\
                        ring_sub l ((C:num->(num->num)->L) e1 m) (C e2 m) =
                        ring_mul l w d
               else ring_0 l` THEN
      SUBGOAL_THEN
       `!m. m IN B
            ==> (D:(num->num)->L) m IN ring_carrier l /\
                ring_sub l ((C:num->(num->num)->L) e1 m) (C e2 m) =
                ring_mul l w (D m)`
      ASSUME_TAC THENL
       [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `m:num->num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `jw:L->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "jw" THEN
        SIMP_TAC[IDEAL_GENERATED_SING; ASSUME `(w:L) IN ring_carrier l`;
                 IN_ELIM_THM; ring_divides] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(D:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
       [EXPAND_TAC "P" THEN
        REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
        CONJ_TAC THEN X_GEN_TAC `m:num->num` THENL
         [ASM_CASES_TAC `(m:num->num) IN B` THEN ASM_SIMP_TAC[] THEN
          EXPAND_TAC "D" THEN ASM_REWRITE_TAC[RING_0];
          DISCH_TAC THEN EXPAND_TAC "D" THEN
          SUBGOAL_THEN `~((m:num->num) IN B)` (fun th -> REWRITE_TAC[th]) THEN
          EXPAND_TAC "B" THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub P ((C:num->(num->num)->L) e1) (C e2) =
        ring_mul P (poly_const l w) D`
      SUBST1_TAC THENL
       [EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_RING_CLAUSES] THEN
        SUBGOAL_THEN `ring_powerseries l (D:(num->num)->L)` ASSUME_TAC THENL
         [UNDISCH_TAC `(D:(num->num)->L) IN ring_carrier P` THEN
          EXPAND_TAC "P" THEN SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
          ALL_TAC] THEN
        ASM_SIMP_TAC[POWSER_MUL_CONST] THEN
        REWRITE_TAC[poly_sub; FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
        ASM_CASES_TAC `(m:num->num) IN B` THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `(C:num->(num->num)->L) e1 m = ring_0 l /\ C e2 m = ring_0 l`
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "D" THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO; RING_0];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `x = poly_var l (i:num):(num->num)->L` THEN
    SUBGOAL_THEN `(x:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub P (ring_pow P x e1) (ring_pow P (x:(num->num)->L) e2) IN J`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub P (ring_pow P x e1) (ring_pow P (x:(num->num)->L) e2) =
        ring_add P
         (ring_sub P (ring_sub P (ring_pow P x e1) (C e1))
                     (ring_sub P (ring_pow P x e2) (C e2)))
         (ring_sub P ((C:num->(num->num)->L) e1) (C e2))`
      SUBST1_TAC THENL
       [USE_THEN "C" (fun th -> MP_TAC(SPEC `e1:num` th) THEN
                                MP_TAC(SPEC `e2:num` th)) THEN
        SUBGOAL_THEN
         `ring_pow P (x:(num->num)->L) e1 IN ring_carrier P /\
          ring_pow P x e2 IN ring_carrier P`
        MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
        SPEC_TAC(`ring_pow P (x:(num->num)->L) e1`,`a1:(num->num)->L`) THEN
        SPEC_TAC(`ring_pow P (x:(num->num)->L) e2`,`a2:(num->num)->L`) THEN
        SPEC_TAC(`(C:num->(num->num)->L) e1`,`b1:(num->num)->L`) THEN
        SPEC_TAC(`(C:num->(num->num)->L) e2`,`b2:(num->num)->L`) THEN
        REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
        UNDISCH_TAC `(a1:(num->num)->L) IN ring_carrier P` THEN
        UNDISCH_TAC `(a2:(num->num)->L) IN ring_carrier P` THEN
        UNDISCH_TAC `(b1:(num->num)->L) IN ring_carrier P` THEN
        UNDISCH_TAC `(b2:(num->num)->L) IN ring_carrier P` THEN
        CONV_TAC RING_RULE;
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "C" (fun th -> MP_TAC(SPEC `e1:num` th) THEN
                              MP_TAC(SPEC `e2:num` th)) THEN
      EXPAND_TAC "x" THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `u = ring_sub P (ring_1 P) (ring_pow P (x:(num->num)->L) (e2 - e1))` THEN
    SUBGOAL_THEN `ring_unit P (u:(num->num)->L)` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN EXPAND_TAC "x" THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[RING_UNIT_POWSER_RING] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
        MATCH_MP_TAC RING_POW THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[POWSER_VAR_POW_INDICATOR; POWSER_RING_CLAUSES] THEN
        REWRITE_TAC[poly_sub; poly_1; poly_const] THEN
        SUBGOAL_THEN
         `~(monomial_1 = (\j:num. if j = i then e2 - e1 else 0))`
        (fun th -> REWRITE_TAC[th]) THENL
         [REWRITE_TAC[monomial_1; FUN_EQ_THM] THEN
          DISCH_THEN(MP_TAC o SPEC `i:num`) THEN REWRITE_TAC[] THEN
          ASM_ARITH_TAC;
          SIMP_TAC[RING_SUB_RZERO; RING_1; RING_UNIT_1]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW];
      ALL_TAC] THEN
    EXISTS_TAC `e1 + 1` THEN REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow P (x:(num->num)->L) e1 =
      ring_mul P (ring_inv P u)
        (ring_sub P (ring_pow P x e1) (ring_pow P x e2))`
    (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
     [SUBGOAL_THEN
       `ring_pow P (x:(num->num)->L) e2 =
        ring_mul P (ring_pow P x e1) (ring_pow P x (e2 - e1))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `u:(num->num)->L`]
        RING_MUL_LINV) THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `u:(num->num)->L`] RING_INV) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `u:(num->num)->L`)) THEN
      SUBGOAL_THEN
       `ring_pow P (x:(num->num)->L) e1 IN ring_carrier P /\
        ring_pow P x (e2 - e1) IN ring_carrier P`
      MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      UNDISCH_TAC `(u:(num->num)->L) IN ring_carrier P` THEN
      SPEC_TAC(`ring_inv P (u:(num->num)->L)`,`v:(num->num)->L`) THEN
      SPEC_TAC(`ring_pow P (x:(num->num)->L) e1`,`a1:(num->num)->L`) THEN
      SPEC_TAC(`ring_pow P (x:(num->num)->L) (e2 - e1)`,`a2:(num->num)->L`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_PRIMES_MAXIMAL THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:((num->num)->L)->bool` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | p IN ring_carrier P /\
         (p:(num->num)->L) monomial_1 IN ideal_generated l {w:L}}
    SUBSET p`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (let f,_ = strip_comb(lhs(concl th)) in
       is_const f && fst(dest_const f) = "ideal_generated") &&
      can (find_term ((=) `monomial_1:num->num`)) (rhs(concl th)))) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_SING;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM SET_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RADICAL_PRIME_IDEAL) THEN
      REWRITE_TAC[radical; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "?"))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p = {p | p IN ring_carrier P /\
             (p:(num->num)->L) monomial_1 IN ideal_generated l {w:L}}`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    is_comb(concl th) &&
    (let f,_ = strip_comb(concl th) in
     is_const f && fst(dest_const f) = "maximal_ideal") &&
    can (find_term ((=) `monomial_1:num->num`)) (concl th))) THEN
  REWRITE_TAC[maximal_ideal] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `p:((num->num)->L)->bool`) THEN
  ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN ASM SET_TAC[]);;

let POWSER_QUOTIENT_FINITE_ALGEBRA_NILPOTENT = prove
 (`!(l:L ring) w n (t:B ring) ht (th:((num->num)->L)->B).
        PID l /\ local_ring l /\ ~field l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        local_ring t /\ finite_algebra (l,t) ht /\ ~ring_unit t (ht w) /\
        ring_homomorphism(powser_ring l {i:num | i < n},t) th /\
        IMAGE th (ring_carrier(powser_ring l {i:num | i < n})) =
        ring_carrier t
        ==> ?N. ideal_pow (powser_ring l {i:num | i < n})
                  {p | p IN ring_carrier(powser_ring l {i:num | i < n}) /\
                       p monomial_1 IN ideal_generated l {w}} N SUBSET
                {p | p IN ring_carrier(powser_ring l {i:num | i < n}) /\
                     th p IN ideal_generated t {ht w}}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `n:num`; `w:L`]
    POWSER_RING_DVR_REGULAR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`; `ideal_generated l {w:L}`;
                 `{w:L}`] POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; SING_SUBSET; IDEAL_GENERATED_INC; IN_SING] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC `P = powser_ring (l:L ring) {i:num | i < n}` THEN
  ABBREV_TAC
   `L = {p | p IN ring_carrier P /\
             (p:(num->num)->L) monomial_1 IN ideal_generated l {w:L}}` THEN
  ABBREV_TAC `wt = ideal_generated t {(ht:L->B) w}` THEN
  SUBGOAL_THEN `local_ring (P:((num->num)->L) ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[regular_local_ring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,t) (ht:L->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `(ht:L->B) w IN ring_carrier t` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal t (wt:B->bool) /\ proper_ideal t wt`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "wt" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      DISCH_TAC THEN
      ASM_SIMP_TAC[proper_ideal; PSUBSET; RING_IDEAL_IMP_SUBSET] THEN
      EXPAND_TAC "wt" THEN
      SIMP_TAC[IDEAL_GENERATED_SING_EQ_CARRIER;
               ASSUME `(ht:L->B) w IN ring_carrier t`;
               ASSUME `~ring_unit t ((ht:L->B) w)`]];
    ALL_TAC] THEN
  ABBREV_TAC `A = quotient_ring t (wt:B->bool)` THEN
  SUBGOAL_THEN `artinian_ring (A:(B->bool) ring) /\ local_ring A`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `l:L ring` FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_coset t (wt:B->bool) o (ht:L->B)`; `ideal_generated l {w:L}`] THEN
      ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN CONJ_TAC THENL
       [EXPAND_TAC "A" THEN MATCH_MP_TAC FINITE_ALGEBRA_QUOTIENT_RING THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `c:L` THEN ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
        REWRITE_TAC[IN_ELIM_THM; ring_divides; o_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `e:L` STRIP_ASSUME_TAC))) THEN
        EXPAND_TAC "A" THEN ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
        SUBGOAL_THEN `(ht:L->B) c IN wt /\ (ht:L->B) c IN ring_carrier t`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [ALL_TAC; ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]] THEN
          ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism(l,t) (ht:L->B)`)] THEN
          EXPAND_TAC "wt" THEN
          MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
           [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
            ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
            ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
          MP_TAC(ISPECL [`t:B ring`; `wt:B->bool`; `(ht:L->B) c`]
            RING_COSET_EQ_IDEAL) THEN
          ASM_REWRITE_TAC[]]];
      EXPAND_TAC "A" THEN MATCH_MP_TAC LOCAL_QUOTIENT_RING THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `A:(B->bool) ring` ARTINIAN_LOCAL_RING_NILPOTENT_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N:num` THEN
  ABBREV_TAC `th1 = ring_coset t (wt:B->bool) o (th:((num->num)->L)->B)` THEN
  SUBGOAL_THEN `ring_homomorphism(P,A) (th1:((num->num)->L)->B->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["th1"; "A"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (th1:((num->num)->L)->B->bool) L SUBSET
    {a | a IN ring_carrier A /\ ~ring_unit A a}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(num->num)->L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:(num->num)->L) IN L` THEN EXPAND_TAC "L" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `?q. q IN ring_carrier P /\
                      (th1:((num->num)->L)->B->bool) q = y`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:B->bool) IN ring_carrier A` THEN EXPAND_TAC "A" THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `IMAGE (th:((num->num)->L)->B) (ring_carrier P) = ring_carrier t` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `b:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(num->num)->L` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `q:(num->num)->L` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "th1" THEN ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul P (p:(num->num)->L) q IN L /\ ring_mul P p q IN ring_carrier P`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
        ASM_SIMP_TAC[RING_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit P (ring_sub P (ring_1 P) (ring_mul P (p:(num->num)->L) q))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`P:((num->num)->L) ring`;
                     `ring_neg P (ring_mul P (p:(num->num)->L) q)`]
        LOCAL_RING_UNIT_ADD_NONUNIT) THEN
      ASM_SIMP_TAC[RING_NEG; RING_UNIT_NEG_EQ; ring_sub] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `L:((num->num)->L)->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_mul P (p:(num->num)->L) q`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(th:((num->num)->L)->B) (ring_mul P p q) IN ring_carrier t`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(th:((num->num)->L)->B)
        (ring_sub P (ring_1 P) (ring_mul P (p:(num->num)->L) q)) IN wt`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_coset t wt ((th:((num->num)->L)->B) (ring_mul P p q)) =
        ring_coset t wt (ring_1 t)`
      MP_TAC THENL
       [UNDISCH_TAC `ring_mul A ((th1:((num->num)->L)->B->bool) p) y =
                     ring_1 A` THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `y:B->bool`)) THEN
        EXPAND_TAC "A" THEN EXPAND_TAC "th1" THEN
        SIMP_TAC[o_THM; QUOTIENT_RING_1;
                 ASSUME `ring_ideal t (wt:B->bool)`] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`t:B ring`; `wt:B->bool`;
                       `(th:((num->num)->L)->B) p`;
                       `(th:((num->num)->L)->B) q`]
          QUOTIENT_RING_MUL) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->B)`)];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`t:B ring`; `wt:B->bool`;
                     `(th:((num->num)->L)->B) (ring_mul P p q)`; `ring_1 t:B`]
        RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(th:((num->num)->L)->B)
          (ring_sub P (ring_1 P) (ring_mul P (p:(num->num)->L) q)) =
        ring_neg t (ring_sub t (th(ring_mul P p q)) (ring_1 t))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->B)`);
          MATCH_MP RING_HOMOMORPHISM_1
          (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->B)`);
          RING_1] THEN
        UNDISCH_TAC
         `(th:((num->num)->L)->B) (ring_mul P p q) IN ring_carrier t` THEN
        CONV_TAC RING_RULE;
        MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `proper_ideal t (wt:B->bool)` THEN
    REWRITE_TAC[PROPER_IDEAL_UNIT] THEN
    REWRITE_TAC[SET_RULE `DISJOINT s t <=> !x:A. x IN s ==> ~(x IN t)`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT2 th))) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `P:((num->num)->L) ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:((num->num)->L) ring`; `A:(B->bool) ring`;
                 `th1:((num->num)->L)->B->bool`; `L:((num->num)->L)->bool`;
                 `{a | a IN ring_carrier A /\ ~ring_unit A (a:B->bool)}`;
                 `N:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_SING] THEN
  DISCH_TAC THEN X_GEN_TAC `p:(num->num)->L` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `(p:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(num->num)->L`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "th1" THEN EXPAND_TAC "A" THEN
  ASM_SIMP_TAC[o_THM; QUOTIENT_RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`t:B ring`; `wt:B->bool`; `(th:((num->num)->L)->B) p`]
    RING_COSET_EQ_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[]]);;

let POWSER_TRUNCATED_RELATIONS = prove
 (`!(l:L ring) n N (g0:num->num->(num->num)->L) J1 P IX.
        ~(ring_1 l = ring_0 l) /\
        P = powser_ring l {i:num | i < n} /\
        IX = {p | p IN ring_carrier P /\ p monomial_1 = ring_0 l} /\
        ring_ideal P J1 /\ ideal_pow P IX N SUBSET J1 /\
        (!i j. i < n /\ j < n ==> g0 i j IN ring_carrier P)
        ==> ?r g.
             (!i. i < n
                  ==> r i IN ring_carrier P /\
                      !m. ~(r i m = ring_0 l) ==> monomial_deg m < N + 1) /\
             (!i j. i < n /\ j < n
                    ==> g i j IN ring_carrier P /\
                        ring_sub P (g i j) (g0 i j) IN J1) /\
             (!i. i < n
                  ==> ring_sub P (ring_pow P (poly_var l i) (N + 1)) (r i) =
                      ring_sum P {j | j < n}
                        (\j. ring_mul P (g i j) (poly_var l j))) /\
             (!i. i < n
                  ==> ring_sub P
                        (ring_sub P (ring_pow P (poly_var l i) (N + 1)) (r i))
                        (ring_sum P {j | j < n}
                           (\j. ring_mul P (g0 i j) (poly_var l j))) IN
                      ideal_prod P IX J1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) &&
       (lhs(concl th) = `P:((num->num)->L) ring` ||
        lhs(concl th) = `IX:((num->num)->L)->bool`)
    then SYM th else th) THEN
  SUBGOAL_THEN
   `(!i. i < n ==> (poly_var l i:(num->num)->L) IN ring_carrier P) /\
    ideal_generated P (IMAGE (poly_var (l:L ring)) {i:num | i < n}) = IX /\
    (!i j. poly_var l i:(num->num)->L = poly_var l j ==> i = j) /\
    (!p q m. ring_sub P p q m =
             ring_sub l ((p:(num->num)->L) m) (q m)) /\
    (!p m. ring_neg P p m = ring_neg l ((p:(num->num)->L) m)) /\
    ideal_pow P IX (N + 1) =
    {p | p IN ring_carrier P /\
         !m. (p:(num->num)->L) m IN
             ideal_pow l {ring_0 l} ((N + 1) - monomial_deg m)}`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[];
      MAP_EVERY EXPAND_TAC ["IX"; "P"] THEN
      MATCH_MP_TAC POWSER_RING_IDEAL_GENERATED_VARS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      DISCH_THEN(MP_TAC o C AP_THM `monomial_var (i:num)`) THEN
      REWRITE_TAC[poly_var; MONOMIAL_VAR_EQ] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_RING_CLAUSES; poly_sub];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_RING_CLAUSES; poly_neg];
      MP_TAC(REWRITE_RULE[IN_SING] (ISPECL
        [`l:L ring`; `{i:num | i < n}`; `{ring_0 l:L}`; `N + 1`]
        IDEAL_POW_POWSER_RING)) THEN
      REWRITE_TAC[RING_IDEAL_0; FINITE_NUMSEG_LT] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal P (IX:((num->num)->L)->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `IX:((num->num)->L)->bool` &&
      (let f,_ = strip_comb(lhs(concl th)) in is_const f &&
         fst(dest_const f) = "ideal_generated"))) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (poly_var l i:(num->num)->L) IN IX`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `IX:((num->num)->L)->bool` &&
      (let f,_ = strip_comb(lhs(concl th)) in is_const f &&
         fst(dest_const f) = "GSPEC"))) THEN
    REWRITE_TAC[IN_ELIM_THM; POLY_VAR_MONOMIAL_1] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_pow P IX (N + 1) SUBSET ideal_prod P IX (J1:((num->num)->L)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ADD1; IDEAL_POW_SUC] THEN
    MATCH_MP_TAC IDEAL_PROD_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?ri c.
              ri IN ring_carrier P /\
              (!m. ~(ri m = ring_0 l) ==> monomial_deg m < N + 1) /\
              (!j. j < n ==> c j IN (J1:((num->num)->L)->bool)) /\
              ring_sub P
                (ring_sub P (ring_pow P (poly_var l i) (N + 1)) ri)
                (ring_sum P {j | j < n}
                   (\j. ring_mul P ((g0:num->num->(num->num)->L) i j)
                                   (poly_var l j))) =
              ring_sum P {j | j < n} (\j. ring_mul P (c j) (poly_var l j)) /\
              ring_sub P
                (ring_sub P (ring_pow P (poly_var l i) (N + 1)) ri)
                (ring_sum P {j | j < n}
                   (\j. ring_mul P (g0 i j) (poly_var l j))) IN
              ideal_prod P IX J1`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ABBREV_TAC
     `s = ring_sum P {j:num | j < n}
            (\j. ring_mul P ((g0:num->num->(num->num)->L) i j)
                            (poly_var l j))` THEN
    SUBGOAL_THEN `(s:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    ABBREV_TAC
     `tr = \m:num->num. if monomial_deg m < N + 1 then (s:(num->num)->L) m
                        else ring_0 l` THEN
    SUBGOAL_THEN `(tr:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [EXPAND_TAC "tr" THEN EXPAND_TAC "P" THEN
      MATCH_MP_TAC POLY_IN_POWSER_RING THEN
      MATCH_MP_TAC POWSER_TRUNCATION_POLY THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      UNDISCH_TAC `(s:(num->num)->L) IN ring_carrier P` THEN
      EXPAND_TAC "P" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub P
        (ring_sub P (ring_pow P (poly_var l i) (N + 1))
           (ring_neg P (tr:(num->num)->L))) s IN
      ideal_pow P IX (N + 1)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub P
          (ring_sub P (ring_pow P (poly_var l i) (N + 1))
             (ring_neg P (tr:(num->num)->L))) s =
        ring_sub P (ring_pow P (poly_var l i) (N + 1)) (ring_sub P s tr)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_pow P (poly_var l i:(num->num)->L) (N + 1) IN ring_carrier P`
        MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
        UNDISCH_TAC `(s:(num->num)->L) IN ring_carrier P` THEN
        UNDISCH_TAC `(tr:(num->num)->L) IN ring_carrier P` THEN
        SPEC_TAC(`ring_pow P (poly_var l i:(num->num)->L) (N + 1)`,
                 `x:(num->num)->L`) THEN
        GEN_TAC THEN CONV_TAC RING_RULE;
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      X_GEN_TAC `m:num->num` THEN EXPAND_TAC "tr" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `(s:(num->num)->L) m IN ring_carrier l` ASSUME_TAC THENL
         [UNDISCH_TAC `(s:(num->num)->L) IN ring_carrier P` THEN
          EXPAND_TAC "P" THEN MESON_TAC[POWSER_MONOMIAL_IN_CARRIER];
          ASM_SIMP_TAC[RING_SUB_REFL] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
        SUBGOAL_THEN `(N + 1) - monomial_deg(m:num->num) = 0` SUBST1_TAC THENL
         [ASM_ARITH_TAC; REWRITE_TAC[IDEAL_POW_0]] THEN
        MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_0] THEN
        UNDISCH_TAC `(s:(num->num)->L) IN ring_carrier P` THEN
        EXPAND_TAC "P" THEN MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub P
        (ring_sub P (ring_pow P (poly_var l i) (N + 1))
           (ring_neg P (tr:(num->num)->L))) s IN
      ideal_prod P J1 (ideal_generated P (IMAGE (poly_var l) {i:num | i < n}))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `IX:((num->num)->L)->bool`;
                     `J1:((num->num)->L)->bool`] IDEAL_PROD_COMM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J1:((num->num)->L)->bool`;
                   `IMAGE (poly_var l) {i:num | i < n}:((num->num)->L)->bool`]
      IDEAL_PROD_IDEAL_GENERATED_FINITE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((num->num)->L)->(num->num)->L`
      STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_neg P (tr:(num->num)->L)`;
      `\j. (c:((num->num)->L)->(num->num)->L) (poly_var l j)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_NEG];
      X_GEN_TAC `m:num->num` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "tr" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_NEG_0];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF];
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `IX:((num->num)->L)->bool`;
                     `J1:((num->num)->L)->bool`] IDEAL_PROD_COMM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `IX:((num->num)->L)->bool` &&
        (let f,_ = strip_comb(lhs(concl th)) in is_const f &&
           fst(dest_const f) = "ideal_generated"))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J1:((num->num)->L)->bool`;
                     `IMAGE (poly_var l) {i:num | i < n}:
                      ((num->num)->L)->bool`]
        IDEAL_PROD_IDEAL_GENERATED_FINITE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `c:((num->num)->L)->(num->num)->L` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->(num->num)->L`
    (X_CHOOSE_THEN `C:num->num->(num->num)->L` (LABEL_TAC "RC"))) THEN
  MAP_EVERY EXISTS_TAC
   [`R:num->(num->num)->L`;
    `\i j. ring_add P ((g0:num->num->(num->num)->L) i j)
             ((C:num->num->(num->num)->L) i j)`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n ==> (C:num->num->(num->num)->L) i j IN ring_carrier P`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `J1:((num->num)->L)->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "RC" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "RC" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    SUBGOAL_THEN
     `ring_sub P (ring_add P ((g0:num->num->(num->num)->L) i j) (C i j))
                 (g0 i j) = C i j`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(g0:num->num->(num->num)->L) i j IN ring_carrier P /\
        (C:num->num->(num->num)->L) i j IN ring_carrier P`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`(g0:num->num->(num->num)->L) i j`,`a:(num->num)->L`) THEN
      SPEC_TAC(`(C:num->num->(num->num)->L) i j`,`b:(num->num)->L`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      USE_THEN "RC" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "RC" (MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[ASSUME `i:num < n`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sum P {j | j < n}
        (\j. ring_mul P (ring_add P ((g0:num->num->(num->num)->L) i j)
                                    ((C:num->num->(num->num)->L) i j))
                        (poly_var l j)) =
      ring_add P
        (ring_sum P {j | j < n} (\j. ring_mul P (g0 i j) (poly_var l j)))
        (ring_sum P {j | j < n} (\j. ring_mul P (C i j) (poly_var l j)))`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term ((=) `C:num->num->(num->num)->L`)) (concl th))) THEN
    SUBGOAL_THEN
     `ring_pow P (poly_var l i:(num->num)->L) (N + 1) IN ring_carrier P /\
      ring_sum P {j | j < n}
        (\j. ring_mul P ((g0:num->num->(num->num)->L) i j) (poly_var l j)) IN
      ring_carrier P /\
      ring_sum P {j | j < n}
        (\j. ring_mul P ((C:num->num->(num->num)->L) i j) (poly_var l j)) IN
      ring_carrier P`
    MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUM]; ALL_TAC] THEN
    UNDISCH_TAC `(R:num->(num->num)->L) i IN ring_carrier P` THEN
    SPEC_TAC(`ring_pow P (poly_var l i:(num->num)->L) (N + 1)`,
             `x:(num->num)->L`) THEN
    SPEC_TAC(`ring_sum P {j | j < n}
                (\j. ring_mul P ((g0:num->num->(num->num)->L) i j)
                                (poly_var l j))`, `y:(num->num)->L`) THEN
    SPEC_TAC(`ring_sum P {j | j < n}
                (\j. ring_mul P ((C:num->num->(num->num)->L) i j)
                                (poly_var l j))`, `z:(num->num)->L`) THEN
    REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "RC" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[]]);;

let COTANGENT_SYZYGY_MATRIX_LT = prove
 (`!(l:L ring) (r:A ring) h x0.
        PID l /\ ~field l /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        (?s. FINITE s /\ s SUBSET ring_carrier r /\
             ideal_generated r s = ring_kernel(r,l) x0) /\
        finite_length_module l (cotangent_module l (r,h) x0)
        ==> ?n (a:num->A) (W:num->num->A).
              (!i. i < n ==> a i IN ring_kernel(r,l) x0) /\
              ideal_generated r {a i | i | i < n} = ring_kernel(r,l) x0 /\
              (!i j. i < n /\ j < n ==> W i j IN ring_carrier r) /\
              (!i. i < n
                   ==> ring_sum r {j | j < n} (\j. ring_mul r (W i j) (a j)) =
                       ring_0 r) /\
              (!b. b IN ring_kernel(r,l) x0
                   ==> ring_mul r (ring_det r {i | i < n} W) b = ring_0 r) /\
              ~(x0(ring_det r {i | i < n} W) = ring_0 l) /\
              finite_length_module l
                (quotient_module (ring_module l)
                   (ideal_generated l {x0(ring_det r {i | i < n} W)})) /\
              module_length l
                (quotient_module (ring_module l)
                   (ideal_generated l {x0(ring_det r {i | i < n} W)})) =
              module_length l (cotangent_module l (r,h) x0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP COTANGENT_SYZYGY_MATRIX) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `g:num->A`
    (X_CHOOSE_THEN `V:num->num->A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\i. (g:num->A) (i + 1)`;
    `\i j. (V:num->num->A) (i + 1) (j + 1)`] THEN
  SUBGOAL_THEN `IMAGE (\i. i + 1) {i:num | i < n} = 1..n` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN {i:num | i < n} /\ y IN {i | i < n} /\ x + 1 = y + 1 ==> x = y`
  ASSUME_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. ring_sum r (1..n) f =
        ring_sum r {j:num | j < n} (\j. (f:num->A) (j + 1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `1..n`)) THEN
    MP_TAC(ISPECL [`r:A ring`; `\i:num. i + 1`; `f:num->A`; `{i:num | i < n}`]
      RING_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det r {i:num | i < n} (\i j. (V:num->num->A) (i + 1) (j + 1)) =
    ring_det r (1..n) V`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `\i:num. i + 1`; `{i:num | i < n}`;
                   `V:num->num->A`] RING_DET_REINDEX) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ideal_generated")) (lhs(concl th)) &&
      can (find_term ((=) `g:num->A`)) (lhs(concl th)))) THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `1..n`)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `V:num->num->A`)) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
        (concl th))) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let ISOMORPHISM_AND_PRESENTATION_OF_LENGTH_COTANGENT_LE = prove
 (`!(l:L ring) m (r:A ring) h x0 (t:B ring) ht y0 (u:A->B).
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        adically_complete l m /\ FINITE(ring_carrier(quotient_ring l m)) /\
        local_ring r /\ noetherian_ring r /\
        adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        local_ring t /\ finite_algebra (l,t) ht /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
               ring_mul t (ht c) x = ring_0 t
               ==> x = ring_0 t) /\
        ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        ring_homomorphism(r,t) u /\ IMAGE u (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> u(h c) = ht c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a) /\
        finite_length_module l (cotangent_module l (r,h) x0) /\
        module_length l (cotangent_module l (r,h) x0) <=
        module_length l
          (quotient_module (ring_module l)
            (IMAGE y0 {a | a IN ring_carrier t /\
                           !b. b IN ring_kernel(t,l) y0
                               ==> ring_mul t a b = ring_0 t}))
        ==> ring_isomorphism(r,t) u /\
            ?n f k.
              (!i. i < n
                   ==> f i IN ring_carrier(powser_ring l {i:num | i < n})) /\
              ring_isomorphism
                (quotient_ring (powser_ring l {i:num | i < n})
                   (ideal_generated (powser_ring l {i:num | i < n})
                      {f i | i | i < n}),t) k /\
              (!c. c IN ring_carrier l
                   ==> k(ring_coset (powser_ring l {i:num | i < n})
                           (ideal_generated (powser_ring l {i:num | i < n})
                              {f i | i | i < n})
                           (poly_const l c)) = ht c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w:L. w IN ring_carrier l /\ ~(w = ring_0 l) /\
                      ideal_generated l {w} = m`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `m:L->bool` o CONJUNCT2 o
      GEN_REWRITE_RULE I [PID]) THEN
    ASM_REWRITE_TAC[principal_ideal] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:L` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `maximal_ideal l (m:L->bool)` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
    REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,t) (ht:L->B) /\ ~(ring_1 l = ring_0 l) /\
    ~ring_unit l (w:L) /\
    ring_ideal r {a | a IN ring_carrier r /\ ~ring_unit r (a:A)} /\
    ring_kernel(r,l) (x0:A->L) SUBSET
    {a | a IN ring_carrier r /\ ~ring_unit r a}`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_algebra];
      ASM_SMT_TAC[PID; integral_domain];
      MP_TAC(ISPECL [`l:L ring`; `w:L`] IDEAL_GENERATED_SING_EQ_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`l:L ring`; `ideal_generated l {w:L}`]
        MAXIMAL_IMP_PROPER_IDEAL) THEN
      ASM_SIMP_TAC[proper_ideal; PSUBSET];
      ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS];
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit l ((x0:A->L) a)` MP_TAC THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
        ASM_SMT_TAC[PID; integral_domain]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ring_unit t ((ht:L->B) w)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit l ((y0:B->L) ((ht:L->B) w))` MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `t:B ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`]
    COTANGENT_SYZYGY_MATRIX_LT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM finitely_generated_ideal] THEN
    ASM_SMT_TAC[noetherian_ring; RING_IDEAL_RING_KERNEL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:num->A`
    (X_CHOOSE_THEN `W:num->num->A` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `D = ring_det r {i:num | i < n} (W:num->num->A)` THEN
  ABBREV_TAC `wt = ideal_generated t {(ht:L->B) w}` THEN
  SUBGOAL_THEN `~((u:A->B) D IN wt)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `ideal_generated l {w:L}`; `r:A ring`;
                   `x0:A->L`; `t:B ring`; `ht:L->B`; `y0:B->L`; `u:A->B`;
                   `D:A`] CONGRUENCE_ELEMENT_NOT_IN_EXTENDED_MAXIMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "D" THEN REWRITE_TAC[RING_DET];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:B->bool) SUBSET t ==> ~(x IN t) ==> ~(x IN s)`) THEN
    EXPAND_TAC "wt" THEN MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
    REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  ABBREV_TAC `P = powser_ring (l:L ring) {i:num | i < n}` THEN
  ABBREV_TAC `mr = {a | a IN ring_carrier r /\ ~ring_unit r (a:A)}` THEN
  SUBGOAL_THEN `!i. i < n ==> (a:num->A) i IN mr` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal l (ideal_generated l {w:L})` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ideal_generated l {w:L} ==> c IN ring_carrier l /\
                                        ~ring_unit l c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `ideal_generated l {w:L}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN mr ==> (x0:A->L) y IN ideal_generated l {w:L}`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN mr` THEN EXPAND_TAC "mr" THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_generated l {w:L}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul r ((h:L->A) (ring_inv l ((x0:A->L) y))) y IN mr`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_1 r)
        (ring_mul r ((h:L->A) (ring_inv l ((x0:A->L) y))) y) IN mr`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_kernel")) (concl th) &&
        not(is_forall(concl th)))) THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:L->A) (ring_inv l ((x0:A->L) y)) IN ring_carrier r /\
        ring_inv l ((x0:A->L) y) IN ring_carrier l /\
        (x0:A->L) y IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(r,l) (x0:A->L)`);
        MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(r,l) (x0:A->L)`);
        MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r,l) (x0:A->L)`); RING_1; RING_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_LINV; RING_SUB_REFL; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 r IN (mr:A->bool)` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_1 r =
        ring_add r
          (ring_sub r (ring_1 r)
             (ring_mul r ((h:L->A) (ring_inv l ((x0:A->L) y))) y))
          (ring_mul r (h (ring_inv l (x0 y))) y)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `ring_mul r ((h:L->A) (ring_inv l ((x0:A->L) y))) y IN
                      ring_carrier r` MP_TAC THENL
         [ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER; RING_INV];
          ALL_TAC] THEN
        SPEC_TAC(`ring_mul r ((h:L->A) (ring_inv l ((x0:A->L) y))) y`,
                 `z:A`) THEN
        GEN_TAC THEN CONV_TAC RING_RULE;
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "mr" THEN REWRITE_TAC[IN_ELIM_THM; RING_UNIT_1]];
    ALL_TAC] THEN
  ABBREV_TAC `ps = powser_extend (l,r) mr (h:L->A) (a:num->A)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(P,r) (ps:((num->num)->L)->A) /\
    (!c. c IN ring_carrier l ==> ps(poly_const l c) = h c) /\
    (!i. i < n ==> ps(poly_var l i) = a i) /\
    IMAGE ps (ring_carrier P) = ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "ps"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_EXTEND_CONST THEN
      EXISTS_TAC `{i:num | i < n}` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_EXTEND_VAR THEN
      EXISTS_TAC `{i:num | i < n}` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      MATCH_MP_TAC POWSER_EXTEND_SURJECTIVE_GEN THEN
      EXISTS_TAC `ideal_generated l {w:L}` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:L` THEN
        DISCH_TAC THEN EXPAND_TAC "mr" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
        SUBGOAL_THEN `ring_unit l ((x0:A->L) ((h:L->A) c))` MP_TAC THENL
         [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
          EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
          ASM_SMT_TAC[]];
        X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        EXISTS_TAC `(x0:A->L) y` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_kernel")) (concl th) &&
          not(is_forall(concl th)) &&
          can (find_term ((=) `mr:A->bool`)) (concl th))) THEN
        REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
        SUBGOAL_THEN `(x0:A->L) y IN ring_carrier l /\
                      (h:L->A) (x0 y) IN ring_carrier r` STRIP_ASSUME_TAC
        THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(r,l) (x0:A->L)`); RING_SUB_REFL];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
         [UNDISCH_TAC `(y:A) IN mr` THEN EXPAND_TAC "mr" THEN
          SIMP_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        SUBGOAL_THEN `(x0:A->L) y IN ring_carrier l /\
                      (h:L->A) (x0 y) IN ring_carrier r` STRIP_ASSUME_TAC
        THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        SUBGOAL_THEN
         `y = ring_add r ((h:L->A) ((x0:A->L) y)) (ring_sub r y (h(x0 y)))`
        SUBST1_TAC THENL
         [UNDISCH_TAC `(y:A) IN ring_carrier r` THEN
          UNDISCH_TAC `(h:L->A) ((x0:A->L) y) IN ring_carrier r` THEN
          CONV_TAC RING_RULE;
          ALL_TAC] THEN
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
          SUBGOAL_THEN
           `ring_sub r y ((h:L->A) ((x0:A->L) y)) IN ring_kernel(r,l) x0`
          MP_TAC THENL
           [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
            ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
              (ASSUME `ring_homomorphism(r,l) (x0:A->L)`); RING_SUB_REFL];
            ALL_TAC] THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "ring_kernel")) (rhs(concl th)))) THEN
          MATCH_MP_TAC(SET_RULE
           `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
          MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
          REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
          MESON_TAC[]]]];
    ALL_TAC] THEN
  ABBREV_TAC `th = (u:A->B) o (ps:((num->num)->L)->A)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(P,t) (th:((num->num)->L)->B) /\
    IMAGE th (ring_carrier P) = ring_carrier t /\
    (!c. c IN ring_carrier l ==> th(poly_const l c) = ht c)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IMAGE_o];
      ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ht:L->B) w IN ring_carrier t` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `JR = ring_kernel(P,r) (ps:((num->num)->L)->A)` THEN
  ABBREV_TAC `JT = ring_kernel(P,t) (th:((num->num)->L)->B)` THEN
  ABBREV_TAC
   `JT1 = {p | p IN ring_carrier P /\ (th:((num->num)->L)->B) p IN wt}` THEN
  SUBGOAL_THEN
   `ring_ideal P (JR:((num->num)->L)->bool) /\ ring_ideal P JT /\
    ring_ideal P JT1 /\ JR SUBSET JT /\ JT SUBSET JT1 /\
    ring_ideal t (wt:B->bool) /\
    poly_const l w IN JT1 /\ poly_const l (w:L) IN ring_carrier P /\
    JT1 SUBSET ring_setadd P JT (ideal_generated P {poly_const l w}) /\
    (!q. q IN ring_carrier P /\
         th(ring_mul P (poly_const l w) q) = ring_0 t
         ==> th q = ring_0 t)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_ideal t (wt:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "wt" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_const l (w:L) IN ring_carrier(P:((num->num)->L) ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "JR" THEN ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL];
      EXPAND_TAC "JT" THEN ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL];
      EXPAND_TAC "JT1" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `t:B ring` THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXPAND_TAC ["JR"; "JT"] THEN
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
      EXPAND_TAC "th" THEN REWRITE_TAC[o_THM] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      MAP_EVERY EXPAND_TAC ["JT"; "JT1"] THEN
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
      ASM_SMT_TAC[IN_RING_IDEAL_0];
      EXPAND_TAC "JT1" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "wt" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:(num->num)->L` THEN
      EXPAND_TAC "JT1" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(th:((num->num)->L)->B) p IN ring_carrier t` ASSUME_TAC
      THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      UNDISCH_TAC `(th:((num->num)->L)->B) p IN wt` THEN EXPAND_TAC "wt" THEN
      SIMP_TAC[IDEAL_GENERATED_SING;
               ASSUME `(ht:L->B) w IN ring_carrier t`] THEN
      REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
      UNDISCH_TAC
       `IMAGE (th:((num->num)->L)->B) (ring_carrier P) = ring_carrier t` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(num->num)->L` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(th:((num->num)->L)->B) q IN ring_carrier t` ASSUME_TAC
      THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sub P p (ring_mul P (poly_const l w) q):(num->num)->L`;
        `ring_mul P (poly_const l w) q:(num->num)->L`] THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "JT" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->B)`);
          MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->B)`);
          RING_MUL] THEN
        ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL];
        ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides;
                     RING_MUL] THEN
        EXISTS_TAC `q:(num->num)->L` THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `ring_mul P (poly_const l w) (q:(num->num)->L) IN
                      ring_carrier P` MP_TAC THENL
         [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
        UNDISCH_TAC `(p:(num->num)->L) IN ring_carrier P` THEN
        SPEC_TAC(`ring_mul P (poly_const l w) (q:(num->num)->L)`,
                 `z:(num->num)->L`) THEN
        GEN_TAC THEN CONV_TAC RING_RULE];
      X_GEN_TAC `q:(num->num)->L` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ht:L->B`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_mul")) (concl th) &&
        not(can (find_term ((=) `y0:B->L`)) (concl th)))) THEN
      EXISTS_TAC `w:L` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      UNDISCH_TAC
       `(th:((num->num)->L)->B) (ring_mul P (poly_const l w) q) = ring_0 t` THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->B)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> poly_var l i IN ring_carrier(P:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> ?G. G IN ring_carrier P /\
                  (ps:((num->num)->L)->A) G = (W:num->num->A) i j`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `IMAGE (ps:((num->num)->L)->A) (ring_carrier P) = ring_carrier r` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(W:num->num->A) i j`) THEN ASM_SIMP_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Gt:num->num->(num->num)->L` (LABEL_TAC "Gt")) THEN
  SUBGOAL_THEN
   `(!i j. i < n /\ j < n
           ==> (Gt:num->num->(num->num)->L) i j IN ring_carrier P) /\
    (!i. i < n
         ==> ring_sum P {j | j < n} (\j. ring_mul P (Gt i j) (poly_var l j))
             IN JR) /\
    ~(ring_det P {i | i < n} Gt IN JT1)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [USE_THEN "Gt" (fun th -> MESON_TAC[th]); DISCH_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "JR" THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_SUM] THEN
      MP_TAC(ISPECL
       [`\j. ring_mul P ((Gt:num->num->(num->num)->L) i j) (poly_var l j)`;
        `{j:num | j < n}`]
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(P,r) (ps:((num->num)->L)->A)`))) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sum r {j:num | j < n}
          (\j. ring_mul r ((W:num->num->A) i j) ((a:num->A) j))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(P,r) (ps:((num->num)->L)->A)`)] THEN
      USE_THEN "Gt" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    EXPAND_TAC "JT1" THEN REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `(th:((num->num)->L)->B) (ring_det P {i:num | i < n} Gt) = (u:A->B) D`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    EXPAND_TAC "th" THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `r:A ring`;
                   `ps:((num->num)->L)->A`; `{i:num | i < n}`;
                   `Gt:num->num->(num->num)->L`] RING_DET_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "D" THEN MATCH_MP_TAC RING_DET_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "Gt" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`; `t:B ring`; `ht:L->B`;
                 `th:((num->num)->L)->B`]
    POWSER_QUOTIENT_FINITE_ALGEBRA_NILPOTENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  ABBREV_TAC
   `IX = {p | p IN ring_carrier P /\
              (p:(num->num)->L) monomial_1 = ring_0 l}` THEN
  SUBGOAL_THEN `ideal_pow P IX N SUBSET (JT1:((num->num)->L)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ideal_pow P {p | p IN ring_carrier P /\
                       (p:(num->num)->L) monomial_1 IN ideal_generated l {w:L}}
        N` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_POW_MONO THEN
    EXPAND_TAC "IX" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `n:num`; `N:num`;
                 `Gt:num->num->(num->num)->L`; `JT1:((num->num)->L)->bool`;
                 `P:((num->num)->L) ring`; `IX:((num->num)->L)->bool`]
    POWSER_TRUNCATED_RELATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->(num->num)->L`
    (X_CHOOSE_THEN `G:num->num->(num->num)->L` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `J' = ideal_generated P
          (poly_const l (w:L) INSERT
           {ring_sub P (ring_pow P (poly_var l i) (N + 1))
                       ((R:num->(num->num)->L) i) | i | i < n})` THEN
  MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`; `N + 1`;
                 `R:num->(num->num)->L`; `P:((num->num)->L) ring`;
                 `J':((num->num)->L)->bool`]
    POWSER_DVR_QUOTIENT_POWERS_ARTINIAN) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= N + 1`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`; `G:num->num->(num->num)->L`;
                 `\i. ring_sub P (ring_pow P (poly_var l i) (N + 1))
                        ((R:num->(num->num)->L) i)`;
                 `P:((num->num)->L) ring`; `J':((num->num)->L)->bool`]
    POWSER_DVR_QUOTIENT_DET_SOCLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(J':((num->num)->L)->bool) SUBSET JT1` ASSUME_TAC THENL
   [EXPAND_TAC "J'" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub P (ring_pow P (poly_var l i) (N + 1))
        ((R:num->(num->num)->L) i) =
      ring_add P
        (ring_sum P {j | j < n}
           (\j. ring_mul P ((Gt:num->num->(num->num)->L) i j) (poly_var l j)))
        (ring_sub P
           (ring_sub P (ring_pow P (poly_var l i) (N + 1)) (R i))
           (ring_sum P {j | j < n}
              (\j. ring_mul P (Gt i j) (poly_var l j))))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_sub P (ring_pow P (poly_var l i) (N + 1))
          ((R:num->(num->num)->L) i) IN ring_carrier P /\
        ring_sum P {j | j < n}
          (\j. ring_mul P ((Gt:num->num->(num->num)->L) i j) (poly_var l j))
        IN ring_carrier P`
      MP_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RING_SUM]] THEN
        MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[]; ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SPEC_TAC(`ring_sub P (ring_pow P (poly_var l i) (N + 1))
                  ((R:num->(num->num)->L) i)`,`x:(num->num)->L`) THEN
      SPEC_TAC(`ring_sum P {j | j < n}
                  (\j. ring_mul P ((Gt:num->num->(num->num)->L) i j)
                                  (poly_var l j))`,`y:(num->num)->L`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC(SET_RULE
       `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `ideal_prod P IX (JT1:((num->num)->L)->bool)` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC IDEAL_PROD_SUBSET_RIGHT THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "IX" THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `J':((num->num)->L)->bool = JT1` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_det P {i:num | i < n} (Gt:num->num->(num->num)->L) IN JT1)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_det P {i:num | i < n} (G:num->num->(num->num)->L) IN JT1`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset P JT1
        (ring_det P {i:num | i < n} (G:num->num->(num->num)->L)) =
      ring_coset P JT1
        (ring_det P {i | i < n} (Gt:num->num->(num->num)->L))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`P:((num->num)->L) ring`;
                     `quotient_ring P (JT1:((num->num)->L)->bool)`;
                     `ring_coset P (JT1:((num->num)->L)->bool)`;
                     `{i:num | i < n}`] RING_DET_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; FINITE_NUMSEG_LT] THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPEC `G:num->num->(num->num)->L` th) THEN
        MP_TAC(ISPEC `Gt:num->num->(num->num)->L` th)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `JT1:((num->num)->L)->bool`;
                     `(G:num->num->(num->num)->L) i j`;
                     `(Gt:num->num->(num->num)->L) i j`] RING_COSET_EQ) THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `JT1:((num->num)->L)->bool`;
                   `ring_det P {i:num | i < n}
                      (G:num->num->(num->num)->L)`;
                   `ring_det P {i:num | i < n}
                      (Gt:num->num->(num->num)->L)`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_DET] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_det P {i:num | i < n} (Gt:num->num->(num->num)->L) =
      ring_sub P (ring_det P {i | i < n} (G:num->num->(num->num)->L))
        (ring_sub P (ring_det P {i | i < n} G) (ring_det P {i | i < n} Gt))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `{i:num | i < n}`;
                     `G:num->num->(num->num)->L`] RING_DET) THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `{i:num | i < n}`;
                     `Gt:num->num->(num->num)->L`] RING_DET) THEN
      SPEC_TAC(`ring_det P {i:num | i < n} (G:num->num->(num->num)->L)`,
               `x:(num->num)->L`) THEN
      SPEC_TAC(`ring_det P {i:num | i < n} (Gt:num->num->(num->num)->L)`,
               `y:(num->num)->L`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `n:num`; `w:L`]
    POWSER_RING_DVR_REGULAR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`; `ideal_generated l {w:L}`;
                 `{w:L}`] POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; SING_SUBSET; IDEAL_GENERATED_INC; IN_SING] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `L = {p | p IN ring_carrier P /\
             (p:(num->num)->L) monomial_1 IN ideal_generated l {w:L}}` THEN
  SUBGOAL_THEN
   `noetherian_ring (P:((num->num)->L) ring) /\ local_ring P /\
    poly_const l w IN L /\ IX SUBSET L /\ L SUBSET ring_carrier P /\
    IX SUBSET ring_carrier P /\
    ring_ideal P (ideal_generated P {poly_const l (w:L)})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[regular_local_ring];
      ASM_SMT_TAC[regular_local_ring];
      EXPAND_TAC "L" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      REWRITE_TAC[poly_const] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
      MAP_EVERY EXPAND_TAC ["IX"; "L"] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "L" THEN SET_TAC[];
      EXPAND_TAC "IX" THEN SET_TAC[];
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_setadd (P:((num->num)->L) ring) (ideal_prod P L JT)
      (ideal_generated P {poly_const l (w:L)}) SUBSET
    ring_setadd P (ring_setadd P JR (ideal_prod P L JT))
      (ideal_generated P {poly_const l w}) /\
    ideal_prod P IX JT1 SUBSET
    ring_setadd P (ideal_prod P L JT) (ideal_generated P {poly_const l w})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_SETADD_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
      MATCH_MP_TAC RING_SETADD_SUPERSET_RIGHT THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IMP_SUBSET;
                   RING_IDEAL_IDEAL_PROD];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ideal_prod (P:((num->num)->L) ring) IX
          (ring_setadd P JT (ideal_generated P {poly_const l (w:L)}))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_PROD_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) IDEAL_PROD_SETADD_LDISTRIB o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SETADD_MONO THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_PROD_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
        MATCH_MP_TAC IDEAL_PROD_SUBSET_RIGHT THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(JT:((num->num)->L)->bool) SUBSET JR` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `t:B ring`;
                   `th:((num->num)->L)->B`; `L:((num->num)->L)->bool`;
                   `JR:((num->num)->L)->bool`;
                   `poly_const l (w:L):(num->num)->L`]
      NAKAYAMA_KERNEL_TORSION_FREE_LIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `JT1:((num->num)->L)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `J':((num->num)->L)->bool = JT1`)) THEN
    EXPAND_TAC "J'" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_IDEAL_PROD] THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_GSPEC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC
       `ideal_generated (P:((num->num)->L) ring) {poly_const l (w:L)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
        MATCH_MP_TAC RING_SETADD_SUPERSET_RIGHT THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED] THEN
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_IDEAL_PROD]];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub P (ring_pow P (poly_var l i) (N + 1))
        ((R:num->(num->num)->L) i) =
      ring_add P
        (ring_sum P {j | j < n}
           (\j. ring_mul P ((Gt:num->num->(num->num)->L) i j) (poly_var l j)))
        (ring_sub P
           (ring_sub P (ring_pow P (poly_var l i) (N + 1)) (R i))
           (ring_sum P {j | j < n}
              (\j. ring_mul P (Gt i j) (poly_var l j))))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_sub P (ring_pow P (poly_var l i) (N + 1))
          ((R:num->(num->num)->L) i) IN ring_carrier P /\
        ring_sum P {j | j < n}
          (\j. ring_mul P ((Gt:num->num->(num->num)->L) i j) (poly_var l j))
        IN ring_carrier P`
      MP_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RING_SUM]] THEN
        MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[]; ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SPEC_TAC(`ring_sub P (ring_pow P (poly_var l i) (N + 1))
                  ((R:num->(num->num)->L) i)`,`x:(num->num)->L`) THEN
      SPEC_TAC(`ring_sum P {j | j < n}
                  (\j. ring_mul P ((Gt:num->num->(num->num)->L) i j)
                                  (poly_var l j))`,`y:(num->num)->L`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_IDEAL_PROD];
      MATCH_MP_TAC(SET_RULE
       `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `JR:((num->num)->L)->bool` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_setadd (P:((num->num)->L) ring) JR
          (ideal_prod P L (JT:((num->num)->L)->bool))` THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_SETADD_SUPERSET_LEFT THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
                   RING_IDEAL_IDEAL_PROD; RING_IDEAL_IDEAL_GENERATED;
                   RING_IDEAL_SETADD];
      MATCH_MP_TAC(SET_RULE
       `!x:A s t u. x IN s /\ s SUBSET t /\ t SUBSET u ==> x IN u`) THEN
      MAP_EVERY EXISTS_TAC
       [`ideal_prod (P:((num->num)->L) ring) IX JT1`;
        `ring_setadd (P:((num->num)->L) ring) (ideal_prod P L JT)
           (ideal_generated P {poly_const l (w:L)})`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_isomorphism(r,t) (u:A->B)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
    ASM_REWRITE_TAC[ring_epimorphism; RING_MONOMORPHISM_ALT] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?p. p IN ring_carrier P /\ (ps:((num->num)->L)->A) p = x`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `IMAGE (ps:((num->num)->L)->A) (ring_carrier P) = ring_carrier r` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(num->num)->L) IN JR` MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `JT:((num->num)->L)->bool` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "JT" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "th" THEN REWRITE_TAC[o_THM] THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "JR" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?x y. x IN JT /\ y IN ideal_generated P {poly_const l (w:L)} /\
                  ring_sub P (ring_pow P (poly_var l i) (N + 1))
                    ((R:num->(num->num)->L) i) = ring_add P x y`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub P (ring_pow P (poly_var l i) (N + 1))
        ((R:num->(num->num)->L) i) IN
      ring_setadd P JT (ideal_generated P {poly_const l (w:L)})`
    MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `JT1:((num->num)->L)->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `J':((num->num)->L)->bool = JT1`)) THEN
      EXPAND_TAC "J'" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[INSERT_SUBSET; IN_INSERT; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `q:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[RING_POW];
        DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:num->(num->num)->L`
    (X_CHOOSE_THEN `Ys:num->(num->num)->L` (LABEL_TAC "FY"))) THEN
  ABBREV_TAC
   `KF = ideal_generated P {(Fs:num->(num->num)->L) i | i | i < n}` THEN
  SUBGOAL_THEN
   `(!i. i < n ==> (Fs:num->(num->num)->L) i IN ring_carrier P) /\
    ring_ideal P (KF:((num->num)->L)->bool) /\ KF SUBSET JT /\
    (!i. i < n ==> (Fs:num->(num->num)->L) i IN KF)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r /\ s) ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(SET_RULE `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `JT:((num->num)->L)->bool` THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
      USE_THEN "FY" (fun th -> MP_TAC(MP (SPEC `i:num` th)
        (ASSUME `i:num < n`))) THEN
      SIMP_TAC[];
      DISCH_TAC THEN EXPAND_TAC "KF" THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "FY" (fun th -> MP_TAC(MP (SPEC `i:num` th)
          (ASSUME `i:num < n`))) THEN
        SIMP_TAC[];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(JT:((num->num)->L)->bool) = KF` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `t:B ring`;
                   `th:((num->num)->L)->B`; `L:((num->num)->L)->bool`;
                   `KF:((num->num)->L)->bool`;
                   `poly_const l (w:L):(num->num)->L`]
      NAKAYAMA_KERNEL_TORSION_FREE_LIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `JT1:((num->num)->L)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `J':((num->num)->L)->bool = JT1`)) THEN
    EXPAND_TAC "J'" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_IDEAL_PROD] THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_GSPEC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC
       `ideal_generated (P:((num->num)->L) ring) {poly_const l (w:L)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
        MATCH_MP_TAC RING_SETADD_SUPERSET_RIGHT THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED] THEN
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_IDEAL_PROD]];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "FY" (fun th -> MP_TAC(MP (SPEC `i:num` th)
      (ASSUME `i:num < n`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_IDEAL_PROD];
      MATCH_MP_TAC(SET_RULE
       `!x:A s t u. x IN s /\ s SUBSET t /\ t SUBSET u ==> x IN u`) THEN
      MAP_EVERY EXISTS_TAC
       [`KF:((num->num)->L)->bool`;
        `ring_setadd (P:((num->num)->L) ring) KF
           (ideal_prod P L (JT:((num->num)->L)->bool))`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_SETADD_SUPERSET_LEFT THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
                   RING_IDEAL_IDEAL_PROD; RING_IDEAL_IDEAL_GENERATED;
                   RING_IDEAL_SETADD];
      MATCH_MP_TAC(SET_RULE
       `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC
       `ideal_generated (P:((num->num)->L) ring) {poly_const l (w:L)}` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SETADD_SUPERSET_RIGHT THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
                   RING_IDEAL_IDEAL_PROD; RING_IDEAL_SETADD]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`P:((num->num)->L) ring`; `t:B ring`;
                 `KF:((num->num)->L)->bool`; `th:((num->num)->L)->B`]
    QUOTIENT_RING_UNIVERSAL_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[ring_epimorphism; SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(((num->num)->L)->bool)->B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "kc"))) THEN
  SUBGOAL_THEN
   `ring_isomorphism(quotient_ring P KF,t) (k:(((num->num)->L)->bool)->B) /\
    !c. c IN ring_carrier l
        ==> k(ring_coset P KF (poly_const l c)) = (ht:L->B) c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
      ASM_REWRITE_TAC[ring_epimorphism; RING_MONOMORPHISM_ALT] THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0;
               ASSUME `ring_ideal P (KF:((num->num)->L)->bool)`] THEN
      REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `p:(num->num)->L` THEN DISCH_TAC THEN
      USE_THEN "kc" (fun th ->
        REWRITE_TAC[MP (SPEC `p:(num->num)->L` th)
                      (ASSUME `(p:(num->num)->L) IN ring_carrier P`)]) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `KF:((num->num)->L)->bool`;
                     `p:(num->num)->L`] RING_COSET_EQ_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `JT:((num->num)->L)->bool = KF`)) THEN
      EXPAND_TAC "JT" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `poly_const l (c:L) IN ring_carrier(P:((num->num)->L) ring)`
      ASSUME_TAC THENL
       [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
      USE_THEN "kc" (fun th ->
        REWRITE_TAC[MP (SPEC `poly_const l (c:L):(num->num)->L` th)
                      (ASSUME `poly_const l (c:L) IN
                               ring_carrier(P:((num->num)->L) ring)`)]) THEN
      SIMP_TAC[ASSUME `!c. c IN ring_carrier l
                           ==> (th:((num->num)->L)->B) (poly_const l c) =
                               (ht:L->B) c`;
               ASSUME `(c:L) IN ring_carrier l`]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `Fs:num->(num->num)->L`; `k:(((num->num)->L)->bool)->B`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The module forms, the level change and the ladder (A7 and LA): lengths of *)
(* torsion quotients for perfect T-adjoint pairings (G1 and G2), the module  *)
(* forms of the criterion (F1 to F4, with the Gorenstein pairing and         *)
(* Diamond's freeness criterion), and the algebraic ladder                   *)
(* ISOMORPHISM_AND_FREE_OF_LADDER; see the header.                           *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_IDEAL_GENERATOR = prove
 (`!(l:L ring) (t:T ring) ht y0.
        PID l /\ ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
               ring_mul t (ht c) x = ring_0 t
               ==> x = ring_0 t) /\
        ~(IMAGE y0 {a | a IN ring_carrier t /\
                        !b. b IN ring_kernel(t,l) y0
                            ==> ring_mul t a b = ring_0 t} = {ring_0 l})
        ==> ring_ideal t {a | a IN ring_carrier t /\
                              !b. b IN ring_kernel(t,l) y0
                                  ==> ring_mul t a b = ring_0 t} /\
            ?x0. x0 IN ring_carrier t /\
                 (!b. b IN ring_kernel(t,l) y0
                      ==> ring_mul t x0 b = ring_0 t) /\
                 ~(y0 x0 = ring_0 l) /\
                 IMAGE y0 {a | a IN ring_carrier t /\
                               !b. b IN ring_kernel(t,l) y0
                                   ==> ring_mul t a b = ring_0 t} =
                 ideal_generated l {y0 x0} /\
                 !a. a IN ring_carrier t /\
                     (!b. b IN ring_kernel(t,l) y0
                          ==> ring_mul t a b = ring_0 t)
                     ==> ?c. c IN ring_carrier l /\
                             a = ring_mul t (ht c) x0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
          ring_mul t ((ht:L->T) c) x = ring_0 t
          ==> x = ring_0 t`
   (fun tfree ->
  SUBGOAL_THEN `ring_ideal t (ring_kernel(t,l) (y0:T->L))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN `!b:T. b IN ring_kernel(t,l) (y0:T->L) ==> b IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (y0:T->L) (ring_carrier t) = ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `c:L` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:T` STRIP_ASSUME_TAC) THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC THEN EXISTS_TAC `(ht:L->T) c` THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal t {a | a IN ring_carrier t /\
                      !b. b IN ring_kernel(t,l) (y0:T->L)
                          ==> ring_mul t a b = ring_0 t}`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRY(X_GEN_TAC `z:T` THEN DISCH_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LNEG; RING_NEG_0; RING_ADD_RDISTRIB;
                 RING_ADD_LZERO; GSYM RING_MUL_ASSOC; RING_MUL_RZERO; RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `y0:T->L`]
    RING_IDEAL_CONGRUENCE_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `IMAGE (y0:T->L) {a | a IN ring_carrier t /\
                         !b. b IN ring_kernel(t,l) y0
                             ==> ring_mul t a b = ring_0 t}` o
    CONJUNCT2 o GEN_REWRITE_RULE I [PID]) THEN
  ASM_REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:L` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(e0:L) IN IMAGE (y0:T->L)
       {a | a IN ring_carrier t /\
            !b. b IN ring_kernel(t,l) y0 ==> ring_mul t a b = ring_0 t}`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term ((=) `ideal_generated (l:L ring) {e0}`)) (concl th))) THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:T` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `e0:L`)) THEN
  EXISTS_TAC `x0:T` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((y0:T->L) x0 = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(IMAGE (y0:T->L)
          {a | a IN ring_carrier t /\
               !b. b IN ring_kernel(t,l) y0 ==> ring_mul t a b = ring_0 t} =
        {ring_0 l})` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ideal_generated")) (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[IDEAL_GENERATED_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:T` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y0:T->L) a IN ideal_generated l {y0 x0}` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ideal_generated")) (lhs(concl th)))) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `a:T` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[IDEAL_GENERATED_SING; ASSUME `(y0:T->L) x0 IN ring_carrier l`;
           IN_ELIM_THM; ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  EXISTS_TAC `c:L` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ht:L->T) c IN ring_carrier t /\
    (ht:L->T) ((y0:T->L) x0) IN ring_carrier t /\
    (y0:T->L) x0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `y = ring_sub t (a:T) (ring_mul t ((ht:L->T) c) x0)` THEN
  SUBGOAL_THEN `(y:T) IN ring_carrier t` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_kernel(t,l) (y0:T->L) ==> ring_mul t y b = ring_0 t`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:T` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:T) IN ring_carrier t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL; GSYM RING_MUL_ASSOC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:T) IN ring_kernel(t,l) (y0:T->L)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 RING_MUL] THEN
    SUBGOAL_THEN `ring_mul l c ((y0:T->L) x0) = ring_mul l (y0 x0) c`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub t ((ht:L->T) ((y0:T->L) x0)) x0 IN ring_kernel(t,l) y0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `y = ring_0 t:T` MP_TAC THENL
   [MATCH_MP_TAC tfree THEN
    EXISTS_TAC `(y0:T->L) x0` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_add t (ring_mul t y (ring_sub t ((ht:L->T) ((y0:T->L) x0)) x0))
                 (ring_mul t x0 y)` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(y:T) IN ring_carrier t` THEN
      UNDISCH_TAC `(x0:T) IN ring_carrier t` THEN
      UNDISCH_TAC `(ht:L->T) ((y0:T->L) x0) IN ring_carrier t` THEN
      SPEC_TAC(`(ht:L->T) ((y0:T->L) x0)`,`h:T`) THEN
      REPEAT GEN_TAC THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]];
    EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL]]));;

let MODULE_LENGTH_QUOTIENT_TORSION_SUP = prove
 (`!(l:L ring) (t:T ring) ht y0 (G:M group) smT AnnT P Q.
        PID l /\ local_ring l /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
               ring_mul t (ht c) x = ring_0 t
               ==> x = ring_0 t) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        AnnT = {a | a IN ring_carrier t /\
                    !b. b IN ring_kernel(t,l) y0
                        ==> ring_mul t a b = ring_0 t} /\
        ~(IMAGE y0 AnnT = {ring_0 l}) /\
        P = {m | m IN group_carrier G /\
                 !a. a IN ring_kernel(t,l) y0 ==> smT a m = group_id G} /\
        Q = {m | m IN group_carrier G /\ !a. a IN AnnT ==> smT a m = group_id G}
        ==> (?b. FINITE b /\
                 module_basis l (subgroup_generated G P,\c. smT (ht c)) b) /\
            finite_length_module l
              (quotient_module (ring_module l) (IMAGE y0 AnnT)) /\
            finite_length_module l
              (quotient_module (G,\c. smT (ht c)) (group_setmul G P Q)) /\
            module_length l
              (quotient_module (G,\c. smT (ht c)) (group_setmul G P Q)) <=
            module_dimension l (subgroup_generated G P,\c. smT (ht c)) *
            module_length l (quotient_module (ring_module l) (IMAGE y0 AnnT)) /\
            (module_length l
               (quotient_module (G,\c. smT (ht c)) (group_setmul G P Q)) =
             module_dimension l (subgroup_generated G P,\c. smT (ht c)) *
             module_length l
               (quotient_module (ring_module l) (IMAGE y0 AnnT)) <=>
             P = module_ideal_product t (G,smT) AnnT (group_carrier G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
          ring_mul t ((ht:L->T) c) x = ring_0 t
          ==> x = ring_0 t`
   (fun tfree ->
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       mem (fst(dest_var(lhs(concl th)))) ["AnnT"; "P"; "Q"]
    then SYM th else th) THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ ~(ring_1 l = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PID; integral_domain]; ALL_TAC] THEN
  ABBREV_TAC `smO = \c:L. (smT:T->M->M) (ht c)` THEN
  SUBGOAL_THEN `module l (G:M group,(smO:L->M->M))` ASSUME_TAC THENL
   [EXPAND_TAC "smO" THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c m. (smO:L->M->M) c m = (smT:T->M->M) (ht c) m`
  ASSUME_TAC THENL
   [EXPAND_TAC "smO" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`]
    CONGRUENCE_IDEAL_GENERATOR) THEN
  ASM_REWRITE_TAC[tfree] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x0:T` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(x0:T) IN AnnT /\
    (!a. a IN AnnT
         ==> a IN ring_carrier t /\
             (!b. b IN ring_kernel(t,l) (y0:T->L)
                  ==> ring_mul t a b = ring_0 t) /\
             ?c. c IN ring_carrier l /\ a = ring_mul t ((ht:L->T) c) x0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "AnnT" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel(t,l) (y0:T->L) SUBSET ring_carrier t /\
    (AnnT:T->bool) SUBSET ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule t (G:M group,(smT:T->M->M)) P /\ submodule t (G,smT) Q`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBMODULE_TORSION_BY_SET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule l (G:M group,(smO:L->M->M)) P /\ submodule l (G,smO) Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "smO" THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:M->bool) SUBSET group_carrier G /\ (Q:M->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(y0:T->L) x0 IN ring_carrier l /\ (ht:L->T) (y0 x0) IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier G ==> (smT:T->M->M) x0 m IN P`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:M` THEN DISCH_TAC THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:T` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:T) IN ring_carrier t` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`))] THEN
      SUBGOAL_THEN `ring_mul t (a:T) x0 = ring_0 t` SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `ring_mul t x0 (a:T)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
        MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:M->bool) subgroup_of G /\ (Q:M->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub t x0 ((ht:L->T) ((y0:T->L) x0)) IN ring_kernel(t,l) y0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN P ==> (smT:T->M->M) x0 p = smO ((y0:T->L) x0) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(p:M) IN group_carrier G /\
      (smT:T->M->M) (ring_sub t x0 ((ht:L->T) ((y0:T->L) x0))) p =
      group_id G`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(p:M) IN P` THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(smT:T->M->M) (ring_sub t x0 ((ht:L->T) ((y0:T->L) x0))) p =
      group_id G` THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL (ASSUME
      `module (t:T ring) (G:M group,(smT:T->M->M))`)] THEN
    SUBGOAL_THEN
     `(smT:T->M->M) x0 p IN group_carrier G /\
      smT ((ht:L->T) ((y0:T->L) x0)) p IN group_carrier G`
    MP_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)];
      SIMP_TAC[GROUP_DIV_EQ_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier G
        ==> ((smT:T->M->M) x0 m = group_id G <=> m IN Q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:M` THEN DISCH_TAC THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[IN_ELIM_THM; ASSUME `(m:M) IN group_carrier G`] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `a:T` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(a:T) IN AnnT`) o SPEC `a:T` o
        check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `AnnT:T->bool`)) (concl th) &&
          can (find_term ((=) `x0:T`)) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `a:T`)) THEN
      SUBGOAL_THEN `(ht:L->T) c IN ring_carrier t` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. FINITE b /\
        module_basis l (subgroup_generated G P,(smO:L->M->M)) b`
  (X_CHOOSE_THEN `bP:M->bool` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC PID_SUBMODULE_FINITE_BASIS THEN EXISTS_TAC `s:M->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module l (subgroup_generated G P,(smO:L->M->M)) /\
    module_dimension l (subgroup_generated G P,smO) = CARD(bP:M->bool)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_length_module l
      (quotient_module (ring_module l) (IMAGE (y0:T->L) AnnT))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PID_LOCAL_QUOTIENT_RING_FINITE_LENGTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule l (subgroup_generated G P,(smO:L->M->M))
      (IMAGE (smO ((y0:T->L) x0)) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `subgroup_generated (G:M group) P`;
                   `smO:L->M->M`; `(y0:T->L) x0`] SUBMODULE_IMAGE_SMUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P subgroup_of
      subgroup_generated G P /\
    IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P normal_subgroup_of
      subgroup_generated G P`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      DISCH_TAC THEN
      SUBGOAL_THEN `abelian_group (subgroup_generated (G:M group) P)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
        ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
        ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `QP = quotient_module (subgroup_generated G P,(smO:L->M->M))
           (IMAGE (smO ((y0:T->L) x0)) P)` THEN
  SUBGOAL_THEN
   `module l (QP:(M->bool)group#(L->(M->bool)->(M->bool))) /\
    group_id(FST QP) = IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "QP" THEN REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
    REWRITE_TAC[GSYM quotient_module] THEN
    MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `subgroup_generated (G:M group) P`;
                 `smO:L->M->M`; `bP:M->bool`; `(y0:T->L) x0`]
    MODULE_LENGTH_QUOTIENT_SMUL_BASIS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier l ==> (ht:L->T) c IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism l ((G:M group,(smO:L->M->M)),(G,smO))
      ((smT:T->M->M) x0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`c:L`; `m:M`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `th = right_coset (subgroup_generated G P)
           (IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P) o (smT:T->M->M) x0` THEN
  SUBGOAL_THEN
   `module_homomorphism l ((G:M group,(smO:L->M->M)),
      QP) (th:M->M->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(subgroup_generated (G:M group) P,(smO:L->M->M))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `(G:M group,(smO:L->M->M))`;
                     `(G:M group,(smO:L->M->M))`; `P:M->bool`;
                     `(smT:T->M->M) x0`]
        MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`l:L ring`; `subgroup_generated (G:M group) P`;
                     `smO:L->M->M`; `IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P`]
        MODULE_EPIMORPHISM_RIGHT_COSET) THEN
      ASM_SIMP_TAC[MODULE_EPIMORPHISM_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,FST(QP:(M->bool)group#(L->(M->bool)->(M->bool))))
      (th:M->M->bool) =
    group_setmul G P Q`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "th" THEN REWRITE_TAC[o_THM] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `m:M` THEN
    REWRITE_TAC[IN_ELIM_THM; group_setmul] THEN
    ASM_CASES_TAC `(m:M) IN group_carrier G` THENL
     [REWRITE_TAC[ASSUME `(m:M) IN group_carrier G`];
      REWRITE_TAC[ASSUME `~((m:M) IN group_carrier G)`] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:M`
        (X_CHOOSE_THEN `y:M` STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `~((m:M) IN group_carrier G)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[]] THEN
    MP_TAC(ISPECL [`subgroup_generated (G:M group) P`;
                   `IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P`;
                   `(smT:T->M->M) x0 m`] RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `p:M` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(p:M) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`p:M`; `group_div G (m:M) p`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `group_div G (m:M) p IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
        REWRITE_TAC[GSYM(MATCH_MP (ASSUME
          `!m:M. m IN group_carrier G
                 ==> ((smT:T->M->M) x0 m = group_id G <=> m IN Q)`)
          (ASSUME `group_div G (m:M) p IN group_carrier G`))] THEN
        SIMP_TAC[MATCH_MP MODULE_SMUL_DIV (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`);
          ASSUME `(x0:T) IN ring_carrier t`;
          ASSUME `(m:M) IN group_carrier G`;
          ASSUME `(p:M) IN group_carrier G`] THEN
        REWRITE_TAC[ASSUME
         `(smT:T->M->M) x0 m = smO ((y0:T->L) x0) (p:M)`] THEN
        SIMP_TAC[ASSUME
         `!p:M. p IN P ==> (smT:T->M->M) x0 p = smO ((y0:T->L) x0) p`;
         ASSUME `(p:M) IN P`] THEN
        MATCH_MP_TAC GROUP_DIV_REFL THEN
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
          `module l (G:M group,(smO:L->M->M))`)) THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]];
      DISCH_THEN(X_CHOOSE_THEN `x:M`
        (X_CHOOSE_THEN `y:M` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `x:M` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:M) IN group_carrier G /\ (y:M) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)] THEN
      SUBGOAL_THEN `(smT:T->M->M) x0 y = group_id G` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_MUL_RID THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `G:M group`; `smO:L->M->M`;
    `FST(QP:(M->bool)group#(L->(M->bool)->(M->bool)))`;
    `SND(QP:(M->bool)group#(L->(M->bool)->(M->bool)))`;
    `th:M->M->bool`; `group_setmul (G:M group) P Q`]
    MODULE_LENGTH_QUOTIENT_LE_KERNEL) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  CONJ_TAC THENL [EXISTS_TAC `bP:M->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) =
    `module_length (l:L ring)
       (QP:(M->bool)group#(L->(M->bool)->(M->bool)))`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE ((smT:T->M->M) x0) (group_carrier G) =
    module_ideal_product t (G,smT) AnnT (group_carrier G)`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `m:M` THEN
      DISCH_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_IMAGE_SMUL] THEN
      MAP_EVERY X_GEN_TAC [`a:T`; `m:M`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(a:T) IN AnnT`) o SPEC `a:T` o
        check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `AnnT:T->bool`)) (concl th) &&
          can (find_term ((=) `x0:T`)) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `a:T`)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(smT:T->M->M) ((ht:L->T) c) m` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`)] THEN
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule l (QP:(M->bool)group#(L->(M->bool)->(M->bool)))
      (IMAGE (th:M->M->bool) (group_carrier G)) /\
    submodule l (G:M group,(smO:L->M->M)) (group_setmul G P Q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `G:M group`; `smO:L->M->M`;
        `FST(QP:(M->bool)group#(L->(M->bool)->(M->bool)))`;
        `SND(QP:(M->bool)group#(L->(M->bool)->(M->bool)))`; `th:M->M->bool`]
        SUBMODULE_GROUP_IMAGE) THEN
      REWRITE_TAC[PAIR; group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_length l (quotient_module (G:M group,(smO:L->M->M))
                       (group_setmul G P Q)) =
    module_length l (QP:(M->bool)group#(L->(M->bool)->(M->bool))) <=>
    IMAGE (th:M->M->bool) (group_carrier G) = group_carrier(FST QP)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `G:M group`; `smO:L->M->M`;
      `FST(QP:(M->bool)group#(L->(M->bool)->(M->bool)))`;
      `SND(QP:(M->bool)group#(L->(M->bool)->(M->bool)))`; `th:M->M->bool`]
      FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME
     `group_kernel (G,FST(QP:(M->bool)group#(L->(M->bool)->(M->bool))))
        (th:M->M->bool) = group_setmul G P Q`;
     group_image] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `quotient_module (G:M group,(smO:L->M->M)) (group_setmul G P Q)`;
      `(subgroup_generated (FST(QP:(M->bool)group#(L->(M->bool)->(M->bool))))
          (IMAGE (th:M->M->bool) (group_carrier G)),SND QP)`]
      MODULE_LENGTH_ISOMORPHIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `QP:(M->bool)group#(L->(M->bool)->(M->bool))`;
                   `IMAGE (th:M->M->bool) (group_carrier G)`]
      MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `a = a + b <=> b = 0`] THEN
    MP_TAC(ISPECL [`l:L ring`;
      `quotient_module (QP:(M->bool)group#(L->(M->bool)->(M->bool)))
         (IMAGE (th:M->M->bool) (group_carrier G))`]
      MODULE_LENGTH_EQ_0) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[trivial_group] THEN
    MATCH_MP_TAC QUOTIENT_MODULE_TRIVIAL THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(QP:(M->bool)group#(L->(M->bool)->(M->bool)))) =
    {right_coset (subgroup_generated G P)
       (IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P) x | x | x IN P}`
  SUBST1_TAC THENL
   [EXPAND_TAC "QP" THEN REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  EXPAND_TAC "th" THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `right_coset (subgroup_generated G P)
          (IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P) (p:M)` o
        REWRITE_RULE[EXTENSION]) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM] THEN
      MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL [EXISTS_TAC `p:M` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:M` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(p:M) IN right_coset (subgroup_generated G P)
           (IMAGE ((smO:L->M->M) ((y0:T->L) x0)) P) ((smT:T->M->M) x0 m)`
      MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          can (find_term ((=) `p:M`)) (lhs(concl th)) &&
          can (find_term ((=) `m:M`)) (rhs(concl th)))) THEN
        MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ALL_TAC] THEN
      REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:M` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `r:M` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `y:M`)) THEN
      SUBGOAL_THEN `(r:M) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `group_mul G (r:M) m` THEN CONJ_TAC THENL
       [SIMP_TAC[MATCH_MP MODULE_SMUL_MUL (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`);
          ASSUME `(x0:T) IN ring_carrier t`;
          ASSUME `(r:M) IN group_carrier G`;
          ASSUME `(m:M) IN group_carrier G`] THEN
        SIMP_TAC[ASSUME
         `!p:M. p IN P ==> (smT:T->M->M) x0 p = smO ((y0:T->L) x0) p`;
         ASSUME `(r:M) IN P`];
        ASM_SIMP_TAC[GROUP_MUL]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `z:M->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `m:M` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(smT:T->M->M) x0 m` THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:M` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(x:M) IN IMAGE ((smT:T->M->M) x0) (group_carrier G)`
      MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:M` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `m:M` THEN ASM_REWRITE_TAC[]]]));;

let TORSION_PAIRING_COORDINATE_EPIMORPHISM = prove
 (`!(l:L ring) (t:T ring) ht y0 (G:M group) smT B AnnT P Q (k:K->bool) v.
        PID l /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        (!m. m IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (B m)) /\
        (!n. n IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (\m. B m n)) /\
        (!a m n. a IN ring_carrier t /\ m IN group_carrier G /\
                 n IN group_carrier G
                 ==> B (smT a m) n = B m (smT a n)) /\
        (!m. m IN group_carrier G /\
             (!n. n IN group_carrier G ==> B m n = ring_0 l)
             ==> m = group_id G) /\
        (!g. module_homomorphism l ((G,\c. smT (ht c)),ring_module l) g
             ==> ?m. m IN group_carrier G /\
                     !n. n IN group_carrier G ==> B m n = g n) /\
        AnnT = {a | a IN ring_carrier t /\
                    !b. b IN ring_kernel(t,l) y0
                        ==> ring_mul t a b = ring_0 t} /\
        ~(IMAGE y0 AnnT = {ring_0 l}) /\
        P = {m | m IN group_carrier G /\
                 !a. a IN ring_kernel(t,l) y0 ==> smT a m = group_id G} /\
        Q = {m | m IN group_carrier G /\
                 !a. a IN AnnT ==> smT a m = group_id G} /\
        FINITE k /\ (!i. i IN k ==> v i IN P) /\
        (!i j. i IN k /\ j IN k /\ v i = v j ==> i = j) /\
        module_basis l (subgroup_generated G P,\c. smT (ht c)) (IMAGE v k)
        ==> module_epimorphism l ((G,\c. smT (ht c)),free_module l k)
              (\m. RESTRICTION k (\i. B m (v i))) /\
            group_kernel (G,FST(free_module l k))
              (\m. RESTRICTION k (\i. B m (v i))) = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!m. m IN group_carrier G /\
        (!n. n IN group_carrier G ==> (B:M->M->L) m n = ring_0 l)
        ==> m = group_id G`
   (fun nondeg ->
  UNDISCH_THEN
   `!i j. i IN k /\ j IN k /\ (v:K->M) i = v j ==> i = j`
   (fun vinj ->
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       mem (fst(dest_var(lhs(concl th)))) ["AnnT"; "P"; "Q"]
    then SYM th else th) THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ ~(ring_1 l = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PID; integral_domain]; ALL_TAC] THEN
  ABBREV_TAC `smO = \c:L. (smT:T->M->M) (ht c)` THEN
  SUBGOAL_THEN `module l (G:M group,(smO:L->M->M))` ASSUME_TAC THENL
   [EXPAND_TAC "smO" THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier l ==> (ht:L->T) c IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m n. m IN group_carrier G /\ n IN group_carrier G
           ==> (B:M->M->L) m n IN ring_carrier l) /\
    (!m m' n. m IN group_carrier G /\ m' IN group_carrier G /\
              n IN group_carrier G
              ==> B (group_mul G m m') n = ring_add l (B m n) (B m' n)) /\
    (!c m n. c IN ring_carrier l /\ m IN group_carrier G /\
             n IN group_carrier G
             ==> B ((smO:L->M->M) c m) n = ring_mul l c (B m n)) /\
    (!c m n. c IN ring_carrier l /\ m IN group_carrier G /\
             n IN group_carrier G
             ==> B m (smO c n) = ring_mul l c (B m n))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; ring_module;
      GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `smO:L->M->M`; `s:M->bool`]
    MODULE_BASIS_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_kernel(t,l) (y0:T->L) SUBSET ring_carrier t /\
    (AnnT:T->bool) SUBSET ring_carrier t /\
    (!a b. a IN AnnT /\ b IN ring_kernel(t,l) y0
           ==> ring_mul t a b = ring_0 t)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "AnnT" THEN
    REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule t (G:M group,(smT:T->M->M)) P /\ submodule t (G,smT) Q /\
    submodule l (G,(smO:L->M->M)) P /\ submodule l (G,smO) Q`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\ d`)
    THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN CONJ_TAC THEN
      MATCH_MP_TAC SUBMODULE_TORSION_BY_SET THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN EXPAND_TAC "smO" THEN CONJ_TAC THEN
      MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN
      EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:M->bool) SUBSET group_carrier G /\ (Q:M->bool) SUBSET group_carrier G /\
    P subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a p. a IN ring_carrier t /\ p IN P
          ==> (smT:T->M->M) a p = smO ((y0:T->L) a) p`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:T`; `p:M`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y0:T->L) a IN ring_carrier l /\ (ht:L->T) (y0 a) IN ring_carrier t`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(p:M) IN group_carrier G /\
      (smT:T->M->M) (ring_sub t a ((ht:L->T) ((y0:T->L) a))) p = group_id G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(p:M) IN P` THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                     (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                   RING_SUB_REFL];
      ALL_TAC] THEN
    EXPAND_TAC "smO" THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(smT:T->M->M) (ring_sub t a ((ht:L->T) ((y0:T->L) a))) p =
      group_id G` THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL (ASSUME
      `module (t:T ring) (G:M group,(smT:T->M->M))`)] THEN
    SUBGOAL_THEN
     `(smT:T->M->M) a p IN group_carrier G /\
      smT ((ht:L->T) ((y0:T->L) a)) p IN group_carrier G`
    MP_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)];
      SIMP_TAC[GROUP_DIV_EQ_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a m. a IN AnnT /\ m IN group_carrier G ==> (smT:T->M->M) a m IN P`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:T`; `m:M`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:T) IN ring_carrier t` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `b:T` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(b:T) IN ring_carrier t` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`))] THEN
      SUBGOAL_THEN `ring_mul t (b:T) a = ring_0 t` SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `ring_mul t a (b:T)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
        MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN group_carrier G /\
          (smO:L->M->M) c x IN P
          ==> x IN P`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:T` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:T) IN ring_carrier t` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:M group,(smO:L->M->M))`; `c:L`;
                   `(smT:T->M->M) b x`; `group_id G:M`]
      MODULE_TORSION_FREE_SMUL_CANCEL) THEN
    ASM_REWRITE_TAC[FST; SND; GROUP_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "smO" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(ht:L->T) c IN ring_carrier t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID (ASSUME
      `module (t:T ring) (G:M group,(smT:T->M->M))`)] THEN
    TRANS_TAC EQ_TRANS `(smT:T->M->M) b (smT ((ht:L->T) c) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM (ASSUME
        `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `(smO:L->M->M) c x IN P` THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "smO" THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `smO:L->M->M`; `s:M->bool`;
                 `P:M->bool`] PID_SATURATED_SUBMODULE_RETRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:M->M` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?e0:T. e0 IN AnnT /\ ~((y0:T->L) e0 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(IMAGE (y0:T->L) AnnT = {ring_0 l})` THEN
    SUBGOAL_THEN `ring_0 t:T IN AnnT /\ (y0:T->L) (ring_0 t) = ring_0 l`
    MP_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "AnnT" THEN REWRITE_TAC[IN_ELIM_THM; RING_0] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN ASM SET_TAC[];
        ASM_MESON_TAC[RING_HOMOMORPHISM_0]];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN k ==> (v:K->M) i IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier G
        ==> RESTRICTION k (\i. (B:M->M->L) m ((v:K->M) i)) IN
            group_carrier(FST(free_module l (k:K->bool)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism l ((G:M group,(smO:L->M->M)),free_module l (k:K->bool))
      (\m. RESTRICTION k (\i. (B:M->M->L) m ((v:K->M) i)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; GROUP_HOMOMORPHISM;
                SUBSET; FORALL_IN_IMAGE; FREE_MODULE_OPERATIONS] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. n IN group_carrier G ==> (B:M->M->L) (group_id G) n = ring_0 l) /\
    (!m. m IN group_carrier G ==> (B:M->M->L) m (group_id G) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; ring_module;
      group_homomorphism; RING_ADDITIVE_GROUP]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,FST(free_module l (k:K->bool)))
      (\m. RESTRICTION k (\i. (B:M->M->L) m ((v:K->M) i))) = Q`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; FREE_MODULE_OPERATIONS;
                RESTRICTION_EXTENSION] THEN
    EXPAND_TAC "Q" THEN GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `m:M` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(m:M) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `!p. p IN P ==> (B:M->M->L) m p = ring_0 l` ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`l:L ring`; `subgroup_generated (G:M group) P`; `smO:L->M->M`;
          `ring_additive_group (l:L ring)`; `ring_mul (l:L ring)`;
          `(B:M->M->L) m`; `\x:M. ring_0 (l:L ring)`; `IMAGE (v:K->M) k`]
          MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
        REWRITE_TAC[GSYM ring_module] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_RING_MODULE] THEN
          CONJ_TAC THENL
           [MP_TAC(ISPECL [`l:L ring`; `(G:M group,(smO:L->M->M))`;
                           `ring_module (l:L ring)`; `P:M->bool`;
                           `(B:M->M->L) m`]
              MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
            ASM_SIMP_TAC[FST; SND];
            ALL_TAC] THEN
          CONJ_TAC THENL
           [MP_TAC(ISPECL [`l:L ring`;
                           `(subgroup_generated (G:M group) P,(smO:L->M->M))`;
                           `ring_module (l:L ring)`]
              MODULE_HOMOMORPHISM_ZERO) THEN
            REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                        RING_ADDITIVE_GROUP];
            REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        MP_TAC(ASSUME
         `module_basis l (subgroup_generated G P,(smO:L->M->M))
            (IMAGE (v:K->M) k)`) THEN
        REWRITE_TAC[module_basis] THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ALL_TAC] THEN
      X_GEN_TAC `a:T` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:T) IN ring_carrier t` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC nondeg THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
          `module (t:T ring) (G:M group,(smT:T->M->M))`)) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `n:M` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
      DISCH_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y0:T->L) e0 IN ring_carrier l /\ (e0:T) IN ring_carrier t`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:L ring`; `(y0:T->L) e0`;
                     `(B:M->M->L) m ((v:K->M) i)`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       `(B:M->M->L) m ((smO:L->M->M) ((y0:T->L) e0) ((v:K->M) i))` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(B:M->M->L) ((smT:T->M->M) e0 m) ((v:K->M) i)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
        SUBGOAL_THEN `(smT:T->M->M) e0 m = group_id G` SUBST1_TAC THENL
         [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN k ==> (@j. j IN k /\ (v:K->M) j = v i) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[vinj];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:K->L` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `EXTENSIONAL k (z:K->L) /\ (!i. i IN k ==> z i IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:K->L) IN group_carrier(FST(free_module l k))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `subgroup_generated (G:M group) P`; `smO:L->M->M`;
    `ring_additive_group (l:L ring)`; `ring_mul (l:L ring)`;
    `IMAGE (v:K->M) k`; `\y:M. (z:K->L) (@i. i IN k /\ (v:K->M) i = y)`]
    MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
  REWRITE_TAC[GSYM ring_module] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_RING_MODULE; FINITE_IMAGE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:M->L` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `module_homomorphism l ((G:M group,(smO:L->M->M)),ring_module l)
      ((f:M->L) o (rho:M->M))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(subgroup_generated (G:M group) P,(smO:L->M->M))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:M group,(smO:L->M->M))`;
                   `(G:M group,(smO:L->M->M))`; `P:M->bool`; `rho:M->M`]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
   `module_homomorphism l ((G:M group,(smO:L->M->M)),ring_module l)
      ((f:M->L) o (rho:M->M))`) o SPEC `(f:M->L) o (rho:M->M)` o
    check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "module_homomorphism")) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:M` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:M` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM] THEN
  SUBGOAL_THEN `(rho:M->M) ((v:K->M) i) = v i` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:K->M) i IN IMAGE v k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[]])));;

let TORSION_SMUL_POINT = prove
 (`!(l:L ring) (t:T ring) ht y0 (G:M group) smT a p.
        ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\ module t (G,smT) /\
        a IN ring_carrier t /\ p IN group_carrier G /\
        (!b. b IN ring_kernel(t,l) y0 ==> smT b p = group_id G)
        ==> smT a p = smT (ht(y0 a)) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(y0:T->L) a IN ring_carrier l /\ (ht:L->T) (y0 a) IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(smT:T->M->M) (ring_sub t a ((ht:L->T) ((y0:T->L) a))) p = group_id G`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 RING_SUB_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL (ASSUME
    `module (t:T ring) (G:M group,(smT:T->M->M))`)] THEN
  SUBGOAL_THEN
   `(smT:T->M->M) a p IN group_carrier G /\
    smT ((ht:L->T) ((y0:T->L) a)) p IN group_carrier G`
  MP_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME
      `module (t:T ring) (G:M group,(smT:T->M->M))`)];
    SIMP_TAC[GROUP_DIV_EQ_ID]]);;

let MODULE_LENGTH_QUOTIENT_TORSION_SUP_LEVEL_CHANGE = prove
 (`!(l:L ring) (t:T ring) ht y0 (G:M group) smT B AnnT P Q
    (t':U ring) ht' y0' (G':N group) smT' B' AnnT' P' Q'
    (i:M->N) (j:N->M) dl.
        PID l /\ local_ring l /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
               ring_mul t (ht c) x = ring_0 t
               ==> x = ring_0 t) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        (!m. m IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (B m)) /\
        (!n. n IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (\m. B m n)) /\
        (!a m n. a IN ring_carrier t /\ m IN group_carrier G /\
                 n IN group_carrier G
                 ==> B (smT a m) n = B m (smT a n)) /\
        (!m. m IN group_carrier G /\
             (!n. n IN group_carrier G ==> B m n = ring_0 l)
             ==> m = group_id G) /\
        (!g. module_homomorphism l ((G,\c. smT (ht c)),ring_module l) g
             ==> ?m. m IN group_carrier G /\
                     !n. n IN group_carrier G ==> B m n = g n) /\
        AnnT = {a | a IN ring_carrier t /\
                    !b. b IN ring_kernel(t,l) y0
                        ==> ring_mul t a b = ring_0 t} /\
        ~(IMAGE y0 AnnT = {ring_0 l}) /\
        P = {m | m IN group_carrier G /\
                 !a. a IN ring_kernel(t,l) y0 ==> smT a m = group_id G} /\
        Q = {m | m IN group_carrier G /\
                 !a. a IN AnnT ==> smT a m = group_id G} /\
        ring_homomorphism(l,t') ht' /\ ring_homomorphism(t',l) y0' /\
        (!c. c IN ring_carrier l ==> y0'(ht' c) = c) /\
        module t' (G',smT') /\
        (?s. FINITE s /\ module_basis l (G',\c. smT' (ht' c)) s) /\
        (!m. m IN group_carrier G'
             ==> module_homomorphism l ((G',\c. smT' (ht' c)),ring_module l)
                   (B' m)) /\
        (!n. n IN group_carrier G'
             ==> module_homomorphism l ((G',\c. smT' (ht' c)),ring_module l)
                   (\m. B' m n)) /\
        (!a m n. a IN ring_carrier t' /\ m IN group_carrier G' /\
                 n IN group_carrier G'
                 ==> B' (smT' a m) n = B' m (smT' a n)) /\
        (!m. m IN group_carrier G' /\
             (!n. n IN group_carrier G' ==> B' m n = ring_0 l)
             ==> m = group_id G') /\
        (!g. module_homomorphism l ((G',\c. smT' (ht' c)),ring_module l) g
             ==> ?m. m IN group_carrier G' /\
                     !n. n IN group_carrier G' ==> B' m n = g n) /\
        AnnT' = {a | a IN ring_carrier t' /\
                     !b. b IN ring_kernel(t',l) y0'
                         ==> ring_mul t' a b = ring_0 t'} /\
        ~(IMAGE y0' AnnT' = {ring_0 l}) /\
        P' = {m | m IN group_carrier G' /\
                  !a. a IN ring_kernel(t',l) y0' ==> smT' a m = group_id G'} /\
        Q' = {m | m IN group_carrier G' /\
                  !a. a IN AnnT' ==> smT' a m = group_id G'} /\
        module_homomorphism l ((G,\c. smT (ht c)),(G',\c. smT' (ht' c))) i /\
        module_homomorphism l ((G',\c. smT' (ht' c)),(G,\c. smT (ht c))) j /\
        (!m' m. m' IN group_carrier G' /\ m IN group_carrier G
                ==> B (j m') m = B' m' (i m)) /\
        dl IN ring_carrier t /\
        (!m. m IN group_carrier G ==> j (i m) = smT dl m) /\
        ~(y0 dl = ring_0 l) /\
        IMAGE i P = P'
        ==> module_dimension l (subgroup_generated G' P',\c. smT' (ht' c)) =
            module_dimension l (subgroup_generated G P,\c. smT (ht c)) /\
            finite_length_module l
              (quotient_module (G',\c. smT' (ht' c)) (group_setmul G' P' Q')) /\
            module_length l
              (quotient_module (G',\c. smT' (ht' c)) (group_setmul G' P' Q')) =
            module_length l
              (quotient_module (G,\c. smT (ht c)) (group_setmul G P Q)) +
            module_dimension l (subgroup_generated G P,\c. smT (ht c)) *
            module_length l
              (quotient_module (ring_module l) (ideal_generated l {y0 dl}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       mem (fst(dest_var(lhs(concl th))))
           ["AnnT"; "P"; "Q"; "AnnT'"; "P'"; "Q'"]
    then SYM th else th) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`; `G:M group`;
                 `smT:T->M->M`; `AnnT:T->bool`; `P:M->bool`; `Q:M->bool`]
    MODULE_LENGTH_QUOTIENT_TORSION_SUP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `bP:M->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ ~(ring_1 l = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PID; integral_domain]; ALL_TAC] THEN
  ABBREV_TAC `smO = \c:L. (smT:T->M->M) (ht c)` THEN
  ABBREV_TAC `smO' = \c:L. (smT':U->N->N) (ht' c)` THEN
  SUBGOAL_THEN
   `module l (G:M group,(smO:L->M->M)) /\ module l (G':N group,(smO':L->N->N))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["smO"; "smO'"] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS THENL
     [EXISTS_TAC `t:T ring`; EXISTS_TAC `t':U ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `smO:L->M->M`; `s:M->bool`]
    MODULE_BASIS_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(P:M->bool) SUBSET group_carrier G /\
    (P':N->bool) SUBSET group_carrier G' /\
    (P:M->bool) subgroup_of G /\ (bP:M->bool) SUBSET P /\
    submodule l (G:M group,(smO:L->M->M)) P /\
    submodule l (G':N group,(smO':L->N->N)) P'`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `submodule l (G:M group,(smO:L->M->M)) P /\
      submodule l (G':N group,(smO':L->N->N)) P'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "smO" THEN EXPAND_TAC "P" THEN
        MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN
        EXISTS_TAC `t:T ring` THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC SUBMODULE_TORSION_BY_SET THEN
        ASM_REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
        EXPAND_TAC "smO'" THEN
        SUBST1_TAC(SYM(ASSUME
         `{m | m IN group_carrier G' /\
               !a. a IN ring_kernel(t':U ring,l:L ring) y0'
                   ==> (smT':U->N->N) a m = group_id G'} =
          (P':N->bool)`)) THEN
        MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN
        EXISTS_TAC `t':U ring` THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC SUBMODULE_TORSION_BY_SET THEN
        ASM_REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:M->bool) subgroup_of G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET];
      ASM_SMT_TAC[SUBMODULE_IMP_SUBSET];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET o check (fun th ->
        can (find_term ((=) `bP:M->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN P ==> (smT:T->M->M) dl x = smO ((y0:T->L) dl) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:M` THEN DISCH_TAC THEN EXPAND_TAC "smO" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC TORSION_SMUL_POINT THEN
    MAP_EVERY EXISTS_TAC [`l:L ring`; `t:T ring`; `G:M group`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:M) IN P` THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN P /\ y IN P /\ (i:M->N) x = i y ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:M group,(smO:L->M->M))`; `(y0:T->L) dl`;
                   `x:M`; `y:M`] MODULE_TORSION_FREE_SMUL_CANCEL) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM SET_TAC[]; ASM SET_TAC[];
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(x:M) IN P`))]) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(y:M) IN P`))]) THEN
      SUBGOAL_THEN `(x:M) IN group_carrier G /\ (y:M) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term ((=) `j:N->M`)) (concl th) &&
           can (find_term ((=) `dl:T`)) (concl th)
        then REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(x:M) IN group_carrier G`));
                         GSYM(MATCH_MP th (ASSUME `(y:M) IN group_carrier G`))]
        else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`; `G:M group`;
                 `smT:T->M->M`; `B:M->M->L`; `AnnT:T->bool`; `P:M->bool`;
                 `Q:M->bool`; `bP:M->bool`; `\y:M. y`]
    TORSION_PAIRING_COORDINATE_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[IMAGE_ID] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `s:M->bool` THEN ASM_REWRITE_TAC[];
      ASM SET_TAC[];
      MESON_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_basis l (subgroup_generated G' P',(smO':L->N->N))
      (IMAGE (i:M->N) bP)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`subgroup_generated (G:M group) P`; `smO:L->M->M`] THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
    REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c /\ d ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`;
                     `(subgroup_generated (G:M group) P,(smO:L->M->M))`;
                     `(G':N group,(smO':L->N->N))`; `P':N->bool`; `i:M->N`]
        MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL] THEN
      MP_TAC(ISPECL [`l:L ring`; `(G:M group,(smO:L->M->M))`;
                     `(G':N group,(smO':L->N->N))`; `P:M->bool`; `i:M->N`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND];
      DISCH_THEN(ACCEPT_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM);
      SUBGOAL_THEN `(P':N->bool) subgroup_of G'` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t':U ring`; `ht':L->U`; `y0':U->L`;
                 `G':N group`; `smT':U->N->N`; `B':N->N->L`; `AnnT':U->bool`;
                 `P':N->bool`; `Q':N->bool`; `bP:M->bool`; `i:M->N`]
    TORSION_PAIRING_COORDINATE_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `s':N->bool` THEN ASM_REWRITE_TAC[];
      ASM SET_TAC[];
      ASM_SMT_TAC[SUBSET]];
    STRIP_TAC] THEN
  ABBREV_TAC `Psi = \m:M. RESTRICTION bP (\y. (B:M->M->L) m y)` THEN
  ABBREV_TAC
   `Psi' = \m:N. RESTRICTION bP (\y. (B':N->N->L) m ((i:M->N) y))` THEN
  SUBGOAL_THEN
   `module l (FST(free_module (l:L ring) (bP:M->bool)),
              SND(free_module (l:L ring) (bP:M->bool))) /\
    submodule l (FST(free_module (l:L ring) (bP:M->bool)),
                 SND(free_module (l:L ring) (bP:M->bool)))
      (IMAGE (Psi:M->M->L) P) /\
    isomorphic_module l
     (quotient_module (G:M group,(smO:L->M->M)) (group_setmul G P Q),
      quotient_module (FST(free_module (l:L ring) (bP:M->bool)),
                       SND(free_module (l:L ring) (bP:M->bool)))
        (IMAGE Psi P)) /\
    isomorphic_module l
     (quotient_module (G':N group,(smO':L->N->N)) (group_setmul G' P' Q'),
      quotient_module (FST(free_module (l:L ring) (bP:M->bool)),
                       SND(free_module (l:L ring) (bP:M->bool)))
        (IMAGE (Psi':N->M->L) P'))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c /\ d) ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL [REWRITE_TAC[PAIR; MODULE_FREE_MODULE]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G:M group,(smO:L->M->M))` THEN
      ASM_REWRITE_TAC[PAIR] THEN
      UNDISCH_TAC
       `module_epimorphism l ((G:M group,(smO:L->M->M)),
          free_module l (bP:M->bool)) (Psi:M->M->L)` THEN
      SIMP_TAC[MODULE_EPIMORPHISM_GEN];
      MP_TAC(ISPECL [`l:L ring`; `G:M group`; `smO:L->M->M`;
                     `FST(free_module (l:L ring) (bP:M->bool))`;
                     `SND(free_module (l:L ring) (bP:M->bool))`;
                     `Psi:M->M->L`; `P:M->bool`]
        ISOMORPHIC_QUOTIENT_MODULE_EPIMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`l:L ring`; `G':N group`; `smO':L->N->N`;
                     `FST(free_module (l:L ring) (bP:M->bool))`;
                     `SND(free_module (l:L ring) (bP:M->bool))`;
                     `Psi':N->M->L`; `P':N->bool`]
        ISOMORPHIC_QUOTIENT_MODULE_EPIMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c m n. c IN ring_carrier l /\ m IN group_carrier G /\
            n IN group_carrier G
            ==> (B:M->M->L) ((smO:L->M->M) c m) n = ring_mul l c (B m n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(MP (SPEC `n:M` (ASSUME
     `!n:M. n IN group_carrier G
            ==> module_homomorphism l ((G:M group,(smO:L->M->M)),ring_module l)
                  (\m. (B:M->M->L) m n)`))
     (ASSUME `(n:M) IN group_carrier G`)) THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:L`; `m:M`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (Psi':N->M->L) P' =
    IMAGE (SND(free_module (l:L ring) (bP:M->bool)) ((y0:T->L) dl))
          (IMAGE (Psi:M->M->L) P)`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `IMAGE (i:M->N) P = P'`)) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN
    MATCH_MP_TAC(MESON[]
     `(!x:M. x IN P ==> (f:M->M->L) x = g x)
      ==> !z. (?x. z = f x /\ x IN P) <=> (?x. z = g x /\ x IN P)`) THEN
    X_GEN_TAC `x:M` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["Psi"; "Psi'"] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:M` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:M) IN group_carrier G /\ (y:M) IN group_carrier G /\
                  (i:M->N) x IN group_carrier G'`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `j:N->M`)) (concl th) &&
         can (find_term ((=) `B':N->N->L`)) (concl th)
      then REWRITE_TAC[GSYM(MATCH_MP th (CONJ
             (ASSUME `(i:M->N) x IN group_carrier G'`)
             (ASSUME `(y:M) IN group_carrier G`)))]
      else NO_TAC) THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y0:T->L) dl IN ring_carrier l /\
    module_dimension l (subgroup_generated G P,(smO:L->M->M)) =
    CARD(bP:M->bool) /\
    module_dimension l (subgroup_generated G' P',(smO':L->N->N)) =
    CARD(bP:M->bool)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN
      ASM_SIMP_TAC[MODULE_SUBMODULE];
      TRANS_TAC EQ_TRANS `CARD(IMAGE (i:M->N) bP)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN
        ASM_SIMP_TAC[MODULE_SUBMODULE; FINITE_IMAGE];
        MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[SUBSET]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `submodule l (G:M group,(smO:L->M->M)) (group_setmul G P Q) /\
    submodule l (G':N group,(smO':L->N->N)) (group_setmul G' P' Q') /\
    submodule l (FST(free_module (l:L ring) (bP:M->bool)),
                 SND(free_module (l:L ring) (bP:M->bool)))
      (IMAGE (Psi':N->M->L) P')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `group_kernel (G,FST(free_module (l:L ring) (bP:M->bool)))
         (Psi:M->M->L) = Q` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN
      EXISTS_TAC `SND(free_module (l:L ring) (bP:M->bool))` THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `module_epimorphism l ((G:M group,(smO:L->M->M)),
          free_module l (bP:M->bool)) (Psi:M->M->L)` THEN
      SIMP_TAC[MODULE_EPIMORPHISM_GEN];
      MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `group_kernel (G',FST(free_module (l:L ring) (bP:M->bool)))
         (Psi':N->M->L) = Q'` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN
      EXISTS_TAC `SND(free_module (l:L ring) (bP:M->bool))` THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `module_epimorphism l ((G':N group,(smO':L->N->N)),
          free_module l (bP:M->bool)) (Psi':N->M->L)` THEN
      SIMP_TAC[MODULE_EPIMORPHISM_GEN];
      MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G':N group,(smO':L->N->N))` THEN
      ASM_REWRITE_TAC[PAIR] THEN
      UNDISCH_TAC
       `module_epimorphism l ((G':N group,(smO':L->N->N)),
          free_module l (bP:M->bool)) (Psi':N->M->L)` THEN
      SIMP_TAC[MODULE_EPIMORPHISM_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_length_module l
      (quotient_module (FST(free_module (l:L ring) (bP:M->bool)),
                        SND(free_module (l:L ring) (bP:M->bool)))
         (IMAGE (Psi:M->M->L) P)) /\
    module_length l
      (quotient_module (FST(free_module (l:L ring) (bP:M->bool)),
                        SND(free_module (l:L ring) (bP:M->bool)))
         (IMAGE (Psi:M->M->L) P)) =
    module_length l
      (quotient_module (G:M group,(smO:L->M->M)) (group_setmul G P Q))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`;
                   `quotient_module (G:M group,(smO:L->M->M))
                      (group_setmul G P Q)`;
                   `quotient_module (FST(free_module (l:L ring) (bP:M->bool)),
                                     SND(free_module (l:L ring) (bP:M->bool)))
                       (IMAGE (Psi:M->M->L) P)`]
      MODULE_LENGTH_ISOMORPHIC) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ASSUME
     `finite_length_module l
        (quotient_module (G:M group,(smO:L->M->M)) (group_setmul G P Q))`) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`;
                 `quotient_module (G':N group,(smO':L->N->N))
                    (group_setmul G' P' Q')`;
                 `quotient_module (FST(free_module (l:L ring) (bP:M->bool)),
                                   SND(free_module (l:L ring) (bP:M->bool)))
                     (IMAGE (Psi':N->M->L) P')`]
    MODULE_LENGTH_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `FST(free_module (l:L ring) (bP:M->bool))`;
                 `SND(free_module (l:L ring) (bP:M->bool))`;
                 `IMAGE (free_module_basis (l:L ring) (bP:M->bool)) bP`;
                 `IMAGE (Psi:M->M->L) P`; `(y0:T->L) dl`]
    MODULE_LENGTH_QUOTIENT_SMUL_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (free_module_basis (l:L ring) (bP:M->bool)) bP) = CARD bP`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `bP:M->bool`] CARD_IMAGE_FREE_MODULE_BASIS) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  SUBST1_TAC(SYM(ASSUME
   `IMAGE (Psi':N->M->L) P' =
    IMAGE (SND(free_module (l:L ring) (bP:M->bool)) ((y0:T->L) dl))
          (IMAGE (Psi:M->M->L) P)`)) THEN
  MP_TAC(ASSUME
   `module_length l
      (quotient_module (FST(free_module (l:L ring) (bP:M->bool)),
                        SND(free_module (l:L ring) (bP:M->bool)))
         (IMAGE (Psi:M->M->L) P)) =
    module_length l
      (quotient_module (G:M group,(smO:L->M->M)) (group_setmul G P Q))`) THEN
  SMT_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* GORENSTEIN_PAIRING_OF_PRESENTATION (a complete intersection T =           *)
(* l[[X_0..X_(n-1)]]/(f_0..f_(n-1)), finite free over a local PID l that is  *)
(* not a field, has a perfect T-balanced l-bilinear pairing), and            *)
(* FREE_OF_TORSION_EQ_ANNIHILATOR_SMUL (Diamond's freeness criterion: with   *)
(* such a pairing on T, eta nonzero, and a perfect T-adjoint pairing on M    *)
(* finite free over l, rank M = rank M[ker y0] * rank T and M[ker y0] =      *)
(* Ann.M give M free over T).                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pairing (with the input from POWSER_DVR_QUOTIENT_DET_SOCLE). The case *)
(* of a trivial t is the zero pairing. Otherwise let w be a uniformizer, P = *)
(* l[[X]], theta = k o coset : P -> t. The constant terms of the f_i lie in  *)
(* (w) (else some f_i is a unit and theta(f_i) = 0 is a unit of t), so (w,f) *)
(* = (w,f') with f'_i = sum_j g_ij X_j (POWSER_RING_IDEAL_GENERATED_VARS),   *)
(* and J = (w,f') is the preimage of w t under theta, so P/J and t/wt are    *)
(* isomorphic and Artinian (t is a finite l-algebra). By the socle lemma,    *)
(* delta = theta(det g) is not in w t and lies in every ideal x t + w t with *)
(* x not in w t. Some coordinate of delta is a unit; lam is the coordinate   *)
(* functional there and C(x,y) = lam(x y). Then every x outside w t has some *)
(* y with lam(x y) a unit, so the Gram determinant of lam is a unit and the  *)
(* pairing is perfect.                                                       *)
(* ------------------------------------------------------------------------- *)

let GORENSTEIN_PAIRING_OF_PRESENTATION = prove
 (`!(l:L ring) (t:T ring) ht n (f:num->(num->num)->L) k.
        PID l /\ local_ring l /\ ~field l /\
        ring_homomorphism(l,t) ht /\
        (?s. FINITE s /\ module_basis l (algebra_module (l,t) ht) s) /\
        (!i. i < n ==> f i IN ring_carrier(powser_ring l {i:num | i < n})) /\
        ring_isomorphism
          (quotient_ring (powser_ring l {i:num | i < n})
             (ideal_generated (powser_ring l {i:num | i < n})
                {f i | i | i < n}),t) k /\
        (!c. c IN ring_carrier l
             ==> k(ring_coset (powser_ring l {i:num | i < n})
                     (ideal_generated (powser_ring l {i:num | i < n})
                        {f i | i | i < n})
                     (poly_const l c)) = ht c)
        ==> ?C. (!x. x IN ring_carrier t
                     ==> module_homomorphism l
                           (algebra_module (l,t) ht,ring_module l) (C x)) /\
                (!y. y IN ring_carrier t
                     ==> module_homomorphism l
                           (algebra_module (l,t) ht,ring_module l)
                           (\x. C x y)) /\
                (!a x y. a IN ring_carrier t /\ x IN ring_carrier t /\
                         y IN ring_carrier t
                         ==> C (ring_mul t a x) y = C x (ring_mul t a y)) /\
                (!x. x IN ring_carrier t /\
                     (!y. y IN ring_carrier t ==> C x y = ring_0 l)
                     ==> x = ring_0 t) /\
                (!g. module_homomorphism l
                       (algebra_module (l,t) ht,ring_module l) g
                     ==> ?x. x IN ring_carrier t /\
                             !y. y IN ring_carrier t ==> C x y = g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = powser_ring (l:L ring) {i:num | i < n}` THEN
  ABBREV_TAC
   `jf = ideal_generated (P:((num->num)->L) ring)
           {(f:num->(num->num)->L) i | i | i < n}` THEN
  SUBGOAL_THEN
   `module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l)
      (\x:T. ring_0 l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module; ring_module; module_homomorphism;
                group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[RING_0; RING_NEG_0; RING_ADD_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `trivial_ring(t:T ring)` THENL
   [EXISTS_TAC `\x:T y:T. ring_0 (l:L ring)` THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[trivial_ring]) THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    SIMP_TAC[FORALL_UNWIND_THM2; UNWIND_THM2] THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:T->L` THEN
    REWRITE_TAC[algebra_module; ring_module; module_homomorphism;
                group_homomorphism; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:L. w IN ring_carrier l /\ maximal_ideal l (ideal_generated l {w})`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `mm:L->bool` (ASSUME_TAC o CONJUNCT1) o
      REWRITE_RULE[local_ring; EXISTS_UNIQUE]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `mm:L->bool` o CONJUNCT2 o REWRITE_RULE[PID]) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; principal_ideal] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:L` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `m = ideal_generated (l:L ring) {w}` THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:L. c IN ring_carrier l ==> ring_mul l w c IN m`
  (LABEL_TAC "WM") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "m" THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:L. c IN m ==> ?e. e IN ring_carrier l /\ c = ring_mul l w e`
  (LABEL_TAC "MW") THENL
   [EXPAND_TAC "m" THEN
    SIMP_TAC[IDEAL_GENERATED_SING; ASSUME `(w:L) IN ring_carrier l`] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(num->num)->L. p IN ring_carrier P ==> !mo. p mo IN ring_carrier l`
  (LABEL_TAC "PC") THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:T->bool) SUBSET ring_carrier t` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s` THEN
    REWRITE_TAC[algebra_module; module_basis] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    is_binary "SUBSET" (concl th))) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier t
        ==> ?c. (!b. b IN s ==> c b IN ring_carrier l) /\
                x = ring_sum t s (\b. ring_mul t ((ht:L->T) (c b)) b)`
  (LABEL_TAC "CO") THENL
   [X_GEN_TAC `x:T` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `algebra_module (l,t) (ht:L->T)`; `s:T->bool`;
                   `x:T`] MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. (!b. b IN s ==> c b IN ring_carrier l /\ d b IN ring_carrier l) /\
          ring_sum t s (\b. ring_mul t ((ht:L->T) (c b)) b) =
          ring_sum t s (\b. ring_mul t (ht (d b)) b)
          ==> !b. b IN s ==> c b = d b`
  (LABEL_TAC "UN") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `algebra_module (l,t) (ht:L->T)`; `s:T->bool`;
                   `c:T->L`; `d:T->L`] MODULE_BASIS_COORDINATES_UNIQUE) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal P (jf:((num->num)->L)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "jf" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RING_ISOMORPHISM] o check
   (fun th -> is_comb(concl th) &&
              fst(dest_const(fst(strip_comb(concl th)))) = "ring_isomorphism"))
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "KS") (LABEL_TAC "KI"))) THEN
  SUBGOAL_THEN `(k:(((num->num)->L)->bool)->T) jf = ring_0 t` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
     `ring_homomorphism (quotient_ring P jf,t)
                        (k:(((num->num)->L)->bool)->T)`)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(num->num)->L. p IN ring_carrier P
        ==> ring_coset P jf p IN ring_carrier(quotient_ring P jf)`
  ASSUME_TAC THENL
   [REMOVE_THEN "KI" (K ALL_TAC) THEN REMOVE_THEN "UN" (K ALL_TAC) THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(jf:((num->num)->L)->bool) IN ring_carrier(quotient_ring P jf)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_ring P (jf:((num->num)->L)->bool)` RING_0) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0];
    ALL_TAC] THEN
  ABBREV_TAC `th = (k:(((num->num)->L)->bool)->T) o ring_coset P jf` THEN
  SUBGOAL_THEN `ring_homomorphism(P,t) (th:((num->num)->L)->T)` ASSUME_TAC
  THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring P (jf:((num->num)->L)->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:T. y IN ring_carrier t
          ==> ?p. p IN ring_carrier P /\ (th:((num->num)->L)->T) p = y`
  (LABEL_TAC "TS") THENL
   [X_GEN_TAC `y:T` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:T) IN IMAGE (k:(((num->num)->L)->bool)->T)
                     (ring_carrier(quotient_ring P jf))`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IN_IMAGE; IN_ELIM_THM;
             ASSUME `ring_ideal P (jf:((num->num)->L)->bool)`] THEN
    EXPAND_TAC "th" THEN REWRITE_TAC[o_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier P
        ==> ((th:((num->num)->L)->T) p = ring_0 t <=> p IN jf)`
  (LABEL_TAC "TK") THENL
   [X_GEN_TAC `p:(num->num)->L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `jf:((num->num)->L)->bool`;
                   `p:(num->num)->L`] RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "th" THEN REWRITE_TAC[o_THM] THEN
    REWRITE_TAC[SYM(ASSUME `(k:(((num->num)->L)->bool)->T) jf = ring_0 t`)] THEN
    EQ_TAC THENL [DISCH_TAC; SIMP_TAC[]] THEN
    USE_THEN "KI" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l
        ==> (th:((num->num)->L)->T) (poly_const l c) = ht c`
  (LABEL_TAC "TC") THENL
   [EXPAND_TAC "th" THEN REWRITE_TAC[o_THM] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(num->num)->L. p IN ring_carrier P
                      ==> (th:((num->num)->L)->T) p IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:L. c IN ring_carrier l
          ==> poly_const l c IN ring_carrier (P:((num->num)->L) ring)`
  (LABEL_TAC "PK") THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (f:num->(num->num)->L) i IN jf` (LABEL_TAC "FJ")
  THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "jf" THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (f:num->(num->num)->L) i monomial_1 IN ring_carrier l`
  (LABEL_TAC "FC") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "PC" (MP_TAC o SPEC `(f:num->(num->num)->L) i`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (f:num->(num->num)->L) i monomial_1 IN m`
  (LABEL_TAC "FM") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `m:L->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~trivial_ring(t:T ring)` THEN
    REWRITE_TAC[GSYM RING_UNIT_0] THEN
    SUBGOAL_THEN `ring_0 t = (th:((num->num)->L)->T) (f(i:num))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "TK" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `P:((num->num)->L) ring` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_sub P ((f:num->(num->num)->L) i)
                       (poly_const l (f i monomial_1)) IN ring_carrier P /\
            ring_sub P (f i) (poly_const l (f i monomial_1)) monomial_1 =
            ring_0 l`
  (LABEL_TAC "FP") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN USE_THEN "PK" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:num->(num->num)->L) i monomial_1 IN ring_carrier l`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "P" THEN
    REWRITE_TAC[ring_sub; POWSER_RING; poly_add; poly_neg; poly_const] THEN
    SIMP_TAC[RING_ADD_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g:num->num->(num->num)->L.
      (!i j. i < n /\ j < n ==> g i j IN ring_carrier P) /\
      (!i. i < n
           ==> ring_sub P (f i) (poly_const l (f i monomial_1)) =
               ring_sum P {j | j < n}
                 (\j. ring_mul P (g i j) (poly_var l j)))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!i. ?gi:num->(num->num)->L.
          i < n
          ==> (!j. j < n ==> gi j IN ring_carrier P) /\
              ring_sub P ((f:num->(num->num)->L) i)
                         (poly_const l (f i monomial_1)) =
              ring_sum P {j | j < n} (\j. ring_mul P (gi j) (poly_var l j))`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `{j:num | j < n}`]
        POWSER_RING_IDEAL_GENERATED_VARS) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`; `{j:num | j < n}`;
                     `poly_var (l:L ring):num->(num->num)->L`]
        IDEAL_GENERATED_FINITE_IMAGE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC
       `ring_sub P ((f:num->(num->num)->L) i) (poly_const l (f i monomial_1))`)
      THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (q <=> p) ==> r`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
      REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "GE" o ONCE_REWRITE_RULE[EQ_SYM_EQ] o check
   (fun th -> is_forall(concl th) &&
              can (find_term (fun t -> is_const t &&
                                       fst(dest_const t) = "poly_var"))
                  (concl th))) THEN
  ABBREV_TAC
   `J = ideal_generated P
          (poly_const l w INSERT
           {ring_sub P ((f:num->(num->num)->L) i)
                       (poly_const l (f i monomial_1)) | i | i < n})` THEN
  SUBGOAL_THEN `ring_ideal P (J:((num->num)->L)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(J:((num->num)->L)->bool) SUBSET ring_carrier P` ASSUME_TAC
  THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_const l w IN (J:((num->num)->L)->bool) /\
    !i. i < n
        ==> ring_sub P ((f:num->(num->num)->L) i)
                       (poly_const l (f i monomial_1)) IN J`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    SUBGOAL_THEN
     `poly_const l w INSERT
      {ring_sub P ((f:num->(num->num)->L) i)
                  (poly_const l (f i monomial_1)) | i | i < n}
      SUBSET ring_carrier P`
    ASSUME_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_GSPEC] THEN CONJ_TAC THENL
       [USE_THEN "PK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "FP" (fun th -> SIMP_TAC[th])];
      ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(jf:((num->num)->L)->bool) SUBSET J` ASSUME_TAC THENL
   [EXPAND_TAC "jf" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "MW" (MP_TAC o SPEC `(f:num->(num->num)->L) i monomial_1`) THEN
    ANTS_TAC THENL
     [USE_THEN "FM" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:L` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(f:num->(num->num)->L) i =
      ring_add P (ring_sub P (f i) (poly_const l (f i monomial_1)))
                 (ring_mul P (poly_const l w) (poly_const l e))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (P:((num->num)->L) ring) (poly_const l w) (poly_const l e) =
        poly_const l ((f:num->(num->num)->L) i monomial_1)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`l:L ring`; `{i:num | i < n}`]
          RING_HOMOMORPHISM_POWSER_CONST) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
        ALL_TAC] THEN
      MP_TAC(ISPECL [`P:((num->num)->L) ring`;
                     `(f:num->(num->num)->L) i`;
                     `poly_const l ((f:num->(num->num)->L) i monomial_1):
                      (num->num)->L`]
        (RING_RULE `!r x y:A. ring_add r (ring_sub r x y) y = x`)) THEN
      USE_THEN "PK" (fun th -> ASM_SIMP_TAC[th]);
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      USE_THEN "PK" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:L. c IN m ==> c IN ring_carrier l` (LABEL_TAC "MC") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o check
     (fun th -> concl th = `ring_ideal l (m:L->bool)`)) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ht:L->T) w IN ring_carrier t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `wt = ideal_generated t {(ht:L->T) w}` THEN
  SUBGOAL_THEN `ring_ideal t (wt:T->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "wt" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(ht:L->T) w IN wt` ASSUME_TAC THENL
   [EXPAND_TAC "wt" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:T. z IN wt
          ==> ?y. y IN ring_carrier t /\ z = ring_mul t ((ht:L->T) w) y`
  (LABEL_TAC "WT") THENL
   [EXPAND_TAC "wt" THEN
    SIMP_TAC[IDEAL_GENERATED_SING; ASSUME `(ht:L->T) w IN ring_carrier t`] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:L. c IN m ==> (ht:L->T) c IN wt` (LABEL_TAC "WE") THENL
   [X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    USE_THEN "MW" (MP_TAC o C MP (ASSUME `(c:L) IN m`) o SPEC `c:L`) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:L` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(l,t) (ht:L->T)`)] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(J:((num->num)->L)->bool) SUBSET
    {p | p IN ring_carrier P /\ (th:((num->num)->L)->T) p IN wt}`
  (LABEL_TAC "JW") THENL
   [EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [USE_THEN "PK" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "TC" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    CONJ_TAC THENL [USE_THEN "FP" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `t:T ring`;
                   `th:((num->num)->L)->T`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> USE_THEN "PK" (fun pk -> ASM_SIMP_TAC[th; pk])) THEN
    SUBGOAL_THEN `(th:((num->num)->L)->T) (f(i:num)) = ring_0 t`
    SUBST1_TAC THENL
     [USE_THEN "TK" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    USE_THEN "TC" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier P
        ==> (p IN J <=> (th:((num->num)->L)->T) p IN wt)`
  (LABEL_TAC "F1") THENL
   [X_GEN_TAC `p:(num->num)->L` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "JW" (MP_TAC o SPEC `p:(num->num)->L` o
        REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "WT" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:T` STRIP_ASSUME_TAC) THEN
    USE_THEN "TS" (MP_TAC o C MP (ASSUME `(y:T) IN ring_carrier t`) o
      SPEC `y:T`) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(num->num)->L` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `poly_const l w IN ring_carrier (P:((num->num)->L) ring)`
    ASSUME_TAC THENL [USE_THEN "PK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub P p (ring_mul P (poly_const l w) q) IN ring_carrier P /\
      ring_mul P (poly_const l w) (q:(num->num)->L) IN ring_carrier P`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub P p (ring_mul P (poly_const l w) q) IN
                  (jf:((num->num)->L)->bool)`
    ASSUME_TAC THENL
     [USE_THEN "TK" (fun tk -> REWRITE_TAC[GSYM(MATCH_MP tk (ASSUME
        `ring_sub P p (ring_mul P (poly_const l w) q) IN
         ring_carrier (P:((num->num)->L) ring)`))]) THEN
      REMOVE_THEN "TK" (K ALL_TAC) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->T)`);
        MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->T)`)] THEN
      USE_THEN "TC" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((num->num)->L) ring`; `p:(num->num)->L`;
                   `ring_mul P (poly_const l w) (q:(num->num)->L)`]
        (RING_RULE `!r x y:A. ring_add r (ring_sub r x y) y = x`)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_algebra (l,t) (ht:L->T)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[finite_algebra] THEN
    UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s` THEN
    REWRITE_TAC[algebra_module; module_basis; finitely_generated_module;
                RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN EXISTS_TAC `s:T->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `artinian_ring(quotient_ring t (wt:T->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `l:L ring` FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_coset t (wt:T->bool) o (ht:L->T)`; `m:L->bool`] THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; FINITE_ALGEBRA_QUOTIENT_RING] THEN
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MP_TAC(ISPECL [`t:T ring`; `wt:T->bool`; `(ht:L->T) c`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism(P,quotient_ring t wt)
      (ring_coset t (wt:T->bool) o (th:((num->num)->L)->T))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN EXISTS_TAC `t:T ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; ring_epimorphism] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:T` THEN
    EQ_TAC THENL [STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
    USE_THEN "TS" (MP_TAC o C MP (ASSUME `(y:T) IN ring_carrier t`) o
      SPEC `y:T`) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel(P,quotient_ring t wt)
      (ring_coset t (wt:T->bool) o (th:((num->num)->L)->T)) = J`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN X_GEN_TAC `p:(num->num)->L` THEN
    ASM_CASES_TAC `(p:(num->num)->L) IN ring_carrier P` THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "F1" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `~((p:(num->num)->L) IN ring_carrier P)` THEN
      UNDISCH_TAC `(J:((num->num)->L)->bool) SUBSET ring_carrier P` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `artinian_ring(quotient_ring P (J:((num->num)->L)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((num->num)->L) ring`; `quotient_ring t (wt:T->bool)`;
                   `ring_coset t (wt:T->bool) o (th:((num->num)->L)->T)`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_ARTINIANNESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `w:L`; `n:num`; `g:num->num->(num->num)->L`;
                 `\i. ring_sub P ((f:num->(num->num)->L) i)
                                 (poly_const l (f i monomial_1))`;
                 `P:((num->num)->L) ring`; `J:((num->num)->L)->bool`]
    POWSER_DVR_QUOTIENT_DET_SOCLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "GE" (fun th -> SIMP_TAC[GSYM th]);
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D1") (LABEL_TAC "D2"))] THEN
  SUBGOAL_THEN
   `ring_det P {i | i < n} (g:num->num->(num->num)->L) IN ring_carrier P`
  ASSUME_TAC THENL [REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(th:((num->num)->L)->T)
      (ring_det P {i | i < n} (g:num->num->(num->num)->L)) IN ring_carrier t /\
    ~((th:((num->num)->L)->T)
        (ring_det P {i | i < n} (g:num->num->(num->num)->L)) IN wt)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "F1" (MP_TAC o C MP (ASSUME
     `ring_det P {i | i < n} (g:num->num->(num->num)->L) IN ring_carrier P`) o
     SPEC `ring_det P {i | i < n} (g:num->num->(num->num)->L)`) THEN
    USE_THEN "D1" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `dl = (th:((num->num)->L)->T)
                     (ring_det P {i | i < n} (g:num->num->(num->num)->L))` THEN
  SUBGOAL_THEN
   `!e. (!b. b IN s ==> e b IN ring_carrier l)
        ==> ring_mul t ((ht:L->T) w)
              (ring_sum t s (\b. ring_mul t (ht (e b)) b)) =
            ring_sum t s (\b. ring_mul t (ht (ring_mul l w (e b))) b)`
  (LABEL_TAC "WS") THENL
   [X_GEN_TAC `e:T->L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`t:T ring`; `\b:T. ring_mul t ((ht:L->T) (e b)) b`;
                   `(ht:L->T) w`; `s:T->bool`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:T` THEN DISCH_TAC THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(l,t) (ht:L->T)`); RING_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!b. b IN s ==> c b IN m)
        ==> ring_sum t s (\b. ring_mul t ((ht:L->T) (c b)) b) IN wt`
  (LABEL_TAC "J0") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:T` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c b. (!b. b IN s ==> c b IN ring_carrier l) /\
          ring_sum t s (\b. ring_mul t ((ht:L->T) (c b)) b) IN wt /\ b IN s
          ==> c b IN m`
  (LABEL_TAC "J1") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      ASSUME_TAC)) THEN
    DISCH_THEN(fun th -> USE_THEN "WT" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:T` STRIP_ASSUME_TAC) THEN
    USE_THEN "CO" (MP_TAC o C MP (ASSUME `(z:T) IN ring_carrier t`) o
      SPEC `z:T`) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:T->L` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(c:T->L) b = ring_mul l w (e b)` SUBST1_TAC THENL
     [USE_THEN "UN" (MP_TAC o SPECL
        [`c:T->L`; `\b:T. ring_mul (l:L ring) w ((e:T->L) b)`])
      THEN REWRITE_TAC[] THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
                      FIRST_ASSUM ACCEPT_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      USE_THEN "WS" (MP_TAC o SPEC `e:T->L`) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `ring_mul t ((ht:L->T) w) z`)) THEN
      REFL_TAC;
      USE_THEN "WM" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "CO" (MP_TAC o C MP (ASSUME `(dl:T) IN ring_carrier t`) o
    SPEC `dl:T`) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:T->L` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?b0:T. b0 IN s /\ ~((d:T->L) b0 IN m)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((dl:T) IN wt)` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `dl:T`)) THEN
    USE_THEN "J0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "KI" (K ALL_TAC) THEN REMOVE_THEN "UN" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `ring_additive_group (t:T ring)`;
                 `\a x. ring_mul (t:T ring) ((ht:L->T) a) x`; `s:T->bool`;
                 `b0:T`] MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
  REWRITE_TAC[GSYM(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
    algebra_module)] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:T->L` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "LC"))) THEN
  SUBGOAL_THEN `(lam:T->L) dl = d (b0:T)` (LABEL_TAC "LD") THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `dl:T`)) THEN
    USE_THEN "LC" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[algebra_module; ring_module;
    module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
    FORALL_IN_IMAGE] o check (fun th -> concl th =
    `module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l)
       (lam:T->L)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "L1") (CONJUNCTS_THEN2 (LABEL_TAC "L2")
     (CONJUNCTS_THEN2 (LABEL_TAC "L3") (LABEL_TAC "L4"))))
   (LABEL_TAC "L5")) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `s:T->bool`; `lam:T->L`;
                 `m:L->bool`]
                   ALGEBRA_FUNCTIONAL_PAIRING_DET_NOT_IN_MAXIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:T->L` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `b1:T` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `x = ring_sum t s (\b. ring_mul t ((ht:L->T) (c b)) b)` THEN
    SUBGOAL_THEN `(x:T) IN ring_carrier t` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `~((x:T) IN wt)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((c:T->L) b1 IN m)` THEN REWRITE_TAC[] THEN
      USE_THEN "J1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "TS" (MP_TAC o C MP (ASSUME `(x:T) IN ring_carrier t`) o
      SPEC `x:T`) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(num->num)->L` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((p:(num->num)->L) IN J)` ASSUME_TAC THENL
     [USE_THEN "F1" (fun f1 -> REWRITE_TAC[MATCH_MP f1
        (ASSUME `(p:(num->num)->L) IN ring_carrier P`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "D2" (MP_TAC o SPEC
      `ideal_generated P ((p:(num->num)->L) INSERT J)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ideal_generated P (J:((num->num)->L)->bool)` THEN
        CONJ_TAC THENL
         [SIMP_TAC[IDEAL_GENERATED_RING_IDEAL; SUBSET_REFL;
                   ASSUME `ring_ideal P (J:((num->num)->L)->bool)`];
          MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[]];
        DISCH_TAC THEN UNDISCH_TAC `~((p:(num->num)->L) IN J)` THEN
        REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[INSERT_SUBSET; IN_INSERT]];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[IDEAL_GENERATED_INSERT] THEN
    SIMP_TAC[IDEAL_GENERATED_RING_IDEAL; IDEAL_GENERATED_SING;
             ASSUME `ring_ideal P (J:((num->num)->L)->bool)`;
             ASSUME `(p:(num->num)->L) IN ring_carrier P`] THEN
    REWRITE_TAC[ring_setadd; IN_ELIM_THM; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->L` (X_CHOOSE_THEN `j:(num->num)->L`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `q:(num->num)->L` STRIP_ASSUME_TAC)))
         ASSUME_TAC)
       ASSUME_TAC))) THEN
    SUBGOAL_THEN `(j:(num->num)->L) IN ring_carrier P` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(J:((num->num)->L)->bool) SUBSET ring_carrier P`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `(th:((num->num)->L)->T) q` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC `~((d:T->L) b0 IN m)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `th:((num->num)->L)->T` o check (fun th ->
      is_eq(concl th) &&
      aconv (lhs(concl th))
            `ring_det P {i | i < n} (g:num->num->(num->num)->L)`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->T)`);
     MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(P,t) (th:((num->num)->L)->T)`); RING_MUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM `lam:T->L`) THEN ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(th:((num->num)->L)->T) j IN wt` MP_TAC THENL
     [USE_THEN "F1" (fun f1 -> REWRITE_TAC[GSYM(MATCH_MP f1
        (ASSUME `(j:(num->num)->L) IN ring_carrier P`))]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "WT" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:T` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit l (ring_det l s (\i j. (lam:T->L)(ring_mul t i j)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `m:L->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      UNDISCH_TAC
       `~(ring_det l s (\i j. (lam:T->L)(ring_mul t i j)) IN m)` THEN
      REWRITE_TAC[th; IN_ELIM_THM; RING_DET]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `s:T->bool`; `lam:T->L`]
    ALGEBRA_FUNCTIONAL_PAIRING_PERFECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `PID (l:L ring)` THEN SIMP_TAC[PID];
    ALL_TAC] THEN
  DISCH_THEN(fun pp ->
    EXISTS_TAC `\x y. (lam:T->L)(ring_mul t x y)` THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:T` THEN DISCH_TAC THEN
  REWRITE_TAC[algebra_module; ring_module; module_homomorphism;
              group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_RZERO; RING_MUL_RNEG; RING_ADD_LDISTRIB;
               RING_NEG; RING_ADD] THEN
      MAP_EVERY X_GEN_TAC [`a:L`; `y:T`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t:T ring`; `x:T`; `(ht:L->T) a`; `y:T`]
    (RING_RULE `!r x y z:A. ring_mul r x (ring_mul r y z) =
                            ring_mul r y (ring_mul r x z)`)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN ASM_SIMP_TAC[RING_MUL];
      X_GEN_TAC `y:T` THEN DISCH_TAC THEN
  REWRITE_TAC[algebra_module; ring_module; module_homomorphism;
              group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_LZERO; RING_MUL_LNEG; RING_ADD_RDISTRIB;
               RING_NEG; RING_ADD] THEN
  MAP_EVERY X_GEN_TAC [`a:L`; `x:T`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL];
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`t:T ring`; `a:T`; `x:T`; `y:T`]
    (RING_RULE `!r a x y:A. ring_mul r (ring_mul r a x) y =
                            ring_mul r x (ring_mul r a y)`)) THEN
  ASM_SIMP_TAC[];
      ACCEPT_TAC(CONJUNCT1 pp);
      ACCEPT_TAC(CONJUNCT2 pp)]));;

(* ------------------------------------------------------------------------- *)
(* Diamond's criterion. By CONGRUENCE_IDEAL_GENERATOR, Ann = l x0 with       *)
(* y0(x0) nonzero; C(u,x0) = y0(u) C(1,x0) and C(1,x0) is a unit; the        *)
(* saturation gives M[ker y0] = x0 M. Take an l-basis bP of M[ker y0] and    *)
(* m_p with x0 m_p = p. The map A : M -> T^bP, C(A(m)_p, u) = B(m, u m_p),   *)
(* is T-linear; G_pq = A(m_q)_p reduces under y0 to C(1,x0)^-1 B(q, m_p),    *)
(* and that matrix is invertible over l (B is perfect and bP is a basis), so *)
(* det G is a unit of T. Then s = G^-1 A is a left inverse of e(v) = sum_q   *)
(* v_q m_q. The span U of the l-basis {b m_p} of the image and the kernel K  *)
(* of A are complementary l-submodules, and the rank condition forces K = 0. *)
(* So e is onto and the m_p are a T-basis.                                   *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHISM_AND_TORSION_EQ_SMUL_OF_LENGTH_LE = prove
 (`!(l:L ring) m (r:A ring) h x0 (t:T ring) ht y0 (u:A->T) (G:M group) smT.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        adically_complete l m /\ FINITE(ring_carrier(quotient_ring l m)) /\
        local_ring r /\ noetherian_ring r /\
        adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        local_ring t /\ ring_homomorphism(l,t) ht /\
        (?s. FINITE s /\ module_basis l (algebra_module (l,t) ht) s) /\
        ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        ring_homomorphism(r,t) u /\ IMAGE u (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> u(h c) = ht c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a) /\
        ~(IMAGE y0 {a | a IN ring_carrier t /\
                        !b. b IN ring_kernel(t,l) y0
                            ==> ring_mul t a b = ring_0 t} = {ring_0 l}) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        ~({x | x IN group_carrier G /\
               !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G} =
          {group_id G}) /\
        finite_length_module l (cotangent_module l (r,h) x0) /\
        module_dimension l
          (subgroup_generated G
             {x | x IN group_carrier G /\
                  !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G},
           \c. smT (ht c)) *
        module_length l (cotangent_module l (r,h) x0) <=
        module_length l
          (quotient_module (G,\c. smT (ht c))
             (group_setmul G
                {x | x IN group_carrier G /\
                     !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G}
                {x | x IN group_carrier G /\
                     !a. a IN {a | a IN ring_carrier t /\
                                   !b. b IN ring_kernel(t,l) y0
                                       ==> ring_mul t a b = ring_0 t}
                         ==> smT a x = group_id G}))
        ==> ring_isomorphism(r,t) u /\
            (?n f k.
              (!i. i < n
                   ==> f i IN ring_carrier(powser_ring l {i:num | i < n})) /\
              ring_isomorphism
                (quotient_ring (powser_ring l {i:num | i < n})
                   (ideal_generated (powser_ring l {i:num | i < n})
                      {f i | i | i < n}),t) k /\
              (!c. c IN ring_carrier l
                   ==> k(ring_coset (powser_ring l {i:num | i < n})
                           (ideal_generated (powser_ring l {i:num | i < n})
                              {f i | i | i < n})
                           (poly_const l c)) = ht c)) /\
            {x | x IN group_carrier G /\
                 !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G} =
            module_ideal_product t (G,smT)
              {a | a IN ring_carrier t /\
                   !b. b IN ring_kernel(t,l) y0 ==> ring_mul t a b = ring_0 t}
              (group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `AnnT = {a | a IN ring_carrier (t:T ring) /\
                !b. b IN ring_kernel(t,l:L ring) (y0:T->L)
                    ==> ring_mul t a b = ring_0 t}` THEN
  ABBREV_TAC
   `P = {x | x IN group_carrier (G:M group) /\
             !a. a IN ring_kernel(t:T ring,l:L ring) (y0:T->L)
                 ==> (smT:T->M->M) a x = group_id G}` THEN
  ABBREV_TAC
   `Q = {x | x IN group_carrier (G:M group) /\
             !a. a IN (AnnT:T->bool) ==> (smT:T->M->M) a x = group_id G}` THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ ~(ring_1 l = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PID; integral_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
    FINITE_FREE_ALGEBRA_TORSION_FREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`; `G:M group`;
                 `smT:T->M->M`; `AnnT:T->bool`; `P:M->bool`; `Q:M->bool`]
    MODULE_LENGTH_QUOTIENT_TORSION_SUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `bP:M->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `t:T ring`;
                 `y0:T->L`; `u:A->T`]
    LENGTH_QUOTIENT_CONGRUENCE_IDEAL_LE_COTANGENT_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM finitely_generated_ideal] THEN
    ASM_SMT_TAC[noetherian_ring; RING_IDEAL_RING_KERNEL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule l (G:M group,\c. (smT:T->M->M) ((ht:L->T) c)) P /\
    P subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN
      EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "P" THEN MATCH_MP_TAC SUBMODULE_TORSION_BY_SET THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_IDEAL_RING_KERNEL;
                                           RING_IDEAL_IMP_SUBSET];
      MESON_TAC[SUBMODULE_IMP_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module l (subgroup_generated G P,\c. (smT:T->M->M) ((ht:L->T) c)) /\
    module_dimension l (subgroup_generated G P,\c. smT (ht c)) =
    CARD(bP:M->bool) /\
    ~(CARD bP = 0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
      EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN ASM_REWRITE_TAC[];
        ALL_TAC]] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(P = {group_id(G:M group)})` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_basis l (subgroup_generated G P,\c. (smT:T->M->M) ((ht:L->T) c))
        {}` THEN
    REWRITE_TAC[module_basis] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `subgroup_generated G (P:M->bool)`;
                     `\c. (smT:T->M->M) ((ht:L->T) c)`]
        SUBMODULE_TRIVIAL) THEN
      ASM_REWRITE_TAC[SUBGROUP_GENERATED] THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_REWRITE_TAC[INTER_EMPTY; EMPTY_SUBSET];
      REWRITE_TAC[SING_SUBSET] THEN
      MP_TAC(ISPECL [`l:L ring`; `subgroup_generated G (P:M->bool)`;
                     `\c. (smT:T->M->M) ((ht:L->T) c)`; `{}:M->bool`]
        MODULE_SPAN_0) THEN
      ASM_REWRITE_TAC[SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_length l (cotangent_module l (r,h) (x0:A->L)) <=
    module_length l
      (quotient_module (ring_module l) (IMAGE (y0:T->L) AnnT)) /\
    module_length l
      (quotient_module (G,\c. (smT:T->M->M) ((ht:L->T) c))
         (group_setmul G P Q)) =
    module_dimension l (subgroup_generated G P,\c. smT (ht c)) *
    module_length l (quotient_module (ring_module l) (IMAGE y0 AnnT))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(prove
     (`!d c e X. ~(d = 0) /\ d * c <= X /\ X <= d * e /\ e <= c
                 ==> c <= e /\ X = d * e`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `c:num <= e` ASSUME_TAC THENL
       [MP_TAC(SPECL [`d:num`; `c:num`; `e:num`] LE_MULT_LCANCEL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_MESON_TAC[LE_TRANS];
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `c:num = e` SUBST_ALL_TAC THENL
         [ASM_ARITH_TAC; ASM_ARITH_TAC]])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:A ring`; `h:L->A`; `x0:A->L`;
                 `t:T ring`; `ht:L->T`; `y0:T->L`; `u:A->T`]
    ISOMORPHISM_AND_PRESENTATION_OF_LENGTH_COTANGENT_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_iff(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "module_ideal_product")) (concl th))) THEN
  ASM_REWRITE_TAC[]);;


let LENGTH_COTANGENT_MUL_EQ_LENGTH_QUOTIENT_OF_FREE = prove
 (`!(l:L ring) m (r:A ring) h x0 (t:T ring) ht y0 (u:A->T) (G:M group) smT.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        adically_complete l m /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        ring_homomorphism(l,t) ht /\
        (?s. FINITE s /\ module_basis l (algebra_module (l,t) ht) s) /\
        ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        ring_isomorphism(r,t) u /\
        (!c. c IN ring_carrier l ==> u(h c) = ht c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a) /\
        ~(IMAGE y0 {a | a IN ring_carrier t /\
                        !b. b IN ring_kernel(t,l) y0
                            ==> ring_mul t a b = ring_0 t} = {ring_0 l}) /\
        (?n f k.
           (!i. i < n
                ==> f i IN ring_carrier(powser_ring l {i:num | i < n})) /\
           ring_isomorphism
             (quotient_ring (powser_ring l {i:num | i < n})
                (ideal_generated (powser_ring l {i:num | i < n})
                   {f i | i | i < n}),t) k /\
           (!c. c IN ring_carrier l
                ==> k(ring_coset (powser_ring l {i:num | i < n})
                        (ideal_generated (powser_ring l {i:num | i < n})
                           {f i | i | i < n})
                        (poly_const l c)) = ht c)) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        (?b. FINITE b /\ module_basis t (G,smT) b)
        ==> finite_length_module l (cotangent_module l (r,h) x0) /\
            module_dimension l
              (subgroup_generated G
                 {x | x IN group_carrier G /\
                      !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G},
               \c. smT (ht c)) *
            module_length l (cotangent_module l (r,h) x0) =
            module_length l
              (quotient_module (G,\c. smT (ht c))
                 (group_setmul G
                    {x | x IN group_carrier G /\
                         !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G}
                    {x | x IN group_carrier G /\
                         !a. a IN {a | a IN ring_carrier t /\
                                       !b. b IN ring_kernel(t,l) y0
                                           ==> ring_mul t a b = ring_0 t}
                             ==> smT a x = group_id G}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `bT:M->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:num->(num->num)->L`
    (X_CHOOSE_THEN `k:(((num->num)->L)->bool)->T` STRIP_ASSUME_TAC)) o
    check (fun th -> is_exists(concl th) &&
                     fst(dest_var(fst(dest_exists(concl th)))) = "n")) THEN
  ABBREV_TAC
   `AnnT = {a | a IN ring_carrier (t:T ring) /\
                !b. b IN ring_kernel(t,l:L ring) (y0:T->L)
                    ==> ring_mul t a b = ring_0 t}` THEN
  ABBREV_TAC
   `P = {x | x IN group_carrier (G:M group) /\
             !a. a IN ring_kernel(t:T ring,l:L ring) (y0:T->L)
                 ==> (smT:T->M->M) a x = group_id G}` THEN
  ABBREV_TAC
   `Q = {x | x IN group_carrier (G:M group) /\
             !a. a IN (AnnT:T->bool) ==> (smT:T->M->M) a x = group_id G}` THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ ~(ring_1 l = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PID; integral_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
    FINITE_FREE_ALGEBRA_TORSION_FREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`; `G:M group`;
                 `smT:T->M->M`; `AnnT:T->bool`; `P:M->bool`; `Q:M->bool`]
    MODULE_LENGTH_QUOTIENT_TORSION_SUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `bP:M->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `t:T ring`; `ht:L->T`; `y0:T->L`;
                 `n:num`; `f:num->(num->num)->L`;
                 `k:(((num->num)->L)->bool)->T`]
    LENGTH_COTANGENT_EQ_OF_PRESENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphism] o check (fun th ->
    is_comb(concl th) && is_const(fst(strip_comb(concl th))) &&
    fst(dest_const(fst(strip_comb(concl th)))) = "ring_isomorphism" &&
    rand(concl th) = `u:A->T`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `v:T->A`) THEN
  SUBGOAL_THEN
   `ring_epimorphism(r,t) (u:A->T) /\ ring_epimorphism(t,r) (v:T->A)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_EPIMORPHISM THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM; RING_ISOMORPHISMS_SYM];
    REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`; `r:A ring`;
                 `h:L->A`; `x0:A->L`; `v:T->A`] LENGTH_COTANGENT_MODULE_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(ht:L->T) c = u((h:L->A) c)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      X_GEN_TAC `z:T` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:T->A) z IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(y0:T->L) (u((v:T->A) z))` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
        AP_TERM_TAC THEN ASM_SIMP_TAC[]]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `x0:A->L`; `t:T ring`;
                 `ht:L->T`; `y0:T->L`; `u:A->T`]
    LENGTH_COTANGENT_MODULE_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_length l (cotangent_module l (r,h) (x0:A->L)) =
    module_length l
      (quotient_module (ring_module l) (IMAGE (y0:T->L) AnnT))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `!a b c:num. a <= b /\ b <= a /\ b = c ==> a = c`) THEN
    EXISTS_TAC `module_length l (cotangent_module l (t,ht) (y0:T->L))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_iff(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "module_ideal_product")) (concl th))) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "AnnT"] THEN
    MATCH_MP_TAC TORSION_BY_SET_EQ_ANNIHILATOR_PRODUCT_OF_FREE THEN
    EXISTS_TAC `bT:M->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_IDEAL_RING_KERNEL; RING_IDEAL_IMP_SUBSET];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;
