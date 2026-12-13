(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE POSITIVE LEMMA ON THE       *)
(* CORNER, CLAUSE (a) (ML_XI_POSITIVE_NZ_A), through the classes that the    *)
(* operator of the central element does not kill: they come from the         *)
(* functions on the coset sets G/B_H (the class step, MLXQ_CLASS).           *)
(*                                                                           *)
(* Let sq be a finite set of primes with product m, N0 a level, k a field of *)
(* characteristic 0. For q in sq let B_q = gl2_borel_subgroup (Z/q) H_q be   *)
(* the group of the matrices (a d, b; 0, d) with a in H_q = ml_xi_units p q  *)
(* (the units modulo q of order prime to p). The central element of          *)
(* FLT/ml_aut_xi.ml, ml_xi_elts k p sq, acts on the functions on             *)
(* mgs_pairs sq (the product of the sets of pairs of lines), a module of     *)
(* GL2(Z/m) and through it of Gamma_0(N0).                                   *)
(*                                                                           *)
(* MLXQ_CLASS: if a class X of H^1(Gamma_0(N0), k[mgs_pairs sq]) is not      *)
(* killed by the map that ml_xi_elts k p sq induces on H^1, then for one     *)
(* point x1 of mgs_pairs sq the class hcoh_h1_map (mlxq_psi k p sq x1) X of  *)
(* H^1(Gamma_0(N0), k[mlxq_cosets p sq]) is not 0, where mlxq_cosets p sq is *)
(* the product of the sets of the left cosets of the B_q in the GL2(Z/q) and *)
(* mlxq_psi k p sq x1 is the orbital sum: the function fn goes to            *)
(*   y |-> the sum of the fn(t x1) over the t with t (base point) = y,       *)
(* t in the product P of the groups GL2(Z/q).                                *)
(*                                                                           *)
(* How the proof goes.                                                       *)
(* (1) A class killed by the factors is killed by the sum                    *)
(* (MLXQ_H1_MAP_SUM_KILLED): for homomorphisms psi j, phj j, u of modules of *)
(* a group and scalars n, c with n u = c (the sum of the phj j o psi j), a   *)
(* class that every psi j kills is killed by n u. With crossed               *)
(* homomorphisms: if psi j o f is principal with the element a j for every   *)
(* j, then n (u o f) is principal with c (the sum of the phj j (a j)).       *)
(* (2) Orbital sums (orbital_sum): for a finite group                        *)
(* acting on two sets they are homomorphisms of the modules of functions     *)
(* (ORBITAL_SUM_HOMOMORPHISM), and the sum over x1 of the composites there   *)
(* and back is the sum over s and the t with t y0 = s y0 of the values at    *)
(* t s^-1 y (ORBITAL_SUM_COMPOSE).                                           *)
(* (3) ONE PRIME (MLXQ_AFFINE_SUM_AVERAGE, _POINT): for a finite field f     *)
(* with q elements and a module of GL2(f) on which the scalar matrices act   *)
(* trivially, q + 1 times the sum over g in GL2(f) and b in B_h of the       *)
(* g b g^-1 x is (q - 1) |GL2(f)| times the central element at x: the        *)
(* central element is the sum of the q + 1 conjugates of the sum e_K over    *)
(* the affine subgroup (GL2_AFFINE_SUM_CONJUGATES) and commutes with the     *)
(* group, so |GL2(f)| times it is q + 1 times the sum of the g e_K g^-1;     *)
(* and the sum over B_h is q - 1 times e_K (MLXQ_BOREL_SUM).                 *)
(* (4) THE PRODUCT (MLXQ_DSUM_LIST, MLXQ_ELTS_AVERAGE): by induction along   *)
(* the list of the primes, one coordinate at a time (MLXQ_DSUM_INSERT, a     *)
(* double sum over products of finite sets: MLXQ_RING_SUM_CARTESIAN_INSERT2) *)
(* with the partial functions of MLXI_COORD_SLICE: with c the product of the *)
(* q + 1 and n the product of the (q - 1) |GL2(Z/q)|,                        *)
(*   c (the sum over x1 of Phi_x1 (Psi_x1 fn)) = n (ml_xi_elts k p sq fn)    *)
(* (MLXQ_ELTS_FACTOR; Phi_x1 = mlxq_phi k p sq x1 the orbital sum back).     *)
(* (5) Psi_x1 and Phi_x1 are homomorphisms of modules of the product P,      *)
(* hence of GL2(Z/m), which acts through its reductions (MLXQ_RED_FACTS,     *)
(* MLXQ_PSI_PHI_HOMOMORPHISM), hence of Gamma_0(N0); (1) gives MLXQ_CLASS,   *)
(* n being a unit of k.                                                      *)
(*                                                                           *)
(* Section 4 has, as terms built by code, the statements of the positive     *)
(* lemma in the family form on the corner of a level N with inserted primes  *)
(* (mlxq_pos_nz_tm with its clauses (a) and (b), mlxq_pos_nz_a_tm with (a)   *)
(* alone). THE STATEMENT WITH (a) IS PROVED: ML_XI_POSITIVE_NZ_A (section    *)
(* 8), a corollary of the statement for a set ls of primes outside INs with  *)
(* values cl l in Ap, ML_XI_POSITIVE_NZ_LS (sections 6 and 8); the statement *)
(* with (a) and (b) is not proved in this file (it is ML_XI_POSITIVE_NZ_LS   *)
(* at the set of the primes outside sp and the primes of N outside INs, once *)
(* the operators U_r are known to be scalars on the eigenspace of the        *)
(* point).                                                                   *)
(* (6) THE DESCENT (section 5, MLXQ_DESCENT): Ap a domain with field of      *)
(* fractions (k,jf) of characteristic 0; a class xc of H^1(Gamma_0(N0),      *)
(* k[mgs_pairs sq]) that the central element does not kill, an eigenclass of *)
(* the Hecke operators at the l of a set ls with values jf (cl l), cl l in   *)
(* Ap, gives a nonzero class zeta of Hom(Gamma_hn(N0 m), Ap), hn =           *)
(* cohcarrier_tw_units p (N0 m) sq, with <d> T_l zeta = cl l zeta for the l  *)
(* of ls and the unit classes d with d d l in hm = cohcarrier_tw_units p m   *)
(* sq modulo m: the class step, the naturality of the Hecke operators,       *)
(* Shapiro's map for a transitive set whose base point has the stabilizer    *)
(* B_H (MLSHAP_COEFF_SHAPIRO_BOREL_H), a common denominator and the          *)
(* injectivity of the change of coefficients. The facts on the product of    *)
(* the coset sets that this needs are collected in mlxq_cosets_good p sq.    *)
(* (7) THE CORNER (sections 6 and 8, ML_XI_POSITIVE_NZ_LS): N = N0 m^2 with  *)
(* N0 prime to m; a nonzero class z of the span of the corner over Fr with   *)
(* T_l z = jf (cl l) z for the l of ls is not killed by the operator of the  *)
(* central element (ML_XI_LEVEL_POINT_INJECTIVE); Shapiro's isomorphism for  *)
(* the pairs of lines (ML_XI_OP_SHAPIRO) turns it into a class xc as in (6); *)
(* N DIV m = N0 m. For ML_XI_POSITIVE_NZ_A: ls the primes outside sp and cl  *)
(* l the value of the point at T_l.                                          *)
(* (8) THE COSET SETS ARE GOOD (section 7, MLXQ_COSETS_GOOD), for an odd     *)
(* prime p: every unit modulo m is a square times a unit of order prime to p *)
(* (MLXQ_GROUP_SQUARE_COPRIME, MLXQ_UNITS_SQUARE); GL2(Z/m) is transitive on *)
(* the product of the coset sets (MLXQ_GL_CRT: a family of matrices of the   *)
(* GL2(Z/q) is the reduction of one matrix of GL2(Z/m);                      *)
(* MLXQ_COSETS_TRANSITIVE); the stabilizer of the base point is the group of *)
(* the upper triangular s with s11/s22 in hm (MLXQ_BOREL_ENTRIES,            *)
(* MLXQ_TW_UNITS_PRIMEWISE, MLXQ_COSETS_STABILIZER).                         *)
(*                                                                           *)
(* Lemmas free of modular notions: MLXQ_CARTESIAN_UPDATE,                    *)
(* MLXQ_RING_SUM_CARTESIAN_INSERT, _INSERT2, MLXQ_RING_SUM_LMUL_EQ,          *)
(* orbital_sum, ORBITAL_SUM_HOMOMORPHISM, ORBITAL_SUM_COMPOSE,               *)
(* MLXQ_PERMUTATION_SUM_POINT, MLXQ_PERMUTATION_POW_POINT,                   *)
(* MLXQ_H1_MAP_SUM_KILLED, MLXQ_GROUP_SUM_RIGHT_TRANSLATION,                 *)
(* MLXQ_PRODUCT_GROUP_ACTION, MLXQ_MODULE_UNIT_CANCEL, MLXQ_BOREL_SUBSET,    *)
(* MLXQ_BOREL_SUBGROUP, MLXQ_BOREL_PARAMETRIZATION, MLXQ_BOREL_SUM,          *)
(* MLXQ_AFFINE_SUM_AVERAGE, MLXQ_AFFINE_SUM_AVERAGE_POINT,                   *)
(* MLXQ_BOREL_ENTRIES, MLXQ_GROUP_SQUARE_COPRIME, MLXQ_INT_COPRIME_NPRODUCT, *)
(* MLXQ_REM_REM_CONG, MLXQ_LEVEL_SQUARE, MLXQ_DIV_SQUARE,                    *)
(* MLXQ_DET_UNIT_COPRIME, MLXQ_GL_CRT, MLXQ_UNITS_SQUARE,                    *)
(* MLXQ_TW_UNITS_REDUCE, MLXQ_TW_UNITS_PRIMEWISE, MLXQ_COEFF_MAP_DIAMOND.    *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_xi_positive2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_xi_positive.ml";;

let ml_aut_xi_positive2_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The instance of a labelled assumption at given terms, with its antecedent *)
(* discharged from the assumptions, as an antecedent of the goal.            *)
let mlxq_use (lab:string) (tms:term list) : tactic =
  USE_THEN lab (fun th -> MP_TAC(ISPECL tms th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC];;

(* ========================================================================= *)
(* 1. Sums over a product of finite sets.                                    *)
(* ========================================================================= *)

(* A point of a product with one more coordinate.                            *)

let MLXQ_CARTESIAN_UPDATE = prove
 (`!(a:K) k (t:K->A->bool) y x.
        ~(a IN k) /\ y IN t a /\ x IN cartesian_product k t
        ==> (\i. if i = a then y else x i) IN
            cartesian_product (a INSERT k) t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM; IN_INSERT] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `i:K` THEN
  ASM_CASES_TAC `i:K = a` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* A sum over the product of the sets t i, i in a INSERT k, is the sum over  *)
(* t a of the sums over the product of the t i, i in k.                      *)

let MLXQ_RING_SUM_CARTESIAN_INSERT = prove
 (`!(r:B ring) (a:K) (k:K->bool) (t:K->A->bool) (gg:(K->A)->B).
        FINITE k /\ ~(a IN k) /\ FINITE(t a) /\
        (!i. i IN k ==> FINITE(t i)) /\
        (!x. x IN cartesian_product (a INSERT k) t ==> gg x IN ring_carrier r)
        ==> ring_sum r (cartesian_product (a INSERT k) t) gg =
            ring_sum r (t a)
              (\y. ring_sum r (cartesian_product k t)
                     (\x. gg (\i. if i = a then y else x i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cartesian_product (a INSERT k) (t:K->A->bool) =
    IMAGE (\(y,x). \i. if i = a then y else x i)
          {y,x | y IN t a /\ x IN cartesian_product k t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    X_GEN_TAC `z:K->A` THEN EQ_TAC THENL
     [REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(z:K->A) a`; `\i. if i = a then ARB else (z:K->A) i`] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[IN_INSERT];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`y:A`; `x:K->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC MLXQ_CARTESIAN_UPDATE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(cartesian_product k (t:K->A->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `x:K->A`; `y':A`; `x':K->A`] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (LABEL_TAC "eq" o REWRITE_RULE[FUN_EQ_THM]))) THEN
    CONJ_TAC THENL
     [USE_THEN "eq" (MP_TAC o SPEC `a:K`) THEN REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `i:K = a` THENL
       [ASM_SMT_TAC[];
        REMOVE_THEN "eq" (MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:B ring`; `(t:K->A->bool) a`;
    `\y:A. cartesian_product k (t:K->A->bool)`;
    `\(y:A) (x:K->A). (gg:(K->A)->B) (\i. if i = a then y else x i)`]
   RING_SUM_SUM_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC MLXQ_CARTESIAN_UPDATE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

(* ========================================================================= *)
(* Orbital sums. A finite group G acts on a set xs (by a)                    *)
(* and on a set ys (by b). For x1 in xs and y0 in ys,                        *)
(*   orbital_sum k G a b ys x1 y0 f = (y |-> the sum of the f(t x1) over the *)
(*                                     t of G with t y0 = y)                 *)
(* is a homomorphism of the modules of G of the functions on xs to the       *)
(* functions on ys (ORBITAL_SUM_HOMOMORPHISM).                               *)
(* ========================================================================= *)

let orbital_sum = new_definition
 `orbital_sum (k:A ring) (G:K group) (a:K->P->P) (b:K->Q->Q) (ys:Q->bool)
              (x1:P) (y0:Q) =
        \(f:P->A). RESTRICTION ys
                    (\y. ring_sum k {t | t IN group_carrier G /\ b t y0 = y}
                                    (\t. f (a t x1)))`;;

let ORBITAL_SUM_HOMOMORPHISM = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (ys:Q->bool) (a:K->P->P)
    (b:K->Q->Q) (act:K->(P->A)->(P->A)) (act':K->(Q->A)->(Q->A)) x1 y0.
        FINITE(group_carrier G) /\
        group_action G xs a /\ group_action G ys b /\
        (!gm fn. gm IN group_carrier G
                 ==> act gm fn =
                     RESTRICTION xs (\x. fn (a (group_inv G gm) x))) /\
        (!gm fn. gm IN group_carrier G
                 ==> act' gm fn =
                     RESTRICTION ys (\y. fn (b (group_inv G gm) y))) /\
        x1 IN xs /\ y0 IN ys
        ==> group_module_homomorphism k G
             (product_module xs (\x:P. ring_module k),
              product_module ys (\y:Q. ring_module k))
             (act,act')
             (orbital_sum k G a b ys x1 y0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (fun th -> let c = CONJUNCTS(REWRITE_RULE[group_action] th) in
              LABEL_TAC "ac" (el 0 c) THEN LABEL_TAC "am" (el 2 c))
   (CONJUNCTS_THEN2
     (fun th -> let c = CONJUNCTS(REWRITE_RULE[group_action] th) in
                ASSUME_TAC th THEN LABEL_TAC "bc" (el 0 c) THEN
                LABEL_TAC "bm" (el 2 c))
     (CONJUNCTS_THEN2 (LABEL_TAC "act") (CONJUNCTS_THEN2 (LABEL_TAC "act'")
       STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `(!y:Q. FINITE {t:K | t IN group_carrier G /\ b t (y0:Q) = y}) /\
    (!t:K. t IN group_carrier G ==> (a:K->P->P) t x1 IN xs)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS;
              orbital_sum; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `fn:P->A` THEN STRIP_TAC THEN X_GEN_TAC `y:Q` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; RING_SUM];
    MAP_EVERY X_GEN_TAC [`fn:P->A`; `fm:P->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:Q` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:A`; `fn:P->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:Q` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`gm:K`; `fn:P->A`] THEN STRIP_TAC THEN
  USE_THEN "act" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "act'" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:Q` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv G (gm:K) IN group_carrier G /\
    (b:K->Q->Q) (group_inv G gm) y IN ys /\
    b gm (b (group_inv G gm) y) = y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC GROUP_ACTION_RINV THEN
    EXISTS_TAC `ys:Q->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\t:K. group_mul G (group_inv G gm) t`; `\t:K. group_mul G gm t`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN X_GEN_TAC `t:K` THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV;
               GROUP_MUL_LID; RESTRICTION]);;

(* The sum over x1 of the composites of the orbital sums from xs to ys and   *)
(* back is the sum over the s of G and the t with t y0 = s y0 of the values  *)
(* at t s^-1 y.                                                              *)

let ORBITAL_SUM_COMPOSE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (ys:Q->bool) (a:K->P->P)
    (b:K->Q->Q) y0 fn y.
        FINITE(group_carrier G) /\ FINITE xs /\
        group_action G xs a /\ group_action G ys b /\ y0 IN ys /\ y IN xs
        ==> ring_sum k xs
              (\x1. orbital_sum k G b a xs y0 x1
                      (orbital_sum k G a b ys x1 y0 fn) y) =
            ring_sum k (group_carrier G)
              (\s. ring_sum k {t | t IN group_carrier G /\ b t y0 = b s y0}
                     (\t. fn (a t (a (group_inv G s) y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ph = \s:K. ring_sum k
                {t:K | t IN group_carrier G /\ (b:K->Q->Q) t y0 = b s y0}
                (\t. (fn:P->A) ((a:K->P->P) t (a (group_inv G s) y)))` THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (xs:P->bool)
     (\x1. ring_sum k
            {s:K | s IN group_carrier G /\
                   (a:K->P->P) (group_inv G s) y = x1} (ph:K->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x1:P` THEN DISCH_TAC THEN
    REWRITE_TAC[orbital_sum] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `{s:K | s IN group_carrier G /\ (a:K->P->P) s x1 = y} =
      {s | s IN group_carrier G /\ a (group_inv G s) y = x1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `s:K` THEN
      ASM_CASES_TAC `(s:K) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      EQ_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_ACTION_RINV THEN EXISTS_TAC `xs:P->bool` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `s:K` THEN STRIP_TAC THEN EXPAND_TAC "ph" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:K->Q->Q) s y0 IN ys` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_action]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\s:K. (a:K->P->P) (group_inv G s) y`; `ph:K->A`;
    `group_carrier(G:K group)`] RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `s:K` THEN
    DISCH_TAC THEN ASM_SMT_TAC[group_action; GROUP_INV];
    X_GEN_TAC `x1:P` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{s:K | s IN group_carrier G /\ (a:K->P->P) (group_inv G s) y = x1} =
      {}`
     (fun th -> REWRITE_TAC[th; RING_SUM_CLAUSES]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[]]);;

(* ========================================================================= *)
(* The first cohomology through crossed homomorphisms: a class that every    *)
(* psi j kills is killed by n u, when n u = c (the sum of the phj j o psi j) *)
(* for homomorphisms psi j, phj j, u of modules of G. If psi j o f is the    *)
(* principal crossed homomorphism of a j for every j, then n (u o f) is that *)
(* of c (the sum of the phj j (a j)).                                        *)
(* ========================================================================= *)

let MLXQ_H1_MAP_SUM_KILLED = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (act':K->C->C) (J:I->bool) (psi:I->B->C) (phj:I->C->B)
    (u:B->B) n c xc.
        group_module r G M act /\ group_module r G N act' /\ FINITE J /\
        (!j. j IN J
             ==> group_module_homomorphism r G (M,N) (act,act') (psi j) /\
                 group_module_homomorphism r G (N,M) (act',act) (phj j)) /\
        group_module_homomorphism r G (M,M) (act,act) u /\
        n IN ring_carrier r /\ c IN ring_carrier r /\
        (!x. x IN group_carrier(FST M)
             ==> SND M n (u x) =
                 SND M c (group_sum (FST M) J (\j. phj j (psi j x)))) /\
        xc IN group_carrier(FST(hcoh_h1_space G M act)) /\
        (!j. j IN J
             ==> hcoh_h1_map G N act' (psi j) xc =
                 group_id(FST(hcoh_h1_space G N act')))
        ==> SND(hcoh_h1_space G M act) n (hcoh_h1_map G M act u xc) =
            group_id(FST(hcoh_h1_space G M act))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fac")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kill")))))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `xc:(K->B)->bool`] MLCOEFF_H1_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `!j:I. j IN J
          ==> ?a. a IN group_carrier(FST(N:C group#(A->C->C))) /\
                  !s:K. s IN group_carrier G
                        ==> (psi:I->B->C) j ((f:K->B) s) =
                            group_div (FST N) ((act':K->C->C) s a) a`
  MP_TAC THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    mlxq_use "kill" [`j:I`] THEN mlxq_use "hom" [`j:I`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
      `(psi:I->B->C) j`; `f:K->B`] MLCOEFF_H1_MAP_H1PI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
      `RESTRICTION (group_carrier G) (\s:K. (psi:I->B->C) j ((f:K->B) s))`]
     MLCOEFF_H1PI_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:C` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `s:K` THEN
    ASM_CASES_TAC `(s:K) IN group_carrier G` THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `aj:I->C` (LABEL_TAC "aj")) THEN
  SUBGOAL_THEN
   `abelian_group(FST(M:B group#(A->B->B))) /\ module r M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "clo" (el 1 cs) THEN LABEL_TAC "asm" (el 7 cs)) THEN
  SUBGOAL_THEN
   `!j:I. j IN J
          ==> (phj:I->C->B) j ((aj:I->C) j) IN
              group_carrier(FST(M:B group#(A->B->B))) /\
              !s:K. s IN group_carrier G
                    ==> phj j ((psi:I->B->C) j ((f:K->B) s)) =
                        group_div (FST M) ((act:K->B->B) s (phj j (aj j)))
                                          (phj j (aj j))`
  (LABEL_TAC "pj") THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    mlxq_use "aj" [`j:I`] THEN mlxq_use "hom" [`j:I`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES o
      CONJUNCT2) THEN
    DISCH_THEN(fun th -> let cs = CONJUNCTS th in
      LABEL_TAC "p1" (el 0 cs) THEN LABEL_TAC "p5" (el 4 cs) THEN
      LABEL_TAC "p7" (el 6 cs)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ajs")) THEN
    CONJ_TAC THENL
     [USE_THEN "p1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    USE_THEN "ajs" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN
     `(act':K->C->C) s ((aj:I->C) j) IN
      group_carrier(FST(N:C group#(A->C->C)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                     `act':K->C->C`] GROUP_MODULE_ACTION) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "p5" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "p7" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `S0 = group_sum (FST(M:B group#(A->B->B))) (J:I->bool)
                   (\j. (phj:I->C->B) j ((aj:I->C) j))` THEN
  SUBGOAL_THEN `(S0:B) IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [EXPAND_TAC "S0" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `act:K->B->B`; `u:B->B`; `f:K->B`]
   MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `n:A`;
    `RESTRICTION (group_carrier G) (\s:K. (u:B->B) ((f:K->B) s))`]
   MLCOEFF_H1PI_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `RESTRICTION (group_carrier G)
      (\s:K. SND (M:B group#(A->B->B)) n
              (RESTRICTION (group_carrier G)
                (\s:K. (u:B->B) ((f:K->B) s)) s))`]
   MLCOEFF_H1PI_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `SND (M:B group#(A->B->B)) (c:A) (S0:B)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_SMUL_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `(f:K->B) s IN group_carrier(FST(M:B group#(A->B->B))) /\
    (act:K->B->B) s S0 IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CROSSED_HOMOMORPHISMS_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`G:K group`; `act:K->B->B`] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "fac" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "asm" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(MATCH_MP MODULE_SMUL_DIV (GEN_REWRITE_RULE RAND_CONV [GSYM PAIR]
    (ASSUME `module r (M:B group#(A->B->B))`))) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!j:I. j IN J
          ==> (phj:I->C->B) j ((aj:I->C) j) IN
              group_carrier(FST(M:B group#(A->B->B))) /\
              (act:K->B->B) s (phj j (aj j)) IN group_carrier(FST M)`
  (LABEL_TAC "pm") THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    mlxq_use "pj" [`j:I`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (J:I->bool)
     (\j. group_mul (FST M) ((act:K->B->B) s ((phj:I->C->B) j ((aj:I->C) j)))
                            (group_inv (FST M) (phj j (aj j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM group_div] THEN
    mlxq_use "pj" [`j:I`] THEN
    DISCH_THEN(MP_TAC o SPEC `s:K` o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `J:I->bool`;
    `\j:I. (act:K->B->B) s ((phj:I->C->B) j ((aj:I->C) j))`;
    `\j:I. group_inv (FST(M:B group#(A->B->B)))
                     ((phj:I->C->B) j ((aj:I->C) j))`]
   ABELIAN_GROUP_SUM_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_div] THEN BINOP_TAC THENL
   [EXPAND_TAC "S0" THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `s:K`;
      `J:I->bool`; `\j:I. (phj:I->C->B) j ((aj:I->C) j)`]
     GROUP_MODULE_ACTION_GROUP_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    EXPAND_TAC "S0" THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `J:I->bool`;
      `\j:I. (phj:I->C->B) j ((aj:I->C) j)`] ABELIAN_GROUP_SUM_INV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT]]);;

(* ========================================================================= *)
(* 2. ONE PRIME. For a finite field f with q elements, a subgroup h of its   *)
(* units and a module of GL2(f) on which the scalar matrices act trivially:  *)
(* the sum of the translates under B_h = gl2_borel_subgroup f h is q - 1     *)
(* times the sum e_K under the affine subgroup (MLXQ_BOREL_SUM), and         *)
(*   (q + 1) (the sum over g in GL2(f) and b in B_h of g b g^-1 x)           *)
(*     = (q - 1) |GL2(f)| (the central element at x)                         *)
(* (MLXQ_AFFINE_SUM_AVERAGE): the central element is e_K + the sum of the    *)
(* s_t e_K s_t^-1 and commutes with the group, so |GL2(f)| times it is       *)
(* q + 1 times the sum of the g e_K g^-1.                                    *)
(* ========================================================================= *)

let MLXQ_SCALAR_AFFINE_MUL = prove
 (`!(f:B ring) d a b.
        d IN ring_carrier f /\ a IN ring_carrier f /\ b IN ring_carrier f
        ==> ring_matrix_mul f (ring_mat2 d (ring_0 f) (ring_0 f) d)
                              (ring_mat2 a b (ring_0 f) (ring_1 f)) =
            ring_mat2 (ring_mul f a d) (ring_mul f d b) (ring_0 f) d`,
  REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC);;

let MLXQ_SCALAR_AFFINE_DIV = prove
 (`!(f:A ring) a b d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_matrix_mul f
             (ring_mat2 d (ring_0 f) (ring_0 f) d)
             (ring_mat2 a (ring_div f b d) (ring_0 f) (ring_1 f)) =
            ring_mat2 (ring_mul f a d) b (ring_0 f) d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_DIV; RING_0; RING_1;
               RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN FIELD_TAC);;

(* B_h is the set of the products of a scalar matrix and a matrix of K.      *)

let MLXQ_BOREL_PARAMETRIZATION = prove
 (`!(f:B ring) h.
        field f /\ h subgroup_of unit_group f
        ==> gl2_borel_subgroup f h =
            IMAGE (\(d,m). ring_matrix_mul f
                             (ring_mat2 d (ring_0 f) (ring_0 f) d) m)
                  {d,m | ring_unit f d /\ m IN gl2_affine_subgroup f h}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a:B. a IN h ==> a IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:B->bool) subgroup_of unit_group f` THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[gl2_borel_subgroup; gl2_affine_subgroup; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B^2^2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
     (X_CHOOSE_THEN `d:B`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
    MP_TAC(ISPECL [`f:B ring`; `d:B`] FIELD_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`d:B`; `ring_mat2 a (ring_div f b d) (ring_0 f) (ring_1 f):B^2^2`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLXQ_SCALAR_AFFINE_DIV THEN
      ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [`a:B`; `ring_div f b d:B`] THEN
      ASM_SIMP_TAC[RING_DIV]];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:B`; `m:B^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MAP_EVERY EXISTS_TAC [`a:B`; `ring_mul f d b:B`; `d:B`] THEN
    ASM_SIMP_TAC[RING_MUL; MLXQ_SCALAR_AFFINE_MUL]]);;

let MLXQ_SCALAR_AFFINE_INJECTIVE = prove
 (`!(f:B ring) h d m d' m'.
        h subgroup_of unit_group f /\
        ring_unit f d /\ m IN gl2_affine_subgroup f h /\
        ring_unit f d' /\ m' IN gl2_affine_subgroup f h /\
        ring_matrix_mul f (ring_mat2 d (ring_0 f) (ring_0 f) d) m =
        ring_matrix_mul f (ring_mat2 d' (ring_0 f) (ring_0 f) d') m'
        ==> d = d' /\ m = m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(e:B) (k:B^2^2).
        ring_unit f e /\ k IN gl2_affine_subgroup f h
        ==> (ring_matrix_mul f (ring_mat2 e (ring_0 f) (ring_0 f) e) k)$2$2 =
            e /\
            ring_mat2 e (ring_0 f) (ring_0 f) e IN
            group_carrier(general_linear_group f) /\
            k IN group_carrier(general_linear_group f)`
  (LABEL_TAC "c") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[gl2_affine_subgroup; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B`
     (X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
    SUBGOAL_THEN
     `ring_unit f (a:B) /\ a IN ring_carrier f /\ (e:B) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(h:B->bool) subgroup_of unit_group f` THEN
      REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
      ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MLXQ_SCALAR_AFFINE_MUL; RING_MAT2_COMPONENT;
                 IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE;
                 IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `d:B = d'` SUBST_ALL_TAC THENL
   [mlxq_use "c" [`d:B`; `m:B^2^2`] THEN mlxq_use "c" [`d':B`; `m':B^2^2`] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  mlxq_use "c" [`d':B`; `m:B^2^2`] THEN mlxq_use "c" [`d':B`; `m':B^2^2`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (f:B ring):(B^2^2)group`;
    `ring_mat2 d' (ring_0 f) (ring_0 f) (d':B):B^2^2`; `m:B^2^2`;
    `m':B^2^2`] GROUP_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

(* The sum of the translates under B_h, where the scalar matrices act        *)
(* trivially, is q - 1 times the sum under the affine subgroup.              *)

let MLXQ_BOREL_SUM = prove
 (`!(r:A ring) (f:B ring) h (M:C group#(A->C->C)) act y.
        field f /\ FINITE(ring_carrier f) /\ h subgroup_of unit_group f /\
        group_module r (general_linear_group f) M act /\
        (!d x. ring_unit f d /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 d (ring_0 f) (ring_0 f) d) x = x) /\
        y IN group_carrier(FST M)
        ==> group_sum (FST M) (gl2_borel_subgroup f h) (\m. act m y) =
            group_pow (FST M)
             (group_sum (FST M) (gl2_affine_subgroup f h) (\m. act m y))
             (CARD(ring_carrier f) - 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fz") ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "clo" (el 1 cs) THEN LABEL_TAC "amul" (el 3 cs)) THEN
  ASM_SIMP_TAC[MLXQ_BOREL_PARAMETRIZATION] THEN
  SUBGOAL_THEN
   `FINITE {d:B | ring_unit f d} /\
    FINITE(gl2_affine_subgroup (f:B ring) h) /\
    (!m. m IN gl2_affine_subgroup f h
         ==> m IN group_carrier(general_linear_group f)) /\
    (!d:B. ring_unit f d
           ==> ring_mat2 d (ring_0 f) (ring_0 f) d IN
               group_carrier(general_linear_group f))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GL2_AFFINE_SUBGROUP] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier(f:B ring)` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      MATCH_MP_TAC GL2_AFFINE_SUBGROUP THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `d:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
                   RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:C group#(A->C->C))`;
    `\(d:B) (m:B^2^2). ring_matrix_mul f
                         (ring_mat2 d (ring_0 f) (ring_0 f) d) m`;
    `{d:B | ring_unit f d}`; `gl2_affine_subgroup (f:B ring) h`;
    `\m:B^2^2. (act:B^2^2->C->C) m y`]
   ABELIAN_GROUP_SUM_IMAGE_PAIRS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`f:B ring`; `h:B->bool`; `i:B`; `j:B^2^2`; `i':B`;
                     `j':B^2^2`] MLXQ_SCALAR_AFFINE_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `general_linear_group (f:B ring):(B^2^2)group`
        GROUP_MUL) THEN
      REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:C group#(A->C->C))) {d:B | ring_unit f d}
     (\d. group_pow (FST M)
           (group_sum (FST M) (gl2_affine_subgroup f h)
                      (\m. (act:B^2^2->C->C) m y)) 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    SIMP_TAC[GROUP_POW_1; GROUP_SUM] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `m:B^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "amul" (MP_TAC o SPECL
     [`ring_mat2 d (ring_0 f) (ring_0 f) (d:B):B^2^2`; `m:B^2^2`; `y:C`]) THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "fz" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:C group#(A->C->C))`;
    `group_sum (FST(M:C group#(A->C->C))) (gl2_affine_subgroup f h)
               (\m. (act:B^2^2->C->C) m y)`;
    `\d:B. 1`; `{d:B | ring_unit f d}`] ABELIAN_GROUP_SUM_POW_NSUM) THEN
  ASM_REWRITE_TAC[GROUP_SUM] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES] THEN
  SUBGOAL_THEN `{d:B | ring_unit f d} = ring_carrier f DELETE ring_0 f`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ASM_SIMP_TAC[CARD_DELETE; RING_0]]);;

let MLXQ_BOREL_SUBSET = prove
 (`!(f:B ring) h.
        h subgroup_of unit_group f
        ==> gl2_borel_subgroup f h SUBSET
            group_carrier(general_linear_group f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[gl2_borel_subgroup; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `d:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit f (a:B) /\ a IN ring_carrier f /\ (d:B) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL;
               RING_MUL_RZERO; RING_SUB_RZERO; RING_UNIT_MUL]);;

(* A sum over a group is invariant under the translation on the right by an  *)
(* element of the group.                                                     *)

let MLXQ_GROUP_SUM_RIGHT_TRANSLATION = prove
 (`!(W:C group) (G:K group) (u:K->C) c.
        abelian_group W /\ c IN group_carrier G
        ==> group_sum W (group_carrier G) (\gg. u (group_mul G gg c)) =
            group_sum W (group_carrier G) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`W:C group`; `\gg:K. group_mul G gg (c:K)`; `u:K->C`;
    `group_carrier(G:K group)`] GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GROUP_MUL_RCANCEL];
    REWRITE_TAC[o_DEF]] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:K` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    DISCH_TAC THEN EXISTS_TAC `group_mul G y (group_inv G (c:K))` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_RID]]);;

(* THE AVERAGE: q + 1 times the sum over g in GL2(f) and b in B_h of the     *)
(* g b g^-1 x is (q - 1) |GL2(f)| times the central element at x.            *)

let MLXQ_AFFINE_SUM_AVERAGE = prove
 (`!(r:A ring) (f:B ring) h (M:C group#(A->C->C)) act x.
        field f /\ FINITE(ring_carrier f) /\ h subgroup_of unit_group f /\
        group_module r (general_linear_group f) M act /\
        (!d y. ring_unit f d /\ y IN group_carrier(FST M)
               ==> act (ring_mat2 d (ring_0 f) (ring_0 f) d) y = y) /\
        x IN group_carrier(FST M)
        ==> group_pow (FST M)
             (group_sum (FST M) (group_carrier(general_linear_group f))
               (\gg. group_sum (FST M) (gl2_borel_subgroup f h)
                     (\b. act gg (act b
                           (act (group_inv (general_linear_group f) gg) x)))))
             (CARD(ring_carrier f) + 1) =
            group_pow (FST M) (gl2_affine_sum f h (FST M) act x)
             ((CARD(ring_carrier f) - 1) *
              CARD(group_carrier(general_linear_group f:(B^2^2)group)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fz") ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "clo" (el 1 cs) THEN LABEL_TAC "aid" (el 2 cs) THEN
    LABEL_TAC "amul" (el 3 cs)) THEN
  SUBGOAL_THEN
   `!gg:B^2^2. gg IN group_carrier(general_linear_group f)
              ==> group_homomorphism
                   (FST(M:C group#(A->C->C)),FST M) ((act:B^2^2->C->C) gg)`
  (LABEL_TAC "ahom") THENL
   [UNDISCH_TAC
     `group_module r (general_linear_group (f:B ring))
        (M:C group#(A->C->C)) (act:B^2^2->C->C)` THEN
    REWRITE_TAC[group_module; MODULE_HOMOMORPHISM_GEN] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `eK = \z:C. group_sum (FST(M:C group#(A->C->C)))
                 (gl2_affine_subgroup (f:B ring) h)
                 (\m. (act:B^2^2->C->C) m z)` THEN
  ABBREV_TAC
   `Eg = \gg:B^2^2. (act:B^2^2->C->C) gg
          ((eK:C->C) (act (group_inv (general_linear_group f) gg) x))` THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(general_linear_group (f:B ring):(B^2^2)group)) /\
    FINITE(gl2_borel_subgroup (f:B ring) h) /\
    (!b. b IN gl2_borel_subgroup f h
         ==> b IN group_carrier(general_linear_group f)) /\
    (!z:C. (eK:C->C) z IN group_carrier(FST(M:C group#(A->C->C))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:B ring`; `h:B->bool`] MLXQ_BOREL_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier(general_linear_group (f:B ring):(B^2^2)group)` THEN
      ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP];
      ASM_REWRITE_TAC[GSYM SUBSET];
      EXPAND_TAC "eK" THEN REWRITE_TAC[GROUP_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg:B^2^2.
        gg IN group_carrier(general_linear_group f)
        ==> group_inv (general_linear_group f) gg IN
            group_carrier(general_linear_group f) /\
            (act:B^2^2->C->C) (group_inv (general_linear_group f) gg) x IN
            group_carrier(FST(M:C group#(A->C->C))) /\
            act gg (act (group_inv (general_linear_group f) gg) x) = x /\
            (Eg:B^2^2->C) gg IN group_carrier(FST M)`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `gg:B^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_inv (general_linear_group f) (gg:B^2^2) IN
      group_carrier(general_linear_group f)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    EXPAND_TAC "Eg" THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_ACTION_RINV THEN
    EXISTS_TAC `group_carrier(FST(M:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_module r (general_linear_group (f:B ring))
        (M:C group#(A->C->C)) (act:B^2^2->C->C)` THEN
    SIMP_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg:B^2^2.
        gg IN group_carrier(general_linear_group f)
        ==> group_sum (FST(M:C group#(A->C->C)))
              (gl2_borel_subgroup (f:B ring) h)
              (\b. (act:B^2^2->C->C) gg
                     (act b (act (group_inv (general_linear_group f) gg) x))) =
            group_pow (FST M) ((Eg:B^2^2->C) gg) (CARD(ring_carrier f) - 1)`
  (LABEL_TAC "s1") THENL
   [X_GEN_TAC `gg:B^2^2` THEN DISCH_TAC THEN
    mlxq_use "inv" [`gg:B^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
      `M:C group#(A->C->C)`; `act:B^2^2->C->C`; `gg:B^2^2`;
      `gl2_borel_subgroup (f:B ring) h`;
      `\b:B^2^2. (act:B^2^2->C->C) b
                   (act (group_inv (general_linear_group f) gg) x)`]
     GROUP_MODULE_ACTION_GROUP_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "clo" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:B->bool`; `M:C group#(A->C->C)`;
      `act:B^2^2->C->C`;
      `(act:B^2^2->C->C) (group_inv (general_linear_group f) gg) x`]
     MLXQ_BOREL_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "Eg" THEN EXPAND_TAC "eK" THEN REWRITE_TAC[] THEN
    mlxq_use "ahom" [`gg:B^2^2`] THEN
    DISCH_THEN(fun th ->
      SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_SUM]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(M:C group#(A->C->C)))
      (group_carrier(general_linear_group f))
      (\gg. group_sum (FST M) (gl2_borel_subgroup (f:B ring) h)
            (\b. (act:B^2^2->C->C) gg
                   (act b (act (group_inv (general_linear_group f) gg) x)))) =
    group_pow (FST M)
     (group_sum (FST M) (group_carrier(general_linear_group f))
                (Eg:B^2^2->C))
     (CARD(ring_carrier f) - 1)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (FST(M:C group#(A->C->C)))
       (group_carrier(general_linear_group (f:B ring)))
       (\gg. group_pow (FST M) ((Eg:B^2^2->C) gg)
                      (CARD(ring_carrier f) - 1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC ABELIAN_GROUP_SUM_POW THEN
      ASM_SIMP_TAC[FINITE_RESTRICT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:C. z IN group_carrier(FST(M:C group#(A->C->C)))
          ==> gl2_affine_sum (f:B ring) h (FST M) (act:B^2^2->C->C) z =
              group_mul (FST M) ((eK:C->C) z)
               (group_sum (FST M) (ring_carrier f)
                 (\t. act (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f))
                       (eK (act (ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f)
                                           (ring_neg f t)) z))))`
  (LABEL_TAC "cj") THENL
   [EXPAND_TAC "eK" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GL2_AFFINE_SUM_CONJUGATES THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B. t IN ring_carrier f
          ==> ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f) IN
              group_carrier(general_linear_group f) /\
              ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f) (ring_neg f t) IN
              group_carrier(general_linear_group f) /\
              group_inv (general_linear_group f)
                (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f)) =
              ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f) (ring_neg f t)`
  (LABEL_TAC "wt") THENL
   [X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `t:B`] GL2_WEYL_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:B->bool`; `M:C group#(A->C->C)`;
                 `act:B^2^2->C->C`] GL2_AFFINE_SUM_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "xh" o last o CONJUNCTS o
    MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  SUBGOAL_THEN
   `!gg:B^2^2.
        gg IN group_carrier(general_linear_group f)
        ==> gl2_affine_sum (f:B ring) h (FST(M:C group#(A->C->C)))
              (act:B^2^2->C->C) x =
            group_mul (FST M) ((Eg:B^2^2->C) gg)
             (group_sum (FST M) (ring_carrier f)
               (\t. Eg (group_mul (general_linear_group f) gg
                        (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f)))))`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `gg:B^2^2` THEN DISCH_TAC THEN
    mlxq_use "inv" [`gg:B^2^2`] THEN STRIP_TAC THEN
    mlxq_use "xh"
     [`gg:B^2^2`;
      `(act:B^2^2->C->C) (group_inv (general_linear_group f) gg) x`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    mlxq_use "cj"
     [`(act:B^2^2->C->C) (group_inv (general_linear_group f) gg) x`] THEN
    DISCH_THEN SUBST1_TAC THEN
    mlxq_use "ahom" [`gg:B^2^2`] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_SUM]) THEN
    BINOP_TAC THENL
     [EXPAND_TAC "Eg" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
      `M:C group#(A->C->C)`; `act:B^2^2->C->C`; `gg:B^2^2`;
      `ring_carrier(f:B ring)`;
      `\t:B. (act:B^2^2->C->C)
              (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f))
              ((eK:C->C)
               (act (ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f)
                               (ring_neg f t))
                    (act (group_inv (general_linear_group f) gg) x)))`]
     GROUP_MODULE_ACTION_GROUP_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "clo" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    mlxq_use "wt" [`t:B`] THEN
    STRIP_TAC THEN EXPAND_TAC "Eg" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL] THEN
    USE_THEN "amul" (fun th -> ASM_SIMP_TAC[th; GROUP_INV; GROUP_MUL]);
    ALL_TAC] THEN
  ABBREV_TAC
   `Es = group_sum (FST(M:C group#(A->C->C)))
           (group_carrier(general_linear_group (f:B ring))) (Eg:B^2^2->C)` THEN
  SUBGOAL_THEN
   `(Es:C) IN group_carrier(FST(M:C group#(A->C->C))) /\
    gl2_affine_sum (f:B ring) h (FST M) (act:B^2^2->C->C) x IN
    group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "Es" THEN REWRITE_TAC[GROUP_SUM];
      USE_THEN "cj" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_SUM])];
    ALL_TAC] THEN
  ABBREV_TAC
   `X0 = gl2_affine_sum (f:B ring) h (FST(M:C group#(A->C->C)))
                        (act:B^2^2->C->C) x` THEN
  REMOVE_THEN "pt" (fun pt ->
  SUBGOAL_THEN
   `group_pow (FST(M:C group#(A->C->C))) (X0:C)
      (CARD(group_carrier(general_linear_group f:(B^2^2)group))) =
    group_pow (FST M) (Es:C) (CARD(ring_carrier f) + 1)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (FST(M:C group#(A->C->C)))
       (group_carrier(general_linear_group (f:B ring)))
       (\gg:B^2^2. group_mul (FST M) ((Eg:B^2^2->C) gg)
           (group_sum (FST M) (ring_carrier f)
             (\t. Eg (group_mul (general_linear_group f) gg
                      (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f))))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FST(M:C group#(A->C->C))`; `X0:C`; `\gg:B^2^2. 1`;
        `group_carrier(general_linear_group (f:B ring):(B^2^2)group)`]
       ABELIAN_GROUP_SUM_POW_NSUM) THEN
      ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES; GROUP_POW_1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `gg:B^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC pt THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(M:C group#(A->C->C))`;
      `group_carrier(general_linear_group (f:B ring):(B^2^2)group)`;
      `Eg:B^2^2->C`;
      `\gg:B^2^2. group_sum (FST(M:C group#(A->C->C))) (ring_carrier f)
          (\t:B. (Eg:B^2^2->C) (group_mul (general_linear_group f) gg
                   (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f))))`]
     ABELIAN_GROUP_SUM_MUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_SUM]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD1; group_pow] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`FST(M:C group#(A->C->C))`;
      `group_carrier(general_linear_group (f:B ring):(B^2^2)group)`;
      `ring_carrier(f:B ring)`;
      `\(gg:B^2^2) (t:B). (Eg:B^2^2->C) (group_mul (general_linear_group f) gg
                           (ring_mat2 t (ring_1 f) (ring_1 f) (ring_0 f)))`]
     ABELIAN_GROUP_SUM_SWAP) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:C group#(A->C->C))) (ring_carrier(f:B ring))
                (\t:B. group_pow (FST M) (Es:C) 1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_POW_1] THEN EXPAND_TAC "Es" THEN
      MATCH_MP_TAC MLXQ_GROUP_SUM_RIGHT_TRANSLATION THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`FST(M:C group#(A->C->C))`; `Es:C`; `\t:B. 1`;
        `ring_carrier(f:B ring)`] ABELIAN_GROUP_SUM_POW_NSUM) THEN
      ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES]];
    ALL_TAC]) THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [MULT_SYM] THEN
  ASM_SIMP_TAC[GROUP_POW_MUL]);;

(* B_h is a subgroup of GL2(f).                                              *)

let MLXQ_BOREL_SUBGROUP = prove
 (`!(f:B ring) h.
        h subgroup_of unit_group f
        ==> gl2_borel_subgroup f h subgroup_of general_linear_group f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MLXQ_BOREL_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hu") (CONJUNCTS_THEN2
   (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "hi") (LABEL_TAC "hm")))) THEN
  REWRITE_TAC[subgroup_of] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[gl2_borel_subgroup; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM; RING_MATRIX_1_MAT2] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_0 f:B`; `ring_1 f:B`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_UNIT_1; RING_MUL_LID];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit f (a:B) /\ a IN ring_carrier f /\ (d:B) IN ring_carrier f /\
      ring_inv f a IN h /\ ring_inv f a IN ring_carrier f /\
      ring_inv f d IN ring_carrier f /\ ring_unit f (ring_inv f a) /\
      ring_unit f (ring_inv f d) /\
      ring_mul f a (ring_inv f a) = ring_1 f /\
      ring_mul f d (ring_inv f d) = ring_1 f`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_UNIT_INV;
                   RING_MUL_RINV];
      ALL_TAC] THEN
    ABBREV_TAC `ai:B = ring_inv f a` THEN POP_ASSUM(K ALL_TAC) THEN
    ABBREV_TAC `di:B = ring_inv f d` THEN POP_ASSUM(K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ai:B`;
      `ring_neg f (ring_mul f (ring_mul f ai di) (ring_mul f b di)):B`;
      `di:B`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN
    REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_MUL; RING_NEG;
                 RING_MUL; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    RING_MAT2_EQ_TAC;
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    X_GEN_TAC `a':B` THEN DISCH_TAC THEN X_GEN_TAC `b':B` THEN DISCH_TAC THEN
    X_GEN_TAC `d':B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:B) IN ring_carrier f /\ (a':B) IN ring_carrier f /\
      (d:B) IN ring_carrier f /\ (d':B) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f a a':B`;
      `ring_add f (ring_mul f (ring_mul f a d) b') (ring_mul f b d'):B`;
      `ring_mul f d d':B`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_UNIT_MUL] THEN RING_MAT2_EQ_TAC]);;

(* The functions on a set: a sum and a multiple in the module of the         *)
(* functions, at a point.                                                    *)

let MLXQ_PERMUTATION_SUM_POINT = prove
 (`!(k:A ring) (xs:P->bool) (s:I->bool) (u:I->P->A) y.
        FINITE s /\
        (!i. i IN s
             ==> u i IN group_carrier
                         (FST(product_module xs (\x:P. ring_module k)))) /\
        y IN xs
        ==> group_sum (FST(product_module xs (\x:P. ring_module k))) s u y =
            ring_sum k s (\i. u i y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[product_module; ring_module; FST] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`xs:P->bool`; `\x:P. ring_additive_group (k:A ring)`; `s:I->bool`;
    `u:I->P->A`; `y:P`] GROUP_SUM_PRODUCT_GROUP_COMPONENT) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP]);;

let MLXQ_PERMUTATION_POW_POINT = prove
 (`!(k:A ring) (xs:P->bool) (fn:P->A) n y.
        fn IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        y IN xs
        ==> group_pow (FST(product_module xs (\x:P. ring_module k))) fn n y =
            ring_mul k (ring_of_num k n) (fn y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module k (product_module xs (\x:P. ring_module (k:A ring)))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `fn:P->A`] o
    MATCH_MP MODULE_OF_NUM_SMUL o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; RESTRICTION]);;

(* THE AVERAGE ON FUNCTIONS. GL2(f) acts on a set xs, the scalar matrices    *)
(* trivially; fn a function on xs with values in a ring k, y a point: q + 1  *)
(* times the sum, over s in GL2(f) and the t with t B_h = s B_h, of the      *)
(* fn(t s^-1 y) is (q - 1) |GL2(f)| times the central element of fn at y.    *)

let MLXQ_AFFINE_SUM_AVERAGE_POINT = prove
 (`!(k:A ring) (f:B ring) h (xs:P->bool) (a:B^2^2->P->P) act fn y.
        field f /\ FINITE(ring_carrier f) /\ h subgroup_of unit_group f /\
        group_action (general_linear_group f) xs a /\
        (!gm fm. gm IN group_carrier(general_linear_group f)
                 ==> act gm fm =
                     RESTRICTION xs
                      (\x. fm (a (group_inv (general_linear_group f) gm)
                                  x))) /\
        (!d x. ring_unit f d /\ x IN xs
               ==> a (ring_mat2 d (ring_0 f) (ring_0 f) d) x = x) /\
        fn IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        y IN xs
        ==> ring_mul k (ring_of_num k (CARD(ring_carrier f) + 1))
             (ring_sum k (group_carrier(general_linear_group f))
               (\s. ring_sum k
                     {t | t IN group_carrier(general_linear_group f) /\
                          left_coset (general_linear_group f) t
                            (gl2_borel_subgroup f h) =
                          left_coset (general_linear_group f) s
                            (gl2_borel_subgroup f h)}
                     (\t. fn (a t
                           (a (group_inv (general_linear_group f) s) y))))) =
            ring_mul k
             (ring_of_num k
               ((CARD(ring_carrier f) - 1) *
                CARD(group_carrier(general_linear_group f:(B^2^2)group))))
             (gl2_affine_sum f h
               (FST(product_module xs (\x:P. ring_module k))) act fn y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "act") (CONJUNCTS_THEN2 (LABEL_TAC "sc")
       STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(LABEL_TAC "ac" o CONJUNCT1 o REWRITE_RULE[group_action]) THEN
  FIRST_ASSUM(LABEL_TAC "am" o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[group_action]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:B ring):(B^2^2)group`;
    `xs:P->bool`; `a:B^2^2->P->P`; `act:B^2^2->(P->A)->(P->A)`]
   MLSHAP_PERM_GROUP_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "clo" o el 1 o CONJUNCTS o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!d fm. ring_unit f (d:B) /\
           fm IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
           ==> (act:B^2^2->(P->A)->(P->A))
                 (ring_mat2 d (ring_0 f) (ring_0 f) d) fm = fm`
  (LABEL_TAC "fz") THENL
   [MAP_EVERY X_GEN_TAC [`d:B`; `fm:P->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 d (ring_0 f) (ring_0 f) (d:B) IN
      group_carrier(general_linear_group f)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
                   RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `z:P` THEN DISCH_TAC THEN
    USE_THEN "act" (fun th -> ASM_SIMP_TAC[th; RESTRICTION]) THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `(a:B^2^2->P->P)
        (group_inv (general_linear_group f)
          (ring_mat2 d (ring_0 f) (ring_0 f) d))
        (a (ring_mat2 d (ring_0 f) (ring_0 f) d) z)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "sc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `h:B->bool`] MLXQ_BOREL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(general_linear_group (f:B ring):(B^2^2)group)) /\
    FINITE(gl2_borel_subgroup (f:B ring) h) /\
    (!b. b IN gl2_borel_subgroup f h
         ==> b IN group_carrier(general_linear_group f))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier(general_linear_group (f:B ring):(B^2^2)group)` THEN
      ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP];
      ASM_REWRITE_TAC[GSYM SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg b:B^2^2.
        gg IN group_carrier(general_linear_group f) /\
        b IN gl2_borel_subgroup f h
        ==> (act:B^2^2->(P->A)->(P->A)) gg
              (act b (act (group_inv (general_linear_group f) gg) fn)) IN
            group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
            act gg (act b (act (group_inv (general_linear_group f) gg) fn)) y =
            fn ((a:B^2^2->P->P) gg
                 (a (group_inv (general_linear_group f) b)
                    (a (group_inv (general_linear_group f) gg) y)))`
  (LABEL_TAC "val") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(b:B^2^2) IN group_carrier(general_linear_group f) /\
      group_inv (general_linear_group f) (gg:B^2^2) IN
      group_carrier(general_linear_group f) /\
      group_inv (general_linear_group f) (b:B^2^2) IN
      group_carrier(general_linear_group f)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT(USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]); ALL_TAC] THEN
    USE_THEN "act" (fun th -> ASM_SIMP_TAC[th; RESTRICTION; GROUP_INV_INV]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg:B^2^2.
        gg IN group_carrier(general_linear_group f)
        ==> group_sum (FST(product_module xs (\x:P. ring_module k)))
              (gl2_borel_subgroup f h)
              (\b. (act:B^2^2->(P->A)->(P->A)) gg
                     (act b (act (group_inv (general_linear_group f) gg) fn)))
              y =
            ring_sum k
             {t | t IN group_carrier(general_linear_group f) /\
                  left_coset (general_linear_group f) t
                    (gl2_borel_subgroup f h) =
                  left_coset (general_linear_group f) gg
                    (gl2_borel_subgroup f h)}
             (\t. fn ((a:B^2^2->P->P) t
                       (a (group_inv (general_linear_group f) gg) y)))`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `gg:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `xs:P->bool`; `gl2_borel_subgroup (f:B ring) h`;
      `\b:B^2^2. (act:B^2^2->(P->A)->(P->A)) gg
                  (act b (act (group_inv (general_linear_group f) gg) fn))`;
      `y:P`] MLXQ_PERMUTATION_SUM_POINT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `group_inv (general_linear_group f) (gg:B^2^2) IN
      group_carrier(general_linear_group f) /\
      (a:B^2^2->P->P) (group_inv (general_linear_group f) gg) y IN xs`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC
     [`\b:B^2^2. group_mul (general_linear_group f) gg
                  (group_inv (general_linear_group f) b)`;
      `\t:B^2^2. group_mul (general_linear_group f)
                  (group_inv (general_linear_group f) t) gg`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:B^2^2` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`general_linear_group (f:B ring):(B^2^2)group`;
          `gl2_borel_subgroup (f:B ring) h`; `t:B^2^2`; `gg:B^2^2`]
         LEFT_COSET_EQ) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                     GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID]];
      ALL_TAC] THEN
    X_GEN_TAC `b:B^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(b:B^2^2) IN group_carrier(general_linear_group f) /\
      group_inv (general_linear_group f) (b:B^2^2) IN
      group_carrier(general_linear_group f)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    USE_THEN "val" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "am" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL]) THEN
    MP_TAC(ISPECL
     [`general_linear_group (f:B ring):(B^2^2)group`;
      `gl2_borel_subgroup (f:B ring) h`;
      `group_mul (general_linear_group f) (gg:B^2^2)
         (group_inv (general_linear_group f) b)`; `gg:B^2^2`]
     LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                 GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:B->bool`;
                 `product_module xs (\x:P. ring_module (k:A ring))`;
                 `act:B^2^2->(P->A)->(P->A)`] GL2_AFFINE_SUM_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `fn:P->A` o CONJUNCT1 o
    MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:B ring`; `h:B->bool`;
    `product_module xs (\x:P. ring_module (k:A ring))`;
    `act:B^2^2->(P->A)->(P->A)`; `fn:P->A`] MLXQ_AFFINE_SUM_AVERAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `y:P`) THEN
  ASM_SIMP_TAC[MLXQ_PERMUTATION_POW_POINT; MLXQ_PERMUTATION_SUM_POINT;
               GROUP_SUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `gg:B^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN USE_THEN "pt" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. THE PRODUCT OF THE PRIMES OF A FINITE SET sq. The product P of the     *)
(* groups GL2(Z/q) acts on mgs_pairs sq and on the product of the sets of    *)
(* the left cosets of the groups B_q, coordinate by coordinate, and          *)
(* GL2(Z/m), m the product of sq, acts through its reductions.               *)
(* ========================================================================= *)

(* A double sum over products of finite sets, the inner sets depending on    *)
(* the outer coordinates, with one coordinate taken out.                     *)

let MLXQ_RING_SUM_CARTESIAN_INSERT2 = prove
 (`!(r:B ring) (a:K) (k:K->bool) (c:K->A->bool) (d:K->A->A->bool)
    (gg:(K->A)->(K->A)->B).
        FINITE k /\ ~(a IN k) /\
        (!i. i IN a INSERT k ==> FINITE(c i)) /\
        (!i u. i IN a INSERT k /\ u IN c i ==> FINITE(d i u)) /\
        (!s t. s IN cartesian_product (a INSERT k) c /\
               t IN cartesian_product (a INSERT k) (\i. d i (s i))
               ==> gg s t IN ring_carrier r)
        ==> ring_sum r (cartesian_product (a INSERT k) c)
              (\s. ring_sum r (cartesian_product (a INSERT k) (\i. d i (s i)))
                     (\t. gg s t)) =
            ring_sum r (c a)
              (\u. ring_sum r (d a u)
                (\v. ring_sum r (cartesian_product k c)
                  (\s. ring_sum r (cartesian_product k (\i. d i (s i)))
                    (\t. gg (\i. if i = a then u else s i)
                           (\i. if i = a then v else t i)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fc") (CONJUNCTS_THEN2 (LABEL_TAC "fd")
     (LABEL_TAC "gc"))))) THEN
  SUBGOAL_THEN
   `FINITE((c:K->A->bool) a) /\ (!i. i IN k ==> FINITE(c i)) /\
    FINITE(cartesian_product k c)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_INSERT]; DISCH_TAC] THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:B ring`; `a:K`; `k:K->bool`; `c:K->A->bool`;
    `\s:K->A. ring_sum r
       (cartesian_product (a INSERT k) (\i. (d:K->A->A->bool) i (s i)))
       (\t. (gg:(K->A)->(K->A)->B) s t)`] MLXQ_RING_SUM_CARTESIAN_INSERT) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE((d:K->A->A->bool) a u)` ASSUME_TAC THENL
   [USE_THEN "fd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product k (c:K->A->bool))
     (\s. ring_sum r ((d:K->A->A->bool) a u)
       (\v. ring_sum r (cartesian_product k (\i. d i (s i)))
         (\t. (gg:(K->A)->(K->A)->B) (\i. if i = a then u else s i)
                                    (\i. if i = a then v else t i))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`r:B ring`;
      `\(s:K->A) (v:A). ring_sum r (cartesian_product k (\i. d i (s i)))
         (\t. (gg:(K->A)->(K->A)->B) (\i. if i = a then u else s i)
                                    (\i. if i = a then v else t i))`;
      `cartesian_product k (c:K->A->bool)`; `(d:K->A->A->bool) a u`]
     RING_SUM_SWAP) THEN
    ASM_REWRITE_TAC[RING_SUM]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:K->A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\i. if i = a then u else (s:K->A) i) IN
    cartesian_product (a INSERT k) (c:K->A->bool) /\
    cartesian_product k
     (\i:K. (d:K->A->A->bool) i (if i = a then u else (s:K->A) i)) =
    cartesian_product k (\i. d i (s i))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MLXQ_CARTESIAN_UPDATE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:B ring`; `a:K`; `k:K->bool`;
    `\i:K. (d:K->A->A->bool) i (if i = a then u else (s:K->A) i)`;
    `\t:K->A. (gg:(K->A)->(K->A)->B) (\i. if i = a then u else s i) t`]
   MLXQ_RING_SUM_CARTESIAN_INSERT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(i:K = a) /\ (s:K->A) i IN c i` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[];
          UNDISCH_TAC `(s:K->A) IN cartesian_product k c` THEN
          REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      USE_THEN "fd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
      X_GEN_TAC `t:K->A` THEN DISCH_TAC THEN USE_THEN "gc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* A family of actions of the groups G i on the sets xf i gives an action    *)
(* of the product of the groups on the product of the sets.                  *)

let MLXQ_PRODUCT_GROUP_ACTION = prove
 (`!(G:I->K group) (k:I->bool) (xf:I->P->bool) (af:I->K->P->P).
        (!i. i IN k ==> group_action (G i) (xf i) (af i))
        ==> group_action (product_group k G) (cartesian_product k xf)
              (\s x. RESTRICTION k (\i. af i (s i) (x i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action; PRODUCT_GROUP] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[RESTRICTION_UNIQUE; IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* The definitions: the product of the groups GL2(Z/q), q in sq; its action  *)
(* on mgs_pairs sq; the product of the sets of the left cosets of the        *)
(* groups B_q = gl2_borel_subgroup (Z/q) (ml_xi_units p q) with its action   *)
(* and its base point; the reduction of GL2(Z/m) into the product; the       *)
(* action of GL2(Z/m) on the product of the coset sets; the orbital sums.    *)

let mlxq_group = new_definition
 `mlxq_group (sq:num->bool) =
        product_group sq
         (\q. general_linear_group (integer_mod_ring q):(int^2^2)group)`;;

let mlxq_pairs_act = new_definition
 `mlxq_pairs_act (sq:num->bool) =
        \(s:num->int^2^2) (x:num->(int^2->bool)#(int^2->bool)).
           RESTRICTION sq (\q. mgs_pairs_act q (s q) (x q))`;;

let mlxq_cosets = new_definition
 `mlxq_cosets p (sq:num->bool) =
        cartesian_product sq
         (\q. {left_coset (general_linear_group (integer_mod_ring q)) s
                 (gl2_borel_subgroup (integer_mod_ring q) (ml_xi_units p q)) |
               s | s IN group_carrier
                         (general_linear_group (integer_mod_ring q))})`;;

let mlxq_cosets_act = new_definition
 `mlxq_cosets_act (sq:num->bool) =
        \(s:num->int^2^2) (y:num->int^2^2->bool).
           RESTRICTION sq
            (\q. IMAGE (group_mul (general_linear_group (integer_mod_ring q))
                                  (s q)) (y q))`;;

let mlxq_cosets_base = new_definition
 `mlxq_cosets_base p (sq:num->bool) =
        RESTRICTION sq
         (\q. gl2_borel_subgroup (integer_mod_ring q) (ml_xi_units p q))`;;

let mlxq_red = new_definition
 `mlxq_red (sq:num->bool) (s:int^2^2) =
        RESTRICTION sq
         (\q. ring_matrix_map (ring_of_int (integer_mod_ring q)) s:int^2^2)`;;

let mlxq_cosets_acts = new_definition
 `mlxq_cosets_acts (sq:num->bool) =
        \(s:int^2^2) (y:num->int^2^2->bool).
           mlxq_cosets_act sq (mlxq_red sq s) y`;;

let mlxq_psi = new_definition
 `mlxq_psi (k:A ring) p (sq:num->bool) x1 =
        orbital_sum k (mlxq_group sq) (mlxq_pairs_act sq) (mlxq_cosets_act sq)
          (mlxq_cosets p sq) x1 (mlxq_cosets_base p sq)`;;

let mlxq_phi = new_definition
 `mlxq_phi (k:A ring) p (sq:num->bool) x1 =
        orbital_sum k (mlxq_group sq) (mlxq_cosets_act sq) (mlxq_pairs_act sq)
          (mgs_pairs sq) (mlxq_cosets_base p sq) x1`;;

(* The facts of the product: the group is finite, it acts on the two sets,   *)
(* the base point lies in the product of the coset sets, the sets are        *)
(* finite.                                                                   *)

let MLXQ_PRODUCT_FACTS = prove
 (`!sq p. FINITE sq /\ (!r. r IN sq ==> prime r)
     ==> FINITE(group_carrier(mlxq_group sq)) /\
         group_action (mlxq_group sq) (mgs_pairs sq) (mlxq_pairs_act sq) /\
         group_action (mlxq_group sq) (mlxq_cosets p sq)
                      (mlxq_cosets_act sq) /\
         mlxq_cosets_base p sq IN mlxq_cosets p sq /\
         FINITE(mgs_pairs sq) /\ FINITE(mlxq_cosets p sq)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN sq
        ==> FINITE(group_carrier
                    (general_linear_group (integer_mod_ring q)
                     :(int^2^2)group)) /\
            gl2_borel_subgroup (integer_mod_ring q) (ml_xi_units p q) SUBSET
            group_carrier(general_linear_group (integer_mod_ring q))`
  (LABEL_TAC "fq") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN ASM_MESON_TAC[PRIME_0];
      MATCH_MP_TAC MLXQ_BOREL_SUBSET THEN REWRITE_TAC[ML_XI_UNITS_SUBGROUP]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[mlxq_group; PRODUCT_GROUP] THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_SIMP_TAC[];
    REWRITE_TAC[mlxq_group; mgs_pairs; mlxq_pairs_act] THEN
    MP_TAC(ISPECL
     [`\q:num. general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `sq:num->bool`; `\q:num. ml_line_pairs q`; `\q:num. mgs_pairs_act q`]
     MLXQ_PRODUCT_GROUP_ACTION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `q:num` THEN
    DISCH_TAC THEN MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
    ASM_SIMP_TAC[mgs_torus_set];
    REWRITE_TAC[mlxq_group; mlxq_cosets; mlxq_cosets_act] THEN
    MP_TAC(ISPECL
     [`\q:num. general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `sq:num->bool`;
      `\q:num. {left_coset (general_linear_group (integer_mod_ring q)) s
                  (gl2_borel_subgroup (integer_mod_ring q)
                                      (ml_xi_units p q)) |
                s | s IN group_carrier
                          (general_linear_group (integer_mod_ring q))}`;
      `\(q:num) (s:int^2^2) (y:int^2^2->bool).
          IMAGE (group_mul (general_linear_group (integer_mod_ring q)) s) y`]
     MLXQ_PRODUCT_GROUP_ACTION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `q:num` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `gl2_borel_subgroup (integer_mod_ring q) (ml_xi_units p q)`]
     GROUP_ACTION_LEFT_COSET_MULTIPLICATION) THEN
    ASM_SIMP_TAC[o_DEF; ETA_AX];
    REWRITE_TAC[mlxq_cosets_base; mlxq_cosets;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    EXISTS_TAC
     `group_id (general_linear_group (integer_mod_ring q)):int^2^2` THEN
    REWRITE_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LEFT_COSET_ID THEN ASM_SIMP_TAC[];
    MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
    ASM_SIMP_TAC[mgs_torus_set];
    REWRITE_TAC[mlxq_cosets] THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[]]);;

(* The elements of the product with a given translate of the base point.     *)

let MLXQ_COSETS_FIBRE = prove
 (`!sq p (s:num->int^2^2).
        {t | t IN group_carrier(mlxq_group sq) /\
             mlxq_cosets_act sq t (mlxq_cosets_base p sq) =
             mlxq_cosets_act sq s (mlxq_cosets_base p sq)} =
        cartesian_product sq
         (\q. {t | t IN group_carrier
                         (general_linear_group (integer_mod_ring q)) /\
                   left_coset (general_linear_group (integer_mod_ring q)) t
                     (gl2_borel_subgroup (integer_mod_ring q)
                                         (ml_xi_units p q)) =
                   left_coset (general_linear_group (integer_mod_ring q))
                     (s q)
                     (gl2_borel_subgroup (integer_mod_ring q)
                                         (ml_xi_units p q))})`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; mlxq_group; PRODUCT_GROUP;
              IN_CARTESIAN_PRODUCT; mlxq_cosets_act; mlxq_cosets_base;
              RESTRICTION_EXTENSION; LEFT_COSET_AS_IMAGE] THEN
  X_GEN_TAC `t:num->int^2^2` THEN SIMP_TAC[RESTRICTION] THEN SMT_TAC[]);;

(* THE DOUBLE SUM over the coordinates of a subset sl of sq: the sum, over   *)
(* the s_q in GL2(Z/q) and the t_q with t_q B_q = s_q B_q (q in sl), of the  *)
(* values of fn at the point y with the coordinates y_q, q in sl, replaced   *)
(* by t_q s_q^-1 y_q.                                                        *)

let mlxq_dsum = new_definition
 `mlxq_dsum (k:A ring) p (sl:num->bool)
            (fn:(num->(int^2->bool)#(int^2->bool))->A) y =
        ring_sum k
         (cartesian_product sl
           (\q. group_carrier
                 (general_linear_group (integer_mod_ring q):(int^2^2)group)))
         (\s. ring_sum k
               (cartesian_product sl
                 (\q. {t | t IN group_carrier
                                 (general_linear_group (integer_mod_ring q)) /\
                           left_coset
                             (general_linear_group (integer_mod_ring q)) t
                             (gl2_borel_subgroup (integer_mod_ring q)
                                                 (ml_xi_units p q)) =
                           left_coset
                             (general_linear_group (integer_mod_ring q)) (s q)
                             (gl2_borel_subgroup (integer_mod_ring q)
                                                 (ml_xi_units p q))}))
               (\t. fn (\r. if r IN sl
                            then mgs_pairs_act r (t r)
                                  (mgs_pairs_act r
                                    (group_inv (general_linear_group
                                                 (integer_mod_ring r)) (s r))
                                    (y r))
                            else y r)))`;;

let MLXQ_DSUM_EMPTY = prove
 (`!(k:A ring) p fn y.
        fn y IN ring_carrier k ==> mlxq_dsum k p {} fn y = fn y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[mlxq_dsum; CARTESIAN_PRODUCT_EMPTY; NOT_IN_EMPTY;
              RING_SUM_SING; ETA_AX] THEN
  ASM_REWRITE_TAC[]);;

(* The moved point lies in mgs_pairs sq.                                     *)

let MLXQ_PAIRS_MOVE_IN = prove
 (`!sq sl (s:num->int^2^2) (t:num->int^2^2) y.
        (!r. r IN sq ==> prime r) /\ sl SUBSET sq /\
        (!r. r IN sl
             ==> s r IN group_carrier
                         (general_linear_group (integer_mod_ring r)) /\
                 t r IN group_carrier
                         (general_linear_group (integer_mod_ring r))) /\
        y IN mgs_pairs sq
        ==> (\r. if r IN sl
                 then mgs_pairs_act r (t r)
                       (mgs_pairs_act r
                         (group_inv (general_linear_group
                                      (integer_mod_ring r)) (s r))
                         (y r))
                 else y r) IN mgs_pairs sq`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_pairs; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
              SUBSET] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (general_linear_group (integer_mod_ring r))
                 (ml_line_pairs r) (mgs_pairs_act r)`
  MP_TAC THENL
   [MP_TAC(SPEC `r:num` MG_S_PAIRS_TORUS) THEN ASM_SIMP_TAC[mgs_torus_set];
    ALL_TAC] THEN
  REWRITE_TAC[group_action] THEN DISCH_THEN(LABEL_TAC "cl" o CONJUNCT1) THEN
  USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]);;

(* The double sum with one more coordinate.                                  *)

let MLXQ_DSUM_INSERT = prove
 (`!sq (k:A ring) p sl q fn y.
        FINITE sq /\ (!r. r IN sq ==> prime r) /\ q IN sq /\ sl SUBSET sq /\
        ~(q IN sl) /\
        fn IN group_carrier
               (FST(product_module (mgs_pairs sq)
                     (\x:num->(int^2->bool)#(int^2->bool). ring_module k))) /\
        y IN mgs_pairs sq
        ==> mlxq_dsum k p (q INSERT sl) fn y =
            ring_sum k
             (group_carrier(general_linear_group (integer_mod_ring q)))
             (\u. ring_sum k
                   {t | t IN group_carrier
                              (general_linear_group (integer_mod_ring q)) /\
                        left_coset (general_linear_group (integer_mod_ring q))
                          t (gl2_borel_subgroup (integer_mod_ring q)
                                                (ml_xi_units p q)) =
                        left_coset (general_linear_group (integer_mod_ring q))
                          u (gl2_borel_subgroup (integer_mod_ring q)
                                                (ml_xi_units p q))}
                   (\v. mlxq_dsum k p sl fn
                         (\r. if r = q
                              then mgs_pairs_act q v
                                    (mgs_pairs_act q
                                      (group_inv (general_linear_group
                                                   (integer_mod_ring q)) u)
                                      (y q))
                              else y r)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlxq_dsum] THEN
  SUBGOAL_THEN
   `FINITE(sl:num->bool) /\ (q INSERT sl) SUBSET sq /\
    !r. r IN sq
        ==> FINITE(group_carrier
                    (general_linear_group (integer_mod_ring r)
                     :(int^2^2)group))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ASM SET_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `sl:num->bool`;
    `\q:num. group_carrier
              (general_linear_group (integer_mod_ring q):(int^2^2)group)`;
    `\(q:num) (u:int^2^2).
        {t | t IN group_carrier(general_linear_group (integer_mod_ring q)) /\
             left_coset (general_linear_group (integer_mod_ring q)) t
               (gl2_borel_subgroup (integer_mod_ring q) (ml_xi_units p q)) =
             left_coset (general_linear_group (integer_mod_ring q)) u
               (gl2_borel_subgroup (integer_mod_ring q) (ml_xi_units p q))}`;
    `\(s:num->int^2^2) (t:num->int^2^2).
        (fn:(num->(int^2->bool)#(int^2->bool))->A)
         (\r. if r IN q INSERT sl
              then mgs_pairs_act r (t r)
                    (mgs_pairs_act r
                      (group_inv (general_linear_group (integer_mod_ring r))
                                 (s r))
                      (y r))
              else y r)`]
   MLXQ_RING_SUM_CARTESIAN_INSERT2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_RESTRICT THEN
      ASM_SMT_TAC[SUBSET];
      MAP_EVERY X_GEN_TAC [`s:num->int^2^2`; `t:num->int^2^2`] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `(fn:(num->(int^2->bool)#(int^2->bool))->A) IN
        group_carrier
         (FST(product_module (mgs_pairs sq)
               (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))` THEN
      REWRITE_TAC[PERMUTATION_MODULE_CARRIER] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC MLXQ_PAIRS_MOVE_IN THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num->int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num->int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; IN_INSERT] THEN
  X_GEN_TAC `r:num` THEN ASM_CASES_TAC `r:num = q` THEN ASM_REWRITE_TAC[]);;

(* Small lemmas for the induction: the scalar matrices fix every pair of     *)
(* lines; three facts on sums and products in a ring.                        *)

let MLXQ_PAIRS_SCALAR = prove
 (`!q d x. prime q /\ ring_unit (integer_mod_ring q) d /\
           x IN ml_line_pairs q
           ==> mgs_pairs_act q
                (ring_mat2 d (ring_0 (integer_mod_ring q))
                           (ring_0 (integer_mod_ring q)) d) x = x`,
  REWRITE_TAC[mgs_pairs_act; ml_line_pairs; IN_ELIM_THM;
              CUSPIDAL_PROJLINE_RING_LINES;
              GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_FIXES_LINES THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]);;

let MLXQ_RING_CHAIN = prove
 (`!(r:A ring) a c n b s s' x.
        a IN ring_carrier r /\ c IN ring_carrier r /\ n IN ring_carrier r /\
        b IN ring_carrier r /\ s IN ring_carrier r /\ s' IN ring_carrier r /\
        x IN ring_carrier r /\
        ring_mul r c s = ring_mul r n s' /\ ring_mul r a s' = ring_mul r b x
        ==> ring_mul r (ring_mul r a c) s = ring_mul r (ring_mul r b n) x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let MLXQ_RING_SUM_LMUL_EQ = prove
 (`!(r:A ring) (f:K->A) gg c n s.
        FINITE s /\ c IN ring_carrier r /\ n IN ring_carrier r /\
        (!a. a IN s
             ==> f a IN ring_carrier r /\ gg a IN ring_carrier r /\
                 ring_mul r c (f a) = ring_mul r n (gg a))
        ==> ring_mul r c (ring_sum r s f) = ring_mul r n (ring_sum r s gg)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_SUM_LMUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let MLXQ_DSUM_CARRIER = prove
 (`!(k:A ring) p sl fn y. mlxq_dsum k p sl fn y IN ring_carrier k`,
  REWRITE_TAC[mlxq_dsum; RING_SUM]);;

(* THE IDENTITY ALONG A LIST of primes of sq without repetitions: the        *)
(* product of the q + 1 times the double sum over the coordinates of the     *)
(* list is the product of the (q - 1) |GL2(Z/q)| times the composite of the  *)
(* central elements of these coordinates. By induction: one coordinate is    *)
(* taken out of the double sum (MLXQ_DSUM_INSERT), the rest is the composite *)
(* of the tail at the moved point (induction hypothesis), and the sum over   *)
(* the coordinate is the central element of one prime on the partial         *)
(* function (MLXQ_AFFINE_SUM_AVERAGE_POINT, MLXI_COORD_SLICE).               *)

let MLXQ_DSUM_LIST = prove
 (`!sq (k:A ring) p.
     FINITE sq /\ (!r. r IN sq ==> prime r)
     ==> !l. (!q. MEM q l ==> q IN sq) /\ LENGTH l = CARD(set_of_list l)
             ==> !fn y.
                   fn IN group_carrier
                          (FST(product_module (mgs_pairs sq)
                                (\x:num->(int^2->bool)#(int^2->bool).
                                     ring_module k))) /\
                   y IN mgs_pairs sq
                   ==> ring_mul k
                        (ring_of_num k (ITLIST (\q n. (q + 1) * n) l 1))
                        (mlxq_dsum k p (set_of_list l) fn y) =
                       ring_mul k
                        (ring_of_num k
                          (ITLIST
                            (\q n. ((q - 1) *
                                    CARD(group_carrier
                                          (general_linear_group
                                            (integer_mod_ring q)
                                           :(int^2^2)group))) * n) l 1))
                        (gl2_affine_sums (\q. integer_mod_ring q)
                           (\q. ml_xi_units p q)
                           (FST(product_module (mgs_pairs sq)
                                 (\x:num->(int^2->bool)#(int^2->bool).
                                      ring_module k)))
                           (ml_xi_coord_act sq) l fn y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `sq:num->bool`; `k:A ring`; `p:num`]
    MLXI_ELTS_LIST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
    DISCH_THEN(LABEL_TAC "el")] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; set_of_list; GL2_AFFINE_SUMS] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MLXQ_DSUM_EMPTY THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [PERMUTATION_MODULE_CARRIER]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MEM; LENGTH; set_of_list; ITLIST; GL2_AFFINE_SUMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem") MP_TAC) THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_SET_OF_LIST] THEN COND_CASES_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `t:num list` CARD_SET_OF_LIST_LE) THEN
    POP_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`];
    REWRITE_TAC[SUC_INJ] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(h:num) IN sq /\ (!q. MEM q t ==> q IN sq)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC
   [`fn:(num->(int^2->bool)#(int^2->bool))->A`;
    `y:num->(int^2->bool)#(int^2->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `prime h /\ ~(h = 0) /\ set_of_list (t:num list) SUBSET sq /\
    (y:num->(int^2->bool)#(int^2->bool)) h IN ml_line_pairs h /\
    FINITE(group_carrier
            (general_linear_group (integer_mod_ring h):(int^2^2)group)) /\
    group_action (general_linear_group (integer_mod_ring h))
                 (ml_line_pairs h) (mgs_pairs_act h)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `prime h /\ ~(h = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBSET; IN_SET_OF_LIST] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MLXI_PAIRS_COORD];
      MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING];
      MP_TAC(SPEC `h:num` MG_S_PAIRS_TORUS) THEN
      ASM_SIMP_TAC[mgs_torus_set]];
    ALL_TAC] THEN
  ABBREV_TAC
   `fn' = gl2_affine_sums (\q. integer_mod_ring q) (\q. ml_xi_units p q)
            (FST(product_module (mgs_pairs sq)
                  (\x:num->(int^2->bool)#(int^2->bool).
                       ring_module (k:A ring))))
            (ml_xi_coord_act sq) t
            (fn:(num->(int^2->bool)#(int^2->bool))->A)` THEN
  SUBGOAL_THEN
   `(fn':(num->(int^2->bool)#(int^2->bool))->A) IN
    group_carrier
     (FST(product_module (mgs_pairs sq)
           (\x:num->(int^2->bool)#(int^2->bool). ring_module k))) /\
    gl2_affine_sum (integer_mod_ring h) (ml_xi_units p h)
      (FST(product_module (mgs_pairs sq)
            (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))))
      (ml_xi_coord_act sq h) fn' IN
    group_carrier
     (FST(product_module (mgs_pairs sq)
           (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "fn'" THEN USE_THEN "el" (MP_TAC o SPEC `t:num list`);
      USE_THEN "el" (MP_TAC o SPEC `CONS (h:num) t`)] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[MEM]; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o SPEC `fn:(num->(int^2->bool)#(int^2->bool))->A` o
      CONJUNCT1 o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GL2_AFFINE_SUMS];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "acl" o CONJUNCT1 o REWRITE_RULE[group_action]) THEN
  SUBGOAL_THEN
   `!u v:int^2^2.
        u IN group_carrier(general_linear_group (integer_mod_ring h)) /\
        v IN group_carrier(general_linear_group (integer_mod_ring h))
        ==> mgs_pairs_act h v
             (mgs_pairs_act h
               (group_inv (general_linear_group (integer_mod_ring h)) u)
               (y h)) IN ml_line_pairs h /\
            (\r. if r = h
                 then mgs_pairs_act h v
                       (mgs_pairs_act h
                         (group_inv (general_linear_group
                                      (integer_mod_ring h)) u) (y h))
                 else (y:num->(int^2->bool)#(int^2->bool)) r) IN
            mgs_pairs sq`
  (LABEL_TAC "ystar") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "acl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "acl" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      DISCH_TAC THEN MATCH_MP_TAC MLXI_PAIRS_UPDATE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sq:num->bool`; `k:A ring`; `p:num`; `set_of_list (t:num list)`; `h:num`;
    `fn:(num->(int^2->bool)#(int^2->bool))->A`;
    `y:num->(int^2->bool)#(int^2->bool)`] MLXQ_DSUM_INSERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN MATCH_MP_TAC MLXQ_RING_CHAIN THEN
  EXISTS_TAC
   `ring_sum k (group_carrier(general_linear_group (integer_mod_ring h)))
     (\u. ring_sum k
           {t | t IN group_carrier
                      (general_linear_group (integer_mod_ring h)) /\
                left_coset (general_linear_group (integer_mod_ring h)) t
                  (gl2_borel_subgroup (integer_mod_ring h)
                                      (ml_xi_units p h)) =
                left_coset (general_linear_group (integer_mod_ring h)) u
                  (gl2_borel_subgroup (integer_mod_ring h)
                                      (ml_xi_units p h))}
           (\v. (fn':(num->(int^2->bool)#(int^2->bool))->A)
                 (\r. if r = h
                      then mgs_pairs_act h v
                            (mgs_pairs_act h
                              (group_inv (general_linear_group
                                           (integer_mod_ring h)) u) (y h))
                      else y r)))` THEN
  SIMP_TAC[RING_OF_NUM; RING_SUM; RING_MUL] THEN
  SUBGOAL_THEN
   `!z. z IN mgs_pairs sq
        ==> (fn':(num->(int^2->bool)#(int^2->bool))->A) z IN ring_carrier k`
  (LABEL_TAC "fv") THENL
   [UNDISCH_TAC
     `(fn':(num->(int^2->bool)#(int^2->bool))->A) IN
      group_carrier
       (FST(product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))` THEN
    SIMP_TAC[PERMUTATION_MODULE_CARRIER];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun tm ->
        is_const tm && fst(dest_const tm) = "gl2_affine_sum"))
        (concl th))) THEN
    ASM_SIMP_TAC[PERMUTATION_MODULE_CARRIER];
    MATCH_MP_TAC MLXQ_RING_SUM_LMUL_EQ THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_SUM] THEN
    X_GEN_TAC `u:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLXQ_RING_SUM_LMUL_EQ THEN
    REWRITE_TAC[RING_OF_NUM; MLXQ_DSUM_CARRIER; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `v:int^2^2` THEN STRIP_TAC THEN
    mlxq_use "ystar" [`u:int^2^2`; `v:int^2^2`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "fv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "fn'" THEN USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sq:num->bool`; `h:num`; `k:A ring`; `p:num`;
    `y:num->(int^2->bool)#(int^2->bool)`;
    `fn':(num->(int^2->bool)#(int^2->bool))->A`] MLXI_COORD_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `fn':(num->(int^2->bool)#(int^2->bool))->A` o CONJUNCT1 o
    MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES)
   (SUBST1_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[ml_xi_elt] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring h`; `ml_xi_units p h`; `ml_line_pairs h`;
    `mgs_pairs_act h`;
    `mgs_fun_act h (mgs_pairs_act h) (ml_line_pairs h)
     :int^2^2->((int^2->bool)#(int^2->bool)->A)
      ->((int^2->bool)#(int^2->bool)->A)`;
    `RESTRICTION (ml_line_pairs h)
      (\z. (fn':(num->(int^2->bool)#(int^2->bool))->A)
             (\r. if r = h then z else y r))`;
    `(y:num->(int^2->bool)#(int^2->bool)) h`]
   MLXQ_AFFINE_SUM_AVERAGE_POINT) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               ML_XI_UNITS_SUBGROUP; CARD_INTEGER_MOD_RING;
               MLXQ_PAIRS_SCALAR; RING_OF_NUM_MUL] THEN
  ANTS_TAC THENL [REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `v:int^2^2` THEN STRIP_TAC THEN
  mlxq_use "ystar" [`u:int^2^2`; `v:int^2^2`] THEN
  SIMP_TAC[RESTRICTION]);;

(* THE IDENTITY FOR THE PRODUCT in the letters of the orbital sums: with c   *)
(* the product of the q + 1 and n the product of the (q - 1) |GL2(Z/q)|,     *)
(*   c (the sum over x1 of Phi_x1 (Psi_x1 fn) at y) = n (ml_xi_elts fn at y) *)

let MLXQ_ELTS_AVERAGE = prove
 (`!sq (k:A ring) p fn y.
     FINITE sq /\ (!r. r IN sq ==> prime r) /\
     fn IN group_carrier
            (FST(product_module (mgs_pairs sq)
                  (\x:num->(int^2->bool)#(int^2->bool). ring_module k))) /\
     y IN mgs_pairs sq
     ==> ring_mul k (ring_of_num k (nproduct sq (\q. q + 1)))
           (ring_sum k (mgs_pairs sq)
             (\x1. mlxq_phi k p sq x1 (mlxq_psi k p sq x1 fn) y)) =
         ring_mul k
          (ring_of_num k
            (nproduct sq
              (\q. (q - 1) *
                   CARD(group_carrier
                         (general_linear_group (integer_mod_ring q)
                          :(int^2^2)group)))))
          (ml_xi_elts k p sq fn y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sq:num->bool`; `k:A ring`; `p:num`] MLXQ_DSUM_LIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `list_of_set (sq:num->bool)`) THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET; LIST_OF_SET_PROPERTIES] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`fn:(num->(int^2->bool)#(int^2->bool))->A`;
    `y:num->(int^2->bool)#(int^2->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\q:num. q + 1`; `sq:num->bool`]
    MLXP_ITLIST_LIST_OF_SET) THEN
  MP_TAC(ISPECL
   [`\q:num. (q - 1) *
             CARD(group_carrier
                   (general_linear_group (integer_mod_ring q)
                    :(int^2^2)group))`;
    `sq:num->bool`] MLXP_ITLIST_LIST_OF_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM ml_xi_elts] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[mlxq_phi; mlxq_psi] THEN
  MP_TAC(ISPECL [`sq:num->bool`; `p:num`] MLXQ_PRODUCT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mlxq_group sq`; `mgs_pairs sq`; `mlxq_cosets p sq`;
    `mlxq_pairs_act sq`; `mlxq_cosets_act sq`; `mlxq_cosets_base p sq`;
    `fn:(num->(int^2->bool)#(int^2->bool))->A`;
    `y:num->(int^2->bool)#(int^2->bool)`] ORBITAL_SUM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MLXQ_COSETS_FIBRE; mlxq_dsum] THEN
  REWRITE_TAC[mlxq_group; PRODUCT_GROUP] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num->int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num->int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[mlxq_pairs_act; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `r:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(y:num->(int^2->bool)#(int^2->bool)) IN mgs_pairs sq` THEN
  REWRITE_TAC[mgs_pairs; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* The reduction of GL2(Z/m) into the product of the GL2(Z/q): a             *)
(* homomorphism, through which GL2(Z/m) acts on mgs_pairs sq.                *)

let MLXQ_RED_FACTS = prove
 (`!sq. FINITE sq /\ (!r. r IN sq ==> prime r)
        ==> group_homomorphism
             (general_linear_group (integer_mod_ring (nproduct sq (\r. r))),
              mlxq_group sq) (mlxq_red sq) /\
            mgs_pairs_acts sq =
            (\s x. mlxq_pairs_act sq (mlxq_red sq s) x) /\
            (!s. s IN group_carrier
                       (general_linear_group
                         (integer_mod_ring (nproduct sq (\r. r))))
                 ==> mlxq_red sq
                      (ring_matrix_inv
                        (integer_mod_ring (nproduct sq (\r. r))) s) =
                     group_inv (mlxq_group sq) (mlxq_red sq s))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN sq
        ==> group_homomorphism
             (general_linear_group (integer_mod_ring m):(int^2^2)group,
              general_linear_group (integer_mod_ring q))
             (ring_matrix_map (ring_of_int (integer_mod_ring q)))`
  (LABEL_TAC "hq") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                 INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; mlxq_group;
                PRODUCT_GROUP; mlxq_red; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:int^2^2`] THEN DISCH_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN mlxq_use "hq" [`i:num`] THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `q:num` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      mlxq_use "hq" [`q:num`] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[FUN_EQ_THM; mgs_pairs_acts; mlxq_pairs_act; mlxq_red;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    DISCH_TAC THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[MLSHAP_GL_INV] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[]]);;

(* The orbital sums of the product are homomorphisms of modules of GL2(Z/m), *)
(* which acts through the reduction.                                         *)

let MLXQ_ORBITAL_PULLBACK = prove
 (`!sq (k:A ring) (xs:P->bool) (ys:Q->bool) (a:(num->int^2^2)->P->P)
    (b:(num->int^2^2)->Q->Q) x1 y0.
     FINITE sq /\ (!r. r IN sq ==> prime r) /\
     group_action (mlxq_group sq) xs a /\ group_action (mlxq_group sq) ys b /\
     x1 IN xs /\ y0 IN ys
     ==> group_module_homomorphism k
           (general_linear_group (integer_mod_ring (nproduct sq (\r. r))))
           (product_module xs (\x:P. ring_module k),
            product_module ys (\y:Q. ring_module k))
           (mgs_fun_act (nproduct sq (\r. r)) (\s x. a (mlxq_red sq s) x) xs,
            mgs_fun_act (nproduct sq (\r. r)) (\s y. b (mlxq_red sq s) y) ys)
           (orbital_sum k (mlxq_group sq) a b ys x1 y0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sq:num->bool`; `0`] MLXQ_PRODUCT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `sq:num->bool` MLXQ_RED_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ri" o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mlxq_group sq`;
    `general_linear_group (integer_mod_ring (nproduct sq (\r. r)))
     :(int^2^2)group`;
    `product_module xs (\x:P. ring_module (k:A ring))`;
    `product_module ys (\y:Q. ring_module (k:A ring))`;
    `\(t:num->int^2^2) (fn:P->A).
        RESTRICTION xs
         (\x. fn ((a:(num->int^2^2)->P->P) (group_inv (mlxq_group sq) t) x))`;
    `\(t:num->int^2^2) (fn:Q->A).
        RESTRICTION ys
         (\y. fn ((b:(num->int^2^2)->Q->Q) (group_inv (mlxq_group sq) t) y))`;
    `mlxq_red sq`;
    `orbital_sum (k:A ring) (mlxq_group sq) (a:(num->int^2^2)->P->P)
       (b:(num->int^2^2)->Q->Q) ys x1 y0`]
   GROUP_MODULE_HOMOMORPHISM_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ORBITAL_SUM_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `gg:int^2^2` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `fn:P->A` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[mgs_fun_act] THEN
  USE_THEN "ri" (fun th -> ASM_SIMP_TAC[th]));;

let MLXQ_PSI_PHI_HOMOMORPHISM = prove
 (`!sq (k:A ring) p x1.
     FINITE sq /\ (!r. r IN sq ==> prime r) /\ x1 IN mgs_pairs sq
     ==> group_module_homomorphism k
           (general_linear_group (integer_mod_ring (nproduct sq (\r. r))))
           (product_module (mgs_pairs sq)
              (\x:num->(int^2->bool)#(int^2->bool). ring_module k),
            product_module (mlxq_cosets p sq)
              (\y:num->int^2^2->bool. ring_module k))
           (mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
              (mgs_pairs sq),
            mgs_fun_act (nproduct sq (\r. r)) (mlxq_cosets_acts sq)
              (mlxq_cosets p sq))
           (mlxq_psi k p sq x1) /\
         group_module_homomorphism k
           (general_linear_group (integer_mod_ring (nproduct sq (\r. r))))
           (product_module (mlxq_cosets p sq)
              (\y:num->int^2^2->bool. ring_module k),
            product_module (mgs_pairs sq)
              (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
           (mgs_fun_act (nproduct sq (\r. r)) (mlxq_cosets_acts sq)
              (mlxq_cosets p sq),
            mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
              (mgs_pairs sq))
           (mlxq_phi k p sq x1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sq:num->bool`; `p:num`] MLXQ_PRODUCT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MLXQ_RED_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[mlxq_cosets_acts; mlxq_psi; mlxq_phi] THEN CONJ_TAC THEN
  MATCH_MP_TAC MLXQ_ORBITAL_PULLBACK THEN ASM_REWRITE_TAC[]);;

(* THE FACTORIZATION in the module of the functions: n (ml_xi_elts fn) = c   *)
(* (the sum over x1 of Phi_x1 (Psi_x1 fn)).                                  *)

let MLXQ_ELTS_FACTOR = prove
 (`!sq (k:A ring) p fn.
     FINITE sq /\ (!r. r IN sq ==> prime r) /\
     fn IN group_carrier
            (FST(product_module (mgs_pairs sq)
                  (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
     ==> SND(product_module (mgs_pairs sq)
              (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
          (ring_of_num k
            (nproduct sq
              (\q. (q - 1) *
                   CARD(group_carrier
                         (general_linear_group (integer_mod_ring q)
                          :(int^2^2)group)))))
          (ml_xi_elts k p sq fn) =
         SND(product_module (mgs_pairs sq)
              (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
          (ring_of_num k (nproduct sq (\q. q + 1)))
          (group_sum
            (FST(product_module (mgs_pairs sq)
                  (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
            (mgs_pairs sq)
            (\x1. mlxq_phi k p sq x1 (mlxq_psi k p sq x1 fn)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(mgs_pairs sq) /\
    (ml_xi_elts k p sq (fn:(num->(int^2->bool)#(int^2->bool))->A)) IN
    group_carrier
     (FST(product_module (mgs_pairs sq)
           (\x:num->(int^2->bool)#(int^2->bool). ring_module k))) /\
    !x1. x1 IN mgs_pairs sq
         ==> mlxq_phi k p sq x1
              (mlxq_psi k p sq x1
                (fn:(num->(int^2->bool)#(int^2->bool))->A)) IN
             group_carrier
              (FST(product_module (mgs_pairs sq)
                    (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`sq:num->bool`; `p:num`] MLXQ_PRODUCT_FACTS) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`1`; `sq:num->bool`; `k:A ring`; `p:num`]
        ML_XI_LEVEL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ARITH_EQ; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o
        MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES o CONJUNCT1) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x1:num->(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`sq:num->bool`; `k:A ring`; `p:num`;
                     `x1:num->(int^2->bool)#(int^2->bool)`]
        MLXQ_PSI_PHI_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN
       (ASSUME_TAC o CONJUNCT1 o MATCH_MP
         GROUP_MODULE_HOMOMORPHISM_CLAUSES)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (product_module (mgs_pairs sq)
               (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring)))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE]; ALL_TAC] THEN
  MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`mgs_pairs sq`; `k:A ring`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
    REWRITE_TAC[RING_OF_NUM; GROUP_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `y:num->(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[MLXQ_PERMUTATION_SUM_POINT] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLXQ_ELTS_AVERAGE THEN ASM_REWRITE_TAC[]);;

(* In a module, a unit scalar kills only the zero.                           *)

let MLXQ_MODULE_UNIT_CANCEL = prove
 (`!r (M:B group#(A->B->B)) a z.
        module r M /\ ring_unit r a /\ z IN group_carrier(FST M) /\
        SND M a z = group_id(FST M)
        ==> z = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`; `z:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `z = (e:A->B->B) (ring_mul r (ring_inv r a) a) z`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LINV] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_SMUL_ID th;
                 RING_INV; RING_UNIT_IN_CARRIER]));;

(* THE CLASS STEP. Gamma_0(N0) acts on the functions on mgs_pairs sq and on  *)
(* the product of the coset sets through GL2(Z/m). Over a field of           *)
(* characteristic 0: if the class X of H^1(Gamma_0(N0), k[mgs_pairs sq]) is  *)
(* not killed by the central element, then for one point x1 the class        *)
(* Psi_x1 (X) with coefficients in the functions on the coset sets is not 0. *)

let mlxq_gam =
 `subgroup_generated (special_linear_group integer_ring)
    (cohcarrier_gamma_h N0 (group_carrier(unit_group(integer_mod_ring N0))))`;;
let mlxq_wx =
 `product_module (mgs_pairs sq)
    (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))`;;
let mlxq_wy =
 `product_module (mlxq_cosets p sq)
    (\y:num->int^2^2->bool. ring_module (k:A ring))`;;
let mlxq_ax =
 `mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq) (mgs_pairs sq)
  :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
   ->((num->(int^2->bool)#(int^2->bool))->A)`;;
let mlxq_ay =
 `mgs_fun_act (nproduct sq (\r. r)) (mlxq_cosets_acts sq) (mlxq_cosets p sq)
  :int^2^2->((num->int^2^2->bool)->A)->((num->int^2^2->bool)->A)`;;
let mlxq_rx = list_mk_icomb "ml_red_act" [`nproduct sq (\r. r)`; mlxq_ax];;
let mlxq_ry = list_mk_icomb "ml_red_act" [`nproduct sq (\r. r)`; mlxq_ay];;
let mlxq_ins tm =
  vsubst (zip [mlxq_gam; mlxq_wx; mlxq_wy; mlxq_rx; mlxq_ry]
              (fst(strip_abs tm))) (snd(strip_abs tm));;
let mlxq_nn =
 `ring_of_num (k:A ring)
   (nproduct sq
     (\q. (q - 1) *
          CARD(group_carrier
                (general_linear_group (integer_mod_ring q)
                 :(int^2^2)group))))`;;

let mlxq_class_tm =
  let bod = mlxq_ins
   `\(g0:(int^2^2)group)
     (wx:((num->(int^2->bool)#(int^2->bool))->A)group#
         (A->((num->(int^2->bool)#(int^2->bool))->A)
           ->((num->(int^2->bool)#(int^2->bool))->A)))
     (wy:((num->int^2^2->bool)->A)group#
         (A->((num->int^2^2->bool)->A)->((num->int^2^2->bool)->A)))
     (rx:int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
         ->((num->(int^2->bool)#(int^2->bool))->A))
     (ry:int^2^2->((num->int^2^2->bool)->A)->((num->int^2^2->bool)->A)).
       ~(N0 = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r) /\
       field (k:A ring) /\ ring_char k = 0 /\
       xc IN group_carrier(FST(hcoh_h1_space g0 wx rx)) /\
       ~(hcoh_h1_map g0 wx rx (ml_xi_elts k p sq) xc =
         group_id(FST(hcoh_h1_space g0 wx rx)))
       ==> ?x1. x1 IN mgs_pairs sq /\
                ~(hcoh_h1_map g0 wy ry (mlxq_psi k p sq x1) xc =
                  group_id(FST(hcoh_h1_space g0 wy ry)))` in
  list_mk_forall
   ([`N0:num`; `sq:num->bool`; `k:A ring`; `p:num`] @
    filter (fun v -> fst(dest_var v) = "xc") (frees bod),bod);;

let MLXQ_CLASS = prove
 (mlxq_class_tm,
  let glm = `general_linear_group (integer_mod_ring (nproduct sq (\r. r)))
             :(int^2^2)group`
  and top = `group_carrier(unit_group(integer_mod_ring N0))`
  and xv = hd(filter (fun v -> fst(dest_var v) = "xc")
                     (fst(strip_forall mlxq_class_tm)))
  and pick th =
    find (fun c ->
      let tm = concl c in
      (try fst(dest_const(fst(strip_comb tm))) = "group_module"
       with Failure _ -> false) &&
      can (find_term (fun u ->
        is_const u && fst(dest_const u) = "ml_red_act")) tm) (CONJUNCTS th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "kill" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sq:num->bool`; `p:num`] MLXQ_PRODUCT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MLXQ_RED_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (list_mk_conj
     [list_mk_icomb "group_action" [glm; `mgs_pairs sq`; `mgs_pairs_acts sq`];
      list_mk_icomb "group_action"
       [glm; `mlxq_cosets p sq`; `mlxq_cosets_acts sq`]])
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
      ASM_SIMP_TAC[mgs_torus_set];
      REWRITE_TAC[mlxq_cosets_acts] THEN
      MATCH_MP_TAC MLSHP_GROUP_ACTION_HOMOMORPHISM THEN
      EXISTS_TAC `mlxq_group sq` THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N0:num`; top; `nproduct sq (\r. r)`; `mgs_pairs sq`;
                 `mgs_pairs_acts sq`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  MP_TAC(ISPECL [`N0:num`; top; `nproduct sq (\r. r)`; `mlxq_cosets p sq`;
                 `mlxq_cosets_acts sq`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(ASSUME_TAC o pick) THEN DISCH_THEN(ASSUME_TAC o pick) THEN
  SUBGOAL_THEN
   (mlxq_ins
     `\(g0:(int^2^2)group)
       (wx:((num->(int^2->bool)#(int^2->bool))->A)group#
           (A->((num->(int^2->bool)#(int^2->bool))->A)
             ->((num->(int^2->bool)#(int^2->bool))->A)))
       (wy:((num->int^2^2->bool)->A)group#
           (A->((num->int^2^2->bool)->A)->((num->int^2^2->bool)->A)))
       (rx:int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
           ->((num->(int^2->bool)#(int^2->bool))->A))
       (ry:int^2^2->((num->int^2^2->bool)->A)->((num->int^2^2->bool)->A)).
         !j. j IN mgs_pairs sq
             ==> group_module_homomorphism (k:A ring) g0 (wx,wy) (rx,ry)
                   (mlxq_psi k p sq j) /\
                 group_module_homomorphism k g0 (wy,wx) (ry,rx)
                   (mlxq_phi k p sq j)`)
  (LABEL_TAC "hj") THENL
   [X_GEN_TAC `j:num->(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`sq:num->bool`; `k:A ring`; `p:num`;
                   `j:num->(int^2->bool)#(int^2->bool)`]
      MLXQ_PSI_PHI_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_AND THEN
    REWRITE_TAC[MLCOEFF_GROUP_MODULE_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `sq:num->bool`; `k:A ring`; `p:num`] ML_XI_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N0:num`; top; `nproduct sq (\r. r)`; mlxq_wx; mlxq_wx;
    mlxq_ax; mlxq_ax; `ml_xi_elts (k:A ring) p sq`]
   MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; mlxq_gam; mlxq_wx; mlxq_wy; mlxq_rx; mlxq_ry; `mgs_pairs sq`;
    `mlxq_psi (k:A ring) p sq`; `mlxq_phi (k:A ring) p sq`;
    `ml_xi_elts (k:A ring) p sq`; mlxq_nn;
    `ring_of_num (k:A ring) (nproduct sq (\q. q + 1))`; xv]
   MLXQ_H1_MAP_SUM_KILLED) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN ANTS_TAC THENL
   [X_GEN_TAC `fn:(num->(int^2->bool)#(int^2->bool))->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLXQ_ELTS_FACTOR THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC MLXQ_MODULE_UNIT_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; mlxq_nn] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; mlxq_gam; mlxq_wx; mlxq_rx]
      MLCOEFF_H1_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    ASM_SIMP_TAC[NPRODUCT_EQ_0; MULT_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THENL
     [MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `q - 1 = 0` THEN ARITH_TAC;
      MP_TAC(ISPEC
       `group_carrier
         (general_linear_group (integer_mod_ring q):(int^2^2)group)`
       CARD_EQ_0) THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_NONEMPTY] THEN
      MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN ASM_SMT_TAC[PRIME_0]];
    MP_TAC(ISPECL
     [`k:A ring`; mlxq_gam; mlxq_wx; mlxq_wx; mlxq_rx; mlxq_rx;
      `ml_xi_elts (k:A ring) p sq`] MLCOEFF_H1_MAP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 4. THE STATEMENTS on the corner of a level N with inserted primes (the    *)
(* setting of FLT/ml_aut_xi_positive.ml: its 23 variables and 52             *)
(* hypotheses). For a point (Ap, hAp, chp) of the local Hecke algebra (the   *)
(* nine clauses of ML_T1_CORNER_MULT_LN_NZ), a field of fractions (Fr, jf)   *)
(* of Ap and a nonzero class of the eigenspace of the point in the span of   *)
(* the corner over Fr: there is a nonzero class z of                         *)
(* Hom(Gamma_hn(N DIV m), Ap), m the product of INs and hn =                 *)
(* cohcarrier_tw_units p (N DIV m) INs, with                                 *)
(*  (a) <d> T_l z = chp(T_l) z for the primes l outside sp and the unit      *)
(*      classes d with d d l in hn;                                          *)
(*  (b) at every prime r of N outside INs a c of Ap congruent to             *)
(*      thetabar (INL r) with <d> U_r z = c z for the unit classes d with    *)
(*      d d r of order prime to p modulo every prime of INs.                 *)
(* mlxq_pos_nz_tm is the statement with (a) and (b), mlxq_pos_nz_a_tm the    *)
(* statement with (a) alone.                                                 *)
(* ========================================================================= *)

let mlxq_pos_nz_tm,mlxq_pos_nz_a_tm =
  let _,a,_ = mlcl_mult_parts in
  let ap = mlcl_mv "Ap" and chp = mlcl_mv "chp" and hap = mlcl_mv "hAp"
  and fr = mlcl_mv "Fr" and jf = mlcl_mv "jf" in
  let tya = hd(snd(dest_type(type_of ap))) in
  let nv = mlcl_cv "N" and pv = mlcl_cv "p" in
  let lev = mk_binop `DIV` nv `nproduct (INs:num->bool) (\q. q)` in
  let hn = list_mk_icomb "cohcarrier_tw_units" [pv; lev; mlxp_ins] in
  let h1 = list_mk_icomb "cohcarrier_h1"
             [lev; hn; list_mk_icomb "ring_module" [ap]] in
  let zv = mk_var("z",mk_fun_ty `:int^2^2` tya) in
  let smul c = list_mk_comb(list_mk_icomb "SND" [h1],[c; zv]) in
  let tl l = list_mk_icomb "cohcarrier_hecke_t"
               [lev; hn; l; list_mk_icomb "ring_module" [ap]; zv] in
  let zr = list_mk_icomb "integer_mod_ring" [lev] in
  let units =
    list_mk_icomb "group_carrier" [list_mk_icomb "unit_group" [zr]] in
  let dv = `d:int` and lv = `l:num` and rv = `r:num` in
  let inp v s = mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,v),s) in
  let pj = mlxp_parse (mlcm_s_pj ^ " " ^ mlcm_s_tl) in
  let cla = list_mk_forall([lv;dv],mk_imp(list_mk_conj
    [`prime l`; mk_neg(inp lv (mlcl_cv "sp")); list_mk_icomb "IN" [dv; units];
     list_mk_icomb "IN"
      [list_mk_icomb "ring_mul" [zr; list_mk_icomb "ring_mul" [zr; dv; dv];
         mk_binop `(rem):int->int->int` `(&l):int`
           (mk_comb(`(&):num->int`,lev))]; hn]],
    mk_eq(list_mk_icomb "cohcarrier_diamond" [lev; hn; dv; tl lv],
          smul (mk_comb(chp,pj))))) in
  let cv = mk_var("c",tya) and c0 = mk_var("c0",mlcl_tyo) in
  let cong = mk_forall(c0,mk_imp(mk_conj(
     list_mk_icomb "IN" [c0; list_mk_icomb "ring_carrier" [mlcl_cv "O"]],
     mk_eq(mk_comb(mlcl_cv "pl",c0),
           mk_comb(mlcl_cv "thetabar",mk_comb(`INL:num->num+int`,rv)))),
     mk_neg(list_mk_icomb "ring_unit"
       [ap; list_mk_icomb "ring_sub" [ap; cv; mk_comb(hap,c0)]]))) in
  let clb = mk_forall(rv,mk_imp(list_mk_conj
    [`prime r`; mk_binop `(divides):num->num->bool` rv nv;
     mk_neg(inp rv mlxp_ins)],
    mk_exists(cv,list_mk_conj
     [list_mk_icomb "IN" [cv; list_mk_icomb "ring_carrier" [ap]]; cong;
      mk_forall(dv,mk_imp(mk_conj(list_mk_icomb "IN" [dv; units],
        vsubst [pv,`p:num`]
         `!v. v IN (INs:num->bool)
              ==> ?e. coprime(e,p) /\
                      (((d:int) * d * &r) pow e == &1) (mod &v)`),
        mk_eq(list_mk_icomb "cohcarrier_diamond" [lev; hn; dv; tl rv],
              smul cv)))]))) in
  let zin = list_mk_icomb "IN"
     [zv; list_mk_icomb "group_carrier" [list_mk_icomb "FST" [h1]]]
  and znz = mk_neg(mk_eq(zv,
     list_mk_icomb "group_id" [list_mk_icomb "FST" [h1]])) in
  let mk cls =
    list_mk_forall(mlxp_vars,mk_imp(list_mk_conj mlxp_hyps,
      list_mk_forall([ap; hap; chp; fr; jf],
        mk_imp(list_mk_conj(map (fun i -> el i a) (41--50) @ [mlcl_nz]),
               mk_exists(zv,list_mk_conj(zin :: znz :: cls)))))) in
  mk [cla; clb],mk [cla];;

(* ========================================================================= *)
(* 5. THE DESCENT of a class that the central element does not kill to       *)
(* Hom(Gamma_hn(N0 m), Ap). mlxq_cosets_good p sq collects the three facts   *)
(* on the product of the coset sets as a set of GL2(Z/m) and on hm =         *)
(* cohcarrier_tw_units p m sq that Shapiro's lemma for the stabilizer B_H    *)
(* (MLSHAP_COEFF_SHAPIRO_BOREL_H) asks: every unit modulo m is a square      *)
(* times an element of hm; GL2(Z/m) is transitive; the stabilizer of the     *)
(* base point is {s | s21 = 0 and s11/s22 in hm}.                            *)
(* MLXQ_DESCENT: let Ap be a domain with field of fractions (k,jf) of        *)
(* characteristic 0 and xc a class of H^1(Gamma_0(N0), k[mgs_pairs sq]) that *)
(* the central element does not kill, an eigenclass of the Hecke operators   *)
(* at the l of a set ls with the values jf (cl l), cl l in Ap. Then there is *)
(* a nonzero class zeta of Hom(Gamma_hn(N0 m), Ap), hn =                     *)
(* cohcarrier_tw_units p (N0 m) sq, with <d> T_l zeta = cl l zeta for the l  *)
(* of ls and the unit classes d with d d l in hm modulo m. Proof: the class  *)
(* step MLXQ_CLASS, the naturality of the Hecke operators                    *)
(* (MLCOEFF_HECKE_NATURAL), Shapiro's map, and a common denominator          *)
(* (MLCRP_CLASS_DENOMINATOR) with the injectivity of the change of           *)
(* coefficients.                                                             *)
(* ========================================================================= *)

let mlxq_cosets_good = new_definition
 `mlxq_cosets_good p (sq:num->bool) <=>
        (!u. u IN group_carrier
                   (unit_group(integer_mod_ring (nproduct sq (\r. r))))
             ==> ?w c. w IN group_carrier
                             (unit_group
                               (integer_mod_ring (nproduct sq (\r. r)))) /\
                       c IN cohcarrier_tw_units p (nproduct sq (\r. r)) sq /\
                       u = ring_mul (integer_mod_ring (nproduct sq (\r. r)))
                             (ring_mul (integer_mod_ring (nproduct sq (\r. r)))
                                       w w) c) /\
        (!x. x IN mlxq_cosets p sq
             ==> ?s. s IN group_carrier
                           (general_linear_group
                             (integer_mod_ring (nproduct sq (\r. r)))) /\
                     mlxq_cosets_acts sq s (mlxq_cosets_base p sq) = x) /\
        (!s. s IN group_carrier
                   (general_linear_group
                     (integer_mod_ring (nproduct sq (\r. r))))
             ==> (mlxq_cosets_acts sq s (mlxq_cosets_base p sq) =
                  mlxq_cosets_base p sq <=>
                  s$2$1 = ring_0 (integer_mod_ring (nproduct sq (\r. r))) /\
                  ring_div (integer_mod_ring (nproduct sq (\r. r)))
                           (s$1$1) (s$2$2) IN
                  cohcarrier_tw_units p (nproduct sq (\r. r)) sq))`;;

(* The change of coefficients commutes with the diamond operators (the       *)
(* proof of MLCHI_COEFF_MAP_DIAMOND of FLT/ml_aut_chi.ml).                   *)

let MLXQ_COEFF_MAP_DIAMOND = prove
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

(* The units of order prime to p at the primes of sq, at a level N0 m with   *)
(* all the primes of sq dividing m, are the units whose reduction modulo m   *)
(* is one of them at the level m.                                            *)

let MLXQ_TW_UNITS_REDUCE = prove
 (`!p N0 m (sq:num->bool).
        ~(m = 0) /\ (!v. v IN sq ==> v divides m)
        ==> cohcarrier_tw_units p (N0 * m) sq =
            {u | u IN group_carrier(unit_group(integer_mod_ring (N0 * m))) /\
                 ring_of_int (integer_mod_ring m) u IN
                 cohcarrier_tw_units p m sq}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_tw_units; EXTENSION; IN_ELIM_THM; UNIT_GROUP;
              INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_UNIT] THEN
  X_GEN_TAC `u:int` THEN
  MATCH_MP_TAC(TAUT
   `(a ==> c) /\ (b <=> d) ==> (a /\ b <=> a /\ c /\ d)`) THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT; RING_OF_INT];
      REWRITE_TAC[INT_COPRIME_LREM] THEN
      UNDISCH_TAC `coprime(u:int,&(N0 * m))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!v. P v ==> (Q v <=> R v))
    ==> ((!v:num. P v ==> Q v) <=> (!v. P v ==> R v))`) THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `((u rem &m) pow c == u pow c) (mod &v)` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_POW THEN
    MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
    EXISTS_TAC `&m:int` THEN
    ASM_SIMP_TAC[INT_REM_MOD_SELF; GSYM num_divides];
    CONV_TAC INTEGER_RULE]);;

let mlxq_descent_tm =
  let top = `group_carrier(unit_group(integer_mod_ring N0))`
  and m = `nproduct sq (\r. r)` in
  let h1x = list_mk_icomb "ml_h1_coeff" [`N0:num`; top; m; mlxq_wx; mlxq_ax] in
  let xv = mk_var("xc",
    hd(snd(dest_type(hd(snd(dest_type(type_of h1x))))))) in
  let carr = list_mk_icomb "group_carrier" [list_mk_icomb "FST" [h1x]]
  and idx = list_mk_icomb "group_id" [list_mk_icomb "FST" [h1x]] in
  let xi = mk_comb(list_mk_icomb "hcoh_h1_map"
    [mlxq_gam; mlxq_wx; mlxq_rx; `ml_xi_elts (k:A ring) p sq`],xv) in
  let eig = mk_eq(
    list_mk_icomb "ml_hecke_coeff"
      [`N0:num`; top; m; mlxq_wx; mlxq_ax; `l:num`; xv],
    list_mk_comb(list_mk_icomb "SND" [h1x],
                 [`(jf:P->A) ((cl:num->P) l)`; xv])) in
  let hyps = list_mk_conj
   [`~(N0 = 0)`; `FINITE (sq:num->bool)`;
    `!r. r IN sq ==> prime r /\ ~(r divides N0)`;
    `field_of_fractions (Ap:P ring,k:A ring) jf`; `ring_char (k:A ring) = 0`;
    `mlxq_cosets_good p sq`; list_mk_icomb "IN" [xv; carr];
    mk_neg(mk_eq(xi,idx));
    mk_forall(`l:num`,mk_imp(`(l:num) IN ls`,list_mk_conj
     [`~(l = 0)`; `coprime(l,nproduct sq (\r. r))`;
      `(cl:num->P) l IN ring_carrier Ap`; eig]))]
  and cnc =
   `\(lev:num) (hn:int->bool) (hm:int->bool)
     (ha:(int^2^2->P)group#(P->(int^2^2->P)->(int^2^2->P))).
      ?zeta. zeta IN group_carrier(FST ha) /\
             ~(zeta = group_id(FST ha)) /\
             !l d. l IN ls /\
                   d IN group_carrier(unit_group(integer_mod_ring lev)) /\
                   ring_of_int (integer_mod_ring (nproduct sq (\r. r)))
                               (d * d * &l) IN hm
                   ==> cohcarrier_diamond lev hn d
                         (cohcarrier_hecke_t lev hn l (ring_module (Ap:P ring))
                                             zeta) =
                       SND ha ((cl:num->P) l) zeta` in
  let lev = `N0 * nproduct sq (\r. r)` in
  let hn = mk_comb(`cohcarrier_tw_units p`,lev) in
  let hn = mk_comb(hn,`sq:num->bool`) in
  let ha = list_mk_icomb "cohcarrier_h1"
            [lev; hn; `ring_module (Ap:P ring)`] in
  let vs,bod = strip_abs cnc in
  let cnc' = vsubst (zip
    [lev; hn; `cohcarrier_tw_units p (nproduct sq (\r. r)) sq`; ha] vs) bod in
  list_mk_forall
   ([`N0:num`; `sq:num->bool`; `p:num`; `Ap:P ring`; `k:A ring`; `jf:P->A`;
     xv; `cl:num->P`; `ls:num->bool`],mk_imp(hyps,cnc'));;

let MLXQ_DESCENT = prove
 (mlxq_descent_tm,
  let top = `group_carrier(unit_group(integer_mod_ring N0))`
  and m = `nproduct sq (\r. r)`
  and lev = `N0 * nproduct sq (\r. r)`
  and hm = `cohcarrier_tw_units p (nproduct sq (\r. r)) sq`
  and hn = `cohcarrier_tw_units p (N0 * nproduct sq (\r. r)) sq`
  and glm = `general_linear_group (integer_mod_ring (nproduct sq (\r. r)))
             :(int^2^2)group`
  and psi = `mlxq_psi (k:A ring) p sq x1`
  and xv = el 6 (fst(strip_forall mlxq_descent_tm)) in
  let h1y = list_mk_icomb "ml_h1_coeff" [`N0:num`; top; m; mlxq_wy; mlxq_ay]
  and hk = list_mk_icomb "cohcarrier_h1" [lev; hn; `ring_module (k:A ring)`]
  and ha = list_mk_icomb "cohcarrier_h1" [lev; hn; `ring_module (Ap:P ring)`]
  and carr h = list_mk_icomb "group_carrier" [list_mk_icomb "FST" [h]]
  and idof h = list_mk_icomb "group_id" [list_mk_icomb "FST" [h]]
  and smul h a x = list_mk_comb(list_mk_icomb "SND" [h],[a; x])
  and inc x s = list_mk_icomb "IN" [x; s] in
  let w1 = mk_comb(list_mk_icomb "hcoh_h1_map"
                     [mlxq_gam; mlxq_wy; mlxq_ry; psi],xv) in
  let psw = mk_comb(mk_var("ps",mk_fun_ty (type_of w1) `:int^2^2->A`),w1)
  and heckey l x = list_mk_icomb "ml_hecke_coeff"
                     [`N0:num`; top; m; mlxq_wy; mlxq_ay; l; x]
  and tl md x = list_mk_icomb "cohcarrier_hecke_t" [lev; hn; `l:num`; md; x]
  and dia x = list_mk_icomb "cohcarrier_diamond" [lev; hn; `d:int`; x]
  and jcl = `(jf:P->A) ((cl:num->P) l)`
  and units = `group_carrier(unit_group(integer_mod_ring
                 (N0 * nproduct sq (\r. r))))` in
  let jf_tac =
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `Ap:P ring` THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hyp" o check (fun th ->
    is_forall(concl th) && free_in `ls:num->bool` (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `!r. r IN sq ==> prime r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(nproduct sq (\r. r),N0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(mk_binop `(subgroup_of):(int->bool)->(int)group->bool` hm
              `unit_group(integer_mod_ring (nproduct sq (\r. r)))`,
            mk_binop `(subgroup_of):(int->bool)->(int)group->bool` hn
              `unit_group(integer_mod_ring (N0 * nproduct sq (\r. r)))`))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVIDES_LMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sq:num->bool`; `p:num`] MLXQ_PRODUCT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MLXQ_RED_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (list_mk_conj
     [list_mk_icomb "group_action" [glm; `mgs_pairs sq`; `mgs_pairs_acts sq`];
      list_mk_icomb "group_action"
       [glm; `mlxq_cosets p sq`; `mlxq_cosets_acts sq`]])
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
      ASM_SIMP_TAC[mgs_torus_set];
      REWRITE_TAC[mlxq_cosets_acts] THEN
      MATCH_MP_TAC MLSHP_GROUP_ACTION_HOMOMORPHISM THEN
      EXISTS_TAC `mlxq_group sq` THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N0:num`; top; m; `mgs_pairs sq`;
                 `mgs_pairs_acts sq`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  MP_TAC(ISPECL [`N0:num`; top; m; `mlxq_cosets p sq`;
                 `mlxq_cosets_acts sq`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; GSYM ml_coeff_module] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`N0:num`; m; hm; hn; `mlxq_cosets p sq`;
                 `mlxq_cosets_acts sq`; `mlxq_cosets_base p sq`; `k:A ring`]
    MLSHAP_COEFF_SHAPIRO_BOREL_H) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [mlxq_cosets_good]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLXQ_TW_UNITS_REDUCE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "pshom")
   (CONJUNCTS_THEN2 (LABEL_TAC "psinj")
     (LABEL_TAC "pshecke" o CONJUNCT2)))) THEN
  MP_TAC(REWRITE_RULE[GSYM ml_h1_coeff]
   (ISPECL [`N0:num`; `sq:num->bool`; `k:A ring`; `p:num`; xv]
      MLXQ_CLASS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:num->(int^2->bool)#(int^2->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `k:A ring`; `p:num`;
                 `x1:num->(int^2->bool)#(int^2->bool)`]
    MLXQ_PSI_PHI_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `N0:num`; top; m; mlxq_wx; mlxq_wy; mlxq_ax;
                 mlxq_ay; psi] MLCOEFF_H1_MAP_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mhom") THEN
  USE_THEN "mhom" (MP_TAC o SPEC xv o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`l:num`,mk_imp(`(l:num) IN ls`,
      mk_eq(heckey `l:num` w1,smul h1y jcl w1))))
  (LABEL_TAC "eig1") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    mlxq_use "hyp" [`l:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N0:num`; top; m; mlxq_wx; mlxq_wy; mlxq_ax;
                   mlxq_ay; psi; `l:num`; xv] MLCOEFF_HECKE_NATURAL) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "mhom" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    ASM_REWRITE_TAC[] THEN jf_tac;
    ALL_TAC] THEN
  USE_THEN "pshom" (MP_TAC o SPEC w1 o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN (mk_neg(mk_eq(psw,idof hk))) ASSUME_TAC THENL
   [DISCH_TAC THEN mlxq_use "psinj" [w1] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_forall([`l:num`; `d:int`],mk_imp(list_mk_conj
     [`(l:num) IN ls`; inc `d:int` units;
      inc `ring_of_int (integer_mod_ring (nproduct sq (\r. r)))
                       (d * d * &l)` hm],
     mk_eq(dia (tl `ring_module (k:A ring)` psw),smul hk jcl psw))))
  (LABEL_TAC "eigw") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
    mlxq_use "hyp" [`l:num`] THEN STRIP_TAC THEN
    mlxq_use "pshecke" [`l:num`; `d:int`; w1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    mlxq_use "eig1" [`l:num`] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pshom" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    ASM_REWRITE_TAC[] THEN jf_tac;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; `k:A ring`; `jf:P->A`; lev; hn; psw]
    MLCRP_CLASS_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:P` (X_CHOOSE_THEN `zeta:int^2^2->P`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "den")))))) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module (Ap:P ring)),FST(ring_module (k:A ring))) jf /\
    (!u v. u IN group_carrier(FST(ring_module Ap)) /\
           v IN group_carrier(FST(ring_module Ap)) /\ jf u = jf v
           ==> u = v)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `ring_monomorphism (Ap:P ring,k:A ring) jf` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(list_mk_icomb "module" [`k:A ring`; hk],
            list_mk_icomb "module" [`Ap:P ring`; ha]))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(jf:P->A) s IN ring_carrier k` ASSUME_TAC THENL
   [jf_tac; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (k:A ring) ((jf:P->A) s)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FIELD_UNIT th]) THEN
    MP_TAC(ISPECL [`Ap:P ring`; `k:A ring`; `jf:P->A`; `s:P`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `zeta:int^2^2->P` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC (mk_neg(mk_eq(psw,idof hk))) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MLXQ_MODULE_UNIT_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(jf:P->A) s`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "den" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
  mlxq_use "hyp" [`l:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN (inc jcl `ring_carrier (k:A ring)`) ASSUME_TAC THENL
   [jf_tac; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; lev; hn; `l:num`]
    MLLIFT_HECKE_T_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; lev; hn; `l:num`]
    MLLIFT_HECKE_T_HOMOMORPHISM) THEN
  MP_TAC(REWRITE_RULE[GSYM ring_module] (ISPECL
   [`Ap:P ring`; lev; hn; `ring_additive_group (Ap:P ring)`;
    `ring_mul (Ap:P ring)`; `d:int`] COHCARRIER_DIAMOND_HOMOMORPHISM)) THEN
  MP_TAC(REWRITE_RULE[GSYM ring_module] (ISPECL
   [`k:A ring`; lev; hn; `ring_additive_group (k:A ring)`;
    `ring_mul (k:A ring)`; `d:int`] COHCARRIER_DIAMOND_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MULT_EQ_0] THEN
  DISCH_THEN(LABEL_TAC "dk") THEN DISCH_THEN(LABEL_TAC "da") THEN
  DISCH_THEN(LABEL_TAC "tk") THEN DISCH_THEN(LABEL_TAC "ta") THEN
  let zv = `zeta:int^2^2->P` and rma = `ring_module (Ap:P ring)`
  and rmk = `ring_module (k:A ring)` and js = `(jf:P->A) s` in
  let tz = tl rma zv and tkw = tl rmk psw
  and sz = smul ha `(cl:num->P) l` zv
  and hom_in lab =
    USE_THEN lab (MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
  and hom_smul lab a x =
    USE_THEN lab (MP_TAC o SPECL [a; x] o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC in
  SUBGOAL_THEN
   (list_mk_conj [inc tz (carr ha); inc (dia tz) (carr ha);
                  inc sz (carr ha); inc tkw (carr hk)])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [hom_in "ta" THEN ASM_REWRITE_TAC[];
      hom_in "da" THEN hom_in "ta" THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`Ap:P ring`; ha] MODULE_SMUL_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      hom_in "tk" THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; lev; hn; rma; `jf:P->A`; dia tz; sz]
    MLLIFT_COEFF_MAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`Ap:P ring`; `k:A ring`; lev; hn; rma; rmk; `jf:P->A`; tz;
                 `d:int`] MLXQ_COEFF_MAP_DIAMOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE; MULT_EQ_0] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`Ap:P ring`; `k:A ring`; lev; hn; `l:num`; rma; rmk;
                 `jf:P->A`; zv] MLLIFT_COEFF_MAP_HECKE_T) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "den" SUBST1_TAC THEN
  hom_smul "tk" js psw THEN hom_smul "dk" js tkw THEN
  mlxq_use "eigw" [`l:num`; `d:int`] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`Ap:P ring`; lev; hn; rma; rmk; `jf:P->A`;
                 `(cl:num->P) l`; jcl; zv] MLLIFT_COEFF_MAP_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "den" SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; hk] MODULE_MUL_SMUL_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [js; jcl; psw] th) THEN
    MP_TAC(SPECL [jcl; js; psw] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 6. THE CORNER, for a set ls of primes outside INs with values cl l in Ap: *)
(* lemmas on the level and the statement as a term. The theorem              *)
(* ML_XI_POSITIVE_NZ_LS is proved in section 8, behind the facts of the      *)
(* coset sets: a nonzero class z of the span of the corner over Fr           *)
(* with T_l z = jf (cl l) z for the l of ls gives a nonzero class over Ap at *)
(* the level N DIV m with <d> T_l = cl l for the l of ls and the unit        *)
(* classes d with d d l in cohcarrier_tw_units p m INs modulo m. The proof:  *)
(* N = N0 m^2 with N0 prime to m (the squares of the primes of INs divide N, *)
(* their cubes do not); z is not killed by the operator of the central       *)
(* element (ML_XI_LEVEL_POINT_INJECTIVE); Shapiro's isomorphism for the      *)
(* pairs of lines (ML_XI_OP_SHAPIRO) turns z into a class xc of              *)
(* H^1(Gamma_0(N0), Fr[mgs_pairs INs]) that the central element does not     *)
(* kill, an eigenclass of the T_l, l in ls, with the values jf (cl l);       *)
(* MLXQ_DESCENT gives the class over Ap at the level N0 m = N DIV m.         *)
(* ========================================================================= *)

let MLXQ_LEVEL_SQUARE = prove
 (`!N sq. FINITE sq /\ (!q. q IN sq ==> prime q /\ q EXP 2 divides N)
          ==> nproduct sq (\r. r) EXP 2 divides N`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NPRODUCT_CLAUSES; EXP_ONE; DIVIDES_1; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "all")) THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; MULT_EXP] THEN
  MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[COPRIME_EXP2; ARITH_EQ] THEN
  CONJ_TAC THENL
   [USE_THEN "ih" MATCH_MP_TAC THEN USE_THEN "all" ACCEPT_TAC;
    ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [mlxq_use "all" [`r:num`] THEN SIMP_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((r:num) IN s)` THEN
      ASM_REWRITE_TAC[]]]);;

let MLXQ_DIV_SQUARE = prove
 (`!a b. ~(b = 0) ==> (a * b EXP 2) DIV b = a * b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
  ASM_REWRITE_TAC[EXP_2; ADD_CLAUSES; MULT_ASSOC; LT_NZ]);;

(* The reduction modulo m of d d l computed modulo n0 m.                     *)

let MLXQ_REM_MUL_REDUCE = prove
 (`!n0 m (d:int) l.
        ring_of_int (integer_mod_ring m)
         (ring_mul (integer_mod_ring (n0 * m))
            (ring_mul (integer_mod_ring (n0 * m)) d d) (&l rem &(n0 * m))) =
        ring_of_int (integer_mod_ring m) (d * d * &l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING; INT_REM_EQ;
              GSYM INT_OF_NUM_MUL] THEN
  W(fun (_,w) ->
    let c = rand(rator(rator w)) in
    let ab = lhand c and kk = rand c in
    MAP_EVERY (fun t -> MP_TAC(SPECL [t; kk] INT_REM_MOD_SELF))
      [ab; lhand(lhand ab); lhand(rand ab)]) THEN
  CONV_TAC INTEGER_RULE);;

let mlxq_good_all_tm =
 `!p sq. FINITE sq /\ (!q. q IN sq ==> prime q) /\ prime p /\ ~(p = 2)
         ==> mlxq_cosets_good p sq`;;

let mlxq_pos_ls_tm =
  let _,a,_ = mlcl_mult_parts in
  let ap = mlcl_mv "Ap" and hap = mlcl_mv "hAp" and chp = mlcl_mv "chp"
  and fr = mlcl_mv "Fr" and jf = mlcl_mv "jf" in
  let tya = hd(snd(dest_type(type_of ap))) in
  let cl = mk_var("cl",mk_fun_ty `:num` tya) and ls = `ls:num->bool` in
  let pinj = ISPECL (mlxp_vars @ [`N0:num`; ap; hap; fr; jf])
               ML_XI_LEVEL_POINT_INJECTIVE in
  let zb,bod = dest_forall(rand(concl pinj)) in
  let z0 = mk_var("z0",type_of zb) in
  let span_in = vsubst [z0,zb] (lhand(lhand bod)) and idfr = rand(rand bod) in
  let h1fr = rand(rator(rand span_in)) in
  let nv,topn,rmfr = match snd(strip_comb h1fr) with
      [x; y; z] -> x,y,z | _ -> failwith "mlxq_pos_ls_tm" in
  let lv = `l:num` and dv = `d:int` in
  let eig = mk_eq(
    list_mk_icomb "cohcarrier_hecke_t" [nv; topn; lv; rmfr; z0],
    list_mk_comb(list_mk_icomb "SND" [h1fr],
                 [mk_comb(jf,mk_comb(cl,lv)); z0])) in
  let inc x st = list_mk_icomb "IN" [x; st] in
  let nz = mk_exists(z0,list_mk_conj
   [span_in; mk_neg(mk_eq(z0,idfr));
    mk_forall(lv,mk_imp(inc lv ls,list_mk_conj
     [`prime l`; mk_neg(inc lv mlxp_ins);
      inc (mk_comb(cl,lv)) (list_mk_icomb "ring_carrier" [ap]); eig]))]) in
  let lev = mk_binop `DIV` nv `nproduct (INs:num->bool) (\q. q)` in
  let hn = list_mk_icomb "cohcarrier_tw_units" [mlcl_cv "p"; lev; mlxp_ins] in
  let rma = list_mk_icomb "ring_module" [ap] in
  let h1 = list_mk_icomb "cohcarrier_h1" [lev; hn; rma] in
  let zv = mk_var("z",mk_fun_ty `:int^2^2` tya) in
  let units = list_mk_icomb "group_carrier"
    [list_mk_icomb "unit_group" [list_mk_icomb "integer_mod_ring" [lev]]] in
  let hm = list_mk_icomb "cohcarrier_tw_units"
    [mlcl_cv "p"; `nproduct (INs:num->bool) (\r. r)`; mlxp_ins] in
  let cls = list_mk_forall([lv; dv],mk_imp(list_mk_conj
    [inc lv ls; inc dv units;
     inc `ring_of_int (integer_mod_ring (nproduct (INs:num->bool) (\r. r)))
                      (d * d * &l)` hm],
    mk_eq(list_mk_icomb "cohcarrier_diamond" [lev; hn; dv;
            list_mk_icomb "cohcarrier_hecke_t" [lev; hn; lv; rma; zv]],
          list_mk_comb(list_mk_icomb "SND" [h1],[mk_comb(cl,lv); zv])))) in
  let cnc = mk_exists(zv,list_mk_conj
   [inc zv (list_mk_icomb "group_carrier" [list_mk_icomb "FST" [h1]]);
    mk_neg(mk_eq(zv,list_mk_icomb "group_id" [list_mk_icomb "FST" [h1]]));
    cls]) in
  list_mk_forall(mlxp_vars,mk_imp(list_mk_conj mlxp_hyps,
    list_mk_forall([ap; hap; chp; fr; jf; cl; ls],
      mk_imp(list_mk_conj(map (fun i -> el i a) (41--50) @ [nz]),cnc))));;

(* ========================================================================= *)
(* 7. THE COSET SETS ARE GOOD: for a finite set sq of primes with product m  *)
(* and an odd prime p, (1) every unit modulo m is a square times a unit of   *)
(* order prime to p (in a finite group with n = p^a e elements, p not        *)
(* dividing e, and p^a x = 2 e y + 1: u = (u^(e y))^-2 u^(p^a x), and the    *)
(* e-th power of u^(p^a x) is 1); (2) GL2(Z/m) is transitive on the product  *)
(* of the coset sets (a family of matrices of the GL2(Z/q) is the reduction  *)
(* of one matrix of GL2(Z/m): the Chinese remainder theorem for the entries  *)
(* of the matrices and of their inverses); (3) the stabilizer of the base    *)
(* point is the group of the upper triangular s with s11/s22 in hm.          *)
(* ========================================================================= *)

let MLXQ_GROUP_SQUARE_COPRIME = prove
 (`!(G:A group) p u.
        FINITE(group_carrier G) /\ prime p /\ ~(p = 2) /\
        u IN group_carrier G
        ==> ?w c e. w IN group_carrier G /\ c IN group_carrier G /\
                    coprime(e,p) /\ group_pow G c e = group_id G /\
                    u = group_mul G (group_mul G w w) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`CARD(group_carrier (G:A group))`; `p:num`]
    INDEX_DECOMPOSITION) THEN
  ABBREV_TAC `a = index p (CARD(group_carrier (G:A group)))` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `~(CARD(group_carrier (G:A group)) = 0) /\ ~(p = 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY] THEN
    ASM_MESON_TAC[PRIME_1];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. group_pow G (group_pow G (u:A) (p EXP a * x)) e = group_id G`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
    SUBGOAL_THEN `(p EXP a * x) * e = CARD(group_carrier (G:A group)) * x`
    SUBST1_TAC THENL
     [UNDISCH_THEN `p EXP a * e = CARD(group_carrier (G:A group))`
       (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MULT_AC];
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_GROUP_ORDER; GROUP_POW_ID]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p EXP a`; `2 * e`] COPRIME_BEZOUT_STRONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP; COPRIME_RMUL] THEN CONJ_TAC THENL
     [DISJ1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[PRIME_2];
        ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
      DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
      REWRITE_TAC[EVEN_MULT; ARITH]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv G (group_pow G (u:A) (e * y))`;
    `group_pow G (u:A) (p EXP a * x)`; `e:num`] THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_POW] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(2 * e) * y + 1 = (e * y + e * y) + 1` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
  SUBGOAL_THEN `group_pow G (u:A) (e * y) IN group_carrier G` MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SPEC_TAC(`group_pow G (u:A) (e * y)`,`t:A`) THEN GEN_TAC THEN DISCH_TAC THEN
  GROUP_TAC);;

let MLXQ_UNITS_SQUARE = prove
 (`!p m (sq:num->bool) u.
        ~(m = 0) /\ (!v. v IN sq ==> v divides m) /\ prime p /\ ~(p = 2) /\
        u IN group_carrier(unit_group(integer_mod_ring m))
        ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                  c IN cohcarrier_tw_units p m sq /\
                  u = ring_mul (integer_mod_ring m)
                        (ring_mul (integer_mod_ring m) w w) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring m)`; `p:num`; `u:int`]
    MLXQ_GROUP_SQUARE_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring m)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; UNIT_GROUP; SUBSET; IN_ELIM_THM;
                    RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP_POW; INTEGER_MOD_RING_POW;
              el 1 (CONJUNCTS UNIT_GROUP); el 3 (CONJUNCTS UNIT_GROUP);
              el 3 (CONJUNCTS INTEGER_MOD_RING); INT_REM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` (X_CHOOSE_THEN `c:int`
   (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`w:int`; `c:int`] THEN
  ASM_REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN EXISTS_TAC `e:num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
  EXISTS_TAC `&m:int` THEN ASM_SIMP_TAC[GSYM num_divides]);;

(* An integer prime to every element of a finite set of numbers is prime to  *)
(* their product.                                                            *)

let MLXQ_INT_COPRIME_NPRODUCT = prove
 (`!sq (x:int). FINITE sq /\ (!r. r IN sq ==> coprime(x,&r))
                ==> coprime(x,&(nproduct sq (\r. r)))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FORALL_IN_INSERT; GSYM INT_OF_NUM_MUL;
           INT_COPRIME_RMUL] THEN
  GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN CONV_TAC INTEGER_RULE);;

(* The determinant of a matrix of reduced residues is a unit modulo n iff    *)
(* it is prime to n as an integer.                                           *)

let MLXQ_DET_UNIT_COPRIME = prove
 (`!n a b c d.
        a rem &n = a /\ b rem &n = b /\ c rem &n = c /\ d rem &n = d
        ==> (ring_unit (integer_mod_ring n)
              (ring_sub (integer_mod_ring n)
                 (ring_mul (integer_mod_ring n) a d)
                 (ring_mul (integer_mod_ring n) b c)) <=>
             coprime(a * d - b * c,&n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (integer_mod_ring n)
      (ring_mul (integer_mod_ring n) a d)
      (ring_mul (integer_mod_ring n) b c) =
    ring_of_int (integer_mod_ring n) (a * d - b * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT];
    REWRITE_TAC[INTEGER_MOD_RING_UNIT; RING_OF_INT] THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INT_COPRIME_LREM]]);;

let MLXQ_REM_REM_CONG = prove
 (`!(x:int) y m r.
        r divides m /\ (x == y) (mod &r) /\ y rem &r = y
        ==> (x rem &m) rem &r = y`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  MP_TAC(SPECL [`x:int`; `&m:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(x:int == y) (mod &r)` THEN
  UNDISCH_TAC `(r:num) divides m` THEN REWRITE_TAC[num_divides] THEN
  SPEC_TAC(`x rem &m`,`z:int`) THEN CONV_TAC INTEGER_RULE);;

(* A family of matrices of the GL2(Z/r), r in a finite set sq of primes, is  *)
(* the family of the reductions of one matrix of GL2(Z/m), m the product.    *)

let MLXQ_GL_CRT = prove
 (`!sq (tf:num->int^2^2).
        FINITE sq /\ (!r. r IN sq ==> prime r) /\
        (!r. r IN sq
             ==> tf r IN group_carrier
                          (general_linear_group (integer_mod_ring r)))
        ==> ?s. s IN group_carrier
                      (general_linear_group
                        (integer_mod_ring (nproduct sq (\r. r)))) /\
                !r. r IN sq
                    ==> ring_matrix_map (ring_of_int (integer_mod_ring r)) s =
                        tf r`,
  let inst_tac lab = USE_THEN lab (fun th ->
    MP_TAC(MP (SPEC `r:num` th) (ASSUME `(r:num) IN sq`))) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tf"))) THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`sq:num->bool`; t] MGSP_CRT_PRIMES))
   [`\r:num. (tf r:int^2^2)$1$1`; `\r:num. (tf r:int^2^2)$1$2`;
    `\r:num. (tf r:int^2^2)$2$1`; `\r:num. (tf r:int^2^2)$2$2`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (LABEL_TAC "d")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` (LABEL_TAC "c")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` (LABEL_TAC "b")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (LABEL_TAC "a")) THEN
  SUBGOAL_THEN
   `!r. r IN sq
        ==> (tf r:int^2^2)$1$1 rem &r = tf r$1$1 /\
            tf r$1$2 rem &r = tf r$1$2 /\
            tf r$2$1 rem &r = tf r$2$1 /\
            tf r$2$2 rem &r = tf r$2$2 /\
            coprime(tf r$1$1 * tf r$2$2 - tf r$1$2 * tf r$2$1,&r)`
  (LABEL_TAC "ent") THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN inst_tac "tf" THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2;
                INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    DISCH_THEN(fun th -> let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (butlast cs) THEN MP_TAC(last cs)) THEN
    ASM_SIMP_TAC[MLXQ_DET_UNIT_COPRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a * d - b * c:int,&m)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC MLXQ_INT_COPRIME_NPRODUCT THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    USE_THEN "ent" (fun th -> MP_TAC(last(CONJUNCTS
      (MP (SPEC `r:num` th) (ASSUME `(r:num) IN sq`))))) THEN
    MAP_EVERY inst_tac ["a"; "b"; "c"; "d"] THEN
    SPEC_TAC(`((tf:num->int^2^2) r)$1$1`,`a0:int`) THEN
    SPEC_TAC(`((tf:num->int^2^2) r)$1$2`,`b0:int`) THEN
    SPEC_TAC(`((tf:num->int^2^2) r)$2$1`,`c0:int`) THEN
    SPEC_TAC(`((tf:num->int^2^2) r)$2$2`,`d0:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mat2 (a rem &m) (b rem &m) (c rem &m) (d rem &m):int^2^2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2;
                INTEGER_MOD_RING_CARRIER_REM_EQ; INT_REM_REM] THEN
    MP_TAC(SPECL [`m:num`; `a rem &m`; `b rem &m`; `c rem &m`; `d rem &m`]
      MLXQ_DET_UNIT_COPRIME) THEN
    REWRITE_TAC[INT_REM_REM] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `coprime(a * d - b * c:int,&m)` THEN
    MAP_EVERY (fun t -> MP_TAC(SPECL [t; `&m:int`] INT_REM_MOD_SELF))
     [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    SPEC_TAC(`a rem &m`,`a1:int`) THEN SPEC_TAC(`b rem &m`,`b1:int`) THEN
    SPEC_TAC(`c rem &m`,`c1:int`) THEN SPEC_TAC(`d rem &m`,`d1:int`) THEN
    CONV_TAC INTEGER_RULE;
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ;
                INTEGER_MOD_RING_OF_INT] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC MLXQ_REM_REM_CONG THEN
    ASM_SIMP_TAC[]]);;

(* Clause (2): GL2(Z/m) is transitive on the product of the coset sets.      *)

let MLXQ_COSETS_TRANSITIVE = prove
 (`!p sq x.
        FINITE sq /\ (!r. r IN sq ==> prime r) /\ x IN mlxq_cosets p sq
        ==> ?s. s IN group_carrier
                      (general_linear_group
                        (integer_mod_ring (nproduct sq (\r. r)))) /\
                mlxq_cosets_acts sq s (mlxq_cosets_base p sq) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mlxq_cosets; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `tf:num->int^2^2` (LABEL_TAC "tf") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(SPECL [`sq:num->bool`; `tf:num->int^2^2`] MLXQ_GL_CRT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    mlxq_use "tf" [`r:num`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[mlxq_cosets_acts; mlxq_cosets_act; mlxq_red;
              mlxq_cosets_base; RESTRICTION_UNIQUE] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; LEFT_COSET_AS_IMAGE] THEN
  mlxq_use "tf" [`q:num`] THEN SIMP_TAC[LEFT_COSET_AS_IMAGE]);;

(* Clause (3). A matrix of GL2(f) lies in the Borel group of h iff its lower *)
(* left entry is 0 and the quotient of its diagonal entries lies in h.       *)

let MLXQ_BOREL_ENTRIES = prove
 (`!(f:B ring) h t.
        h subgroup_of unit_group f /\
        t IN group_carrier(general_linear_group f)
        ==> (t IN gl2_borel_subgroup f h <=>
             t$2$1 = ring_0 f /\ ring_div f (t$1$1) (t$2$2) IN h)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a1:B`; `b1:B`; `c1:B`; `d1:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "hu" o CONJUNCT1) THEN
  REWRITE_TAC[gl2_borel_subgroup; IN_ELIM_THM; RING_MAT2_EQ] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
     (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_div f (ring_mul f a d) d:B = a`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    mlxq_use "hu" [`a:B`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV;
                 RING_UNIT_IN_CARRIER; RING_MUL_RINV; RING_MUL_RID];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_div f a1 d1:B`; `b1:B`; `d1:B`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit f (d1:B)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_unit f (ring_sub f (ring_mul f a1 d1) (ring_mul f b1 c1):B)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                   RING_UNIT_MUL_EQ] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV;
                 RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_RID]]);;

(* A unit u modulo m lies in cohcarrier_tw_units p m sq iff its reduction    *)
(* modulo every q of sq lies in ml_xi_units p q.                             *)

let MLXQ_TW_UNITS_PRIMEWISE = prove
 (`!p m (sq:num->bool) u.
        ~(m = 0) /\ (!v. v IN sq ==> v divides m) /\
        u IN group_carrier(unit_group(integer_mod_ring m))
        ==> (u IN cohcarrier_tw_units p m sq <=>
             !q. q IN sq
                 ==> ring_of_int (integer_mod_ring q) u IN ml_xi_units p q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_xi_units; cohcarrier_tw_units; IN_ELIM_THM;
              FORALL_IN_INSERT; NOT_IN_EMPTY; UNIT_GROUP;
              INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM_EQ; INT_REM_REM;
              INT_COPRIME_LREM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(!v. P v ==> (Q v <=> R v))
    ==> ((!v:num. P v ==> Q v) <=> (!v. P v ==> R v))`) THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `coprime(u:int,&q)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `coprime(u:int,&m)` THEN
    SUBGOAL_THEN `(&q:int) divides &m` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM num_divides]; CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `((u rem &q) pow c == u pow c) (mod &q)` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_POW THEN REWRITE_TAC[INT_REM_MOD_SELF];
    CONV_TAC INTEGER_RULE]);;

let MLXQ_COSETS_STABILIZER = prove
 (`!p sq (s:int^2^2).
        FINITE sq /\ (!r. r IN sq ==> prime r) /\
        s IN group_carrier
              (general_linear_group (integer_mod_ring (nproduct sq (\r. r))))
        ==> (mlxq_cosets_acts sq s (mlxq_cosets_base p sq) =
             mlxq_cosets_base p sq <=>
             s$2$1 = ring_0 (integer_mod_ring (nproduct sq (\r. r))) /\
             ring_div (integer_mod_ring (nproduct sq (\r. r)))
                      (s$1$1) (s$2$2) IN
             cohcarrier_tw_units p (nproduct sq (\r. r)) sq)`,
  let all_tac = MATCH_MP_TAC(MESON[]
   `(!v. P v ==> (Q v <=> R v))
    ==> ((!v:num. P v ==> Q v) <=> (!v. P v ==> R v))`) THEN
   X_GEN_TAC `q:num` THEN DISCH_TAC
  and zero = el 2 (CONJUNCTS INTEGER_MOD_RING) in
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN STRIP_TAC THEN
  DISCH_THEN(LABEL_TAC "sgl") THEN
  SUBGOAL_THEN
   `mlxq_cosets_acts sq (ring_mat2 a b c d) (mlxq_cosets_base p sq) =
    mlxq_cosets_base p sq <=>
    !q. q IN sq
        ==> c rem &q = &0 /\
            ring_div (integer_mod_ring q) (a rem &q) (d rem &q) IN
            ml_xi_units p q`
  SUBST1_TAC THENL
   [REWRITE_TAC[mlxq_cosets_acts; mlxq_cosets_act; mlxq_red;
                mlxq_cosets_base; RESTRICTION_EXTENSION] THEN
    all_tac THEN ASM_SIMP_TAC[RESTRICTION] THEN
    REWRITE_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN
    MP_TAC(SPECL [`m:num`; `q:num`] MGSP_FACTOR_ACTION) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mat2 a b c d:int^2^2` o CONJUNCT1) THEN
    ANTS_TAC THENL [USE_THEN "sgl" ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `ml_xi_units p q`]
      MLXQ_BOREL_SUBGROUP) THEN
    REWRITE_TAC[ML_XI_UNITS_SUBGROUP] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `ml_xi_units p q`;
      `ring_matrix_map (ring_of_int (integer_mod_ring q))
                       (ring_mat2 a b c d):int^2^2`] MLXQ_BOREL_ENTRIES) THEN
    ASM_REWRITE_TAC[ML_XI_UNITS_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT;
                INTEGER_MOD_RING_OF_INT; zero];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; zero] THEN
  USE_THEN "sgl" (MP_TAC o REWRITE_RULE
   [IN_GENERAL_LINEAR_GROUP_MAT2; INTEGER_MOD_RING_CARRIER_REM_EQ]) THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "det" (last cs)) THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM] THEN
  SUBGOAL_THEN `(!q. q IN sq ==> c rem &q = &0) <=> c:int = &0`
  SUBST1_TAC THENL
   [EQ_TAC THENL
     [REWRITE_TAC[INT_REM_EQ_0] THEN DISCH_TAC THEN
      MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:int`) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_REM_ZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `ring_unit (integer_mod_ring m) a /\ ring_unit (integer_mod_ring m) d`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_UNIT; INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "det" MP_TAC THEN
    MP_TAC(SPECL [`m:num`; `a:int`; `b:int`; `&0:int`; `d:int`]
      MLXQ_DET_UNIT_COPRIME) THEN
    ASM_REWRITE_TAC[INT_REM_ZERO] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `m:num`; `sq:num->bool`;
                `ring_div (integer_mod_ring m) a d`]
    MLXQ_TW_UNITS_PRIMEWISE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_DIV];
    DISCH_THEN SUBST1_TAC] THEN
  all_tac THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `m:num`]
    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT) THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CHAR] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_div; GSYM INTEGER_MOD_RING_OF_INT] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_INV th;
    RING_INV; RING_UNIT_IN_CARRIER]));;

(* The three clauses together: the coset sets are good.                      *)

let MLXQ_COSETS_GOOD = prove
 (mlxq_good_all_tm,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlxq_cosets_good] THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLXQ_UNITS_SQUARE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num->int^2^2->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLXQ_COSETS_TRANSITIVE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLXQ_COSETS_STABILIZER THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 8. THE STATEMENT FOR A SET ls AND THE STATEMENT WITH THE CLAUSE (a): the  *)
(* latter is the former at ls = the primes outside sp and cl l = the value   *)
(* of the point at T_l (such an l is not in INs, whose primes divide N; the  *)
(* condition on d d l modulo N DIV m is reduced modulo m).                   *)
(* ========================================================================= *)

let ML_XI_POSITIVE_NZ_LS = mlxp_prove
 (mlxq_pos_ls_tm,
  let ap = mlcl_mv "Ap" and hap = mlcl_mv "hAp" and chp = mlcl_mv "chp"
  and fr = mlcl_mv "Fr" and jf = mlcl_mv "jf" in
  let parse = mlcm_parse_ctx (mlxp_vars @ [ap; hap; chp; fr; jf; `N0:num`]) in
  let fty = hd(snd(dest_type(type_of fr)))
  and tya = hd(snd(dest_type(type_of ap))) in
  let sub tm = vsubst [`INs:num->bool`,`sq:num->bool`;
                       fr,mk_var("k",type_of fr)] (inst [fty,`:A`] tm) in
  let m = `nproduct INs (\r. r)`
  and top0 = `group_carrier(unit_group(integer_mod_ring N0))`
  and wx = sub mlxq_wx and ax = sub mlxq_ax and rx = sub mlxq_rx in
  let h1x = list_mk_icomb "ml_h1_coeff" [`N0:num`; top0; m; wx; ax]
  and h1n = parse (mlcm_s_h1 "Fr")
  and carr h = list_mk_icomb "group_carrier" [list_mk_icomb "FST" [h]]
  and idof h = list_mk_icomb "group_id" [list_mk_icomb "FST" [h]]
  and inc x s = list_mk_icomb "IN" [x; s] in
  let xcv = mk_var("xc",hd(snd(dest_type(hd(snd(dest_type(type_of h1x)))))))
  and z0 = mk_var("z0",type_of mlcl_zv)
  and zeta_v = mk_var("zeta",mk_fun_ty `:int^2^2` tya)
  and xi = parse "ml_xi_elts Fr p INs"
  and cl = mk_var("cl",mk_fun_ty `:num` tya) and ls = `ls:num->bool` in
  let jcl = mk_comb(jf,mk_comb(cl,`l:num`)) in
  let xi_xc =
    mk_comb(list_mk_icomb "hcoh_h1_map" [mlxq_gam; wx; rx; xi],xcv) in
  MP_TAC MLXQ_COSETS_GOOD THEN
  DISCH_THEN(LABEL_TAC "good") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun hth ->
   let hs = CONJUNCTS hth in
   REPEAT GEN_TAC THEN DISCH_THEN(fun pth ->
    let pts = CONJUNCTS pth in
    MAP_EVERY ASSUME_TAC
     [el 2 hs; el 16 hs; el 17 hs; el 42 hs; el 2 pts; el 3 pts; el 9 pts] THEN
    LABEL_TAC "h20" (el 19 hs) THEN LABEL_TAC "h44" (el 43 hs) THEN
    X_CHOOSE_THEN z0 (CONJUNCTS_THEN2 (LABEL_TAC "zspan")
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeig"))) (el 10 pts) THEN
    MP_TAC(SPECL [`N:num`; `INs:num->bool`] MLXQ_LEVEL_SQUARE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      mlxq_use "h44" [`q:num`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num`
      (ASSUME_TAC o ONCE_REWRITE_RULE[MULT_SYM] o SYM) o
      REWRITE_RULE[divides]) THEN
    MP_TAC(SPECL [`N:num`; `N0:num`; `INs:num->bool`] MLXP_INSERT_LEVEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      mlxq_use "h44" [`q:num`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      mlxq_use "h20" [`q:num`] THEN SIMP_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "n0f"))] THEN
    SUBGOAL_THEN `!r. r IN INs ==> prime r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `INs:num->bool` MGSP_NPRODUCT_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `coprime(nproduct INs (\r. r),N0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
      DISCH_TAC THEN mlxq_use "n0f" [`r:num`] THEN
      SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MP_TAC(SPEC `INs:num->bool` MG_S_PRODUCT_TORUS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN (parse "ring_char Fr = 0") ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o
        MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N0:num`; top0; m; `mgs_pairs INs`; `mgs_pairs_acts INs`;
                   fr] MLSHP_GSET_FACTS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      FIRST_ASSUM(ACCEPT_TAC o el 1 o CONJUNCTS o
        GEN_REWRITE_RULE I [mgs_torus_set]);
      DISCH_THEN(fun th -> let cs = CONJUNCTS th in
        ASSUME_TAC(el 2 cs) THEN
        ASSUME_TAC(REWRITE_RULE[GSYM ml_coeff_module] (el 3 cs)))] THEN
    SUBGOAL_THEN (list_mk_icomb "module" [fr; h1x]) ASSUME_TAC THENL
     [REWRITE_TAC[ml_h1_coeff] THEN
      MP_TAC(ISPECL [fr; mlxq_gam; wx; rx] MLCOEFF_H1_STRUCTURE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL (mlxp_vars @ [`N0:num`; ap; hap; fr; jf])
      ML_XI_LEVEL_POINT_INJECTIVE) THEN
    ANTS_TAC THENL
     [ASSUM_LIST(fun asl ->
        W(fun (_,w) -> ACCEPT_TAC(mlcm_prove_conj (asl @ hs) w)));
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC z0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "xinz") THEN
    MP_TAC(ISPECL [`N0:num`; m; `mgs_pairs INs`; `mgs_pairs_acts INs`;
                   `mgs_pairs_base INs`; fr] ML_XI_OP_SHAPIRO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "phiso")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "phhecke")
       (LABEL_TAC "phxi"))))) THEN
    USE_THEN "phiso" (fun th ->
      let cs = CONJUNCTS(MATCH_MP MLXI_ISOMORPHISM_FACTS th) in
      LABEL_TAC "phhom" (el 0 cs) THEN LABEL_TAC "phinj" (el 1 cs) THEN
      LABEL_TAC "phsur" (el 2 cs)) THEN
    SUBGOAL_THEN (inc z0 (carr h1n)) ASSUME_TAC THENL
     [USE_THEN "zspan" (fun th ->
        let sp_tm = rand(concl th) in
        let hh = rand(rator sp_tm) and ss = rand sp_tm in
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
          [fr; list_mk_icomb "FST" [hh]; list_mk_icomb "SND" [hh]; ss]
          MODULE_SPAN_SUBSET))) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
        REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "zspan" ACCEPT_TAC];
      ALL_TAC] THEN
    mlxq_use "phsur" [z0] THEN
    DISCH_THEN(X_CHOOSE_THEN xcv
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    MP_TAC(ISPECL [`N0:num`; `INs:num->bool`; fr; `p:num`] ML_XI_LEVEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN (mk_neg(mk_eq(xi_xc,idof h1x))) ASSUME_TAC THENL
     [DISCH_TAC THEN USE_THEN "xinz" MP_TAC THEN REWRITE_TAC[ml_xi_level] THEN
      mlxq_use "phxi" [xi; xcv] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "phhom" (ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
      ALL_TAC] THEN
    mlxq_use "good" [`p:num`; `INs:num->bool`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N0:num`; `INs:num->bool`; `p:num`; ap; fr; jf; xcv;
                   cl; ls] MLXQ_DESCENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      mlxq_use "zeig" [`l:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zl")))) THEN
      SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
        REWRITE_TAC[PRIME_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `coprime(l,nproduct INs (\r. r))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
        DISCH_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((r:num) IN INs)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [fr; `N0:num`; top0; m; wx; ax; `l:num`]
        MLCOEFF_HECKE_ENDO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN NO_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN (inc jcl (parse "ring_carrier Fr")) ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC ap THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "phinj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [fr; h1x] MODULE_SMUL_GEN) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      mlxq_use "phhecke" [`l:num`; xcv] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "zl" SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN
      USE_THEN "phhom" (MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN zeta_v (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeq")))) THEN
    MP_TAC(SPECL [`N0:num`; m] MLXQ_DIV_SQUARE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC zeta_v THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)));;

let ML_XI_POSITIVE_NZ_A = mlxp_prove
 (mlxq_pos_nz_a_tm,
  let ap = mlcl_mv "Ap" and hap = mlcl_mv "hAp" and chp = mlcl_mv "chp"
  and fr = mlcl_mv "Fr" and jf = mlcl_mv "jf" in
  let parse = mlcm_parse_ctx (mlxp_vars @ [ap; hap; chp; fr; jf]) in
  let tya = hd(snd(dest_type(type_of ap))) in
  let m = `nproduct INs (\r. r)`
  and z0 = mk_var("z0",type_of mlcl_zv)
  and zeta_v = mk_var("zeta",mk_fun_ty `:int^2^2` tya)
  and ls_tm = parse "{l | prime l /\\ ~(l IN sp)}"
  and cl_tm = parse ("\\l. chp (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ")")
  and th_tm = parse mlcm_s_th in
  REPEAT GEN_TAC THEN DISCH_THEN(fun hth ->
   let hs = CONJUNCTS hth in
   let rf = CONJUNCTS(MATCH_MP ML_T1_RING
              (end_itlist CONJ (map (fun i -> el i hs) (2--15)))) in
   REPEAT GEN_TAC THEN DISCH_THEN(fun pth ->
    let pts = CONJUNCTS pth in
    MAP_EVERY ASSUME_TAC [el 42 hs; el 6 pts] THEN
    LABEL_TAC "prS" (el 3 hs) THEN LABEL_TAC "h44" (el 43 hs) THEN
    LABEL_TAC "pjhom" (el 6 rf) THEN
    MP_TAC(SPECL [`N:num`; `INs:num->bool`] MLXQ_LEVEL_SQUARE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      mlxq_use "h44" [`q:num`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num`
      (ASSUME_TAC o ONCE_REWRITE_RULE[MULT_SYM] o SYM) o
      REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `!r. r IN INs ==> prime r` ASSUME_TAC THENL
     [X_GEN_TAC `r:num` THEN DISCH_TAC THEN mlxq_use "h44" [`r:num`] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `INs:num->bool` MGSP_NPRODUCT_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `N DIV nproduct INs (\r. r) = N0 * nproduct INs (\r. r)`
    (LABEL_TAC "lev") THENL
     [MP_TAC(SPECL [`N0:num`; m] MLXQ_DIV_SQUARE) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [ap; hap; chp; fr; jf; cl_tm; ls_tm]
      (MP (SPECL mlxp_vars ML_XI_POSITIVE_NZ_LS) hth)) THEN
    USE_THEN "lev" SUBST1_TAC THEN
    ANTS_TAC THENL
     [MAP_EVERY (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])
        (butlast pts) THEN
      X_CHOOSE_THEN z0 (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) (last pts) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeig")) THEN
      EXISTS_TAC z0 THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [DISCH_TAC THEN mlxq_use "h44" [`l:num`] THEN STRIP_TAC THEN
        UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
        USE_THEN "prS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `l EXP 2 divides N` THEN REWRITE_TAC[EXP_2] THEN
        CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC th_tm THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `gamma0_hecke_algebra N sp` THEN
        CONJ_TAC THENL [USE_THEN "pjhom" ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
        USE_THEN "prS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        mlxq_use "zeig" [`l:num`] THEN DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN zeta_v (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeq")))) THEN
    EXISTS_TAC zeta_v THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcond")))) THEN
    USE_THEN "zeq" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "dcond" MP_TAC THEN
      MP_TAC(SPECL [`p:num`; `N0:num`; m; `INs:num->bool`]
        MLXQ_TW_UNITS_REDUCE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC MLXQ_REM_MUL_REDUCE;
      DISCH_THEN(ACCEPT_TAC o CONV_RULE(DEPTH_CONV BETA_CONV))])));;

the_interface := ml_aut_xi_positive2_saved_interface;;
type_invention_error := ml_aut_xi_positive2_saved_tie;;
