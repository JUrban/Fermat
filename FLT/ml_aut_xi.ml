(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE OPERATOR OF A CENTRAL       *)
(* ELEMENT OF THE GROUP RING OF GL2(Z/m) ON H^1 OF Gamma_0(N m^2).           *)
(*                                                                           *)
(* Let m be prime to N and (xs,a,x0) a torus set of the modulus m (a finite  *)
(* set with a transitive action of GL2(Z/m) and a base point whose           *)
(* stabilizer is the diagonal matrices). Shapiro's lemma                     *)
(* (MLSHAP_TORUS_SET_SHAPIRO) identifies H^1(Gamma_0(N), k[xs]) with         *)
(* Hom(Gamma_0(N m^2), k) for every commutative ring k: the class of a       *)
(* crossed homomorphism f goes to                                            *)
(*     ml_xi_restrict N m x0 f = (y |-> f (conj_lower m y) x0).              *)
(* An endomorphism u of the module k[xs] of GL2(Z/m) acts on the classes (a  *)
(* crossed homomorphism followed by u), hence on Hom(Gamma_0(N m^2), k):     *)
(*     ml_xi_op k N m xs a x0 u.                                             *)
(* ML_XI_OP_SHAPIRO, ML_XI_OP_CLAUSES: it is well defined, an endomorphism   *)
(* of Hom(Gamma_0(N m^2), k), it commutes with every Hecke operator T_l, l   *)
(* <> 0 prime to m (the operators at the primes of N included), its value    *)
(* on the image of f is the image of u o f, and every element of             *)
(* Hom(Gamma_0(N m^2), k) is such an image. ML_XI_OP_COMPOSE: the operator   *)
(* of u o v is the composite of the operators.                               *)
(*                                                                           *)
(* THE CENTRAL ELEMENT. For primes p and q let ml_xi_units p q be the units  *)
(* modulo q whose order is prime to p, and ml_xi_elt k p q the central       *)
(* element gl2_affine_sum of GL2(Z/q) for that subgroup (the sum, over the   *)
(* q + 1 conjugates of the subgroup of the matrices (a b; 0 1) with a in it, *)
(* of the sums of their elements) on the functions on the pairs of distinct  *)
(* lines. Its operator at the level N, q not dividing N, is                  *)
(*     ml_xi_prime k p N q          on Hom(Gamma_0(N q^2), k).               *)
(* For a finite set sq of primes that do not divide N, with product m, the   *)
(* composite ml_xi_elts k p sq of the central elements of the coordinates of *)
(* the product mgs_pairs sq of the pairs of lines has the operator           *)
(*     ml_xi_level k p N sq         on Hom(Gamma_0(N m^2), k).               *)
(* ML_XI_LEVEL: ml_xi_elts k p sq is an endomorphism of the module of        *)
(* GL2(Z/m); ml_xi_level k p N sq is an endomorphism that commutes with T_l  *)
(* for l <> 0 prime to m; and it is the composite, along list_of_set sq, of  *)
(* the operators ml_xi_prime k p (N m_q^2) q of its primes, m_q the product  *)
(* of the primes of sq other than q.                                         *)
(*                                                                           *)
(* THE PRODUCT AT ONE COORDINATE (ML_XI_OP_COORD) is what makes "one prime   *)
(* at a time" legal: an endomorphism uu of the functions on mgs_pairs sq     *)
(* that acts on every partial function in the coordinate q as an             *)
(* endomorphism u of the functions on the pairs of lines modulo q has the    *)
(* operator of u at the one prime q and the level N m_q^2. Proof: a crossed  *)
(* homomorphism f of Gamma_0(N) with values in the functions on the product  *)
(* gives the crossed homomorphism                                            *)
(*     g |-> (y |-> f (conj_lower m_q g) (the base point with the            *)
(*                    coordinate q replaced by diag(m_q,1) y))               *)
(* of Gamma_0(N m_q^2) with values in the functions on the pairs of lines    *)
(* modulo q (the cocycle rule is the identity of points MLXI_COORD_POINT),   *)
(* and both have the same image in Hom(Gamma_0(N m^2), k). The central       *)
(* element of a coordinate is such a uu for u = ml_xi_elt k p q: on a        *)
(* partial function it is the central element of one prime                   *)
(* (MLXI_COORD_SLICE, by the naturality of the central element), and it      *)
(* commutes with GL2(Z/m) (MLXI_COORD_ELT_HOMOMORPHISM).                     *)
(*                                                                           *)
(* Sections: 1 the operator of an endomorphism; 2 the central element and    *)
(* the definitions; 3 the coordinates of the product; 4 the product at one   *)
(* coordinate; 5 composites and the operator of the product. Lemmas of       *)
(* general use: MLXI_ISOMORPHISM_FACTS and MLXI_MODULE_SMUL_GEN;             *)
(* MLXI_FUN_EQ, MLXI_FUN_CLAUSES; MLXI_RED_INV, MLXI_CONJ_LOWER_RED,         *)
(* MLXI_CONJ_LOWER_OFFDIAGONAL.                                              *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load: every       *)
(* chain is read as in a fresh load of its own (the numeral priorities are   *)
(* set between the needs lines).                                             *)
let ml_aut_xi_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cornermult.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweilrec.ml";;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_galdescent.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/dsresidualrep.ml";;
type_invention_error := false;;
needs "FLT/gl2_projective_line.ml";;
type_invention_error := false;;
needs "FLT/gl2_central_sums.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_prod.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_coeff.ml";;

let ml_aut_xi_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The variant of prove without its test on the hypotheses of the result     *)
(* (the theorems that are proved with it have none).                         *)
let mlxi_prove (tm,tac) =
  let th = TAC_PROOF(([],tm),tac) in
  let t' = concl th in
  if t' = tm then th else
  try EQ_MP (ALPHA t' tm) th
  with Failure _ -> failwith "mlxi_prove: wrong theorem";;

(* ========================================================================= *)
(* 1. THE OPERATOR OF AN ENDOMORPHISM OF THE COEFFICIENTS. For a torus set   *)
(* (xs,a,x0) of a modulus m prime to N, Shapiro's lemma identifies           *)
(* H^1(Gamma_0(N), k[xs]) with Hom(Gamma_0(N m^2), k): the class of a        *)
(* crossed homomorphism f goes to ml_xi_restrict N m x0 f, the function      *)
(* y |-> f (conj_lower m y) x0. An endomorphism u of the module k[xs] of     *)
(* GL2(Z/m) acts on the classes ("a crossed homomorphism followed by u");    *)
(* ml_xi_op k N m xs a x0 u is that map on Hom(Gamma_0(N m^2), k).           *)
(* ========================================================================= *)

let ml_xi_restrict = new_definition
 `ml_xi_restrict N m (x0:P) (f:int^2^2->P->A) =
        RESTRICTION
         (cohcarrier_gamma_h (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))))
         (\y. f (cohcarrier_conj_lower m y) x0)`;;

let ml_xi_op = new_definition
 `ml_xi_op (k:A ring) N m (xs:P->bool) (a:int^2^2->P->P) (x0:P)
           (u:(P->A)->(P->A)) (z:int^2^2->A) =
        ml_xi_restrict N m x0
         (\g. u ((@f. f IN crossed_homomorphisms
                            (subgroup_generated
                              (special_linear_group integer_ring)
                              (cohcarrier_gamma_h N
                                (group_carrier(unit_group
                                  (integer_mod_ring N)))))
                            (product_module xs (\x:P. ring_module k))
                            (ml_red_act m (mgs_fun_act m a xs)) /\
                       ml_xi_restrict N m x0 f = z) g))`;;

(* An isomorphism of modules is a homomorphism, injective and onto.          *)
let MLXI_ISOMORPHISM_FACTS = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) ph.
        module_isomorphism r (M,M') ph
        ==> module_homomorphism r (M,M') ph /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
                   ph x = ph y
                   ==> x = y) /\
            (!z. z IN group_carrier(FST M')
                 ==> ?x. x IN group_carrier(FST M) /\ ph x = z)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism; FST] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN SET_TAC[]);;

(* The scalar multiples of an element of a module (the module not given as   *)
(* a pair).                                                                  *)
let MLXI_MODULE_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)) a x.
        module r M /\ a IN ring_carrier r /\ x IN group_carrier(FST M)
        ==> SND M a x IN group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN MESON_TAC[MODULE_SMUL]);;

(* The facts of a torus set at the level Gamma_0(N) that the operator uses.  *)
let MLXI_TORUS_MODULE = prove
 (`!N m (xs:P->bool) (a:int^2^2->P->P) x0 (k:A ring).
        ~(N = 0) /\ ~(m = 0) /\ mgs_torus_set m xs a x0
        ==> group_module k (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module k))
              (mgs_fun_act m a xs) /\
            group_module k
              (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N)))))
              (product_module xs (\x:P. ring_module k))
              (ml_red_act m (mgs_fun_act m a xs)) /\
            group_carrier
              (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))) =
            cohcarrier_gamma_h N
              (group_carrier(unit_group(integer_mod_ring N))) /\
            (!y. y IN cohcarrier_gamma_h (N * m EXP 2)
                       (group_carrier(unit_group
                         (integer_mod_ring (N * m EXP 2))))
                 ==> cohcarrier_conj_lower m y IN
                     cohcarrier_gamma_h N
                       (group_carrier(unit_group(integer_mod_ring N))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_torus_set] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                 `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `k:A ring`]
    MLSHP_GSET_FACTS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLCOEFF_GAMMA_H_CARRIER THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC
     [`N * m EXP 2`;
      `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`] THEN
    ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ]]);;

(* Shapiro's lemma for a torus set with the operators: the isomorphism ph of *)
(* MLSHAP_TORUS_SET_SHAPIRO carries the map induced on the classes by an     *)
(* endomorphism u of the coefficient module to ml_xi_op u.                   *)
let ML_XI_OP_SHAPIRO = mlxi_prove
 (`!N m (xs:P->bool) a x0 (k:A ring).
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0
     ==> ?ph. module_isomorphism k
               (ml_h1_coeff N (group_carrier(unit_group(integer_mod_ring N)))
                  m (product_module xs (\x:P. ring_module k))
                  (mgs_fun_act m a xs),
                cohcarrier_h1 (N * m EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
                  (ring_module k)) ph /\
              (!f. f IN crossed_homomorphisms
                          (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N
                               (group_carrier(unit_group
                                 (integer_mod_ring N)))))
                          (product_module xs (\x:P. ring_module k))
                          (ml_red_act m (mgs_fun_act m a xs))
                   ==> ph (hcoh_h1pi
                            (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N
                                 (group_carrier(unit_group
                                   (integer_mod_ring N)))))
                            (product_module xs (\x:P. ring_module k))
                            (ml_red_act m (mgs_fun_act m a xs)) f) =
                       ml_xi_restrict N m x0 f) /\
              (!l x. ~(l = 0) /\ coprime(l,m) /\
                     x IN group_carrier(FST(ml_h1_coeff N
                            (group_carrier(unit_group(integer_mod_ring N)))
                            m (product_module xs (\x:P. ring_module k))
                            (mgs_fun_act m a xs)))
                     ==> ph (ml_hecke_coeff N
                              (group_carrier(unit_group(integer_mod_ring N)))
                              m (product_module xs (\x:P. ring_module k))
                              (mgs_fun_act m a xs) l x) =
                         cohcarrier_hecke_t (N * m EXP 2)
                           (group_carrier(unit_group
                             (integer_mod_ring (N * m EXP 2))))
                           l (ring_module k) (ph x)) /\
              (!u x. group_module_homomorphism k
                       (general_linear_group (integer_mod_ring m))
                       (product_module xs (\x:P. ring_module k),
                        product_module xs (\x:P. ring_module k))
                       (mgs_fun_act m a xs,mgs_fun_act m a xs) u /\
                     x IN group_carrier(FST(ml_h1_coeff N
                            (group_carrier(unit_group(integer_mod_ring N)))
                            m (product_module xs (\x:P. ring_module k))
                            (mgs_fun_act m a xs)))
                     ==> ml_xi_op k N m xs a x0 u (ph x) =
                         ph (hcoh_h1_map
                              (subgroup_generated
                                 (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N
                                   (group_carrier(unit_group
                                     (integer_mod_ring N)))))
                              (product_module xs (\x:P. ring_module k))
                              (ml_red_act m (mgs_fun_act m a xs)) u x))`,
  let g0 = `subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))))`
  and w = `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`
  and act0 = `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)
              :int^2^2->(P->A)->(P->A)` in
  let ins tm =
    vsubst (zip [g0; w; act0] (fst(strip_abs tm))) (snd(strip_abs tm)) in
  let ph_t = `ph:((int^2^2->P->A)->bool)->int^2^2->A` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHAP_TORUS_SET_SHAPIRO) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLXI_TORUS_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ml_h1_coeff] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC ph_t THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "map") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   (ins `\(g0:(int^2^2)group) (w:(P->A)group#(A->(P->A)->(P->A)))
          (act0:int^2^2->(P->A)->(P->A)).
         !f. f IN crossed_homomorphisms g0 w act0
             ==> (ph:((int^2^2->P->A)->bool)->int^2^2->A)
                   (hcoh_h1pi g0 w act0 f) =
                 ml_xi_restrict N m (x0:P) f`)
  (LABEL_TAC "mapr") THENL
   [REWRITE_TAC[ml_xi_restrict] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`u:(P->A)->(P->A)`; `x:(int^2^2->P->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLXI_ISOMORPHISM_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
                 `group_carrier(unit_group(integer_mod_ring N))`; `m:num`;
                 w; w; `mgs_fun_act m (a:int^2^2->P->P) xs
                        :int^2^2->(P->A)->(P->A)`;
                 `mgs_fun_act m (a:int^2^2->P->P) xs
                  :int^2^2->(P->A)->(P->A)`; `u:(P->A)->(P->A)`]
    MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; g0; w; act0; `x:(int^2^2->P->A)->bool`]
    MLCOEFF_H1_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[ml_xi_op] THEN
  ABBREV_TAC
   (ins `\(g0:(int^2^2)group) (w:(P->A)group#(A->(P->A)->(P->A)))
          (act0:int^2^2->(P->A)->(P->A)).
         ff = @f':int^2^2->P->A.
                 f' IN crossed_homomorphisms g0 w act0 /\
                 ml_xi_restrict N m (x0:P) f' =
                 (ph:((int^2^2->P->A)->bool)->int^2^2->A)
                   (hcoh_h1pi g0 w act0 f)`) THEN
  SUBGOAL_THEN
   (ins `\(g0:(int^2^2)group) (w:(P->A)group#(A->(P->A)->(P->A)))
          (act0:int^2^2->(P->A)->(P->A)).
         (ff:int^2^2->P->A) IN crossed_homomorphisms g0 w act0 /\
         ml_xi_restrict N m (x0:P) ff =
         (ph:((int^2^2->P->A)->bool)->int^2^2->A) (hcoh_h1pi g0 w act0 f)`)
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `f:int^2^2->P->A` THEN
    USE_THEN "mapr" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `\(g0:(int^2^2)group) (w:(P->A)group#(A->(P->A)->(P->A)))
          (act0:int^2^2->(P->A)->(P->A)).
         hcoh_h1pi g0 w act0 (ff:int^2^2->P->A) = hcoh_h1pi g0 w act0 f`)
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "mapr" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC MLCOEFF_H1PI_IN THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; g0; w; w; act0; act0; `u:(P->A)->(P->A)`;
                 `ff:int^2^2->P->A`] MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  USE_THEN "mapr" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[ml_xi_restrict; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

(* The operator of an endomorphism u of the coefficient module: it is an     *)
(* endomorphism of Hom(Gamma_0(N m^2), k); it commutes with every T_l, l <>  *)
(* 0 prime to m (the primes of N included); on the Shapiro image of a        *)
(* crossed homomorphism f it is the Shapiro image of u o f; and every        *)
(* element of Hom(Gamma_0(N m^2), k) is such an image.                       *)
let ML_XI_OP_CLAUSES = mlxi_prove
 (`!N m (xs:P->bool) a x0 (k:A ring) u.
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0 /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u
     ==> module_homomorphism k
          (cohcarrier_h1 (N * m EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
             (ring_module k),
           cohcarrier_h1 (N * m EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
             (ring_module k))
          (ml_xi_op k N m xs a x0 u) /\
         (!l z. ~(l = 0) /\ coprime(l,m) /\
                z IN group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
                      (group_carrier(unit_group
                        (integer_mod_ring (N * m EXP 2))))
                      (ring_module k)))
                ==> ml_xi_op k N m xs a x0 u
                      (cohcarrier_hecke_t (N * m EXP 2)
                        (group_carrier(unit_group
                          (integer_mod_ring (N * m EXP 2))))
                        l (ring_module k) z) =
                    cohcarrier_hecke_t (N * m EXP 2)
                      (group_carrier(unit_group
                        (integer_mod_ring (N * m EXP 2))))
                      l (ring_module k) (ml_xi_op k N m xs a x0 u z)) /\
         (!f. f IN crossed_homomorphisms
                    (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h N
                        (group_carrier(unit_group(integer_mod_ring N)))))
                    (product_module xs (\x:P. ring_module k))
                    (ml_red_act m (mgs_fun_act m a xs))
              ==> ml_xi_restrict N m x0 f IN
                  group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
                      (group_carrier(unit_group
                        (integer_mod_ring (N * m EXP 2))))
                      (ring_module k))) /\
                  ml_xi_op k N m xs a x0 u (ml_xi_restrict N m x0 f) =
                  ml_xi_restrict N m x0 (\g. u (f g))) /\
         (!z. z IN group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
                      (group_carrier(unit_group
                        (integer_mod_ring (N * m EXP 2))))
                      (ring_module k)))
              ==> ?f. f IN crossed_homomorphisms
                         (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h N
                             (group_carrier(unit_group
                               (integer_mod_ring N)))))
                         (product_module xs (\x:P. ring_module k))
                         (ml_red_act m (mgs_fun_act m a xs)) /\
                      ml_xi_restrict N m x0 f = z)`,
  let g0 = `subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))))`
  and w = `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`
  and rho = `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->A)->(P->A)`
  and topn = `group_carrier(unit_group(integer_mod_ring N))` in
  let act0 = mk_comb(`ml_red_act m:(int^2^2->(P->A)->(P->A))
                                   ->int^2^2->(P->A)->(P->A)`,rho) in
  let hm = list_mk_icomb "hcoh_h1_map" [g0; w; act0; `u:(P->A)->(P->A)`] in
  let ins tm =
    vsubst (zip [g0; w; act0] (fst(strip_abs tm))) (snd(strip_abs tm)) in
  let ph_t = `ph:((int^2^2->P->A)->bool)->int^2^2->A` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLXI_TORUS_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] ML_XI_OP_SHAPIRO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN ph_t (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mapr") (CONJUNCTS_THEN2 (LABEL_TAC "hk")
     (MP_TAC o SPEC `u:(P->A)->(P->A)`))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "opc") THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MLXI_ISOMORPHISM_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
                          SUBSET; FORALL_IN_IMAGE])
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "surj"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "phin") (LABEL_TAC "phmul"))
   (LABEL_TAC "phsmul")) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; topn; `m:num`; w; w; rho; rho;
                 `u:(P->A)->(P->A)`] MLCOEFF_H1_MAP_COEFF) THEN
  ASM_REWRITE_TAC[ml_coeff_module] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN;
    GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "hmin") (LABEL_TAC "hmmul"))
   (LABEL_TAC "hmsmul")) THEN
  SUBGOAL_THEN
   (ins `\(g0:(int^2^2)group) (w:(P->A)group#(A->(P->A)->(P->A)))
          (act0:int^2^2->(P->A)->(P->A)).
         (!f. f IN crossed_homomorphisms g0 w act0
              ==> hcoh_h1pi g0 w act0 f IN
                  group_carrier(FST(ml_h1_coeff N
                    (group_carrier(unit_group(integer_mod_ring N))) m w
                    (mgs_fun_act m (a:int^2^2->P->P) xs)))) /\
         (!x. x IN group_carrier(FST(ml_h1_coeff N
                    (group_carrier(unit_group(integer_mod_ring N))) m w
                    (mgs_fun_act m (a:int^2^2->P->P) xs)))
              ==> ?f. f IN crossed_homomorphisms g0 w act0 /\
                      x = hcoh_h1pi g0 w act0 f) /\
         module (k:A ring)
          (ml_h1_coeff N (group_carrier(unit_group(integer_mod_ring N))) m w
            (mgs_fun_act m (a:int^2^2->P->P) xs))`)
  (CONJUNCTS_THEN2 (LABEL_TAC "h1in")
    (CONJUNCTS_THEN2 (LABEL_TAC "cases") (LABEL_TAC "modc"))) THENL
   [REWRITE_TAC[ml_h1_coeff] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MLCOEFF_H1PI_IN THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCOEFF_H1_CASES THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[MLCOEFF_H1_STRUCTURE]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
      USE_THEN "surj" (MP_TAC o SPEC `z:int^2^2->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->P->A)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`z:int^2^2->A`; `z':int^2^2->A`] THEN
      STRIP_TAC THEN
      USE_THEN "surj" (MP_TAC o SPEC `z:int^2^2->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->P->A)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      USE_THEN "surj" (MP_TAC o SPEC `z':int^2^2->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x':(int^2^2->P->A)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      REMOVE_THEN "phmul" (fun th ->
        MP_TAC(ISPECL [`x:(int^2^2->P->A)->bool`;
                       `x':(int^2^2->P->A)->bool`] th) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[GROUP_MUL] THEN ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`c:A`; `z:int^2^2->A`] THEN STRIP_TAC THEN
      USE_THEN "surj" (MP_TAC o SPEC `z:int^2^2->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->P->A)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      SUBGOAL_THEN
       (ins `\(g0:(int^2^2)group) (w:(P->A)group#(A->(P->A)->(P->A)))
          (act0:int^2^2->(P->A)->(P->A)).
         SND(ml_h1_coeff N
                  (group_carrier(unit_group(integer_mod_ring N))) m w
                  (mgs_fun_act m (a:int^2^2->P->P) xs))
                (c:A) (x:(int^2^2->P->A)->bool) IN
             group_carrier(FST(ml_h1_coeff N
                  (group_carrier(unit_group(integer_mod_ring N))) m w
                  (mgs_fun_act m (a:int^2^2->P->P) xs)))`)
      ASSUME_TAC THENL
       [MATCH_MP_TAC MLXI_MODULE_SMUL_GEN THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "phsmul" (fun th ->
        MP_TAC(ISPECL [`c:A`; `x:(int^2^2->P->A)->bool`] th) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[th])];
    MAP_EVERY X_GEN_TAC [`l:num`; `z:int^2^2->A`] THEN STRIP_TAC THEN
    USE_THEN "surj" (MP_TAC o SPEC `z:int^2^2->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->P->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; topn; `m:num`; w; rho; `l:num`]
      MLCOEFF_HECKE_ENDO) THEN
    ASM_REWRITE_TAC[ml_coeff_module; CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; topn; `m:num`; w; w; rho; rho;
                   `u:(P->A)->(P->A)`; `l:num`; `x:(int^2^2->P->A)->bool`]
      MLCOEFF_HECKE_NATURAL) THEN
    ASM_REWRITE_TAC[ml_coeff_module; CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
    REMOVE_THEN "hk" (fun th ->
      MP_TAC(ISPECL [`l:num`; mk_comb(hm,`x:(int^2^2->P->A)->bool`)] th) THEN
      MP_TAC(ISPECL [`l:num`; `x:(int^2^2->P->A)->bool`] th)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `f:int^2^2->P->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; topn; `m:num`; w; w; rho; rho;
                   `u:(P->A)->(P->A)`] MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; g0; w; w; act0; act0; `u:(P->A)->(P->A)`;
                   `f:int^2^2->P->A`] MLCOEFF_H1_MAP_H1PI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mh")) THEN
    REMOVE_THEN "mapr" (fun th ->
      MP_TAC(ISPEC `f:int^2^2->P->A` th) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[ml_xi_restrict; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
    USE_THEN "surj" (MP_TAC o SPEC `z:int^2^2->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->P->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    USE_THEN "cases" (MP_TAC o SPEC `x:(int^2^2->P->A)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `f:int^2^2->P->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 2. THE CENTRAL ELEMENT. For primes p and q, ml_xi_units p q is the group  *)
(* H_q of the units modulo q whose order is prime to p. At one prime the     *)
(* central element is gl2_affine_sum of GL2(Z/q) for H_q on the functions on *)
(* the pairs of lines (ml_xi_elt). For a finite set sq of primes a matrix    *)
(* over Z/q acts on the functions on mgs_pairs sq through the coordinate q   *)
(* (ml_xi_coord_act), and ml_xi_elts is the composite of the central         *)
(* elements of the coordinates along list_of_set sq. The operators on H^1:   *)
(*   ml_xi_prime k p N q   on Hom(Gamma_0(N q^2), k), q not dividing N;      *)
(*   ml_xi_level k p N sq  on Hom(Gamma_0(N m^2), k), m the product of sq.   *)
(* ========================================================================= *)

let ml_xi_units = new_definition
 `ml_xi_units p q = cohcarrier_tw_units p q {q}`;;

let ml_xi_coord_act = new_definition
 `ml_xi_coord_act (sq:num->bool) q (s:int^2^2)
                  (fn:(num->(int^2->bool)#(int^2->bool))->A) =
        RESTRICTION (mgs_pairs sq)
         (\x. fn (\r. if r = q
                      then mgs_pairs_act q
                             (ring_matrix_inv (integer_mod_ring q) s) (x q)
                      else x r))`;;

let ml_xi_elt = new_definition
 `ml_xi_elt (k:A ring) p q =
        gl2_affine_sum (integer_mod_ring q) (ml_xi_units p q)
          (FST(product_module (ml_line_pairs q)
                (\x:(int^2->bool)#(int^2->bool). ring_module k)))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))`;;

let ml_xi_elts = new_definition
 `ml_xi_elts (k:A ring) p (sq:num->bool) =
        gl2_affine_sums (\q. integer_mod_ring q) (\q. ml_xi_units p q)
          (FST(product_module (mgs_pairs sq)
                (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
          (ml_xi_coord_act sq) (list_of_set sq)`;;

let ml_xi_prime = new_definition
 `ml_xi_prime (k:A ring) p N q =
        ml_xi_op k N q (ml_line_pairs q) (mgs_pairs_act q)
          (ml_line_pairs_base q) (ml_xi_elt k p q)`;;

let ml_xi_level = new_definition
 `ml_xi_level (k:A ring) p N (sq:num->bool) =
        ml_xi_op k N (nproduct sq (\q. q)) (mgs_pairs sq) (mgs_pairs_acts sq)
          (mgs_pairs_base sq) (ml_xi_elts k p sq)`;;

let ML_XI_UNITS_SUBGROUP = prove
 (`!p q. ml_xi_units p q subgroup_of unit_group(integer_mod_ring q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_xi_units] THEN
  MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
  REWRITE_TAC[IN_SING] THEN MESON_TAC[DIVIDES_REFL]);;

(* The central element of one prime is an endomorphism of the module of      *)
(* GL2(Z/q) of the functions on the pairs of lines.                          *)
let ML_XI_ELT_HOMOMORPHISM = mlxi_prove
 (`!(k:A ring) p q.
        prime q
        ==> group_module_homomorphism k
              (general_linear_group (integer_mod_ring q))
              (product_module (ml_line_pairs q)
                 (\x:(int^2->bool)#(int^2->bool). ring_module k),
               product_module (ml_line_pairs q)
                 (\x:(int^2->bool)#(int^2->bool). ring_module k))
              (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q),
               mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
              (ml_xi_elt k p q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_elt] THEN
  MATCH_MP_TAC GL2_AFFINE_SUM_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                  ML_XI_UNITS_SUBGROUP] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
                 `ml_line_pairs_base q`; `k:A ring`] MLXI_TORUS_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MG_S_PAIRS_TORUS; ARITH_EQ] THEN ASM_MESON_TAC[PRIME_0];
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* 3. THE COORDINATES OF THE PRODUCT. For q in sq the matrices over Z/q act  *)
(* on mgs_pairs sq through the coordinate q; the partial functions           *)
(* y |-> fn (x with the coordinate q replaced by y) are a homomorphism of    *)
(* modules of GL2(Z/q) of the functions on mgs_pairs sq to the functions on  *)
(* the pairs of lines, so the central element of the coordinate q acts on    *)
(* every partial function as the central element of one prime.               *)
(* ========================================================================= *)

let MLXI_PAIRS_COORD = prove
 (`!sq q (x:num->(int^2->bool)#(int^2->bool)).
        x IN mgs_pairs sq /\ q IN sq ==> x q IN ml_line_pairs q`,
  REWRITE_TAC[mgs_pairs; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[]);;

let MLXI_PAIRS_UPDATE = prove
 (`!sq q (x:num->(int^2->bool)#(int^2->bool)) y.
        q IN sq /\ x IN mgs_pairs sq /\ y IN ml_line_pairs q
        ==> (\r. if r = q then y else x r) IN mgs_pairs sq`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_pairs; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `r:num` THEN
  ASM_CASES_TAC `r:num = q` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MLXI_PAIRS_UPDATE_SELF = prove
 (`!q (x:num->(int^2->bool)#(int^2->bool)).
        (\r. if r = q then x q else x r) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:num` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let MLXI_PAIRS_BASE = prove
 (`!sq q. q IN sq /\ (!r. r IN sq ==> prime r)
          ==> mgs_pairs_base sq IN mgs_pairs sq /\
              mgs_pairs_base sq q = ml_line_pairs_base q`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[mgs_pairs; mgs_pairs_base;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    ASM_SIMP_TAC[MLSHAP_PAIRS_BASE_IN];
    ASM_REWRITE_TAC[mgs_pairs_base; RESTRICTION]]);;

(* The action through the coordinate q, and the module of GL2(Z/q) that it   *)
(* makes of the functions on the product.                                    *)
let MLXI_COORD_ACTION = mlxi_prove
 (`!sq q (k:A ring).
        prime q /\ q IN sq
        ==> group_action (general_linear_group (integer_mod_ring q))
              (mgs_pairs sq)
              (\s x r. if r = q then mgs_pairs_act q s (x q) else x r) /\
            group_module k (general_linear_group (integer_mod_ring q))
              (product_module (mgs_pairs sq)
                (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
              (ml_xi_coord_act sq q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
  ASM_REWRITE_TAC[mgs_torus_set] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[group_action] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`s:int^2^2`; `x:num->(int^2->bool)#(int^2->bool)`] THEN
      STRIP_TAC THEN MATCH_MP_TAC MLXI_PAIRS_UPDATE THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MLXI_PAIRS_COORD];
      X_GEN_TAC `x:num->(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:num` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[MLXI_PAIRS_COORD];
      MAP_EVERY X_GEN_TAC
       [`s:int^2^2`; `t:int^2^2`;
        `x:num->(int^2->bool)#(int^2->bool)`] THEN
      STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:num` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[MLXI_PAIRS_COORD]];
    DISCH_TAC THEN MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN
    EXISTS_TAC
     `\(s:int^2^2) (x:num->(int^2->bool)#(int^2->bool)) r.
          if r = q then mgs_pairs_act q s (x q) else x r` THEN
    ASM_REWRITE_TAC[group_action; ml_xi_coord_act; MLSHAP_GL_INV]]);;

(* The partial functions in the coordinate q, and the central element of     *)
(* the coordinate q on them and at a point.                                  *)
let MLXI_COORD_SLICE = mlxi_prove
 (`!sq q (k:A ring) p x fn.
        prime q /\ q IN sq /\ x IN mgs_pairs sq /\
        fn IN group_carrier
               (FST(product_module (mgs_pairs sq)
                     (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
        ==> group_module_homomorphism k
              (general_linear_group (integer_mod_ring q))
              (product_module (mgs_pairs sq)
                 (\x:num->(int^2->bool)#(int^2->bool). ring_module k),
               product_module (ml_line_pairs q)
                 (\x:(int^2->bool)#(int^2->bool). ring_module k))
              (ml_xi_coord_act sq q,
               mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
              (\fn. RESTRICTION (ml_line_pairs q)
                     (\y. fn (\r. if r = q then y else x r))) /\
            RESTRICTION (ml_line_pairs q)
             (\y. gl2_affine_sum (integer_mod_ring q) (ml_xi_units p q)
                   (FST(product_module (mgs_pairs sq)
                         (\x:num->(int^2->bool)#(int^2->bool).
                              ring_module k)))
                   (ml_xi_coord_act sq q) fn
                   (\r. if r = q then y else x r)) =
            ml_xi_elt k p q
             (RESTRICTION (ml_line_pairs q)
               (\y. fn (\r. if r = q then y else x r))) /\
            gl2_affine_sum (integer_mod_ring q) (ml_xi_units p q)
              (FST(product_module (mgs_pairs sq)
                    (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
              (ml_xi_coord_act sq q) fn x =
            ml_xi_elt k p q
             (RESTRICTION (ml_line_pairs q)
               (\y. fn (\r. if r = q then y else x r))) (x q)`,
  let wx = `product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and wq = `product_module (ml_line_pairs q)
             (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and actq = `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
              :int^2^2->((int^2->bool)#(int^2->bool)->A)
               ->((int^2->bool)#(int^2->bool)->A)`
  and actx = `ml_xi_coord_act sq q
              :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
               ->((num->(int^2->bool)#(int^2->bool))->A)`
  and pr = `\(y:(int^2->bool)#(int^2->bool)) (r:num).
                if r = q then y
                else (x:num->(int^2->bool)#(int^2->bool)) r` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q:num`; `k:A ring`] MLXI_COORD_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
                 `ml_line_pairs_base q`; `k:A ring`] MLXI_TORUS_MODULE) THEN
  ASM_SIMP_TAC[MG_S_PAIRS_TORUS; ARITH_EQ; PRIME_IMP_NZ] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
  ASM_REWRITE_TAC[mgs_torus_set] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT
   `p /\ (p ==> q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `ml_line_pairs q`; `mgs_pairs sq`; `mgs_pairs_act q`;
      `\(s:int^2^2) (x:num->(int^2->bool)#(int^2->bool)) r.
          if r = q then mgs_pairs_act q s (x q) else x r`;
      actq; actx; pr] PERMUTATION_PULLBACK_HOMOMORPHISM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[mgs_fun_act; ml_xi_coord_act; MLSHAP_GL_INV] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
      MATCH_MP_TAC MLXI_PAIRS_UPDATE THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `r:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN REWRITE_TAC[ml_xi_elt] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `integer_mod_ring q`; `ml_xi_units p q`; wx; wq; actx;
      actq;
      `\fn:(num->(int^2->bool)#(int^2->bool))->A.
           RESTRICTION (ml_line_pairs q)
            (\y. fn (\r. if r = q then y
                         else (x:num->(int^2->bool)#(int^2->bool)) r))`;
      `fn:(num->(int^2->bool)#(int^2->bool))->A`]
     GL2_AFFINE_SUM_NATURAL) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 ML_XI_UNITS_SUBGROUP; PRIME_IMP_NZ];
    DISCH_THEN(MP_TAC o C AP_THM `(x:num->(int^2->bool)#(int^2->bool)) q`) THEN
    SUBGOAL_THEN
     `(x:num->(int^2->bool)#(int^2->bool)) q IN ml_line_pairs q`
    ASSUME_TAC THENL [ASM_SMT_TAC[MLXI_PAIRS_COORD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION; MLXI_PAIRS_UPDATE_SELF]]);;

(* Two functions of the module of the functions on a set are equal when they *)
(* agree on the set.                                                         *)
let MLXI_FUN_EQ = prove
 (`!(k:A ring) (xs:P->bool) f g.
        f IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        g IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        (!x. x IN xs ==> f x = g x)
        ==> f = g`,
  REWRITE_TAC[product_module; FST; PRODUCT_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`xs:P->bool`; `\i:P. group_carrier(FST(ring_module (k:A ring)))`] THEN
  ASM_REWRITE_TAC[]);;

(* The reduction modulo a divisor r of m of a matrix of GL2(Z/m) and of its  *)
(* inverse.                                                                  *)
let MLXI_RED_INV = prove
 (`!m r (s:int^2^2).
        r divides m /\
        s IN group_carrier(general_linear_group (integer_mod_ring m))
        ==> ring_matrix_map (ring_of_int (integer_mod_ring r)) s IN
            group_carrier(general_linear_group (integer_mod_ring r)) /\
            ring_matrix_map (ring_of_int (integer_mod_ring r))
              (ring_matrix_inv (integer_mod_ring m) s):int^2^2 =
            ring_matrix_inv (integer_mod_ring r)
              (ring_matrix_map (ring_of_int (integer_mod_ring r)) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`integer_mod_ring m`; `integer_mod_ring r`;
    `ring_of_int (integer_mod_ring r)`]
    GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                  INTEGER_MOD_RING_CHAR] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[MLSHAP_GL_INV] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[]]);;

(* The translate of a point with one coordinate replaced.                    *)
let MLXI_PAIRS_ACTS_UPDATE = prove
 (`!sq q (s:int^2^2) (x:num->(int^2->bool)#(int^2->bool)) y.
        q IN sq
        ==> mgs_pairs_acts sq s (\r. if r = q then y else x r) =
            (\r. if r = q
                 then mgs_pairs_act q
                        (ring_matrix_map (ring_of_int (integer_mod_ring q)) s)
                        y
                 else mgs_pairs_acts sq s x r) /\
            mgs_pairs_acts sq s x q =
            mgs_pairs_act q
              (ring_matrix_map (ring_of_int (integer_mod_ring q)) s) (x q)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[mgs_pairs_acts; RESTRICTION; FUN_EQ_THM] THEN
  X_GEN_TAC `r:num` THEN ASM_CASES_TAC `r:num = q` THEN ASM_REWRITE_TAC[]);;

(* The central element of the coordinate q is an endomorphism of the module  *)
(* of GL2(Z/m) of the functions on the product (m the product of sq): at a   *)
(* point x it is the central element of one prime on the partial function    *)
(* through x, and a matrix s moves the partial function through x to the     *)
(* translate by s modulo q of the partial function through s^-1 x.           *)
let MLXI_COORD_ELT_HOMOMORPHISM = mlxi_prove
 (`!sq q (k:A ring) p.
        FINITE sq /\ (!r. r IN sq ==> prime r) /\ q IN sq
        ==> group_module_homomorphism k
              (general_linear_group
                (integer_mod_ring (nproduct sq (\r. r))))
              (product_module (mgs_pairs sq)
                 (\x:num->(int^2->bool)#(int^2->bool). ring_module k),
               product_module (mgs_pairs sq)
                 (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
              (mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
                 (mgs_pairs sq),
               mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
                 (mgs_pairs sq))
              (gl2_affine_sum (integer_mod_ring q) (ml_xi_units p q)
                (FST(product_module (mgs_pairs sq)
                      (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
                (ml_xi_coord_act sq q))`,
  let wx = `product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and actx = `ml_xi_coord_act sq q
              :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
               ->((num->(int^2->bool)#(int^2->bool))->A)`
  and actm = `mgs_fun_act m (mgs_pairs_acts sq) (mgs_pairs sq)
              :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
               ->((num->(int^2->bool)#(int^2->bool))->A)`
  and x_t = `x:num->(int^2->bool)#(int^2->bool)`
  and x1_t = `x1:num->(int^2->bool)#(int^2->bool)`
  and fn_t = `fn:(num->(int^2->bool)#(int^2->bool))->A`
  and psi = `RESTRICTION (ml_line_pairs q)
              (\y. (fn:(num->(int^2->bool)#(int^2->bool))->A)
                     (\r. if r = q then y
                          else (x1:num->(int^2->bool)#(int^2->bool)) r))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime q` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[mgs_torus_set] th)))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(q:num) divides m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `m:num`; `mgs_pairs sq`; `mgs_pairs_acts sq`;
                 `mgs_pairs_base sq`; `k:A ring`] MLXI_TORUS_MODULE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "ain" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q:num`; `k:A ring`] MLXI_COORD_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `integer_mod_ring q`; `ml_xi_units p q`; wx;
                 actx] GL2_AFFINE_SUM_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               ML_XI_UNITS_SUBGROUP; PRIME_IMP_NZ] THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    LABEL_TAC "uin"
     (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (CONJUNCT1 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `q:num`] ML_XI_ELT_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(LABEL_TAC "eq" o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; fn_t] THEN STRIP_TAC THEN
  MATCH_MP_TAC MLXI_FUN_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `mgs_pairs sq`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC x_t THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_inv (integer_mod_ring m) (s:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MLSHAP_GL_INV] THEN MATCH_MP_TAC GROUP_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `q:num`; `s:int^2^2`] MLXI_RED_INV) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sg:int^2^2 = ring_matrix_inv (integer_mod_ring m) s` THEN
  ABBREV_TAC
   `tu:int^2^2 = ring_matrix_map (ring_of_int (integer_mod_ring q)) s` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `x1:num->(int^2->bool)#(int^2->bool) = mgs_pairs_acts sq sg x` THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):(num->(int^2->bool)#(int^2->bool))
       ->((num->(int^2->bool)#(int^2->bool))->bool)->bool`,x1_t),
     `mgs_pairs sq`))
  ASSUME_TAC THENL
   [EXPAND_TAC "x1" THEN
    UNDISCH_TAC
     `group_action (general_linear_group (integer_mod_ring m))
        (mgs_pairs sq) (mgs_pairs_acts sq)` THEN
    REWRITE_TAC[group_action] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:num->(int^2->bool)#(int^2->bool)) q IN ml_line_pairs q /\
    ring_matrix_inv (integer_mod_ring q) (tu:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring q)) /\
    (x1:num->(int^2->bool)#(int^2->bool)) q =
    mgs_pairs_act q (ring_matrix_inv (integer_mod_ring q) tu) (x q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MLXI_PAIRS_COORD];
      REWRITE_TAC[MLSHAP_GL_INV] THEN MATCH_MP_TAC GROUP_INV THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "x1" THEN ASM_SIMP_TAC[MLXI_PAIRS_ACTS_UPDATE]];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
  ASM_REWRITE_TAC[mgs_torus_set] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[group_action] THEN
  DISCH_THEN(LABEL_TAC "qin" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q:num`; `k:A ring`; `p:num`; x_t;
                 mk_comb(mk_comb(actm,`s:int^2^2`),fn_t)]
    MLXI_COORD_SLICE) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q:num`; `k:A ring`; `p:num`; x1_t; fn_t]
    MLXI_COORD_SLICE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sl")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "v2"))) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [mgs_fun_act] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN USE_THEN "v2" SUBST1_TAC THEN
  SUBGOAL_THEN
   (mk_eq(`RESTRICTION (ml_line_pairs q)
            (\y. mgs_fun_act m (mgs_pairs_acts sq) (mgs_pairs sq) s
                   (fn:(num->(int^2->bool)#(int^2->bool))->A)
                   (\r. if r = q then y
                        else (x:num->(int^2->bool)#(int^2->bool)) r))`,
          list_mk_comb(`mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
                        :int^2^2->((int^2->bool)#(int^2->bool)->A)
                         ->((int^2->bool)#(int^2->bool)->A)`,
                       [`tu:int^2^2`; psi])))
  SUBST1_TAC THENL
   [REWRITE_TAC[mgs_fun_act; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\r. if r = q then y
           else (x:num->(int^2->bool)#(int^2->bool)) r) IN mgs_pairs sq /\
      mgs_pairs_act q (ring_matrix_inv (integer_mod_ring q) tu) y IN
      ml_line_pairs q`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MLXI_PAIRS_UPDATE THEN ASM_REWRITE_TAC[];
        USE_THEN "qin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[RESTRICTION; MLXI_PAIRS_ACTS_UPDATE]];
    ALL_TAC] THEN
  USE_THEN "eq" (MP_TAC o SPECL [`tu:int^2^2`; psi]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "sl" (MP_TAC o SPEC fn_t o CONJUNCT1 o
      MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[mgs_fun_act] THEN ASM_REWRITE_TAC[RESTRICTION]);;

(* ========================================================================= *)
(* 4. THE PRODUCT AT ONE COORDINATE. Let sq be a finite set of primes that   *)
(* do not divide N, m their product, q in sq and m' the product of the other *)
(* primes. Shapiro's map of the product of the pairs of lines at the level N *)
(* is Shapiro's map of the pairs of lines modulo q at the level N m'^2: a    *)
(* crossed homomorphism f of Gamma_0(N) with values in the functions on the  *)
(* product gives the crossed homomorphism                                    *)
(*   g |-> (y |-> f (conj_lower m' g) (base point with the coordinate q      *)
(*                                     replaced by diag(m',1) y))            *)
(* of Gamma_0(N m'^2) with values in the functions on the pairs of lines     *)
(* modulo q, with the same image in Hom(Gamma_0(N m^2), k). So an            *)
(* endomorphism of the coefficients that acts in the coordinate q as an      *)
(* endomorphism u of the module of GL2(Z/q) has the operator of u at one     *)
(* prime (ML_XI_OP_COORD).                                                   *)
(* ========================================================================= *)

(* The reduction modulo q of a lower conjugate.                              *)
let MLXI_CONJ_LOWER_RED = prove
 (`!d q (g:int^2^2).
        ~(d = 0) /\ g IN congruence_subgroup_0 d
        ==> group_mul (general_linear_group (integer_mod_ring q))
              (cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) d))
              (ring_matrix_map (ring_of_int (integer_mod_ring q)) g) =
            group_mul (general_linear_group (integer_mod_ring q))
              (ring_matrix_map (ring_of_int (integer_mod_ring q))
                (cohcarrier_conj_lower d g))
              (cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `d:num`; `cohcarrier_conj_lower d g`]
    MLSHP_RED_CONJ_UPPER) THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower d g IN cohcarrier_gamma0_upper d /\
    cohcarrier_conj_upper d (cohcarrier_conj_lower d g) = g`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM;
                 COHCARRIER_CONJ_LOWER_IN_SL2] THEN
    REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 d` THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT] THEN
    SIMP_TAC[]]);;

(* The off-diagonal entries of a lower conjugate of an element of            *)
(* Gamma_H(M d^2) are divisible by the primes of d.                          *)
let MLXI_CONJ_LOWER_OFFDIAGONAL = prove
 (`!M d r (H:int->bool) (g:int^2^2).
        ~(d = 0) /\ r divides d /\
        g IN cohcarrier_gamma_h (M * d EXP 2) H
        ==> &r divides (cohcarrier_conj_lower d g)$2$1 /\
            &r divides (cohcarrier_conj_lower d g)$1$2`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  REWRITE_TAC[num_divides; int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:int` SUBST1_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&(M * d EXP 2) * t:int = &d * (&M * &d * t)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int` SUBST1_TAC) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `&M * v * t:int` THEN CONV_TAC INT_RING;
    EXISTS_TAC `b * v:int` THEN CONV_TAC INT_RING]);;

(* The arithmetic of a finite set sq of primes that do not divide N, at one  *)
(* of them.                                                                  *)
let MLXI_COORD_ARITH = prove
 (`!N sq q.
        ~(N = 0) /\ FINITE sq /\
        (!r. r IN sq ==> prime r /\ ~(r divides N)) /\ q IN sq
        ==> prime q /\ ~(q = 0) /\
            ~(nproduct sq (\r. r) = 0) /\
            ~(nproduct (sq DELETE q) (\r. r) = 0) /\
            coprime(nproduct sq (\r. r),N) /\
            coprime(q,N * nproduct (sq DELETE q) (\r. r) EXP 2) /\
            coprime(nproduct (sq DELETE q) (\r. r),q) /\
            ~(N * nproduct (sq DELETE q) (\r. r) EXP 2 = 0) /\
            q * nproduct (sq DELETE q) (\r. r) = nproduct sq (\r. r) /\
            (N * nproduct (sq DELETE q) (\r. r) EXP 2) * q EXP 2 =
            N * nproduct sq (\r. r) EXP 2 /\
            (!r. r IN sq ==> r divides nproduct sq (\r. r)) /\
            (!r. r IN sq /\ ~(r = q)
                 ==> prime r /\
                     r divides nproduct (sq DELETE q) (\r. r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime q /\ ~(q divides N)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `sq DELETE (q:num)` MGSP_NPRODUCT_PRIMES) THEN
  REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`\r:num. r`; `sq:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `coprime(q,nproduct (sq DELETE q) (\r. r))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_DELETE] THEN
    REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ];
    REWRITE_TAC[COPRIME_RMUL; COPRIME_REXP] THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0];
    ASM_REWRITE_TAC[];
    SUBST1_TAC(SYM(ASSUME
     `q * nproduct (sq DELETE q) (\r. r) = nproduct sq (\r. r)`)) THEN
    REWRITE_TAC[EXP_2] THEN ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* The elements and the sum of the module of the functions on a set.         *)
let MLXI_FUN_CLAUSES = prove
 (`(!(k:A ring) (xs:P->bool) f x.
        f IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        x IN xs
        ==> f x IN ring_carrier k) /\
   (!(k:A ring) (xs:P->bool) h.
        (!x. x IN xs ==> h x IN ring_carrier k)
        ==> RESTRICTION xs h IN
            group_carrier(FST(product_module xs (\x:P. ring_module k)))) /\
   (!(k:A ring) (xs:P->bool) f g.
        group_mul (FST(product_module xs (\x:P. ring_module k))) f g =
        RESTRICTION xs (\x. ring_add k (f x) (g x)))`,
  REWRITE_TAC[product_module; FST; PRODUCT_GROUP; ring_module;
              RING_ADDITIVE_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN MESON_TAC[]);;

(* A diagonal matrix diag(d,1) modulo q, d prime to q, fixes the base point  *)
(* of the pairs of lines.                                                    *)
let MLXI_DIAG_FIX_BASE = mlxi_prove
 (`!q d. prime q /\ coprime(d,q)
         ==> cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) d) IN
             group_carrier(general_linear_group (integer_mod_ring q)) /\
             mgs_pairs_act q
               (cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) d))
               (ml_line_pairs_base q) = ml_line_pairs_base q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
    MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
    ASM_REWRITE_TAC[mgs_torus_set] THEN
    DISCH_THEN(MP_TAC o SPEC
     `cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) d)` o
     last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[cuspidal_diag_elem; RING_MAT2_COMPONENT]]);;

(* The identity of points behind the crossed homomorphism of a coordinate:   *)
(* for g in Gamma_0(N m'^2) the reduction modulo m of conj_lower m' g moves  *)
(* the base point with the coordinate q replaced by diag(m',1) y to the base *)
(* point with the coordinate q replaced by diag(m',1) (g y).                 *)
let MLXI_COORD_POINT = mlxi_prove
 (`!N sq q (g:int^2^2) y.
        ~(N = 0) /\ FINITE sq /\
        (!r. r IN sq ==> prime r /\ ~(r divides N)) /\ q IN sq /\
        g IN cohcarrier_gamma_h (N * nproduct (sq DELETE q) (\r. r) EXP 2)
              (group_carrier(unit_group(integer_mod_ring
                (N * nproduct (sq DELETE q) (\r. r) EXP 2)))) /\
        y IN ml_line_pairs q
        ==> mgs_pairs_acts sq
              (ring_matrix_map
                (ring_of_int (integer_mod_ring (nproduct sq (\r. r))))
                (cohcarrier_conj_lower (nproduct (sq DELETE q) (\r. r)) g))
              (\r. if r = q
                   then mgs_pairs_act q
                         (cuspidal_diag_elem q
                           (ring_of_num (integer_mod_ring q)
                             (nproduct (sq DELETE q) (\r. r)))) y
                   else mgs_pairs_base sq r) =
            (\r. if r = q
                 then mgs_pairs_act q
                       (cuspidal_diag_elem q
                         (ring_of_num (integer_mod_ring q)
                           (nproduct (sq DELETE q) (\r. r))))
                       (mgs_pairs_act q
                         (ring_matrix_map (ring_of_int (integer_mod_ring q))
                           g) y)
                 else mgs_pairs_base sq r)`,
  let topn = `group_carrier(unit_group(integer_mod_ring N))`
  and topn1 = `group_carrier(unit_group(integer_mod_ring (N * m1 EXP 2)))`
  and cg = `cohcarrier_conj_lower m1 (g:int^2^2)`
  and redq = `ring_matrix_map (ring_of_int (integer_mod_ring q))
              :int^2^2->int^2^2` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `sq:num->bool`; `q:num`] MLXI_COORD_ARITH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN
  ABBREV_TAC `m1 = nproduct (sq DELETE q) (\r:num. r)` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `m1:num`] MLXI_DIAG_FIX_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `dq:int^2^2 =
    cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) m1)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(g:int^2^2) IN congruence_subgroup_0 m1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `N * m1 EXP 2`; topn; topn1; `m1:num`]
      COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET) THEN
    ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    cohcarrier_conj_lower m1 g IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`N * m1 EXP 2`; topn1] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      REWRITE_TAC[CARRIER_SUBGROUP_OF; subgroup_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_CONJ_LOWER_IN_SL2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `g:int^2^2`] MLSHAP_RED_IN_GL) THEN
  MP_TAC(ISPECL [`q:num`; cg] MLSHAP_RED_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m1:num`; `q:num`; `g:int^2^2`] MLXI_CONJ_LOWER_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
  ASM_REWRITE_TAC[mgs_torus_set] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[group_action] THEN
  DISCH_THEN(LABEL_TAC "qmul" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`sq:num->bool`; `q:num`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (cohcarrier_conj_lower m1 (g:int^2^2)):int^2^2`;
    `mgs_pairs_base sq`;
    `mgs_pairs_act q dq (y:(int^2->bool)#(int^2->bool))`]
   MLXI_PAIRS_ACTS_UPDATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:num` THEN
  ASM_CASES_TAC `r:num = q` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[MGSP_RED_RED] THEN
    REMOVE_THEN "qmul" (fun th ->
      MP_TAC(SPECL [mk_comb(redq,cg); `dq:int^2^2`;
                    `y:(int^2->bool)#(int^2->bool)`] th) THEN
      MP_TAC(SPECL [`dq:int^2^2`; mk_comb(redq,`g:int^2^2`);
                    `y:(int^2->bool)#(int^2->bool)`] th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    REWRITE_TAC[mgs_pairs_acts; mgs_pairs_base; RESTRICTION] THEN
    ASM_CASES_TAC `(r:num) IN sq` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MGSP_RED_RED] THEN REWRITE_TAC[mgs_pairs_act] THEN
    MP_TAC(SPECL [`r:num`; cg] MLSHAP_PAIRS_FIX_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MLXI_CONJ_LOWER_OFFDIAGONAL THEN
    MAP_EVERY EXISTS_TAC [`N:num`; topn1] THEN ASM_SIMP_TAC[]]);;

(* THE PRODUCT AT ONE COORDINATE: an endomorphism uu of the functions on the *)
(* product that acts on every partial function in the coordinate q as the    *)
(* endomorphism u of the module of GL2(Z/q) has, on                          *)
(* Hom(Gamma_0(N m^2), k), the operator of u at the one prime q and the      *)
(* level N m'^2.                                                             *)
let ML_XI_OP_COORD = mlxi_prove
 (`!N sq q (k:A ring) u uu.
        ~(N = 0) /\ FINITE sq /\
        (!r. r IN sq ==> prime r /\ ~(r divides N)) /\ q IN sq /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring q))
          (product_module (ml_line_pairs q)
             (\x:(int^2->bool)#(int^2->bool). ring_module k),
           product_module (ml_line_pairs q)
             (\x:(int^2->bool)#(int^2->bool). ring_module k))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q),
           mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) u /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring (nproduct sq (\r. r))))
          (product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module k),
           product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
          (mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
             (mgs_pairs sq),
           mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
             (mgs_pairs sq)) uu /\
        (!x fn. x IN mgs_pairs sq /\
                fn IN group_carrier
                       (FST(product_module (mgs_pairs sq)
                             (\x:num->(int^2->bool)#(int^2->bool).
                                  ring_module k)))
                ==> RESTRICTION (ml_line_pairs q)
                     (\y. uu fn (\r. if r = q then y else x r)) =
                    u (RESTRICTION (ml_line_pairs q)
                        (\y. fn (\r. if r = q then y else x r))))
        ==> !z. z IN group_carrier
                      (FST(cohcarrier_h1 (N * nproduct sq (\r. r) EXP 2)
                            (group_carrier(unit_group(integer_mod_ring
                              (N * nproduct sq (\r. r) EXP 2))))
                            (ring_module k)))
                ==> ml_xi_op k N (nproduct sq (\r. r)) (mgs_pairs sq)
                      (mgs_pairs_acts sq) (mgs_pairs_base sq) uu z =
                    ml_xi_op k
                      (N * nproduct (sq DELETE q) (\r. r) EXP 2) q
                      (ml_line_pairs q) (mgs_pairs_act q)
                      (ml_line_pairs_base q) u z`,
  let tyq = `:(int^2->bool)#(int^2->bool)` in
  let tyx = mk_fun_ty `:num` tyq in
  let tyfq = mk_fun_ty tyq `:A` and tyfx = mk_fun_ty tyx `:A` in
  let wq = `product_module (ml_line_pairs q)
             (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and wx = `product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and actq = `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
              :int^2^2->((int^2->bool)#(int^2->bool)->A)
               ->((int^2->bool)#(int^2->bool)->A)`
  and actm = `mgs_fun_act m (mgs_pairs_acts sq) (mgs_pairs sq)
              :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
               ->((num->(int^2->bool)#(int^2->bool))->A)`
  and topn = `group_carrier(unit_group(integer_mod_ring N))`
  and topn1 = `group_carrier(unit_group(integer_mod_ring (N * m1 EXP 2)))`
  and g0 = `subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))))`
  and g1 = `subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h (N * m1 EXP 2)
                (group_carrier(unit_group
                  (integer_mod_ring (N * m1 EXP 2)))))`
  and ff = mk_var("ff",mk_fun_ty `:int^2^2` tyfx)
  and redq = `ring_matrix_map (ring_of_int (integer_mod_ring q))
              :int^2^2->int^2^2` in
  let fb = mk_comb(
    `RESTRICTION (cohcarrier_gamma_h (N * m1 EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * m1 EXP 2)))))
     :(int^2^2->((int^2->bool)#(int^2->bool)->A))
      ->int^2^2->((int^2->bool)#(int^2->bool)->A)`,
    mk_abs(`g:int^2^2`,
     vsubst [ff,mk_var("ff",mk_fun_ty `:int^2^2` tyfx)]
      `RESTRICTION (ml_line_pairs q)
        (\y. (ff:int^2^2->(num->(int^2->bool)#(int^2->bool))->A)
               (cohcarrier_conj_lower m1 g)
               (\r. if r = q then mgs_pairs_act q dq y
                    else mgs_pairs_base sq r))`)) in
  let act0 = mk_comb(`ml_red_act m:(int^2^2->((num->(int^2->bool)#
                        (int^2->bool))->A)->((num->(int^2->bool)#
                        (int^2->bool))->A))->int^2^2->((num->(int^2->bool)#
                        (int^2->bool))->A)->((num->(int^2->bool)#
                        (int^2->bool))->A)`,actm)
  and act1 = mk_comb(`ml_red_act q:(int^2^2->((int^2->bool)#(int^2->bool)->A)
                        ->((int^2->bool)#(int^2->bool)->A))->int^2^2
                        ->((int^2->bool)#(int^2->bool)->A)
                        ->((int^2->bool)#(int^2->bool)->A)`,actq) in
  let mkin a st = list_mk_icomb "IN" [a; st] in
  let c0 = `cohcarrier_gamma_h N
             (group_carrier(unit_group(integer_mod_ring N)))` in
  let z0 = list_mk_icomb "crossed_homomorphisms" [g0; wx; act0]
  and z1 = list_mk_icomb "crossed_homomorphisms" [g1; wq; act1]
  and x0q = `ml_line_pairs_base q` and x0 = `mgs_pairs_base sq` in
  let rs1 t = list_mk_icomb "ml_xi_restrict" [`N * m1 EXP 2`; `q:num`; x0q; t]
  and rs0 t = list_mk_icomb "ml_xi_restrict" [`N:num`; `m:num`; x0; t] in
  let ufb = mk_abs(`g:int^2^2`,
              mk_comb(mk_var("u",mk_fun_ty tyfq tyfq),
                      mk_comb(fb,`g:int^2^2`)))
  and uff = mk_abs(`g:int^2^2`,
              mk_comb(mk_var("uu",mk_fun_ty tyfx tyfx),
                      mk_comb(ff,`g:int^2^2`))) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "slice" (last cs)) THEN
  MP_TAC(SPECL [`N:num`; `sq:num->bool`; `q:num`] MLXI_COORD_ARITH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN
  ABBREV_TAC `m1 = nproduct (sq DELETE q) (\r:num. r)` THEN STRIP_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    let th' = REWRITE_RULE[mgs_torus_set] th in
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th')) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th')))) THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    let th' = REWRITE_RULE[mgs_torus_set] th in
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th')) THEN
    LABEL_TAC "qin"
     (CONJUNCT1(REWRITE_RULE[group_action] (CONJUNCT1(CONJUNCT2 th')))) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th')))) THEN
  MP_TAC(SPECL [`q:num`; `m1:num`] MLXI_DIAG_FIX_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `dq:int^2^2 =
    cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) m1)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `mgs_pairs sq`; `mgs_pairs_acts sq`;
                 `mgs_pairs_base sq`; `k:A ring`] MLXI_TORUS_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car0") (LABEL_TAC "cm")))) THEN
  MP_TAC(ISPECL [`N * m1 EXP 2`; `q:num`; `ml_line_pairs q`;
                 `mgs_pairs_act q`; `ml_line_pairs_base q`; `k:A ring`]
    MLXI_TORUS_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car1") (LABEL_TAC "cq")))) THEN
  MP_TAC(ISPECL [`N:num`; topn; `m:num`; `mgs_pairs sq`; `mgs_pairs_acts sq`;
                 `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "car0" (fun c0 ->
    LABEL_TAC "ac0" (REWRITE_RULE[c0] (CONJUNCT1(CONJUNCT2 th))))) THEN
  MP_TAC(ISPECL [`N * m1 EXP 2`; topn1; `q:num`; `ml_line_pairs q`;
                 `mgs_pairs_act q`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "car1" (fun c1 ->
    LABEL_TAC "ac1" (REWRITE_RULE[c1] (CONJUNCT1(CONJUNCT2 th))))) THEN
  MP_TAC(ISPECL [`N:num`; `N * m1 EXP 2`; topn; topn1; `m1:num`]
    COHCARRIER_IOTA_DEG_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ; CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(fun th -> USE_THEN "car0" (fun c0 -> USE_THEN "car1" (fun c1 ->
    LABEL_TAC "cmul"
     (REWRITE_RULE[c0; c1] (MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
    LABEL_TAC "cinv"
     (REWRITE_RULE[c0; c1] (MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
    LABEL_TAC "cin" (REWRITE_RULE[c0; c1] (CONJUNCT1(REWRITE_RULE
      [GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] th)))))) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `mgs_pairs sq`; `mgs_pairs_acts sq`;
                 `mgs_pairs_base sq`; `k:A ring`;
                 mk_var("uu",mk_fun_ty tyfx tyfx)] ML_XI_OP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "sa")) THEN
  MP_TAC(ISPECL [`N * m1 EXP 2`; `q:num`; `ml_line_pairs q`;
                 `mgs_pairs_act q`; `ml_line_pairs_base q`; `k:A ring`;
                 mk_var("u",mk_fun_ty tyfq tyfq)] ML_XI_OP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "vb" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
  REMOVE_THEN "sa" (MP_TAC o SPEC `z:int^2^2->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN ff
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  REMOVE_THEN "va" (MP_TAC o SPEC ff) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   (mk_conj
     (mk_forall(`g:int^2^2`,mk_imp
       (mkin `g:int^2^2` c0,
        mkin (mk_comb(ff,`g:int^2^2`))
            (list_mk_icomb "group_carrier" [list_mk_icomb "FST" [wx]]))),
      list_mk_forall([`g:int^2^2`; `h:int^2^2`],mk_imp
       (mk_conj(mkin `g:int^2^2` c0,mkin `h:int^2^2` c0),
        mk_eq(mk_comb(ff,list_mk_icomb "group_mul"
                [g0; `g:int^2^2`; `h:int^2^2`]),
              list_mk_icomb "group_mul"
                [list_mk_icomb "FST" [wx]; mk_comb(ff,`g:int^2^2`);
                 list_mk_comb(act0,[`g:int^2^2`;
                                    mk_comb(ff,`h:int^2^2`)])])))))
  (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "fmul")) THENL
   [UNDISCH_TAC (mkin ff z0) THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "ueq" o last o CONJUNCTS o
    MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES o
    check (fun th ->
      free_in (mk_var("u",mk_fun_ty tyfq tyfq)) (concl th))) THEN
  SUBGOAL_THEN
   `(\r. if r = q then ml_line_pairs_base q else mgs_pairs_base sq r) =
    mgs_pairs_base sq`
  (LABEL_TAC "x0u") THENL
   [MP_TAC(SPECL [`sq:num->bool`; `q:num`] MLXI_PAIRS_BASE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_ACCEPT_TAC
     (ISPECL [`q:num`; `mgs_pairs_base sq`] MLXI_PAIRS_UPDATE_SELF);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ml_line_pairs q
        ==> (\r. if r = q then mgs_pairs_act q dq y
                 else mgs_pairs_base sq r) IN mgs_pairs sq`
  (LABEL_TAC "ptin") THENL
   [X_GEN_TAC `y:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`sq:num->bool`; `q:num`; `mgs_pairs_base sq`;
                   `mgs_pairs_act q dq (y:(int^2->bool)#(int^2->bool))`]
      MLXI_PAIRS_UPDATE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gamma_h (N * m1 EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * m1 EXP 2))))
        ==> ring_matrix_map (ring_of_int (integer_mod_ring q)) g IN
            group_carrier(general_linear_group (integer_mod_ring q))`
  (LABEL_TAC "rq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLSHAP_RED_IN_GL THEN
    MP_TAC(ISPECL [`N * m1 EXP 2`; topn1] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj [mkin fb z1; mk_eq(rs1 fb,rs0 ff); mk_eq(rs1 ufb,rs0 uff)])
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    REMOVE_THEN "vb" (MP_TAC o SPEC fb) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC(el 1 (CONJUNCTS MLXI_FUN_CLAUSES)) THEN
      X_GEN_TAC `y:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(el 0 (CONJUNCTS MLXI_FUN_CLAUSES)) THEN
      EXISTS_TAC `mgs_pairs sq` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [g1; `g:int^2^2`; `h:int^2^2`] GROUP_MUL) THEN
    MP_TAC(ISPECL [g1; `g:int^2^2`] GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    REWRITE_TAC[el 2 (CONJUNCTS MLXI_FUN_CLAUSES)] THEN
    USE_THEN "ac1" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (mkin (list_mk_comb(`mgs_pairs_act q`,
            [mk_comb(redq,list_mk_icomb "group_inv" [g1; `g:int^2^2`]);
             `y:(int^2->bool)#(int^2->bool)`]))
          `ml_line_pairs q`)
    ASSUME_TAC THENL
     [USE_THEN "qin" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `sq:num->bool`; `q:num`;
                  list_mk_icomb "group_inv" [g1; `g:int^2^2`];
                  `y:(int^2->bool)#(int^2->bool)`] MLXI_COORD_POINT) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; el 2 (CONJUNCTS MLXI_FUN_CLAUSES)];
    REWRITE_TAC[ml_xi_restrict] THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `cohcarrier_conj_lower m1 (cohcarrier_conj_lower q y) =
      cohcarrier_conj_lower m y`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`q:num`; `m1:num`; `y:int^2^2`]
        COHCARRIER_CONJ_LOWER_CONJ_LOWER_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
      MAP_EVERY EXISTS_TAC
       [`N:num`; `N * m EXP 2`; topn;
        `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`] THEN
      ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[ml_xi_restrict] THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower m1 (cohcarrier_conj_lower q y) =
    cohcarrier_conj_lower m y`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`; `m1:num`; `y:int^2^2`]
      COHCARRIER_CONJ_LOWER_CONJ_LOWER_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
    MAP_EVERY EXISTS_TAC
     [`N:num`; `N * m EXP 2`; topn;
      `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`] THEN
    ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  ABBREV_TAC (mk_eq(mk_var("ph",tyfx),
                    mk_comb(ff,`cohcarrier_conj_lower m (y:int^2^2)`))) THEN
  SUBGOAL_THEN
   (mkin (mk_var("ph",tyfx))
        (list_mk_icomb "group_carrier" [list_mk_icomb "FST" [wx]]))
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN USE_THEN "fin" MATCH_MP_TAC THEN
    USE_THEN "cm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `psi = RESTRICTION (ml_line_pairs q)
           (\y'. (ph:(num->(int^2->bool)#(int^2->bool))->A)
                  (\r. if r = q then y' else mgs_pairs_base sq r))` THEN
  SUBGOAL_THEN
   (mkin (mk_var("psi",tyfq))
        (list_mk_icomb "group_carrier" [list_mk_icomb "FST" [wq]]))
  ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS MLXI_FUN_CLAUSES)) THEN
    X_GEN_TAC `y':(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(el 0 (CONJUNCTS MLXI_FUN_CLAUSES)) THEN
    EXISTS_TAC `mgs_pairs sq` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLXI_PAIRS_UPDATE THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(`RESTRICTION (ml_line_pairs q)
            (\y'. (ph:(num->(int^2->bool)#(int^2->bool))->A)
                   (\r. if r = q then mgs_pairs_act q dq y'
                        else mgs_pairs_base sq r))`,
          list_mk_comb(actq,[`ring_matrix_inv (integer_mod_ring q)
                               (dq:int^2^2):int^2^2`;
                             mk_var("psi",tyfq)])))
  SUBST1_TAC THENL
   [EXPAND_TAC "psi" THEN REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV] THEN
    SUBGOAL_THEN
     `group_inv (general_linear_group (integer_mod_ring q))
       (group_inv (general_linear_group (integer_mod_ring q)) dq) =
      (dq:int^2^2)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_INV_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y':(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `mgs_pairs_act q dq (y':(int^2->bool)#(int^2->bool)) IN ml_line_pairs q`
    (fun th -> REWRITE_TAC[RESTRICTION; th]) THEN
    USE_THEN "qin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ueq" (MP_TAC o SPECL
   [`ring_matrix_inv (integer_mod_ring q) (dq:int^2^2):int^2^2`;
    mk_var("psi",tyfq)]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLSHAP_GL_INV] THEN MATCH_MP_TAC GROUP_INV THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV] THEN
  ASM_SIMP_TAC[GROUP_INV_INV; RESTRICTION] THEN
  USE_THEN "slice" (MP_TAC o SPECL [x0; mk_var("ph",tyfx)]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* ========================================================================= *)
(* 5. THE OPERATOR OF THE PRODUCT IS THE COMPOSITE OF THE OPERATORS OF ITS   *)
(* PRIMES. The operator of a composite of endomorphisms is the composite of  *)
(* the operators; the central element of the product is an endomorphism of   *)
(* the module of GL2(Z/m); and ml_xi_level k p N sq is the composite, along  *)
(* list_of_set sq, of the operators ml_xi_prime k p (N m_q^2) q, m_q the     *)
(* product of the primes of sq other than q (all of them on                  *)
(* Hom(Gamma_0(N m^2), k)).                                                  *)
(* ========================================================================= *)

(* Shapiro's map only sees the values on Gamma_0(N).                         *)
let ML_XI_RESTRICT_EQ = prove
 (`!N m (x0:P) (f:int^2^2->P->A) f'.
        ~(N = 0) /\ ~(m = 0) /\
        (!g. g IN cohcarrier_gamma_h N
                    (group_carrier(unit_group(integer_mod_ring N)))
             ==> f g = f' g)
        ==> ml_xi_restrict N m x0 f = ml_xi_restrict N m x0 f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_restrict; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN AP_THM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
  MAP_EVERY EXISTS_TAC
   [`N * m EXP 2`;
    `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`] THEN
  ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ]);;

let ML_XI_OP_COMPOSE = mlxi_prove
 (`!N m (xs:P->bool) a x0 (k:A ring) u v z.
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0 /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) v /\
     z IN group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
           (ring_module k)))
     ==> ml_xi_op k N m xs a x0 (u o v) z =
         ml_xi_op k N m xs a x0 u (ml_xi_op k N m xs a x0 v z)`,
  let g0 = `subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))))`
  and w = `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`
  and rho = `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->A)->(P->A)`
  and topn = `group_carrier(unit_group(integer_mod_ring N))` in
  let act0 = mk_comb(`ml_red_act m:(int^2^2->(P->A)->(P->A))
                                   ->int^2^2->(P->A)->(P->A)`,rho) in
  let cl u = ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                     `x0:P`; `k:A ring`; u] ML_XI_OP_CLAUSES in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLXI_TORUS_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(cl `(u:(P->A)->(P->A)) o (v:(P->A)->(P->A))`) THEN
  MP_TAC(cl `u:(P->A)->(P->A)`) THEN MP_TAC(cl `v:(P->A)->(P->A)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vv") (LABEL_TAC "sv")) THEN
  DISCH_THEN(LABEL_TAC "vu" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
      w; w; w; rho; rho; rho; `v:(P->A)->(P->A)`; `u:(P->A)->(P->A)`]
     GROUP_MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "vc" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)] THEN
  REMOVE_THEN "sv" (MP_TAC o SPEC `z:int^2^2->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; topn; `m:num`; w; w; rho; rho;
                 `v:(P->A)->(P->A)`] MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; g0; w; w; act0; act0; `v:(P->A)->(P->A)`;
                 `f:int^2^2->P->A`] MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "vc" (MP_TAC o SPEC `f:int^2^2->P->A`) THEN
  REMOVE_THEN "vv" (MP_TAC o SPEC `f:int^2^2->P->A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  REMOVE_THEN "vu" (MP_TAC o SPEC
   `RESTRICTION
     (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N))))
     (\s. (v:(P->A)->(P->A)) ((f:int^2^2->P->A) s))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ml_xi_restrict N m (x0:P)
     (RESTRICTION
       (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N))))
       (\s. (v:(P->A)->(P->A)) ((f:int^2^2->P->A) s))) =
    ml_xi_restrict N m x0 (\g. v (f g))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ML_XI_RESTRICT_EQ THEN ASM_SIMP_TAC[RESTRICTION];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ML_XI_RESTRICT_EQ THEN ASM_SIMP_TAC[RESTRICTION; o_THM]);;

(* The composite of the central elements of the coordinates of a list of     *)
(* primes of sq: it is an endomorphism of the module of GL2(Z/m), and its    *)
(* operator is the composite of the operators of one prime.                  *)
let MLXI_ELTS_LIST = mlxi_prove
 (`!N sq (k:A ring) p.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N))
     ==> !l. (!q. MEM q l ==> q IN sq)
             ==> group_module_homomorphism k
                   (general_linear_group
                     (integer_mod_ring (nproduct sq (\r. r))))
                   (product_module (mgs_pairs sq)
                      (\x:num->(int^2->bool)#(int^2->bool). ring_module k),
                    product_module (mgs_pairs sq)
                      (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
                   (mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
                      (mgs_pairs sq),
                    mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
                      (mgs_pairs sq))
                   (gl2_affine_sums (\q. integer_mod_ring q)
                      (\q. ml_xi_units p q)
                      (FST(product_module (mgs_pairs sq)
                            (\x:num->(int^2->bool)#(int^2->bool).
                                 ring_module k)))
                      (ml_xi_coord_act sq) l) /\
                 (!z. z IN group_carrier
                            (FST(cohcarrier_h1
                                  (N * nproduct sq (\r. r) EXP 2)
                                  (group_carrier(unit_group(integer_mod_ring
                                    (N * nproduct sq (\r. r) EXP 2))))
                                  (ring_module k)))
                      ==> ml_xi_op k N (nproduct sq (\r. r)) (mgs_pairs sq)
                            (mgs_pairs_acts sq) (mgs_pairs_base sq)
                            (gl2_affine_sums (\q. integer_mod_ring q)
                               (\q. ml_xi_units p q)
                               (FST(product_module (mgs_pairs sq)
                                     (\x:num->(int^2->bool)#(int^2->bool).
                                          ring_module k)))
                               (ml_xi_coord_act sq) l) z =
                          ITLIST
                           (\q w. ml_xi_prime k p
                                   (N * nproduct (sq DELETE q) (\r. r) EXP 2)
                                   q w) l z)`,
  let wx = `product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and actm = `mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
                (mgs_pairs sq)
              :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
               ->((num->(int^2->bool)#(int^2->bool))->A)`
  and uq = `gl2_affine_sum (integer_mod_ring h) (ml_xi_units p h)
             (FST(product_module (mgs_pairs sq)
                   (\x:num->(int^2->bool)#(int^2->bool).
                        ring_module (k:A ring))))
             (ml_xi_coord_act sq h)`
  and sc = `gl2_affine_sums (\q. integer_mod_ring q) (\q. ml_xi_units p q)
             (FST(product_module (mgs_pairs sq)
                   (\x:num->(int^2->bool)#(int^2->bool).
                        ring_module (k:A ring))))
             (ml_xi_coord_act sq) (CONS h t)`
  and st = `gl2_affine_sums (\q. integer_mod_ring q) (\q. ml_xi_units p q)
             (FST(product_module (mgs_pairs sq)
                   (\x:num->(int^2->bool)#(int^2->bool).
                        ring_module (k:A ring))))
             (ml_xi_coord_act sq) t`
  and glm = `general_linear_group (integer_mod_ring (nproduct sq (\r. r)))
             :(int^2^2)group` in
  let cl u = ISPECL [`N:num`; `nproduct sq (\r. r)`; `mgs_pairs sq`;
                     `mgs_pairs_acts sq`; `mgs_pairs_base sq`; `k:A ring`; u]
               ML_XI_OP_CLAUSES in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(nproduct sq (\r. r) = 0) /\ coprime(nproduct sq (\r. r),N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THENL
   [REWRITE_TAC[gl2_affine_sums; ITLIST; GROUP_MODULE_HOMOMORPHISM_ID] THEN
    MP_TAC(cl `\fn:(num->(int^2->bool)#(int^2->bool))->A. fn`) THEN
    ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "sa")) THEN
    X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
    REMOVE_THEN "sa" (MP_TAC o SPEC `z:int^2^2->A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `f:int^2^2->(num->(int^2->bool)#(int^2->bool))->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    REMOVE_THEN "va" (MP_TAC o SPEC
     `f:int^2^2->(num->(int^2->bool)#(int^2->bool))->A`) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(h:num) IN sq /\ (!q. MEM q t ==> q IN sq)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
  SUBGOAL_THEN (mk_eq(sc,mk_binop
    `(o):(((num->(int^2->bool)#(int^2->bool))->A)
          ->((num->(int^2->bool)#(int^2->bool))->A))
         ->(((num->(int^2->bool)#(int^2->bool))->A)
            ->((num->(int^2->bool)#(int^2->bool))->A))
         ->((num->(int^2->bool)#(int^2->bool))->A)
         ->((num->(int^2->bool)#(int^2->bool))->A)` uq st))
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; GL2_AFFINE_SUMS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`sq:num->bool`; `h:num`; `k:A ring`; `p:num`]
    MLXI_COORD_ELT_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; glm; wx; wx; wx; actm; actm; actm; st; uq]
      GROUP_MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `nproduct sq (\r. r)`; `mgs_pairs sq`;
                 `mgs_pairs_acts sq`; `mgs_pairs_base sq`; `k:A ring`; uq; st;
                 `z:int^2^2->A`] ML_XI_OP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(cl st) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2->A` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `h:num`; `k:A ring`;
                 `ml_xi_elt (k:A ring) p h`; uq] ML_XI_OP_COORD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ML_XI_ELT_HOMOMORPHISM THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`x:num->(int^2->bool)#(int^2->bool)`;
        `fn:(num->(int^2->bool)#(int^2->bool))->A`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`sq:num->bool`; `h:num`; `k:A ring`; `p:num`;
                     `x:num->(int^2->bool)#(int^2->bool)`;
                     `fn:(num->(int^2->bool)#(int^2->bool))->A`]
        MLXI_COORD_SLICE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC (mk_comb(list_mk_icomb "ml_xi_op"
    [`k:A ring`; `N:num`; `nproduct sq (\r. r)`; `mgs_pairs sq`;
     `mgs_pairs_acts sq`; `mgs_pairs_base sq`; st],`z:int^2^2->A`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `z:int^2^2->A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ITLIST; ml_xi_prime]);;

(* The operator of the product: the central element is an endomorphism of    *)
(* the module of GL2(Z/m); the operator is an endomorphism of                *)
(* Hom(Gamma_0(N m^2), k), commutes with T_l for every l <> 0 prime to m     *)
(* (the primes of N included), and is the composite of the operators of the  *)
(* primes of sq along list_of_set sq.                                        *)
let ML_XI_LEVEL = mlxi_prove
 (`!N sq (k:A ring) p.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N))
     ==> group_module_homomorphism k
           (general_linear_group (integer_mod_ring (nproduct sq (\r. r))))
           (product_module (mgs_pairs sq)
              (\x:num->(int^2->bool)#(int^2->bool). ring_module k),
            product_module (mgs_pairs sq)
              (\x:num->(int^2->bool)#(int^2->bool). ring_module k))
           (mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
              (mgs_pairs sq),
            mgs_fun_act (nproduct sq (\r. r)) (mgs_pairs_acts sq)
              (mgs_pairs sq))
           (ml_xi_elts k p sq) /\
         module_homomorphism k
          (cohcarrier_h1 (N * nproduct sq (\r. r) EXP 2)
             (group_carrier(unit_group(integer_mod_ring
               (N * nproduct sq (\r. r) EXP 2))))
             (ring_module k),
           cohcarrier_h1 (N * nproduct sq (\r. r) EXP 2)
             (group_carrier(unit_group(integer_mod_ring
               (N * nproduct sq (\r. r) EXP 2))))
             (ring_module k))
          (ml_xi_level k p N sq) /\
         (!l z. ~(l = 0) /\ coprime(l,nproduct sq (\r. r)) /\
                z IN group_carrier(FST(cohcarrier_h1
                      (N * nproduct sq (\r. r) EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (N * nproduct sq (\r. r) EXP 2))))
                      (ring_module k)))
                ==> ml_xi_level k p N sq
                      (cohcarrier_hecke_t (N * nproduct sq (\r. r) EXP 2)
                        (group_carrier(unit_group(integer_mod_ring
                          (N * nproduct sq (\r. r) EXP 2))))
                        l (ring_module k) z) =
                    cohcarrier_hecke_t (N * nproduct sq (\r. r) EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (N * nproduct sq (\r. r) EXP 2))))
                      l (ring_module k) (ml_xi_level k p N sq z)) /\
         (!z. z IN group_carrier(FST(cohcarrier_h1
                      (N * nproduct sq (\r. r) EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (N * nproduct sq (\r. r) EXP 2))))
                      (ring_module k)))
              ==> ml_xi_level k p N sq z =
                  ITLIST
                   (\q w. ml_xi_prime k p
                           (N * nproduct (sq DELETE q) (\r. r) EXP 2) q w)
                   (list_of_set sq) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ml_xi_level; ml_xi_elts] THEN
  SUBGOAL_THEN
   `~(nproduct sq (\r. r) = 0) /\ coprime(nproduct sq (\r. r),N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`]
    MLXI_ELTS_LIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `list_of_set (sq:num->bool)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEM_LIST_OF_SET]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`N:num`; `nproduct sq (\r. r)`; `mgs_pairs sq`; `mgs_pairs_acts sq`;
    `mgs_pairs_base sq`; `k:A ring`;
    `gl2_affine_sums (\q. integer_mod_ring q) (\q. ml_xi_units p q)
      (FST(product_module (mgs_pairs sq)
            (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))))
      (ml_xi_coord_act sq) (list_of_set sq)`] ML_XI_OP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

the_interface := ml_aut_xi_saved_interface;;
type_invention_error := ml_aut_xi_saved_tie;;
