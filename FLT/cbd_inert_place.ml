(* ========================================================================= *)
(* cbd_inert_place.ml -- the inert place as an instance of the abstract      *)
(* setting of the fundamental lemma for the spherical Hecke algebra of GL2   *)
(* at an inert unramified place (Langlands-Tunnell).                         *)
(*                                                                           *)
(* Setting. k, l number fields, h : k -> l a Galois extension of prime       *)
(* degree n with a generator sg of its group, v a nonzero prime of O_k with  *)
(* exactly one prime w of O_l above it (prime_fibre (k,l) h v = {w}), of     *)
(* ramification index 1. O_v, O_w are the completion rings, K_v, L_w their   *)
(* fraction fields, and E = completion_fibre (k,l) h v is the fibre ring: a  *)
(* product over the singleton {w}, with the diagonal map                     *)
(* completion_fibre_hom (k,l) h v of K_v and the automorphism                *)
(* sigma_tensor (k,l) h v sg.                                                *)
(*                                                                           *)
(* Main theorems.                                                            *)
(*  INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION: for an irreducible element  *)
(*    pp of O_v there are h' : O_w -> E, j' : O_v -> O_w and s' : O_w -> O_w *)
(*    such that (O_v,K_v) and (O_w,E) with the maps                          *)
(*    (completion_fibre_hom,j') and (sigma_tensor,s') form an                *)
(*    unramified_cyclic_dvr_extension (cbd_inert_defs.ml) of degree n; the   *)
(*    image of GL2(O_w) under h' is semilocal_integral_set (k,l) h v; and    *)
(*    the ideal of pp is the maximal ideal of O_v in the tree's form.        *)
(*    Here h' r = (w |-> the image of r in L_w), j' = adic_completion_ring_  *)
(*    hom (ring_of_integers l) w h, and s' is the restriction to O_w of the  *)
(*    automorphism of L_w induced by sg.                                     *)
(*  INERT_PLACE_SEMILOCAL_GROUP: semilocal_haar is a Haar measure on GL2(E)  *)
(*    with value 1 on the semilocal integral set, which is a compact open    *)
(*    subgroup; the topology is second countable; the matrix map of          *)
(*    sigma_tensor is a continuous homomorphism with n-th iterate the        *)
(*    identity.                                                              *)
(*  HECKE_FUNCTIONS_LOCALLY_CONSTANT_COMPACT_SUPPORT: for a compact open     *)
(*    subgroup U of a topological group G, the Hecke functions of (G,U) are  *)
(*    locally constant with compact support.                                 *)
(*  INERT_PLACE_HECKE_TEST_FN: hence the Hecke functions of                  *)
(*    (GL2(K_v),local_integral_set) and of (GL2(E),semilocal_integral_set)   *)
(*    are test functions (is_local_test_fn, is_semilocal_test_fn).           *)
(*                                                                           *)
(* Route. Section 2 proves two lemmas about the abstract setting that do     *)
(* not mention number fields: a criterion (CBDP_UNRAMIFIED_CYCLIC_DVR_       *)
(* EXTENSION_AUTOMORPHISM: two complete discrete valuation rings with        *)
(* residue cardinalities q and q^n, an unramified integral homomorphism,     *)
(* and an endomorphism th of the upper fraction field with ITER n th = id    *)
(* and fixed field the lower one that maps the integers into themselves;     *)
(* then th restricts to an automorphism s' of the upper ring and all         *)
(* clauses of the setting hold; the fixed ring comes from                    *)
(* LATTICE_INTEGRAL_HOM_DVR_DESCENT of lattice_twisted_count.ml) and the     *)
(* transport along an isomorphism of the upper field                         *)
(* (CBDP_UNRAMIFIED_CYCLIC_DVR_EXTENSION_ISOMORPHISM). Section 3 collects    *)
(* the hypotheses of the criterion at the place, for the pair (O_w,L_w),     *)
(* from the tree:                                                            *)
(*   NUMBER_FIELD_ADIC_COMPLETION_LOCAL (sidele_cohomology.ml): O_v, O_w     *)
(*     are complete discrete valuation rings with finite residue fields;     *)
(*   DEDEKIND_ADIC_COMPLETION_FIELD_MAP, _RING_HOM_MONOMORPHISM              *)
(*     (localfield_absgal.ml): the maps K_v -> L_w, O_v -> O_w;              *)
(*   DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION (adele_basechange.ml):     *)
(*     with ramification index 1 the image of pp has valuation 1, so it is   *)
(*     irreducible (CBDP_INERT_PLACE_UNIFORMIZER);                           *)
(*   DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD (localfield.ml) and              *)
(*     IDEAL_NORM_RESIDUE_DEGREE (ANT/relative_split.ml): the residue        *)
(*     cardinality q^f (CBDP_INERT_PLACE_RESIDUE_CARD), f = n by             *)
(*   EXISTS_EXTENSION_ALGEQUIV_ADICCOMPLETION_OF_ISFIELD_TENSOR              *)
(*     (basechangeinert.ml), which also gives the automorphism th of L_w     *)
(*     with sigma_tensor x w = th(x w), ITER n th = id and fixed field K_v   *)
(*     (CBDP_INERT_PLACE_AUTOMORPHISM);                                      *)
(*   SIGMA_TENSOR_SEMILOCAL_INTEGERS (twistedsum.ml): th maps the integers   *)
(*     of L_w into themselves (CBDP_INERT_PLACE_AUTOMORPHISM_INTEGRAL).      *)
(* The transport lemma then carries the setting from L_w to the fibre ring   *)
(* along the evaluation at w, whose inverse is y |-> (w |-> y)               *)
(* (CBDP_INERT_PLACE_FIBRE, with INTEGRAL_UNITS_SET_IMAGE_EQ of orbscalar.ml *)
(* and SEMILOCAL_INTEGERS_EQ_IMAGE of twistedsum.ml for the integral set).   *)
(* Section 4 assembles the topological facts from SEMILOCAL_HAAR             *)
(* (localhaar.ml), COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET, SEMILOCAL_TOPOLOGY,  *)
(* SECOND_COUNTABLE_SEMILOCAL_TOPOLOGY, SIGMA_TENSOR_RING_HOMOMORPHISM       *)
(* (orbscalar.ml), SIGMA_GL_SEMILOCAL_INTEGRAL_SET, SIGMA_GL_ITER_EXTENSION_ *)
(* DEGREE, SIGMA_TENSOR_CONTINUOUS (twistedsum.ml), and the test function    *)
(* statement from LOCAL_HAAR and COMPACT_OPEN_LOCAL_INTEGRAL_SET.            *)
(*                                                                           *)
(* Section 1 holds general lemmas in library form.                           *)
(* Loading: the needs lines below in this order (about 90 minutes, 24 GB).   *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

let cbd_inert_place_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/basechangeinert.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;
type_invention_error := true;;

let cbd_inert_place_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* 1. General lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

(* An endomorphism of finite order is an automorphism.                       *)

let CBDP_RING_AUTOMORPHISM_ITER = prove
 (`!(r:A ring) (f:A->A) n.
        ring_homomorphism(r,r) f /\ ~(n = 0) /\
        (!x. x IN ring_carrier r ==> ITER n f x = x)
        ==> ring_automorphism r f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  EXISTS_TAC `ITER m (f:A->A)` THEN
  ASM_SIMP_TAC[ring_isomorphisms; RING_HOMOMORPHISM_ITER] THEN
  CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ITER_ALT)];
    REWRITE_TAC[GSYM(GEN_ALL(CONJUNCT2 ITER))]] THEN
  ASM_SIMP_TAC[]);;

(* An endomorphism f of finite order of a ring k that maps the image of a    *)
(* monomorphism g : r -> k into itself restricts to an automorphism of r of  *)
(* the same finite order.                                                    *)

let CBDP_RING_AUTOMORPHISM_RESTRICT = prove
 (`!(r:A ring) (k:B ring) (g:A->B) (f:B->B) n.
        ring_monomorphism(r,k) g /\ ring_homomorphism(k,k) f /\ ~(n = 0) /\
        (!y. y IN ring_carrier k ==> ITER n f y = y) /\
        (!x. x IN ring_carrier r ==> f(g x) IN IMAGE g (ring_carrier r))
        ==> ?f'. ring_automorphism r f' /\
                 (!x. x IN ring_carrier r ==> g(f' x) = f(g x)) /\
                 (!x. x IN ring_carrier r ==> ITER n f' x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. ?x':A. x IN ring_carrier r
                 ==> x' IN ring_carrier r /\ (g:A->B) x' = f(g x)`
  MP_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE]; REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':A->A` (LABEL_TAC "sel")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `g:A->B`] RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `f:B->B`] RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(r,r) (f':A->A)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x:A. x IN ring_carrier r
            ==> ITER m f' x IN ring_carrier r /\
                (g:A->B)(ITER m f' x) = ITER m f (g x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  EXISTS_TAC `f':A->A` THEN
  MATCH_MP_TAC(TAUT `(c ==> a) /\ b /\ c ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC CBDP_RING_AUTOMORPHISM_ITER THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* The projection of a product ring over a singleton, with its inverse.      *)

let CBDP_RING_ISOMORPHISMS_PRODUCT_RING_SING = prove
 (`!(r:K->A ring) k.
        ring_isomorphisms (product_ring {k} r,r k)
                          ((\x. x k),(\y. RESTRICTION {k} (\i. y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_ISOMORPHISMS_ISOMORPHISM] THEN
  REWRITE_TAC[RING_ISOMORPHISM_PRODUCT_PROJECTION] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b /\ c ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC RING_ISOMORPHISM_INVERSE THEN
    EXISTS_TAC `\x:K->A. x k` THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_PRODUCT_PROJECTION];
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
                IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN
    X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[RESTRICTION; IN_SING]]);;

(* A Cartesian product over a singleton.                                     *)

let CBDP_CARTESIAN_PRODUCT_SING = prove
 (`!(s:K->A->bool) k.
        cartesian_product {k} s =
        IMAGE (\y. RESTRICTION {k} (\i. y)) (s k)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:K->A` THEN
  REWRITE_TAC[IN_IMAGE; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
              IN_SING; FORALL_UNWIND_THM2] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(x:K->A) k` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN
    X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y:A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_SING]]);;

(* In a discrete valuation ring an irreducible element generates the         *)
(* maximal ideal.                                                            *)

let CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL = prove
 (`!(r:A ring) p m.
        DVR r /\ ring_irreducible r p /\ maximal_ideal r m
        ==> ideal_generated r {p} = m`,
  REWRITE_TAC[DVR] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `maximal_ideal r (ideal_generated r {p:A})` MP_TAC THENL
   [ASM_MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL]; ALL_TAC] THEN
  UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN MESON_TAC[]);;

(* The irreducible elements of a discrete valuation ring are the nonzero     *)
(* elements of valuation 1.                                                  *)

let CBDP_DVR_IRREDUCIBLE_EQ_VALUATION = prove
 (`!(r:A ring) (k:B ring) (h:A->B) m x.
        DVR r /\ field_of_fractions (r,k) h /\ maximal_ideal r m /\
        x IN ring_carrier r
        ==> (ring_irreducible r x <=>
             ~(x = ring_0 r) /\ dedekind_valuation (r,k) h m (h x) = &1)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A`; `m:A->bool`]
      CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `x:A`]
      DVR_UNIFORMIZER_VALUATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    STRIP_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `q:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A`; `m:A->bool`]
    CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(h:A->B) x IN ring_carrier k /\ ~(h x = ring_0 k) /\
    h q IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `q:A`; `(h:A->B) x`; `1`]
    DVR_VALUATION_UNIT_POW) THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `x:A = ring_mul r u q` SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    ASM_MESON_TAC[RING_ASSOCIATES_IRREDUCIBLE; RING_ASSOCIATES_LMUL]]);;

(* Hecke functions of a pair (G,U), U a compact open subgroup of a           *)
(* topological group G, are locally constant with compact support: f is      *)
(* constant on the open cosets x U and vanishes off the union of finitely    *)
(* many compact cosets.                                                      *)

let HECKE_FUNCTIONS_LOCALLY_CONSTANT_COMPACT_SUPPORT = prove
 (`!(G:A group) (top:A topology) (U:A->bool) (f:A->complex).
        topological_group G top /\ U subgroup_of G /\ open_in top U /\
        compact_in top U /\
        f IN hecke_functions G U complex_ring
        ==> (!x. x IN topspace top
                 ==> ?t. open_in top t /\ x IN t /\
                         !y. y IN t ==> f y = f x) /\
            (?c. compact_in top c /\
                 !x. x IN topspace top /\ ~(x IN c) ==> f x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `left_coset G (x:A) U` THEN
    ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; IN_LEFT_COSET_SELF] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    EXISTS_TAC
     `UNIONS {left_coset G (x:A) U | x |
              x IN group_carrier G /\ ~((f:A->complex) x = Cx(&0))}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`]
        TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
      ASM_SMT_TAC[IN_LEFT_COSET_SELF]]]);;

(* ------------------------------------------------------------------------- *)
(* 2. The setting unramified_cyclic_dvr_extension: a criterion and the       *)
(* transport along an isomorphism of the upper field.                        *)
(* ------------------------------------------------------------------------- *)

(* The criterion. Two discrete valuation rings R, R' with maximal ideals m,  *)
(* m', complete, with finite residue fields of q and q^n elements, fields    *)
(* of fractions K, K', an integral homomorphism (jl,j') under which an       *)
(* irreducible element of R stays irreducible, and an endomorphism th of K'  *)
(* with n-th iterate the identity and fixed field the image of K that maps   *)
(* the integers into themselves: then th restricts to an automorphism s' of  *)
(* R' and the data form an unramified cyclic extension.                      *)

let CBDP_UNRAMIFIED_CYCLIC_DVR_EXTENSION_AUTOMORPHISM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (jl:A->C) (j':B->D) (th:C->C) (p:B) (n:num) m m'.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        maximal_ideal R m /\
        FINITE(ring_carrier(quotient_ring R m)) /\
        adically_complete R m /\
        DVR R' /\ field_of_fractions (R',K') h' /\ maximal_ideal R' m' /\
        FINITE(ring_carrier(quotient_ring R' m')) /\
        adically_complete R' m' /\
        CARD(ring_carrier(quotient_ring R' m')) =
        CARD(ring_carrier(quotient_ring R m)) EXP n /\
        ring_homomorphism(K,K') jl /\ ring_homomorphism(R,R') j' /\
        (!r. r IN ring_carrier R ==> jl(h r) = h'(j' r)) /\
        ring_irreducible R' (j' p) /\
        ring_homomorphism(K',K') th /\ ~(n = 0) /\
        (!y. y IN ring_carrier K' ==> ITER n th y = y) /\
        (!y. y IN ring_carrier K'
             ==> (th y = y <=> ?a. a IN ring_carrier K /\ y = jl a)) /\
        (!r. r IN ring_carrier R' ==> th(h' r) IN IMAGE h' (ring_carrier R'))
        ==> ?s'. unramified_cyclic_dvr_extension
                   ((R,K),h) ((R',K'),h') (jl,j') (th,s') p n`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("dvr fof irr max fin cpl dvr2 fof2 max2 fin2 cpl2 card " ^
             "homjl homj2 compat irr2 homth nz iter fix int") THEN
  SUBGOAL_THEN
   `ideal_generated R {p:B} = m /\ ideal_generated R' {(j':B->D) p} = m'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_automorphism K' (th:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDP_RING_AUTOMORPHISM_ITER THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `th:C->C`; `n:num`]
    CBDP_RING_AUTOMORPHISM_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':D->D`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "res") (LABEL_TAC "iter2")))) THEN
  EXISTS_TAC `s':D->D` THEN
  SUBGOAL_THEN `ring_homomorphism(R',R') (s':D->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier R ==> (s':D->D)((j':B->D) r) = j' r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(j':B->D) r IN ring_carrier R' /\ (h:B->A) r IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s':D->D)((j':B->D) r) IN ring_carrier R' /\
      (h':D->C)(j' r) IN ring_carrier K'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `ring_monomorphism(R',K') (h':D->C)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "res" (MP_TAC o SPEC `(j':B->D) r`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "fix" (MP_TAC o SPEC `(h':D->C)((j':B->D) r)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXISTS_TAC `(h:B->A) r` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "compat" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier R' /\ (s':D->D) x = x
        ==> x IN IMAGE (j':B->D) (ring_carrier R)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:D` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h':D->C) x IN ring_carrier K'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(th:C->C)((h':D->C) x) = h' x` ASSUME_TAC THENL
     [USE_THEN "res" (MP_TAC o SPEC `x:D`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "fix" (MP_TAC o SPEC `(h':D->C) x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `jl:A->C`; `j':B->D`; `p:B`] LATTICE_INTEGRAL_HOM_DVR_DESCENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[lattice_integral_hom]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:D` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(j':B->D) r IN ring_carrier R'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `ring_monomorphism(R',K') (h':D->C)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "compat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[unramified_cyclic_dvr_extension; lattice_integral_hom;
              lattice_integral_aut] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* Transport: the setting is invariant under an isomorphism (ev,iw) of the   *)
(* upper field K' with another field E that carries the maps j and s.        *)

let CBDP_UNRAMIFIED_CYCLIC_DVR_EXTENSION_ISOMORPHISM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (E:X ring) (ev:X->C) (iw:C->X) (jl:A->C) (j:A->X) (j':B->D)
    (th:C->C) (s:X->X) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension
          ((R,K),h) ((R',K'),h') (jl,j') (th,s') p n /\
        ring_isomorphisms (E,K') (ev,iw) /\
        ring_homomorphism(K,E) j /\
        (!a. a IN ring_carrier K ==> j a = iw(jl a)) /\
        ring_homomorphism(E,E) s /\
        (!x. x IN ring_carrier E ==> ev(s x) = th(ev x))
        ==> unramified_cyclic_dvr_extension
              ((R,K),h) ((R',E),iw o h') (j,j') (s,s') p n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE
     [unramified_cyclic_dvr_extension; lattice_integral_hom;
      lattice_integral_aut]) MP_TAC) THEN
  INTRO_TAC "isos homj jeq homs seq" THEN
  USE_THEN "isos" (STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `ring_isomorphism(K',E) (iw:C->X) /\ ring_isomorphism(E,K') (ev:X->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                  RING_ISOMORPHISMS_IMP_ISOMORPHISM_ALT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier E ==> (s:X->X) x = iw((th:C->C)((ev:X->C) x))`
  (LABEL_TAC "sform") THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:X->X) x IN ring_carrier E` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REMOVE_THEN "seq" (MP_TAC o SPEC `x:X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[unramified_cyclic_dvr_extension] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_OF_FRACTIONS_ISOMORPHISM_RIGHT THEN
    EXISTS_TAC `K':C ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[lattice_integral_hom; o_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:B->A) r IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[lattice_integral_aut; o_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_automorphism] THEN
      MATCH_MP_TAC RING_ISOMORPHISM_EQ THEN
      EXISTS_TAC `(iw:C->X) o (th:C->C) o (ev:X->C)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN
        EXISTS_TAC `K':C ring` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN
        EXISTS_TAC `K':C ring` THEN
        ASM_REWRITE_TAC[GSYM ring_automorphism];
        ASM_SIMP_TAC[o_THM]];
      X_GEN_TAC `r:D` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h':D->C) r IN ring_carrier K'` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `(iw:C->X)((h':D->C) r) IN ring_carrier E` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* 3. The completions at a place v with one prime w above it.                *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses of the theorems of the tree about the pair of completions  *)
(* (from NUMBER_FIELD_ADIC_COMPLETION_DATA).                                 *)

let CBDP_INERT_PLACE_DATA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w}
        ==> prime_ideal (ring_of_integers l) w /\ ~(w = {ring_0 l}) /\
            IMAGE h v SUBSET w /\ ~(v = {ring_0 k}) /\
            dedekind_domain(ring_of_integers k) /\
            dedekind_domain(ring_of_integers l) /\
            ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
            ~(w = {ring_0(ring_of_integers l)}) /\
            {x | x IN ring_carrier(ring_of_integers k) /\ h x IN w} = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (w:B->bool) /\ IMAGE (h:A->B) v SUBSET w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l) (h:A->B) v`
    MP_TAC THENL
     [ASM_REWRITE_TAC[IN_SING]; SIMP_TAC[prime_fibre; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(w = {ring_0(ring_of_integers(l:B ring))})` THEN
  REWRITE_TAC[RING_OF_INTEGERS]);;

(* The two completion rings: discrete valuation rings, complete, with        *)
(* finite residue fields; their fields of fractions and the maps between     *)
(* them.                                                                     *)

let CBDP_INERT_PLACE_COMPLETIONS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w}
        ==> (DVR(adic_completion_ring (ring_of_integers k) v) /\
             maximal_ideal (adic_completion_ring (ring_of_integers k) v)
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v)) /\
             adically_complete (adic_completion_ring (ring_of_integers k) v)
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v)) /\
             FINITE(ring_carrier(quotient_ring
              (adic_completion_ring (ring_of_integers k) v)
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                       v))))) /\
            (DVR(adic_completion_ring (ring_of_integers l) w) /\
             maximal_ideal (adic_completion_ring (ring_of_integers l) w)
              (ideal_generated (adic_completion_ring (ring_of_integers l) w)
                (IMAGE (adic_completion_ring_map (ring_of_integers l) w) w)) /\
             adically_complete (adic_completion_ring (ring_of_integers l) w)
              (ideal_generated (adic_completion_ring (ring_of_integers l) w)
                (IMAGE (adic_completion_ring_map (ring_of_integers l) w) w)) /\
             FINITE(ring_carrier(quotient_ring
              (adic_completion_ring (ring_of_integers l) w)
              (ideal_generated (adic_completion_ring (ring_of_integers l) w)
                (IMAGE (adic_completion_ring_map (ring_of_integers l) w)
                       w))))) /\
            field_of_fractions
             (adic_completion_ring (ring_of_integers k) v,
              fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) v) a}) /\
            field_of_fractions
             (adic_completion_ring (ring_of_integers l) w,
              fraction_ring(adic_completion_ring (ring_of_integers l) w))
             (ring_fractionate (adic_completion_ring (ring_of_integers l) w)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) w) a}) /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) v),
              fraction_ring(adic_completion_ring (ring_of_integers l) w))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h v w) /\
            ring_monomorphism
             (adic_completion_ring (ring_of_integers k) v,
              adic_completion_ring (ring_of_integers l) w)
             (adic_completion_ring_hom (ring_of_integers l) w h) /\
            (!x. x IN ring_carrier
                       (adic_completion_ring (ring_of_integers k) v)
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h v w
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) v)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) v) a}
                        x) =
                     ring_fractionate
                      (adic_completion_ring (ring_of_integers l) w)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers l) w) a}
                      (adic_completion_ring_hom (ring_of_integers l) w h x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(ring_of_integers (k:A ring))`;
    `(ring_of_integers (l:B ring))`;
    `h:A->B`;
    `w:B->bool`;
    `v:A->bool`]
   DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`(ring_of_integers (k:A ring))`;
    `(ring_of_integers (l:B ring))`;
    `h:A->B`;
    `w:B->bool`;
    `v:A->bool`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)))`;
    `(adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l:B ring)) (h:A->B) (v:A->bool) (w:B->bool))`]
      DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[adic_completion_field_hom]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The residue field of the upper ring has q^f elements.                     *)

let CBDP_INERT_PLACE_RESIDUE_CARD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w}
        ==> CARD(ring_carrier(quotient_ring
              (adic_completion_ring (ring_of_integers l) w)
              (ideal_generated (adic_completion_ring (ring_of_integers l) w)
                (IMAGE (adic_completion_ring_map (ring_of_integers l) w)
                       w)))) =
            CARD(ring_carrier(quotient_ring
              (adic_completion_ring (ring_of_integers k) v)
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                       v)))) EXP
            residue_degree (ring_of_integers k,ring_of_integers l) h w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_COMPLETIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`;
                 `v:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`;
                 `w:B->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (adic_completion_ring (ring_of_integers (l:B ring))
     (w:B->bool)) (ideal_generated (adic_completion_ring (ring_of_integers (l:B
     ring)) (w:B->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers l)
     w) w))`;
    `quotient_ring (ring_of_integers (l:B ring)) (w:B->bool)`]
   ISOMORPHIC_RING_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)) (ideal_generated (adic_completion_ring (ring_of_integers (k:A
     ring)) (v:A->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers k)
     v) v))`;
    `quotient_ring (ring_of_integers (k:A ring)) (v:A->bool)`]
   ISOMORPHIC_RING_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ideal_norm] THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`;
                 `(ring_of_integers (l:B ring))`;
                 `h:A->B`;
                 `w:B->bool`]
    IDEAL_NORM_RESIDUE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL
     [`quotient_ring (adic_completion_ring (ring_of_integers (l:B ring))
       (w:B->bool)) (ideal_generated (adic_completion_ring (ring_of_integers
       (l:B ring)) (w:B->bool)) (IMAGE (adic_completion_ring_map
       (ring_of_integers l) w) w))`;
      `quotient_ring (ring_of_integers (l:B ring)) (w:B->bool)`]
     ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* With ramification index 1 an irreducible element of the lower ring stays  *)
(* irreducible in the upper ring (DEDEKIND_ADIC_COMPLETION_FIELD_HOM_        *)
(* VALUATION: its valuation is again 1).                                     *)

let CBDP_INERT_PLACE_UNIFORMIZER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) pp.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w} /\
        ramification_index (ring_of_integers k,ring_of_integers l) h w = 1 /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) v) pp
        ==> ring_irreducible (adic_completion_ring (ring_of_integers l) w)
             (adic_completion_ring_hom (ring_of_integers l) w h pp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_COMPLETIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN `~(pp = ring_0 (adic_completion_ring (ring_of_integers (k:A
    ring)) (v:A->bool)))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
    (v:A->bool))`;
                 `pp:num->A->bool`;
                 `(ideal_generated (adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool)) (IMAGE (adic_completion_ring_map
                   (ring_of_integers k) v) v))`]
    CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
    (v:A->bool))`;
                 `(fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool)))`;
                 `(ring_fractionate (adic_completion_ring (ring_of_integers
                   (k:A ring)) (v:A->bool)) {a | ring_regular
                   (adic_completion_ring (ring_of_integers k) v) a})`;
                 `pp:num->A->bool`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism ((adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)),(fraction_ring(adic_completion_ring (ring_of_integers (k:A
     ring)) (v:A->bool)))) (ring_fractionate (adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
     (adic_completion_ring (ring_of_integers k) v) a}) /\
    ring_homomorphism ((adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)),(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (v:A->bool)))) (ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) /\
    ring_homomorphism ((adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)),(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool))) (adic_completion_ring_hom (ring_of_integers (l:B ring))
      (w:B->bool) (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers k)
     v) a}) pp IN ring_carrier (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool))) /\
    (adic_completion_ring_hom (ring_of_integers (l:B ring)) (w:B->bool)
      (h:A->B)) pp IN ring_carrier (adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers k)
     v) a}) pp = ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
     (k:A ring)) (v:A->bool)))) /\
    ~((adic_completion_ring_hom (ring_of_integers (l:B ring)) (w:B->bool)
      (h:A->B)) pp = ring_0 (adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool))`;
                   `(fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))`;
                   `(ring_fractionate (adic_completion_ring (ring_of_integers
                     (k:A ring)) (v:A->bool)) {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) v) a})`;
                   `pp:num->A->bool`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))`;
                   `(adic_completion_ring (ring_of_integers (l:B ring))
                     (w:B->bool))`;
                   `(adic_completion_ring_hom (ring_of_integers (l:B ring))
                     (w:B->bool) (h:A->B))`;
                   `pp:num->A->bool`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(ring_of_integers (k:A ring))`;
    `(ring_of_integers (l:B ring))`;
    `h:A->B`;
    `w:B->bool`;
    `v:A->bool`;
    `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers k)
      v) a}) pp`]
   DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (l:B ring))
    (w:B->bool))`;
                 `(fraction_ring(adic_completion_ring (ring_of_integers (l:B
                   ring)) (w:B->bool)))`;
                 `(ring_fractionate (adic_completion_ring (ring_of_integers
                   (l:B ring)) (w:B->bool)) {a | ring_regular
                   (adic_completion_ring (ring_of_integers l) w) a})`;
                 `(ideal_generated (adic_completion_ring (ring_of_integers (l:B
                   ring)) (w:B->bool)) (IMAGE (adic_completion_ring_map
                   (ring_of_integers l) w) w))`;
                 `(adic_completion_ring_hom (ring_of_integers (l:B ring))
                   (w:B->bool) (h:A->B)) pp`]
    CBDP_DVR_IRREDUCIBLE_EQ_VALUATION) THEN
  ASM_REWRITE_TAC[]);;

(* The fibre ring over a singleton fibre {w}: evaluation at w is an          *)
(* isomorphism onto L_w with inverse y |-> (w |-> y); the diagonal map and   *)
(* the semilocal integers and integral units in these terms.                 *)

let CBDP_INERT_PLACE_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool).
        prime_fibre (k,l) h v = {w}
        ==> ring_isomorphisms
             (completion_fibre (k,l) h v,
              fraction_ring(adic_completion_ring (ring_of_integers l) w))
             ((\x. x w),(\y. RESTRICTION {w} (\P. y))) /\
            (!a. completion_fibre_hom (k,l) h v a =
                 RESTRICTION {w}
                  (\P. adic_completion_field_hom
                        (ring_of_integers k,ring_of_integers l) h v w a)) /\
            IMAGE
             ((\y. RESTRICTION {w} (\P. y)) o
              ring_fractionate (adic_completion_ring (ring_of_integers l) w)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) w) a})
             (ring_carrier(adic_completion_ring (ring_of_integers l) w)) =
            semilocal_integers (k,l) h v /\
            IMAGE
             (ring_matrix_map
               ((\y. RESTRICTION {w} (\P. y)) o
                ring_fractionate (adic_completion_ring (ring_of_integers l) w)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) w) a}))
             (group_carrier(general_linear_group
               (adic_completion_ring (ring_of_integers l) w))) =
            semilocal_integral_set (k,l) h v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c /\ (a /\ c ==> d) ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\P:B->bool. fraction_ring(adic_completion_ring
                     (ring_of_integers(l:B ring)) P)`;
      `w:B->bool`] CBDP_RING_ISOMORPHISMS_PRODUCT_RING_SING) THEN
    REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[completion_fibre_hom] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[prime_fibre] th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_SING; FORALL_UNWIND_THM2];
    REWRITE_TAC[CONJUNCT1(SPEC_ALL SEMILOCAL_INTEGERS_EQ_IMAGE)] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CBDP_CARTESIAN_PRODUCT_SING; IMAGE_o];
    REWRITE_TAC[semilocal_integral_set] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN `ring_monomorphism ((adic_completion_ring (ring_of_integers
      (l:B ring)) (w:B->bool)),(completion_fibre ((k:A ring),(l:B ring))
      (h:A->B) (v:A->bool))) ((\y:(num->B->bool)#(num->B->bool)->bool.
      RESTRICTION {(w:B->bool)} (\P:B->bool. y)) o (ring_fractionate
      (adic_completion_ring (ring_of_integers (l:B ring)) w) {a | ring_regular
      (adic_completion_ring (ring_of_integers l) w) a}))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(fraction_ring(adic_completion_ring (ring_of_integers (l:B
        ring)) (w:B->bool)))` THEN
      REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE] THEN
      MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
      MATCH_MP_TAC RING_ISOMORPHISMS_IMP_ISOMORPHISM_ALT THEN
      EXISTS_TAC `(\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x
        (w:B->bool))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_UNITS_SET_IMAGE_EQ) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; CARRIER_SUBRING_OF]]);;

(* The automorphism of L_w induced by sg at an inert unramified place        *)
(* (EXISTS_EXTENSION_ALGEQUIV_ADICCOMPLETION_OF_ISFIELD_TENSOR in the terms  *)
(* of this file).                                                            *)

let CBDP_INERT_PLACE_AUTOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        ~(sg = group_id(galois_group(k,l) h)) /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w} /\
        ramification_index (ring_of_integers k,ring_of_integers l) h w = 1
        ==> ?th. ring_homomorphism
                  (fraction_ring(adic_completion_ring (ring_of_integers l) w),
                   fraction_ring(adic_completion_ring (ring_of_integers l) w))
                  th /\
                 (!x. x IN ring_carrier(completion_fibre (k,l) h v)
                      ==> sigma_tensor (k,l) h v sg x w = th(x w)) /\
                 (!y. y IN ring_carrier
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers l) w))
                      ==> ITER (extension_degree(k,l) h) th y = y) /\
                 (!y. y IN ring_carrier
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers l) w))
                      ==> (th y = y <=>
                           ?a. a IN ring_carrier
                                     (fraction_ring
                                       (adic_completion_ring
                                         (ring_of_integers k) v)) /\
                               y = adic_completion_field_hom
                                    (ring_of_integers k,ring_of_integers l)
                                    h v w a)) /\
                 residue_degree (ring_of_integers k,ring_of_integers l) h w =
                 extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `l:B ring`;
    `h:A->B`;
    `v:A->bool`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))`;
    `sg:B->B`]
   EXISTS_EXTENSION_ALGEQUIV_ADICCOMPLETION_OF_ISFIELD_TENSOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC COMPLETION_FIBRE_FIELD_SINGLETON THEN
    EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':B->bool`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SET_RULE `{a:X} = {b} <=> b = a`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(fraction_ring(adic_completion_ring
    (ring_of_integers (l:B ring)) (w:B->bool)))`;
                                `(adic_completion_field_hom (ring_of_integers
                              (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
                              (v:A->bool) (w:B->bool))`]) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:(((num->B->bool)#(num->B->bool)->bool) ->
    ((num->B->bool)#(num->B->bool)->bool))` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `th:(((num->B->bool)#(num->B->bool)->bool) ->
    ((num->B->bool)#(num->B->bool)->bool))` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ring_endomorphism] THEN
  MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN ASM_REWRITE_TAC[]);;

(* That automorphism maps the integers of L_w into themselves, since         *)
(* sigma_tensor preserves the semilocal integers.                            *)

let CBDP_INERT_PLACE_AUTOMORPHISM_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool) th.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        sg IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w} /\
        (!x. x IN ring_carrier(completion_fibre (k,l) h v)
             ==> sigma_tensor (k,l) h v sg x w = th(x w))
        ==> !r. r IN ring_carrier(adic_completion_ring (ring_of_integers l) w)
                ==> th(ring_fractionate
                        (adic_completion_ring (ring_of_integers l) w)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers l) w) a}
                        r) IN
                    IMAGE
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) w)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) w) a})
                     (ring_carrier
                       (adic_completion_ring (ring_of_integers l) w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `r:num->B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_FIBRE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "img" o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `RESTRICTION {(w:B->bool)} (\P:B->bool. (ring_fractionate
     (adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool)) {a |
     ring_regular (adic_completion_ring (ring_of_integers l) w) a}) r) IN
     ring_carrier (completion_fibre ((k:A ring),(l:B ring)) (h:A->B)
     (v:A->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_SING;
                    FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
      `(adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`;
    `RESTRICTION {(w:B->bool)} (\P:B->bool. (ring_fractionate
      (adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers l) w) a}) r)`]
   SIGMA_TENSOR_SEMILOCAL_INTEGERS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "img" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE; o_THM] THEN EXISTS_TAC `r:num->B->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "img" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_IMAGE; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':num->B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r':num->B->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION {(w:B->bool)} (\P:B->bool. (ring_fractionate
     (adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool)) {a |
     ring_regular (adic_completion_ring (ring_of_integers l) w) a}) r)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_SING] THEN MESON_TAC[]);;

(* The inert place as an unramified cyclic extension of complete discrete    *)
(* valuation rings.                                                          *)

let INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool) pp.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        ~(sg = group_id(galois_group(k,l) h)) /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w} /\
        ramification_index (ring_of_integers k,ring_of_integers l) h w = 1 /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) v) pp
        ==> ?h' j' s'.
              unramified_cyclic_dvr_extension
               ((adic_completion_ring (ring_of_integers k) v,
                 fraction_ring(adic_completion_ring (ring_of_integers k) v)),
                ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) a})
               ((adic_completion_ring (ring_of_integers l) w,
                 completion_fibre (k,l) h v),h')
               (completion_fibre_hom (k,l) h v,j')
               (sigma_tensor (k,l) h v sg,s') pp
               (extension_degree(k,l) h) /\
              IMAGE (ring_matrix_map h')
                    (group_carrier(general_linear_group
                      (adic_completion_ring (ring_of_integers l) w))) =
              semilocal_integral_set (k,l) h v /\
              ideal_generated (adic_completion_ring (ring_of_integers k) v)
               {pp} =
              ideal_generated (adic_completion_ring (ring_of_integers k) v)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_COMPLETIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`]
   CBDP_INERT_PLACE_AUTOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:(((num->B->bool)#(num->B->bool)->bool) ->
    ((num->B->bool)#(num->B->bool)->bool))` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`;
    `th:(((num->B->bool)#(num->B->bool)->bool) ->
      ((num->B->bool)#(num->B->bool)->bool))`]
      CBDP_INERT_PLACE_AUTOMORPHISM_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_RESIDUE_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`;
    `pp:num->A->bool`] CBDP_INERT_PLACE_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDP_INERT_PLACE_FIBRE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
   SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism ((fraction_ring(adic_completion_ring (ring_of_integers
     (k:A ring)) (v:A->bool))),(fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (w:B->bool)))) (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
     (v:A->bool) (w:B->bool)) /\
    ring_homomorphism ((adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)),(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool))) (adic_completion_ring_hom (ring_of_integers (l:B ring))
      (w:B->bool) (h:A->B)) /\
    ~((extension_degree((k:A ring),(l:B ring)) (h:A->B)) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))`;
    `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers k)
      v) a})`;
    `(adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool))`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)))`;
    `(ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers l)
      w) a})`;
    `(adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l:B ring)) (h:A->B) (v:A->bool) (w:B->bool))`;
    `(adic_completion_ring_hom (ring_of_integers (l:B ring)) (w:B->bool)
      (h:A->B))`;
    `th:(((num->B->bool)#(num->B->bool)->bool) ->
      ((num->B->bool)#(num->B->bool)->bool))`;
    `pp:num->A->bool`;
    `(extension_degree((k:A ring),(l:B ring)) (h:A->B))`;
    `(ideal_generated (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
      v))`;
    `(ideal_generated (adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers l) w)
      w))`]
   CBDP_UNRAMIFIED_CYCLIC_DVR_EXTENSION_AUTOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `s':(num->B->bool)->(num->B->bool)`) THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))`;
    `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers k)
      v) a})`;
    `(adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool))`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)))`;
    `(ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers l)
      w) a})`;
    `(completion_fibre ((k:A ring),(l:B ring)) (h:A->B) (v:A->bool))`;
    `(\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x (w:B->bool))`;
    `(\y:(num->B->bool)#(num->B->bool)->bool. RESTRICTION {(w:B->bool)}
      (\P:B->bool. y))`;
    `(adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l:B ring)) (h:A->B) (v:A->bool) (w:B->bool))`;
    `(completion_fibre_hom ((k:A ring),(l:B ring)) (h:A->B) (v:A->bool))`;
    `(adic_completion_ring_hom (ring_of_integers (l:B ring)) (w:B->bool)
      (h:A->B))`;
    `th:(((num->B->bool)#(num->B->bool)->bool) ->
      ((num->B->bool)#(num->B->bool)->bool))`;
    `(sigma_tensor ((k:A ring),(l:B ring)) (h:A->B) (v:A->bool) (sg:B->B))`;
    `s':(num->B->bool)->(num->B->bool)`;
    `pp:num->A->bool`;
    `(extension_degree((k:A ring),(l:B ring)) (h:A->B))`]
   CBDP_UNRAMIFIED_CYCLIC_DVR_EXTENSION_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`((\y:(num->B->bool)#(num->B->bool)->bool. RESTRICTION {(w:B->bool)}
     (\P:B->bool. y)) o (ring_fractionate (adic_completion_ring
     (ring_of_integers (l:B ring)) w) {a | ring_regular (adic_completion_ring
     (ring_of_integers l) w) a}))`;
    `(adic_completion_ring_hom (ring_of_integers (l:B ring)) (w:B->bool)
      (h:A->B))`;
    `s':(num->B->bool)->(num->B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 4. The group GL2 of the fibre ring: topological facts, and Hecke          *)
(* functions as test functions.                                              *)
(* ------------------------------------------------------------------------- *)

(* The facts about GL2 of the fibre ring that the abstract statements and    *)
(* the uniqueness of twisted orbital integrals take as hypotheses.           *)

let INERT_PLACE_SEMILOCAL_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        sg IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)})
        ==> haar_measure
             (general_linear_group (completion_fibre (k,l) h v))
             (general_linear_topology (completion_fibre (k,l) h v)
               (product_topology (prime_fibre (k,l) h v)
                 (\P. adic_completion_field_topology (ring_of_integers l) P))
              :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology)
             (semilocal_haar (k,l) h v) /\
            measure_value (semilocal_haar (k,l) h v)
             (semilocal_integral_set (k,l) h v) = &1 /\
            semilocal_integral_set (k,l) h v subgroup_of
            general_linear_group (completion_fibre (k,l) h v) /\
            open_in
             (general_linear_topology (completion_fibre (k,l) h v)
               (product_topology (prime_fibre (k,l) h v)
                 (\P. adic_completion_field_topology (ring_of_integers l) P))
              :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology)
             (semilocal_integral_set (k,l) h v) /\
            compact_in
             (general_linear_topology (completion_fibre (k,l) h v)
               (product_topology (prime_fibre (k,l) h v)
                 (\P. adic_completion_field_topology (ring_of_integers l) P))
              :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology)
             (semilocal_integral_set (k,l) h v) /\
            second_countable
             (general_linear_topology (completion_fibre (k,l) h v)
               (product_topology (prime_fibre (k,l) h v)
                 (\P. adic_completion_field_topology (ring_of_integers l) P))
            :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology) /\
            group_homomorphism
             (general_linear_group (completion_fibre (k,l) h v)
              :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group,
              general_linear_group (completion_fibre (k,l) h v)
              :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
             (ring_matrix_map (sigma_tensor (k,l) h v sg)) /\
            continuous_map
             (general_linear_topology (completion_fibre (k,l) h v)
               (product_topology (prime_fibre (k,l) h v)
                 (\P. adic_completion_field_topology (ring_of_integers l) P))
              :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology,
              general_linear_topology (completion_fibre (k,l) h v)
               (product_topology (prime_fibre (k,l) h v)
                 (\P. adic_completion_field_topology (ring_of_integers l) P))
              :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology)
             (ring_matrix_map (sigma_tensor (k,l) h v sg)) /\
            (!x. x IN group_carrier
                  (general_linear_group (completion_fibre (k,l) h v)
                   :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                    group)
                 ==> ITER (extension_degree(k,l) h)
                      (ring_matrix_map (sigma_tensor (k,l) h v sg)) x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_HAAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`]
    SIGMA_GL_SEMILOCAL_INTEGRAL_SET) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_TOPOLOGY) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SECOND_COUNTABLE_SEMILOCAL_TOPOLOGY) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`]
    SIGMA_TENSOR_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN `second_countable (general_linear_topology (completion_fibre
    ((k:A ring),(l:B ring)) (h:A->B) (v:A->bool)) (product_topology
    (prime_fibre (k,l) h v) (\P. adic_completion_field_topology
    (ring_of_integers l) P))
    :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism ((general_linear_group (completion_fibre ((k:A ring),
     (l:B ring)) (h:A->B) (v:A->bool))
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group),
     (general_linear_group (completion_fibre ((k:A ring),(l:B ring)) (h:A->B)
     (v:A->bool))
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group))
     (ring_matrix_map (sigma_tensor ((k:A ring),(l:B ring)) (h:A->B)
     (v:A->bool) (sg:B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map ((general_linear_topology (completion_fibre ((k:A ring),(l:B
     ring)) (h:A->B) (v:A->bool)) (product_topology (prime_fibre (k,l) h v)
     (\P. adic_completion_field_topology (ring_of_integers l) P))
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology),
     (general_linear_topology (completion_fibre ((k:A ring),(l:B ring))
     (h:A->B) (v:A->bool)) (product_topology (prime_fibre (k,l) h v) (\P.
     adic_completion_field_topology (ring_of_integers l) P))
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology))
     (ring_matrix_map (sigma_tensor ((k:A ring),(l:B ring)) (h:A->B)
     (v:A->bool) (sg:B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`;
    `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
      SIGMA_GL_ITER_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_gl (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B) =
    ring_matrix_map (sigma_tensor ((k:A ring),(l:B ring)) (h:A->B) (v:A->bool)
      (sg:B->B))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; sigma_gl]; REWRITE_TAC[]]);;

the_interface := cbd_inert_place_saved_interface;;
type_invention_error := cbd_inert_place_saved_tie;;
