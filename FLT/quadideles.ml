(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the ideles   *)
(* of a quadratic extension m / k of number fields.                          *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), s an element of the Galois group that is not the         *)
(* identity on m. Notation of this header: A = adele_ring k, A_m =           *)
(* adele_ring m, J(k) and J(m) the ideles, j = adele_transport (k,m) I       *)
(* from A to A_m, sg = adele_transport (m,m) s, Nm = idelic_norm (k,m) I,    *)
(* N = algebra_norm (k,m) I, q(y) = idele_conj_ratio m s y = y / sg(y),      *)
(* |y| the idele norm, U_k (U_m) the unit ideles of k (of m) with infinite   *)
(* part 1.                                                                   *)
(*                                                                           *)
(* a. NUMBER_FIELD_QUADRATIC_GALOIS: m / k is Galois, there is such an s,    *)
(*    every element of the group is the identity or s on m, s o s = id.      *)
(* b. ADELE_CONJ_INVOLUTION (sg o sg = id), ADELE_CONJ_BASECHANGE (sg o j    *)
(*    = j), IDELIC_NORM_QUADRATIC (j(Nm y) = y * sg y), IDELIC_NORM_CONJ     *)
(*    (Nm o sg = Nm), IDELIC_NORM_BASECHANGE_QUADRATIC (Nm(j z) = z * z),    *)
(*    IDELE_NORM_BASECHANGE_QUADRATIC (|j z| = |z|^2), IDELE_NORM_CONJ.      *)
(* c. IDELE_CONJ_RATIO_NORM_ONE (q y is an idele of norm 1), _MUL, _         *)
(*    CONTINUOUS (for the idele topology), _BASECHANGE (q(j z) = 1), _       *)
(*    PRINCIPAL (q of a principal idele is principal, of an element of       *)
(*    norm 1).                                                               *)
(* d. IDELIC_NORM_ONE_CONJ_RATIO (weak Hilbert 90: an idele of norm 1 is     *)
(*    q(y) times the principal idele of an element of norm 1), IDELE_        *)
(*    QUADRATIC_COMPACT_COVER (every idele of m is (principal) * j(z) * w,   *)
(*    w in a fixed compact set), IDELIC_NORM_ONE_COMPACT_COVER (the ideles   *)
(*    of norm 1 are (elements of m of norm 1) times a compact set).          *)
(* e. NUMBER_FIELD_HASSE_NORM_QUADRATIC (an element of k^x that is the       *)
(*    idelic norm of an idele of m is the norm of an element of m^x).        *)
(* f. IDELIC_NORM_INFINITE_IDELE (k without real embedding: an idele with    *)
(*    finite part 1 is a norm), IDELIC_NORM_OPEN_MAP, IDELIC_NORM_UNIT_      *)
(*    IDELES (an element of U_k that is a norm is the norm of an element     *)
(*    of U_m).                                                               *)
(* g. THETA_UNIT_TRANSVERSAL_EXISTS_GEN (if m / k is unramified outside the  *)
(*    finite set s0, there is a theta_unit_transversal (k,m) s0: a finite    *)
(*    set of elements of U_k with component 1 outside s0 that represents     *)
(*    U_k modulo Nm(U_m)).                                                   *)
(*                                                                           *)
(* The first section has the general lemmas (two types, a homomorphism h, no *)
(* theta notion; the first three are corollaries of library theorems):       *)
(*  - fields: an extension of number fields of degree 2 is finite,           *)
(*    separable and Galois with a group of order 2                           *)
(*    (NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS; Library/fieldtheory.ml,      *)
(*    Library/galois.ml and ANT/nf_decomposition.ml have the theorems on     *)
(*    extensions of degree 2: normal, Galois if separable, the group         *)
(*    {I,s}); GALOIS_GROUP_EQ_I;                                             *)
(*  - groups and rings: GROUP_COSETS_TRANSVERSAL (a subgroup of finite       *)
(*    index has a transversal inside any set that meets every coset),        *)
(*    RING_MUL_INV_MUL_CANCEL;                                               *)
(*  - ideles: IDELE_GALOIS_ACTION and IDELE_BASECHANGE (units, inverses,     *)
(*    continuity for the idele topology, from IDELE_BASECHANGE_CLOSED_       *)
(*    EMBEDDING), IDELIC_NORM_UNIT_CLAUSES, IDELIC_NORM_GALOIS_CONJUGATE     *)
(*    (Nm(f y) = Nm y, from IDELE_GALOIS_NORM and GROUP_MODULE_NORM),        *)
(*    IDELIC_NORM_PRINCIPAL_CYCLIC and NUMBER_FIELD_HASSE_NORM_CYCLIC        *)
(*    (Hasse's norm theorem for a cyclic extension, from IDELIC_NORM_        *)
(*    KERNEL_CYCLIC), IDELIC_NORM_OPEN_MAP_GALOIS (from IDELIC_NORM_OPEN_    *)
(*    NEIGHBOURHOOD by translation), IDELIC_NORM_FINITE_PART_ONE (from       *)
(*    IDELIC_NORM_LOCAL_NORMS);                                              *)
(*  - unit ideles: UNIT_IDELES_INFINITE_PART_ONE (U_k by components), its    *)
(*    _SUBGROUP, COMPACT_IN_ and _SPLIT forms; FINITE_IDELIC_NORM_LOCAL_     *)
(*    UNIT_NORMS and IDELIC_NORM_LOCAL_UNIT_NORMS (an element of U_k that    *)
(*    is at every prime the local norm of a unit at one prime above it is    *)
(*    the norm of an element of U_l; the construction of FINITE_IDELIC_      *)
(*    NORM_HIGHER_UNITS_BOX), ADIC_COMPLETION_FIELD_HOM_HIGHER_UNITS_0,      *)
(*    NUMBER_FIELD_QUADRATIC_LOCAL_UNIT_NORM (degree 2: either a prime       *)
(*    above p has e f = 1, or there is one prime above p, by NUMBER_         *)
(*    FIELD_FUNDAMENTAL_IDENTITY), IDELIC_NORM_UNRAMIFIED_UNIT_IDELES (from  *)
(*    ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS, with NUMBER_FIELD_UNRAMIFIED_   *)
(*    INERTIA_GROUP for ramification index 1 <=> trivial inertia group).     *)
(* Route of g: U_k is a compact group, its elements that are norms form      *)
(* an open subgroup (IDELIC_NORM_IMAGE_OPEN) equal to U_k meet Nm(U_m) (f),  *)
(* so the index is finite (COMPACT_TOPOLOGICAL_GROUP_FINITE_INDEX); every    *)
(* element of U_k is t * d with t = 1 outside s0, d = 1 on s0, and d is in   *)
(* Nm(U_m); then GROUP_COSETS_TRANSVERSAL.                                   *)
(*                                                                           *)
(* Ingredients of the tree: Library/galois.ml, fieldtheory.ml,               *)
(* grouptheory.ml; Multivariate/profinite_groups.ml; FLT/ideles.ml,          *)
(* unit_ideles.ml, adele_galois.ml, adele_basechange.ml, first_              *)
(* inequality.ml, sidele_cohomology.ml (GROUP_MODULE_IDELES), second_        *)
(* inequality.ml, localfield_ext.ml, cft_descent.ml (all below cft_          *)
(* descent.ml), idelenormone.ml; the definitions idele_conj_ratio and        *)
(* theta_unit_transversal are in FLT/thetadatum.ml. Loading: the             *)
(* three needs lines below in this order; the file sets its numeral          *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 44 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let quadideles_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cft_descent.ml";;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/idelenormone.ml";;
needs "Library/galois_lemmas.ml";;
type_invention_error := quadideles_saved_tie;;

let quadideles_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas 1: extensions of number fields of degree 2 and the         *)
(* identity of a Galois group (corollaries of theorems of Library/galois.ml  *)
(* and ANT/nf_decomposition.ml).                                             *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS = prove
 (`!(k:A ring) (l:B ring) h.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        extension_degree (k,l) h = 2
        ==> finite_extension (k,l) h /\ separable_extension (k,l) h /\
            galois_extension (k,l) h /\
            group_carrier(galois_group (k,l) h) HAS_SIZE 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NUMBER_FIELD_QUADRATIC_IMP_GALOIS_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; galois_extension]);;

let GALOIS_GROUP_EQ_I = prove
 (`!(h:A->B) k l s.
        s IN group_carrier(galois_group (k,l) h)
        ==> ((!x. x IN ring_carrier l ==> s x = x) <=> s = I)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `s:B->B`; `I:B->B`; `k:A ring`; `l:B ring`]
    GALOIS_GROUP_EQ) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_I; I_THM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas 2: a transversal of a subgroup of finite index             *)
(* inside a set that meets every coset (a corollary of the theorem on        *)
(* representatives of right cosets of Library/grouptheory.ml); a             *)
(* cancellation rule for units (Library/ringtheory.ml).                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_COSETS_TRANSVERSAL = prove
 (`!G (h:A->bool) P.
        h subgroup_of G /\ FINITE(group_cosets G h) /\
        (!x. x IN group_carrier G
             ==> ?t. t IN group_carrier G /\ P t /\
                     group_mul G t (group_inv G x) IN h)
        ==> ?r. FINITE r /\ r SUBSET group_carrier G /\
                (!t. t IN r ==> P t) /\
                (!x. x IN group_carrier G
                     ==> ?!t. t IN r /\ group_mul G t (group_inv G x) IN h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t x:A. t IN group_carrier G /\ x IN group_carrier G
            ==> (group_mul G t (group_inv G x) IN h <=>
                 x IN right_coset G h t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RIGHT_COSET; IN_RIGHT_COSET_EQ; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `h:A->bool`; `{t:A | t IN group_carrier G /\ P t}`]
   RIGHT_COSET_REPRESENTATIVES_EXIST_GEN) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `r:A->bool`]
    RIGHT_COSET_REPRESENTATIVES_CARD) THEN
  ASM_SIMP_TAC[SUBSET] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_MESON_TAC[]);;

let RING_MUL_INV_MUL_CANCEL = prove
 (`!r t n:A. ring_unit r t /\ ring_unit r n
             ==> ring_mul r t (ring_inv r (ring_mul r t n)) = ring_inv r n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_UNIT_IN_CARRIER; RING_MUL_ASSOC; RING_INV;
               RING_MUL_RINV; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas 3: the Galois action and the base change on the            *)
(* ideles (FLT/first_inequality.ml), the idelic norm on the                  *)
(* ideles (FLT/adele_basechange.ml), its invariance under the                *)
(* Galois group (first_inequality.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let ADELE_GALOIS_RING_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) h f.
        number_field l /\ f IN group_carrier(galois_group (k,l) h)
        ==> ring_homomorphism (adele_ring l,adele_ring l)
                              (adele_transport (l,l) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ring_automorphism] THEN
  MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let IDELE_GALOIS_ACTION = prove
 (`!(k:A ring) (l:B ring) h f.
        number_field l /\ f IN group_carrier(galois_group (k,l) h)
        ==> (!y. ring_unit (adele_ring l) y
                 ==> ring_unit (adele_ring l) (adele_transport (l,l) f y)) /\
            (!y. ring_unit (adele_ring l) y
                 ==> adele_transport (l,l) f (ring_inv (adele_ring l) y) =
                     ring_inv (adele_ring l) (adele_transport (l,l) f y)) /\
            continuous_map (idele_topology l,idele_topology l)
                           (adele_transport (l,l) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`]
    ADELE_GALOIS_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_INV THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`]
      IDELE_BASECHANGE_CLOSED_EMBEDDING) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; SIMP_TAC[]]]);;

let IDELE_BASECHANGE = prove
 (`!(k:A ring) (l:B ring) h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> (!z. ring_unit (adele_ring k) z
                 ==> ring_unit (adele_ring l) (adele_transport (k,l) h z)) /\
            (!z. ring_unit (adele_ring k) z
                 ==> adele_transport (k,l) h (ring_inv (adele_ring k) z) =
                     ring_inv (adele_ring l) (adele_transport (k,l) h z)) /\
            continuous_map (idele_topology k,idele_topology l)
                           (adele_transport (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(k:A ring)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_INV THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN
    ASM_SIMP_TAC[IDELE_BASECHANGE_CLOSED_EMBEDDING]]);;

let IDELIC_NORM_UNIT_CLAUSES = prove
 (`!(k:A ring) (l:B ring) h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> (!x. ring_unit (adele_ring l) x
                 ==> ring_unit (adele_ring k) (idelic_norm (k,l) h x)) /\
            idelic_norm (k,l) h (ring_1(adele_ring l)) =
            ring_1(adele_ring k) /\
            (!x. ring_unit (adele_ring l) x
                 ==> idelic_norm (k,l) h (ring_inv (adele_ring l) x) =
                     ring_inv (adele_ring k) (idelic_norm (k,l) h x)) /\
            (!x y. ring_unit (adele_ring l) x /\ ring_unit (adele_ring l) y
                   ==> idelic_norm (k,l) h (ring_mul (adele_ring l) x y) =
                       ring_mul (adele_ring k) (idelic_norm (k,l) h x)
                                               (idelic_norm (k,l) h y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let IDELIC_NORM_GALOIS_CONJUGATE = prove
 (`!(k:A ring) (l:B ring) h f y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        f IN group_carrier(galois_group (k,l) h) /\
        ring_unit (adele_ring l) y
        ==> idelic_norm (k,l) h (adele_transport (l,l) f y) =
            idelic_norm (k,l) h y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_transport (l,l) (f:B->B) y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`]
      IDELE_GALOIS_ACTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  ASM_SIMP_TAC[GSYM IDELE_GALOIS_NORM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_MODULE_NORM)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[FST; UNIT_GROUP; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas 4: the norm kernel of a cyclic extension with the          *)
(* norms of the principal parts, Hasse's norm theorem for a cyclic           *)
(* extension, the idelic norm as an open map, the ideles with                *)
(* finite part 1 as norms (FLT/cft_descent.ml).                              *)
(* ------------------------------------------------------------------------- *)

let IDELIC_NORM_PRINCIPAL_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (s:B->B) a z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier(galois_group(k,l) h) /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> ?n:int. f = group_zpow (galois_group(k,l) h) s n) /\
        ring_unit k a /\ ring_unit (adele_ring l) z /\
        idelic_norm (k,l) h z = adele_map k a
        ==> ?y c. ring_unit (adele_ring l) y /\ ring_unit l c /\
                  algebra_norm (k,l) h c = a /\
                  z = ring_mul (adele_ring l)
                       (ring_mul (adele_ring l)
                         (adele_transport (l,l) s y)
                         (ring_inv (adele_ring l) y))
                       (adele_map l c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
    `z:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   IDELIC_NORM_KERNEL_CYCLIC) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[principal_ideles; LEFT_IMP_EXISTS_THM; IN_IMAGE;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`y:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
    `w:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "w")) THEN
  MAP_EVERY EXISTS_TAC
   [`y:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`; `c:B`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  MP_TAC(ISPEC `l:B ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
  ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_UNIT_IN_CARRIER] THEN
  UNDISCH_THEN `idelic_norm (k:A ring,l:B ring) h z = adele_map k a`
   (SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "z")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`]
    IDELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_map l (c:B)) /\
    adele_map k (algebra_norm (k,l) (h:A->B) c) IN
    ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_HOMOMORPHISM_IN_CARRIER;
                  ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; IDELIC_NORM_GALOIS_CONJUGATE;
               IDELIC_NORM_ADELE_MAP; RING_UNIT_IN_CARRIER;
               RING_MUL_RINV; RING_MUL_LID]);;

let NUMBER_FIELD_HASSE_NORM_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (s:B->B) a x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier(galois_group(k,l) h) /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> ?n:int. f = group_zpow (galois_group(k,l) h) s n) /\
        ring_unit k a /\ ring_unit (adele_ring l) x /\
        idelic_norm (k,l) h x = adele_map k a
        ==> ?c. ring_unit l c /\ algebra_norm (k,l) h c = a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP IDELIC_NORM_PRINCIPAL_CYCLIC) THEN
  MESON_TAC[]);;

let IDELIC_NORM_OPEN_MAP_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> open_map (idele_topology l,idele_topology k)
                     (idelic_norm (k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[open_map] THEN
  X_GEN_TAC
   `u:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool` THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC
   `y:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l)
     (y:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
    `y:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP o
    CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC
   `u:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool` o
   MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `{x | ring_unit (adele_ring (l:B ring)) x /\
          ring_mul (adele_ring l) y x IN
          (u:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool)}`]
   IDELIC_NORM_OPEN_NEIGHBOURHOOD) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_1; RING_MUL_RID;
               RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `w:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `left_coset (unit_group(adele_ring (k:A ring)))
      (idelic_norm (k,l) (h:A->B) y)
      (w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
      `idelic_norm (k:A ring,l:B ring) h y`;
      `w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
     OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; UNIT_GROUP] THEN
    EXISTS_TAC `ring_1(adele_ring(k:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP] THEN
    X_GEN_TAC
     `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o
     GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `x:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_mul (adele_ring (l:B ring)) y
       (x:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))` THEN
    ASM_SIMP_TAC[]]);;

let IDELIC_NORM_FINITE_PART_ONE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        real_embeddings k = {} /\ ring_unit (adele_ring k) z /\
        SND z = ring_1(finite_adele_ring (ring_of_integers k))
        ==> ?x. ring_unit (adele_ring l) x /\ idelic_norm (k,l) h x = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELIC_NORM_LOCAL_NORMS THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY;
               IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`Q:B->bool`;
    `ring_1(fraction_ring
             (adic_completion_ring (ring_of_integers (l:B ring)) Q))`] THEN
  ASM_REWRITE_TAC[RING_1] THEN
  REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MATCH_MP_TAC ALGEBRA_NORM_1 THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas 5: the unit ideles with infinite part 1 by                 *)
(* components; they form a compact subgroup of the ideles and split          *)
(* along any set of primes (FLT/cft_descent.ml).                             *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_INFINITE_PART_ONE = prove
 (`!(k:A ring) u.
        number_field k
        ==> (u IN unit_ideles_outside k {} /\
             FST u = ring_1(infinite_adele_ring k) <=>
             FST u = ring_1(infinite_adele_ring k) /\
             EXTENSIONAL {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})} (SND u) /\
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> SND u P IN higher_units_at (ring_of_integers k) P 0)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  DISCH_TAC THEN REWRITE_TAC[FST; SND] THEN
  ASM_CASES_TAC `z = ring_1(infinite_adele_ring(k:A ring))` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; adele_ring;
              RING_UNIT_PROD_RING; RING_UNIT_1; SND] THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ (q <=> r) ==> (p /\ q <=> r)`) THEN
  CONJ_TAC THENL
   [SIMP_TAC[finite_unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS; FINITE_EMPTY;
               NOT_IN_EMPTY; IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
               RING_OF_INTEGERS] THEN
  MATCH_MP_TAC(TAUT
   `(r ==> q) /\ (r' <=> r) ==> ((p /\ q) /\ r' <=> p /\ r)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `P:A->bool` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `P = {ring_0(k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[HIGHER_UNITS_AT_0; RING_OF_INTEGERS; IN_ELIM_THM]]);;

let UNIT_IDELES_INFINITE_PART_ONE_SUBGROUP = prove
 (`!k:A ring.
        number_field k
        ==> {u | u IN unit_ideles_outside k {} /\
                 FST u = ring_1(infinite_adele_ring k)}
            subgroup_of unit_group(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{u | u IN unit_ideles_outside (k:A ring) {} /\
         FST u = ring_1(infinite_adele_ring k)} =
    unit_ideles_outside k {} INTER
    {u | u IN group_carrier(unit_group(adele_ring k)) /\
         FST u IN {group_id(unit_group(infinite_adele_ring k))}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING; UNIT_GROUP;
                unit_ideles_outside] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_INTER THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`;
    `unit_group(infinite_adele_ring (k:A ring))`;
    `FST:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
         ->(A->complex)->complex`;
    `{group_id(unit_group(infinite_adele_ring (k:A ring)))}`]
   SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]);;

let COMPACT_IN_UNIT_IDELES_INFINITE_PART_ONE = prove
 (`!k:A ring.
        number_field k
        ==> compact_in (idele_topology k)
             {u | u IN unit_ideles_outside k {} /\
                  FST u = ring_1(infinite_adele_ring k)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{}:(A->bool)->bool`;
    `{ring_1(infinite_adele_ring(k:A ring))}`;
    `(\P. {}):(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`]
   COMPACT_IN_IDELE_BOX_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; COMPACT_IN_SING;
                  TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
                  RING_UNIT_1] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING;
              unit_ideles_outside] THEN
  MESON_TAC[]);;

let UNIT_IDELES_INFINITE_PART_ONE_SPLIT = prove
 (`!(k:A ring) s0 u.
        number_field k /\ u IN unit_ideles_outside k {} /\
        FST u = ring_1(infinite_adele_ring k)
        ==> ?t d. (t IN unit_ideles_outside k {} /\
                   FST t = ring_1(infinite_adele_ring k)) /\
                  (d IN unit_ideles_outside k {} /\
                   FST d = ring_1(infinite_adele_ring k)) /\
                  (!P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\ ~(P IN s0)
                       ==> SND t P =
                           ring_1(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) P))) /\
                  (!P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\ P IN s0
                       ==> SND d P =
                           ring_1(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) P))) /\
                  u = ring_mul (adele_ring k) t d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[UNIT_IDELES_INFINITE_PART_ONE] THEN
  SPEC_TAC(`u:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`,
           `u:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P))
            IN higher_units_at (ring_of_integers (k:A ring)) P 0 /\
            (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_1(infinite_adele_ring (k:A ring)),
    RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})}
     (\P. if P IN s0
          then (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))` THEN
  EXISTS_TAC
   `ring_1(infinite_adele_ring (k:A ring)),
    RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})}
     (\P. if P IN s0
          then ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
          else (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)` THEN
  REWRITE_TAC[FST; SND; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING] THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID];
      UNDISCH_TAC
       `EXTENSIONAL {P | prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})}
          (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas 6: norms of unit ideles from local norms of units          *)
(* (the construction of FINITE_IDELIC_NORM_HIGHER_UNITS_BOX, FLT/            *)
(* cft_descent.ml, with unit components throughout); the local               *)
(* lemmas: the image of a unit of the completion below, the case of          *)
(* degree 2, the unramified case (cft_descent.ml).                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELIC_NORM_LOCAL_UNIT_NORMS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    ring_unit (finite_adele_ring (ring_of_integers k)) a /\
    (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
         ==> ?Q y. prime_ideal (ring_of_integers l) Q /\
                   IMAGE h p SUBSET Q /\
                   y IN higher_units_at (ring_of_integers l) Q 0 /\
                   algebra_norm
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p),
                     fraction_ring
                      (adic_completion_ring (ring_of_integers l) Q))
                    (adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p Q)
                    y = a p)
    ==> ?b. ring_unit (finite_adele_ring (ring_of_integers l)) b /\
            (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
                 ==> b Q IN higher_units_at (ring_of_integers l) Q 0) /\
            finite_idelic_norm (k,l) h b = a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`Q0:(A->bool)->(B->bool)`;
    `y:(A->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers l)
                ((Q0:(A->bool)->(B->bool)) p) /\
              IMAGE (h:A->B) p SUBSET Q0 p`
    (LABEL_TAC "q0") THENL [SIMP_TAC[th]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> (y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) p IN
              higher_units_at (ring_of_integers l)
                ((Q0:(A->bool)->(B->bool)) p) 0 /\
              algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l)
                               (Q0 p)))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) (h:A->B) p (Q0 p))
               (y p) = a p`
    (LABEL_TAC "y") THENL [SIMP_TAC[th]; ALL_TAC]) THEN
  ABBREV_TAC
   `cn = \Q:B->bool.
          {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q}` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> prime_ideal (ring_of_integers k) ((cn:(B->bool)->(A->bool)) Q) /\
            ~(cn Q = {ring_0 k}) /\ IMAGE (h:A->B) (cn Q) SUBSET Q`
  (LABEL_TAC "cn") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN EXPAND_TAC "cn" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                     ~(Q = {ring_0(ring_of_integers l)})}
     (\Q. if Q = (Q0:(A->bool)->(B->bool)) ((cn:(B->bool)->(A->bool)) Q)
          then (y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) (cn Q)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q)))` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                             ~(Q = {ring_0(ring_of_integers l)})}
             (\Q. if Q = (Q0:(A->bool)->(B->bool))
                           ((cn:(B->bool)->(A->bool)) Q)
                  then (y:(A->bool)->(num->B->bool)#(num->B->bool)->bool)
                         (cn Q)
                  else ring_1(fraction_ring
                               (adic_completion_ring (ring_of_integers l) Q)))
             Q IN higher_units_at (ring_of_integers l) Q 0`
  (LABEL_TAC "bq") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
      USE_THEN "cn" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "y" (MP_TAC o SPEC `(cn:(B->bool)->(A->bool)) Q`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `0`]
        HIGHER_UNITS_AT_SUBGROUP) THEN
      SIMP_TAC[subgroup_of; UNIT_GROUP]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
       [UNDISCH_TAC `~(Q = {ring_0(ring_of_integers l:B ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      USE_THEN "bq" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `0`]
        HIGHER_UNITS_AT_SUBGROUP) THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN SMT_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(B->bool)->bool` THEN
      REWRITE_TAC[FINITE_EMPTY] THEN GEN_REWRITE_TAC I [SUBSET] THEN
      X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
       [UNDISCH_TAC `~(Q = {ring_0(ring_of_integers l:B ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
        HIGHER_UNITS_AT_0) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN DISCH_TAC THEN
      REMOVE_THEN "bq" (MP_TAC o SPEC `Q:B->bool`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "bq" ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `ring_unit (finite_adele_ring (ring_of_integers k))
       (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "q0" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "y" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product
     (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))
     {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}
     (\P. if P = (Q0:(A->bool)->(B->bool)) p
          then algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                 fraction_ring(adic_completion_ring (ring_of_integers l)
                                 (Q0 p)))
                (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h p (Q0 p))
                ((y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) p)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RING_PRODUCT_DELTA] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; ALGEBRA_TRACE_NORM_IN_CARRIER]] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "SUBSET"))
        (lhand(snd(dest_forall(concl th)))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
  SUBGOAL_THEN `(cn:(B->bool)->(A->bool)) P = p` ASSUME_TAC THENL
   [EXPAND_TAC "cn" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALGEBRA_NORM_1 THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let IDELIC_NORM_LOCAL_UNIT_NORMS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) u.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    u IN unit_ideles_outside k {} /\
    FST u = ring_1(infinite_adele_ring k) /\
    (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
         ==> ?Q y. prime_ideal (ring_of_integers l) Q /\
                   IMAGE h p SUBSET Q /\
                   y IN higher_units_at (ring_of_integers l) Q 0 /\
                   algebra_norm
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p),
                     fraction_ring
                      (adic_completion_ring (ring_of_integers l) Q))
                    (adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p Q)
                    y = SND u p)
    ==> ?e. e IN unit_ideles_outside l {} /\
            FST e = ring_1(infinite_adele_ring l) /\
            idelic_norm (k,l) h e = u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `SND(u:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
    FINITE_IDELIC_NORM_LOCAL_UNIT_NORMS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `(u:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      unit_ideles_outside k {}` THEN
    SIMP_TAC[unit_ideles_outside; finite_unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `b:(B->bool)->(num->B->bool)#(num->B->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(ring_1(infinite_adele_ring (l:B ring)),
     (b:(B->bool)->(num->B->bool)#(num->B->bool)->bool))` THEN
  REWRITE_TAC[FST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`;
      `(ring_1(infinite_adele_ring (l:B ring)),
        (b:(B->bool)->(num->B->bool)#(num->B->bool)->bool))`]
     UNIT_IDELES_INFINITE_PART_ONE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_unit (finite_adele_ring (ring_of_integers l))
        (b:(B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    SIMP_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
             RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[idelic_norm; FST; SND] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[adele_ring; PROD_RING; idelic_norm; PAIR_EQ; FST; SND] THEN
  SIMP_TAC[]);;

let ADIC_COMPLETION_FIELD_HOM_HIGHER_UNITS_0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q t.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        t IN higher_units_at (ring_of_integers k) p 0
        ==> adic_completion_field_hom
              (ring_of_integers k,ring_of_integers l) h p Q t IN
            higher_units_at (ring_of_integers l) Q 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `t IN ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                              p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q t IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  UNDISCH_TAC `t IN higher_units_at (ring_of_integers k) (p:A->bool) 0` THEN
  ASM_SIMP_TAC[HIGHER_UNITS_AT_0; IN_ELIM_THM;
               FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`; `h:A->B`;
    `Q:B->bool`; `p:A->bool`; `t:(num->A->bool)#(num->A->bool)->bool`]
   DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO]);;

let NUMBER_FIELD_QUADRATIC_LOCAL_UNIT_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p b.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    extension_degree (k,l) h = 2 /\
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
    (!Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
         ==> ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
              (b Q)) /\
    ring_product
     (fraction_ring(adic_completion_ring (ring_of_integers k) p))
     {Q | prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q}
     (\Q. algebra_norm
           (fraction_ring(adic_completion_ring (ring_of_integers k) p),
            fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h p Q)
           (b Q)) IN
    higher_units_at (ring_of_integers k) p 0
    ==> ?Q y. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
              y IN higher_units_at (ring_of_integers l) Q 0 /\
              algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) Q))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p Q)
               y =
              ring_product
               (fraction_ring(adic_completion_ring (ring_of_integers k) p))
               {Q | prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q}
               (\Q. algebra_norm
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p),
                      fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q))
                     (adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h p Q)
                     (b Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun u -> is_const u &&
                       fst(dest_const u) = "higher_units_at")) (concl th)))
  THEN
  ABBREV_TAC
   `S = {Q | prime_ideal (ring_of_integers l) Q /\
             IMAGE (h:A->B) p SUBSET Q}` THEN
  ABBREV_TAC
   `u = ring_product
         (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         S
         (\Q. algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) Q))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)
               ((b:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN S <=>
        prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) p SUBSET Q`
  (LABEL_TAC "S") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_CASES_TAC
   `?Q. Q IN S /\
        ramification_index (ring_of_integers k,ring_of_integers l)
                           (h:A->B) Q *
        residue_degree (ring_of_integers k,ring_of_integers l) h Q = 1`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `Q:B->bool` MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`Q:B->bool`;
      `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p Q u`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_HIGHER_UNITS_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
    MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`]
      FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p Q`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
      `u:(num->A->bool)#(num->A->bool)->bool`]
     ALGEBRA_TRACE_NORM_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[RING_PRODUCT];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))`
    (fun th -> SIMP_TAC[th; RING_POW_1]) THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?Q0:B->bool. S = {Q0}` (X_CHOOSE_TAC `Q0:B->bool`) THENL
   [MP_TAC(ISPEC `S:(B->bool)->bool` CARD_LE_1) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) /\ p ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MONO_EXISTS THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\Q:B->bool. 2`;
      `\Q. ramification_index (ring_of_integers k,ring_of_integers l)
                              (h:A->B) Q *
           residue_degree (ring_of_integers k,ring_of_integers l) h Q`;
      `S:(B->bool)->bool`] NSUM_LE) THEN
    ASM_SIMP_TAC[NSUM_CONST] THEN ANTS_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> ~(n = 1) ==> 2 <= n`) THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) Q0 /\ IMAGE (h:A->B) p SUBSET Q0`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "S" (MP_TAC o SPEC `Q0:B->bool`) THEN
    ASM_REWRITE_TAC[IN_SING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`Q0:B->bool`;
    `(b:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q0`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "u")) THEN
    ASM_REWRITE_TAC[RING_PRODUCT_SING; ALGEBRA_TRACE_NORM_IN_CARRIER];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Q0:B->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(b:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q0 IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers l) Q0)) /\
    ~(b Q0 =
      ring_0(fraction_ring(adic_completion_ring (ring_of_integers l) Q0)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  UNDISCH_TAC
   `(u:(num->A->bool)#(num->A->bool)->bool) IN
    higher_units_at (ring_of_integers k) p 0` THEN
  ASM_SIMP_TAC[HIGHER_UNITS_AT_0; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(u:(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k) p))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "u")) THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    fst(dest_var(rhs(concl th))) = "u" &&
    not(can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_product")) (concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q0:B->bool`;
                 `(b:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q0`]
    NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]);;

let IDELIC_NORM_UNRAMIFIED_UNIT_IDELES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s0 d.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s0) /\ prime_ideal (ring_of_integers l) Q /\
               IMAGE h P SUBSET Q
               ==> ramification_index
                    (ring_of_integers k,ring_of_integers l) h Q = 1) /\
        d IN unit_ideles_outside k {} /\
        FST d = ring_1(infinite_adele_ring k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN s0
             ==> SND d P =
                 ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
        ==> ?e. e IN unit_ideles_outside l {} /\
                FST e = ring_1(infinite_adele_ring l) /\
                idelic_norm (k,l) h e = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELIC_NORM_LOCAL_UNIT_NORMS THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY;
               IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(p:A->bool) IN s0` THENL
   [EXISTS_TAC
     `ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers (l:B ring)) Q))` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `0`]
        HIGHER_UNITS_AT_SUBGROUP) THEN
      SIMP_TAC[subgroup_of; UNIT_GROUP];
      MATCH_MP_TAC ALGEBRA_NORM_1 THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                     `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    MATCH_MP_TAC ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                     `Q:B->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p:A->bool` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`;
        `d:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       UNIT_IDELES_INFINITE_PART_ONE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* a. The Galois group of m over k (inclusion I, degree 2).                  *)
(* ------------------------------------------------------------------------- *)

let QIDL_GAL = prove
 (`!(k:A ring) (m:A ring) s.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x)
        ==> finite_extension (k,m) I /\ galois_extension (k,m) I /\
            group_carrier(galois_group (k,m) I) = {I,s} /\ ~(s = I) /\
            s o s = I /\
            (!f. f IN group_carrier(galois_group (k,m) I)
                 ==> ?n:int. f = group_zpow (galois_group (k,m) I) s n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(s:A->A = I)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_EQ_I]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `m:A ring`; `s:A->A`]
    GALOIS_GROUP_QUADRATIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [EXISTS_TAC `&0:int` THEN REWRITE_TAC[GROUP_ZPOW_0; GALOIS_GROUP];
    EXISTS_TAC `&1:int` THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_ZPOW_1 THEN ASM_REWRITE_TAC[]]);;

let NUMBER_FIELD_QUADRATIC_GALOIS = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2
     ==> galois_extension (k,m) I /\
         (?s. s IN group_carrier(galois_group (k,m) I) /\
              ~(!x. x IN ring_carrier m ==> s x = x)) /\
         (!s f. s IN group_carrier(galois_group (k,m) I) /\
                ~(!x. x IN ring_carrier m ==> s x = x) /\
                f IN group_carrier(galois_group (k,m) I)
                ==> (!x. x IN ring_carrier m ==> f x = x) \/
                    (!x. x IN ring_carrier m ==> f x = s x)) /\
         (!s x. s IN group_carrier(galois_group (k,m) I) /\
                ~(!x. x IN ring_carrier m ==> s x = x) /\
                x IN ring_carrier m
                ==> s(s x) = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `m:A ring`; `2`]
      GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[PRIME_2] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:A->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GALOIS_GROUP_EQ_I];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] QIDL_GAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:A->A) IN group_carrier(galois_group (k,m) I)` THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[I_THM];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] QIDL_GAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A` o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `I:A->A`)) THEN
    REWRITE_TAC[o_THM; I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* b. The conjugation on the adeles and ideles of m, and the norm.           *)
(* ------------------------------------------------------------------------- *)

let ADELE_CONJ_INVOLUTION = prove
 (`!(k:A ring) (m:A ring) s y.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     y IN ring_carrier (adele_ring m)
     ==> adele_transport (m,m) s (adele_transport (m,m) s y) = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] QIDL_GAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC
     `y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`)
   (MP_TAC o SPECL
     [`s:A->A`; `s:A->A`;
      `y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`])) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN MESON_TAC[]);;

let ADELE_CONJ_BASECHANGE = prove
 (`!(k:A ring) (m:A ring) s z.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     z IN ring_carrier (adele_ring k)
     ==> adele_transport (m,m) s (adele_transport (k,m) I z) =
         adele_transport (k,m) I z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let IDELIC_NORM_QUADRATIC = prove
 (`!(k:A ring) (m:A ring) s y.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     ring_unit (adele_ring m) y
     ==> adele_transport (k,m) I (idelic_norm (k,m) I y) =
         ring_mul (adele_ring m) y (adele_transport (m,m) s y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] QIDL_GAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_GALOIS_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[group_module_norm; FST] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `s:A->A`]
    IDELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP (CONJUNCT1 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(MP_TAC o SPEC
     `y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(I:A->A = s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  SIMP_TAC[ABELIAN_UNIT_GROUP; FINITE_RESTRICT; FINITE_SING] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GROUP_SUM_SING; UNIT_GROUP; IN_ELIM_THM; IN_SING]);;

let IDELIC_NORM_CONJ = prove
 (`!(k:A ring) (m:A ring) s y.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     ring_unit (adele_ring m) y
     ==> idelic_norm (k,m) I (adele_transport (m,m) s y) =
         idelic_norm (k,m) I y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELIC_NORM_GALOIS_CONJUGATE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] QIDL_GAL) THEN
  ASM_SIMP_TAC[]);;

let IDELIC_NORM_BASECHANGE_QUADRATIC = prove
 (`!(k:A ring) (m:A ring) z.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ ring_unit (adele_ring k) z
     ==> idelic_norm (k,m) I (adele_transport (k,m) I z) =
         ring_mul (adele_ring k) z z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC o
    CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj"))
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "fix"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL] THEN
  ASM_SIMP_TAC[IDELIC_NORM_QUADRATIC] THEN
  USE_THEN "fix" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]);;

let IDELE_NORM_BASECHANGE_QUADRATIC = prove
 (`!(k:A ring) (m:A ring) z.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ ring_unit (adele_ring k) z
     ==> idele_norm m (adele_transport (k,m) I z) = idele_norm k z pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_NORM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  ASM_SIMP_TAC[IDELIC_NORM_BASECHANGE_QUADRATIC; IDELE_NORM_MUL] THEN
  REWRITE_TAC[REAL_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* c. The map y |-> y / s(y) on the ideles of m.                             *)
(* ------------------------------------------------------------------------- *)

let IDELE_CONJ_RATIO_NORM_ONE = prove
 (`!(k:A ring) (m:A ring) s y.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     ring_unit (adele_ring m) y
     ==> ring_unit (adele_ring m) (idele_conj_ratio m s y) /\
         idelic_norm (k,m) I (idele_conj_ratio m s y) = ring_1(adele_ring k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[idele_conj_ratio] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `s:A->A`]
    IDELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; IDELIC_NORM_CONJ;
               RING_MUL_RINV]);;

let IDELE_CONJ_RATIO_MUL = prove
 (`!(k:A ring) (m:A ring) s y y'.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     ring_unit (adele_ring m) y /\ ring_unit (adele_ring m) y'
     ==> idele_conj_ratio m s (ring_mul (adele_ring m) y y') =
         ring_mul (adele_ring m) (idele_conj_ratio m s y)
                                 (idele_conj_ratio m s y')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_conj_ratio] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `s:A->A`]
    ADELE_GALOIS_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_UNIT_IN_CARRIER]) THEN
  SUBGOAL_THEN
   `adele_transport (m,m) (s:A->A) y IN ring_carrier(adele_ring m) /\
    adele_transport (m,m) s y' IN ring_carrier(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_MUL] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER)) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun u -> is_const u &&
                       fst(dest_const u) = "ring_carrier")) (concl th)))) THEN
  MP_TAC(ISPECL [`adele_ring(m:A ring)`;
                 `adele_transport (m,m) (s:A->A) y`] RING_INV) THEN
  MP_TAC(ISPECL [`adele_ring(m:A ring)`;
                 `adele_transport (m,m) (s:A->A) y'`] RING_INV) THEN
  SPEC_TAC(`ring_inv (adele_ring m) (adele_transport (m,m) (s:A->A) y)`,
           `a:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  SPEC_TAC(`ring_inv (adele_ring m) (adele_transport (m,m) (s:A->A) y')`,
           `b:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `adele_ring(m:A ring)` RING_MUL_AC) THEN
  ASM_SIMP_TAC[RING_MUL]);;

let IDELE_CONJ_RATIO_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) s.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x)
     ==> continuous_map (idele_topology m,idele_topology m)
                        (idele_conj_ratio m s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `idele_conj_ratio (m:A ring) s =
    \y. group_mul (unit_group(adele_ring m)) y
          (group_inv (unit_group(adele_ring m))
                     (adele_transport (m,m) s y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; idele_conj_ratio; UNIT_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_ID] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; ETA_AX] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `s:A->A`]
    IDELE_GALOIS_ACTION) THEN
  ASM_SIMP_TAC[]);;

let IDELE_CONJ_RATIO_BASECHANGE = prove
 (`!(k:A ring) (m:A ring) s z.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     ring_unit (adele_ring k) z
     ==> idele_conj_ratio m s (adele_transport (k,m) I z) =
         ring_1 (adele_ring m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_conj_ratio] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] ADELE_CONJ_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_UNIT_IN_CARRIER]) THEN
  MATCH_MP_TAC RING_MUL_RINV THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_BASECHANGE) THEN
  ASM_SIMP_TAC[]);;

let IDELE_CONJ_RATIO_PRINCIPAL = prove
 (`!(k:A ring) (m:A ring) s c.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     ring_unit m c
     ==> ?c'. ring_unit m c' /\ algebra_norm (k,m) I c' = ring_1 k /\
              idele_conj_ratio m s (adele_map m c) = adele_map m c'`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul m (c:A) (ring_inv m (s c))` THEN
  SUBGOAL_THEN `ring_homomorphism (m,m) (s:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit m ((s:A->A) c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (m,adele_ring m) (adele_map (m:A ring)) /\
    ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_conj_ratio m s (adele_map m c) =
    adele_map m (ring_mul m (c:A) (ring_inv m (s c)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[idele_conj_ratio] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      ADELE_GALOIS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th); RING_UNIT_IN_CARRIER]) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_INV
     (ASSUME `ring_homomorphism (m,adele_ring m) (adele_map (m:A ring))`)) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism (m,adele_ring m) (adele_map (m:A ring))`)) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`;
                 `ring_mul m (c:A) (ring_inv m (s c))`]
    IDELIC_NORM_ADELE_MAP) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun u -> is_const u &&
                       fst(dest_const u) = "idele_conj_ratio")) (concl th)))
  THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `adele_map m (c:A)`]
    IDELE_CONJ_RATIO_NORM_ONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* d. The ideles of norm 1: weak Hilbert 90 and the compact covers.          *)
(* ------------------------------------------------------------------------- *)

let IDELIC_NORM_ONE_CONJ_RATIO = prove
 (`!(k:A ring) (m:A ring) s u.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     s IN group_carrier(galois_group (k,m) I) /\
     ~(!x. x IN ring_carrier m ==> s x = x) /\
     ring_unit (adele_ring m) u /\
     idelic_norm (k,m) I u = ring_1(adele_ring k)
     ==> ?y c. ring_unit (adele_ring m) y /\ ring_unit m c /\
               algebra_norm (k,m) I c = ring_1 k /\
               u = ring_mul (adele_ring m) (idele_conj_ratio m s y)
                                           (adele_map m c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] QIDL_GAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`; `s:A->A`; `ring_1 k:A`;
    `u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   IDELIC_NORM_PRINCIPAL_CYCLIC) THEN
  ASM_REWRITE_TAC[RING_UNIT_1; IN_INSERT] THEN ANTS_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`; `c:A`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`adele_transport (m,m) (s:A->A)
      (y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`; `c:A`] THEN
  ASM_REWRITE_TAC[idele_conj_ratio] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `s:A->A`]
    IDELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1 th]) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] ADELE_CONJ_INVOLUTION) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_UNIT_IN_CARRIER]));;

let IDELE_QUADRATIC_COMPACT_COVER = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2
     ==> ?W. compact_in (idele_topology m) W /\
             (!w. w IN W ==> ring_unit (adele_ring m) w) /\
             !y. ring_unit (adele_ring m) y
                 ==> ?c z w. ring_unit m c /\ ring_unit (adele_ring k) z /\
                             w IN W /\
                             y = ring_mul (adele_ring m) (adele_map m c)
                                  (ring_mul (adele_ring m)
                                     (adele_transport (k,m) I z) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `m:A ring` NORM_ONE_IDELE_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC
   `W:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC
   `y:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sqrt(idele_norm (m:A ring) y)`]
    EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
  ASM_SIMP_TAC[SQRT_POS_LT; IDELE_NORM_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  ABBREV_TAC
   `jz = adele_transport (k:A ring,m:A ring) I
          (z:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  SUBGOAL_THEN `idele_norm (m:A ring) jz = idele_norm m y` ASSUME_TAC THENL
   [EXPAND_TAC "jz" THEN
    ASM_SIMP_TAC[IDELE_NORM_BASECHANGE_QUADRATIC] THEN
    MATCH_MP_TAC SQRT_POW_2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; IDELE_NORM_POS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mul (adele_ring (m:A ring)) y (ring_inv (adele_ring m) jz)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
    MP_TAC(ISPECL
     [`m:A ring`;
      `ring_mul (adele_ring (m:A ring)) y (ring_inv (adele_ring m) jz)`;
      `jz:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_INV;
                 RING_MUL_LINV; RING_MUL_RID] THEN
    MP_TAC(ISPECL [`m:A ring`;
      `y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv m (c0:A)`;
    `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `ring_mul (adele_ring m) (adele_map m (c0:A))
       (ring_mul (adele_ring (m:A ring)) y (ring_inv (adele_ring m) jz))`]
  THEN ASM_SIMP_TAC[RING_UNIT_INV] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP o
    check (fun th -> concl th = `number_field (m:A ring)`)) THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring m) (adele_map m (ring_inv m (c0:A)))
                            (adele_map m c0) = ring_1(adele_ring m) /\
    adele_map m (ring_inv m c0) IN ring_carrier(adele_ring m) /\
    adele_map m c0 IN ring_carrier(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                     RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_LINV;
                     MATCH_MP RING_HOMOMORPHISM_1 th]);
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV;
                    RING_UNIT_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r a' a = ring_1 r /\ ring_mul r j j' = ring_1 r
    ==> y = ring_mul r a' (ring_mul r j (ring_mul r a (ring_mul r y j'))):B`))
  THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]);;

let IDELIC_NORM_ONE_COMPACT_COVER = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2
     ==> ?W. compact_in (idele_topology m) W /\
             (!w. w IN W
                  ==> ring_unit (adele_ring m) w /\
                      idelic_norm (k,m) I w = ring_1(adele_ring k)) /\
             !u. ring_unit (adele_ring m) u /\
                 idelic_norm (k,m) I u = ring_1(adele_ring k)
                 ==> ?c w. ring_unit m c /\
                           algebra_norm (k,m) I c = ring_1 k /\
                           w IN W /\
                           u = ring_mul (adele_ring m) (adele_map m c) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC o
    CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] IDELE_QUADRATIC_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `W:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `IMAGE (idele_conj_ratio (m:A ring) s)
     (W:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (m:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDELE_CONJ_RATIO_CONTINUOUS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`]
      IDELE_CONJ_RATIO_NORM_ONE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC
   `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
    `u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    IDELIC_NORM_ONE_CONJ_RATIO) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`; `c0:A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `y:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c1:A`;
    `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `w:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `c1:A`]
    IDELE_CONJ_RATIO_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul m (c2:A) c0`;
    `idele_conj_ratio (m:A ring) s
      (w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; ALGEBRA_NORM_MUL; RING_UNIT_IN_CARRIER;
               RING_MUL_LID; RING_1; FUN_IN_IMAGE] THEN
  SUBGOAL_THEN `ring_homomorphism (m,adele_ring m) (adele_map (m:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring m) (adele_map m (c1:A)) /\
    ring_unit (adele_ring m) (adele_transport (k:A ring,m) I z) /\
    ring_unit (adele_ring m) w /\
    ring_unit (adele_ring m) (idele_conj_ratio (m:A ring) s w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
      MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_BASECHANGE) THEN
      ASM_SIMP_TAC[];
      MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`]
        IDELE_CONJ_RATIO_NORM_ONE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] IDELE_CONJ_RATIO_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_UNIT_MUL]) THEN
  ASM_SIMP_TAC[IDELE_CONJ_RATIO_BASECHANGE; RING_MUL_LID;
               RING_UNIT_IN_CARRIER] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism (m,adele_ring m) (adele_map (m:A ring))`)) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r (ring_mul r a b) c = ring_mul r (ring_mul r a c) b:B`) THEN
  ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* e. Hasse's norm theorem for m over k.                                     *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_HASSE_NORM_QUADRATIC = prove
 (`!(k:A ring) (m:A ring) a x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ ring_unit k a /\
     ring_unit (adele_ring m) x /\ idelic_norm (k,m) I x = adele_map k a
     ==> ?c. ring_unit m c /\ algebra_norm (k,m) I c = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC o
    CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] QIDL_GAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_HASSE_NORM_CYCLIC THEN
  MAP_EVERY EXISTS_TAC
   [`s:A->A`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  ASM_REWRITE_TAC[IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* f. Norms: ideles with finite part 1, openness, unit ideles.               *)
(* ------------------------------------------------------------------------- *)

let IDELIC_NORM_INFINITE_IDELE = prove
 (`!(k:A ring) (m:A ring) z.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     ring_unit (adele_ring k) z /\
     SND z = ring_1(finite_adele_ring (ring_of_integers k))
     ==> ?h. ring_unit (adele_ring m) h /\ idelic_norm (k,m) I h = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELIC_NORM_FINITE_PART_ONE THEN
  ASM_REWRITE_TAC[]);;

let IDELIC_NORM_OPEN_MAP = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2
     ==> open_map (idele_topology m,idele_topology k)
                  (idelic_norm (k,m) I)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELIC_NORM_OPEN_MAP_GALOIS THEN
  ASM_SIMP_TAC[NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS]);;

let IDELIC_NORM_UNIT_IDELES = prove
 (`!(k:A ring) (m:A ring) u y.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     u IN unit_ideles_outside k {} /\
     FST u = ring_1(infinite_adele_ring k) /\
     ring_unit (adele_ring m) y /\ idelic_norm (k,m) I y = u
     ==> ?e. e IN unit_ideles_outside m {} /\
             FST e = ring_1(infinite_adele_ring m) /\
             idelic_norm (k,m) I e = u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELIC_NORM_LOCAL_UNIT_NORMS THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   UNIT_IDELES_INFINITE_PART_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN `idelic_norm (k:A ring,m:A ring) I y = u`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[idelic_norm; SND; finite_idelic_norm; RESTRICTION;
              IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_QUADRATIC_LOCAL_UNIT_NORM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `p:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `ring_unit (adele_ring (m:A ring)) y` THEN
  UNDISCH_TAC `prime_ideal (ring_of_integers m) (Q:A->bool)` THEN
  SPEC_TAC(`y:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`,
           `y:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING; SND;
              RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM; RING_OF_INTEGERS] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* g. The transversal of the unit ideles of k modulo the norms of            *)
(* the unit ideles of m.                                                     *)
(* ------------------------------------------------------------------------- *)

let THETA_UNIT_TRANSVERSAL_EXISTS_GEN = prove
 (`!(k:A ring) (m:A ring) s0.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ FINITE s0 /\
     (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN s0) /\ prime_ideal (ring_of_integers m) Q /\
            IMAGE I P SUBSET Q
            ==> ramification_index
                 (ring_of_integers k,ring_of_integers m) I Q = 1)
     ==> ?R. theta_unit_transversal (k,m) s0 R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `G1 = {u | u IN unit_ideles_outside (k:A ring) {} /\
              FST u = ring_1(infinite_adele_ring k)}` THEN
  ABBREV_TAC
   `U1 = {e | e IN unit_ideles_outside (m:A ring) {} /\
              FST e = ring_1(infinite_adele_ring m)}` THEN
  ABBREV_TAC
   `H = G1 INTER IMAGE (idelic_norm (k:A ring,m:A ring) I) U1` THEN
  ABBREV_TAC
   `G = subgroup_generated (unit_group(adele_ring (k:A ring))) G1` THEN
  SUBGOAL_THEN
   `(!x. x IN G1 <=>
         x IN unit_ideles_outside (k:A ring) {} /\
         FST x = ring_1(infinite_adele_ring k)) /\
    (!x. x IN U1 <=>
         x IN unit_ideles_outside (m:A ring) {} /\
         FST x = ring_1(infinite_adele_ring m))`
  (CONJUNCTS_THEN2 (LABEL_TAC "G1") (LABEL_TAC "U1")) THENL
   [MAP_EVERY EXPAND_TAC ["G1"; "U1"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `G1 subgroup_of unit_group(adele_ring (k:A ring)) /\
    U1 subgroup_of unit_group(adele_ring (m:A ring))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G1"; "U1"] THEN
    ASM_SIMP_TAC[UNIT_IDELES_INFINITE_PART_ONE_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN G1 ==> ring_unit (adele_ring (k:A ring)) x) /\
    (!x. x IN U1 ==> ring_unit (adele_ring (m:A ring)) x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN H <=>
        x IN G1 /\ ?e. e IN U1 /\ idelic_norm (k:A ring,m:A ring) I e = x`
  (LABEL_TAC "H") THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[IN_INTER; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier G = G1 /\
    group_id G = ring_1(adele_ring (k:A ring)) /\
    group_inv G = ring_inv (adele_ring k) /\
    group_mul G = ring_mul (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(H:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
    subgroup_of G`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
    EXPAND_TAC "H" THEN REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring (m:A ring))` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_cosets G
     (H:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_TOPOLOGICAL_GROUP_FINITE_INDEX THEN
    EXISTS_TAC `subtopology (idele_topology (k:A ring)) G1` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "G" THEN MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES];
      MATCH_MP_TAC COMPACT_SPACE_SUBTOPOLOGY THEN
      MP_TAC(ISPEC `k:A ring` COMPACT_IN_UNIT_IDELES_INFINITE_PART_ONE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      EXISTS_TAC
       `IMAGE (idelic_norm (k:A ring,m:A ring) I)
              (group_carrier(unit_group(adele_ring m)))` THEN
      ASM_SIMP_TAC[IDELIC_NORM_IMAGE_OPEN] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC
       `x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      REWRITE_TAC[IN_INTER; IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      USE_THEN "H" (fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC
       `(x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN G1` THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN
       `y:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      REWRITE_TAC[GSYM CONJ_ASSOC] THEN
      MATCH_MP_TAC IDELIC_NORM_UNIT_IDELES THEN
      EXISTS_TAC
       `y:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "G1" (fun th -> REWRITE_TAC[GSYM th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))group`;
    `H:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `\t:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN s0)
            ==> SND t P =
                ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))`]
   GROUP_COSETS_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC
     `u:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0:(A->bool)->bool`;
      `u:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     UNIT_IDELES_INFINITE_PART_ONE_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "G1" (fun th -> REWRITE_TAC[GSYM th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "G1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC
     `t:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_THEN(X_CHOOSE_THEN
     `d:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) t (ring_inv (adele_ring k) u) =
      ring_inv (adele_ring (k:A ring)) d`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "u")) THEN
      MATCH_MP_TAC RING_MUL_INV_MUL_CANCEL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`unit_group(adele_ring (k:A ring))`;
        `G1:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
        `d:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       IN_SUBGROUP_INV) THEN
      REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`; `s0:(A->bool)->bool`;
      `d:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     IDELIC_NORM_UNRAMIFIED_UNIT_IDELES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "G1" (fun th -> REWRITE_TAC[GSYM th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "U1" (fun th -> REWRITE_TAC[GSYM th; CONJ_ASSOC]) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `e:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_inv (adele_ring (m:A ring))
       (e:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`unit_group(adele_ring (m:A ring))`;
        `U1:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
        `e:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       IN_SUBGROUP_INV) THEN
      REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `R:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `R:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
  ASM_REWRITE_TAC[theta_unit_transversal] THEN CONJ_TAC THENL
   [X_GEN_TAC
     `t:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    USE_THEN "G1" (fun th -> REWRITE_TAC[CONJ_ASSOC; GSYM th]) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC
   `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_const t && fst(dest_const t) = "?!"))
         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(!t:B. P t ==> (Q t <=> Q' t))
    ==> (?!t. P t /\ Q t) ==> (?!t. P t /\ Q' t)`) THEN
  X_GEN_TAC
   `t:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  USE_THEN "G1" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "U1" (fun th -> REWRITE_TAC[CONJ_ASSOC; GSYM th]) THEN
  SUBGOAL_THEN
   `(t:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN G1 /\
    (u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN G1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM SET_TAC[];
      USE_THEN "G1" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) t (ring_inv (adele_ring (k:A ring)) u) IN G1`
  (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`;
      `G1:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
     IN_SUBGROUP_MUL) THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`;
      `G1:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
     IN_SUBGROUP_INV) THEN
    REWRITE_TAC[UNIT_GROUP] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) t /\ ring_unit (adele_ring k) u`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN U1
        ==> ring_inv (adele_ring (m:A ring)) e IN U1 /\
            ring_unit (adele_ring m) e /\
            ring_unit (adele_ring (k:A ring)) (idelic_norm (k,m) I e) /\
            idelic_norm (k,m) I (ring_inv (adele_ring m) e) =
            ring_inv (adele_ring k) (idelic_norm (k,m) I e)`
  ASSUME_TAC THENL
   [X_GEN_TAC
     `e:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (m:A ring))`;
      `U1:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
      `e:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_inv (adele_ring (m:A ring))
     (e:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  ASM_SIMP_TAC[] THENL
   [ASM_SIMP_TAC[RING_MUL_INV_MUL_CANCEL; RING_UNIT_INV; RING_INV_INV];
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "u")) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_INV_MUL_CANCEL THEN
    ASM_SIMP_TAC[]]);;

the_interface := quadideles_saved_interface;;
