(* ========================================================================= *)
(* Langlands-Tunnell at 3, the global elliptic comparison, arithmetic half:  *)
(* the local-global principle for norm classes.                              *)
(*                                                                           *)
(* (k,l) h is a cyclic extension of number fields with a generator sg of     *)
(* its Galois group, n its degree, c an elliptic element of GL2(k) (its      *)
(* characteristic polynomial has no root in k). The norm of d in GL2(l) is   *)
(* sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) n d =        *)
(* d sg(d) ... sg^(n-1)(d).                                                  *)
(*                                                                           *)
(* ORB_NORM_CLASS_IMAGE_LOCAL (n prime): if c is a norm up to conjugacy over *)
(*   the fibre ring completion_fibre (k,l) h v at every nonzero prime v of   *)
(*   k and over the infinite adele ring of l (the statements that stand      *)
(*   under the negation in clause (2) of are_matching_on at the instances    *)
(*   of are_matching_local and are_matching_arch), then h(c) is conjugate    *)
(*   in GL2(l) to the norm of some d in GL2(l): is_norm_rep (k,l) h sg c d.  *)
(* ORB_NORM_LOCAL_FINITE, ORB_NORM_LOCAL_REAL (any degree): the two local    *)
(*   hypotheses of the norm theorem of Hasse for the cyclic extension        *)
(*   M = mat2_algebra l (h c) of L = mat2_algebra k c (the quadratic         *)
(*   algebras k + k c and l + l h(c), fields when c and h(c) are elliptic)   *)
(*   and the element c of L.                                                 *)
(* NUMBER_FIELD_HASSE_NORM_CYCLIC_LOCAL: the norm theorem of Hasse for a     *)
(*   cyclic extension of number fields in its classical local form.          *)
(*                                                                           *)
(* Method. If h(c) is not elliptic it is a norm without any local            *)
(* hypothesis (ORB_NORM_SPLIT_QUADRATIC of FLT/cbd_orb_matalgebra.ml).       *)
(* Otherwise M over L is cyclic of degree n with generator SX (sg entrywise) *)
(* and the norm of M over L is the twisted norm                              *)
(* (MAT2_ALGEBRA_CYCLIC_EXTENSION of that file), so by Hasse it is enough to *)
(* make c a local norm at every finite prime p of L and positive at the real *)
(* places of L that become complex in M.                                     *)
(* At a prime v of k below p: the hypothesis gives d over the fibre ring F   *)
(* with norm exactly cF (the image of c) and commuting with it               *)
(* (ORB_NORM_FIBRE_COMMUTING of FLT/cbd_orb_normclass.ml), so d = a 1 +      *)
(* b cF with a, b in F (GL2_REGULAR_SEMISIMPLE_CENTRALIZER of                *)
(* Library/mat2_algebra.ml). For every prime P of M above v the map a 1 +    *)
(* b cF |-> a_Q + b_Q (h c)_P (Q the prime of l below P) is a ring           *)
(* homomorphism of F + F cF into the completion of M at P (ORBL_FIBRE_EVAL;  *)
(* the general statement is ORBL_MAT2_ALGEBRA_EVAL), and these maps turn the *)
(* entrywise twist of F into the transport by SX between the completions of  *)
(* M (ORBL_FIBRE_BRIDGE). Hence the image of h(c) at P is the product over   *)
(* the Galois group of M over L of the conjugates of a finite adele of M,    *)
(* which is the image of a local norm from the completion at P               *)
(* (FINITE_IDELE_GALOIS_LOCAL_NORM, from FINITE_IDELE_GALOIS_NORM_COMPONENT  *)
(* of FLT/first_inequality.ml and the equality of the local norm groups at   *)
(* conjugate primes). At a real embedding gr of L without real extension to  *)
(* M the same evaluation at the embeddings e of l above gr restricted to k   *)
(* gives gr(c) as a product over these e of numbers z(e) with z(cnj o e) =   *)
(* cnj(z(e)), and cnj o e is never e: the product is positive.               *)
(*                                                                           *)
(* The file builds on FLT/cbd_orb_normclass.ml (norm classes), on            *)
(* Library/mat2_algebra.ml and FLT/cbd_orb_matalgebra.ml (the quadratic      *)
(* matrix algebra and its cyclic extension), and on the idelic form of the   *)
(* norm theorem (NUMBER_FIELD_HASSE_NORM_CYCLIC, FLT/quadideles.ml;          *)
(* IDELIC_NORM_LOCAL_NORMS, FLT/adele_basechange.ml). Theorems that other    *)
(* files do not use are named ORBL_; the general statements of section 1     *)
(* have library names.                                                       *)
(*                                                                           *)
(* Sections: 1 general statements; 2 the algebra r + r c over a              *)
(* commutative ring; 3 L, M and the fibre of a finite prime (the             *)
(* evaluations and their compatibility with the twists); 4 the finite        *)
(* primes; 5 the real places; 6 the local-global principle.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 52 theorems of this file are kept.  *)

let cbd_orb_localglobal_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/gl2conjcells.ml";;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;
type_invention_error := false;;
needs "FLT/oddvanishingnorm.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_matalgebra.ml";;
type_invention_error := true;;

let cbd_orb_localglobal_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* 1. General statements on number fields, completions,                      *)
(*    the fibre ring of a prime and the infinite adeles.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Hasse's norm theorem for a cyclic extension of number fields in its       *)
(* classical local form: a nonzero element that is a local norm at every     *)
(* finite prime (from ONE prime above it) and positive at the real places    *)
(* that become complex is a global norm. From IDELIC_NORM_LOCAL_NORMS        *)
(* (FLT/adele_basechange.ml) and NUMBER_FIELD_HASSE_NORM_CYCLIC              *)
(* (FLT/quadideles.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_HASSE_NORM_CYCLIC_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
     ring_unit k a /\
     (!p. prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)})
          ==> ?P y. prime_ideal (ring_of_integers l) P /\
                    IMAGE h p SUBSET P /\
                    y IN ring_carrier
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers l) P)) /\
                    algebra_norm
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p),
                      fraction_ring
                       (adic_completion_ring (ring_of_integers l) P))
                     (adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h p P) y =
                    finite_adele_map (ring_of_integers k,k) I a p) /\
     (!gr. gr IN real_embeddings k /\
           ring_homomorphism_extensions (k,l,complex_ring) (h,gr) INTER
           real_embeddings l = {}
           ==> &0 < Re(gr a))
     ==> ?c. ring_unit l c /\ algebra_norm (k,l) h c = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `adele_map (k:A ring) a`] IDELIC_NORM_LOCAL_NORMS) THEN
  ASM_SIMP_TAC[RING_UNIT_ADELE_MAP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[adele_map] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `gr:A->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(gr:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
     [UNDISCH_TAC `(gr:A->complex) IN real_embeddings k` THEN
      REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[infinite_adele_map; RESTRICTION] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `x:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
   STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NUMBER_FIELD_HASSE_NORM_CYCLIC THEN
  MAP_EVERY EXISTS_TAC
   [`s:B->B`;
    `x:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `s:B->B`]
    CARRIER_SUBGROUP_GENERATED_BY_SING) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The maps of completions in a tower k -> l -> m of number fields: the      *)
(* local form of FINITE_ADELE_BASECHANGE_TOWER (FLT/adele_galois.ml, the     *)
(* same proof from DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE).              *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_HOM_TOWER_CONTRACTION = prove
 (`!(k:A ring) (l:B ring) (m:C ring) (h:A->B) (j:B->C) P Q R x.
     number_field k /\ number_field l /\ number_field m /\
     ring_homomorphism(k,l) h /\ ring_homomorphism(l,m) j /\
     prime_ideal (ring_of_integers m) R /\ ~(R = {ring_0 m}) /\
     {b | b IN ring_carrier(ring_of_integers l) /\ j b IN R} = Q /\
     {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} = P /\
     x IN ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers m)
           j Q R
           (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
             h P Q x) =
         adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
           (j o h) P R x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B) /\
    ring_monomorphism(ring_of_integers l,ring_of_integers m) (j:B->C)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `j:B->C`; `R:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  REWRITE_TAC[adic_completion_field_hom] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `ring_of_integers(l:B ring)`;
    `ring_of_integers(m:C ring)`; `h:A->B`; `j:B->C`;
    `P:A->bool`; `Q:B->bool`; `R:C->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers(l:B ring)) Q)`;
    `fraction_ring(adic_completion_ring (ring_of_integers(m:C ring)) R)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers(k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `ring_fractionate (adic_completion_ring (ring_of_integers(l:B ring)) Q)
      {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a}`;
    `ring_fractionate (adic_completion_ring (ring_of_integers(m:C ring)) R)
      {a | ring_regular (adic_completion_ring (ring_of_integers m) R) a}`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm is invariant under an isomorphism of algebras. This is           *)
(* ALGEBRA_NORM_RING_ISOMORPHISM of FLT/basechangenorm.ml, a file that is    *)
(* not in the chain of this one: the proof is repeated here under a name     *)
(* that says so.                                                             *)
(* ------------------------------------------------------------------------- *)

let ORBL_ALGEBRA_NORM_RING_ISOMORPHISM_COPY = prove
 (`!(k:A ring) (l:B ring) (l':C ring) h h' f n w x.
     ring_homomorphism(k,l) h /\ ring_homomorphism(k,l') h' /\
     ring_isomorphism(l,l') f /\
     (!a. a IN ring_carrier k ==> f(h a) = h' a) /\
     free_basis (k,l) h n w /\ x IN ring_carrier l
     ==> algebra_norm(k,l') h' (f x) = algebra_norm(k,l) h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l,l') (f:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `free_basis (k,l') (h':A->C) n ((f:B->C) o w)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `f:B->C`;
                   `n:num`; `w:num->B`] FREE_BASIS_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[free_basis] THEN
    SUBGOAL_THEN
     `!c. (!i. i < n ==> c i IN ring_carrier k)
          ==> ring_sum l' {i | i < n}
                (\i. ring_mul l' (((f:B->C) o (h:A->B)) (c i))
                                 ((f o (w:num->B)) i)) =
              ring_sum l' {i | i < n}
                (\i. ring_mul l' ((h':A->C) (c i)) ((f o w) i))`
    (fun th -> MESON_TAC[th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `h':A->C`; `I:A->A`; `f:B->C`;
                 `k:A ring`; `l:B ring`; `k:A ring`; `l':C ring`; `n:num`;
                 `w:num->B`; `x:B`] ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* Local norms of a Galois extension of number fields at conjugate primes:   *)
(* the transport by an element f of the Galois group, from the completion at *)
(* P to the completion at f(P), preserves the norm to the completion below.  *)
(* Hence a product of local norms from the primes above p is a local norm    *)
(* from any one of them, and the product of the Galois conjugates of a       *)
(* finite adele is at each prime the image of a local norm (the form of      *)
(* FINITE_IDELE_GALOIS_NORM_COMPONENT with one prime).                       *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_COMPLETION_NORM_CONJUGATE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f p P Q y.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     f IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
     IMAGE f P = Q /\
     y IN ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers l) P))
     ==> algebra_norm
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) h p Q)
          (adic_completion_field_hom
            (ring_of_integers l,ring_of_integers l) f P Q y) =
         algebra_norm
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),
           fraction_ring(adic_completion_ring (ring_of_integers l) P))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) h p P) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`; `p:A->bool`;
                 `P:B->bool`] GALOIS_PRIME_FIBRE_IMAGE) THEN
  ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`]
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`; `f:B->B`;
    `P:B->bool`; `Q:B->bool`] ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`]
   FINITE_EXTENSION_FREE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `w:num->(num->B->bool)#(num->B->bool)->bool`) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q)`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p P`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
      (f:B->B) P Q`;
    `extension_degree
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p P)`;
    `w:num->(num->B->bool)#(num->B->bool)->bool`;
    `y:(num->B->bool)#(num->B->bool)->bool`]
   ORBL_ALGEBRA_NORM_RING_ISOMORPHISM_COPY) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_GALOIS THEN ASM_REWRITE_TAC[]);;

let NUMBER_FIELD_COMPLETION_NORM_FIBRE_PRODUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p P
    (w:(B->bool)->(num->B->bool)#(num->B->bool)->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
     (!P'. prime_ideal (ring_of_integers l) P' /\ IMAGE h p SUBSET P'
           ==> w P' IN
               ring_carrier
                (fraction_ring(adic_completion_ring (ring_of_integers l) P')))
     ==> ?y. y IN ring_carrier
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers l) P)) /\
             algebra_norm
              (fraction_ring(adic_completion_ring (ring_of_integers k) p),
               fraction_ring(adic_completion_ring (ring_of_integers l) P))
              (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) h p P) y =
             ring_product
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              {P' | prime_ideal (ring_of_integers l) P' /\
                    IMAGE h p SUBSET P'}
              (\P'. algebra_norm
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p),
                      fraction_ring
                       (adic_completion_ring (ring_of_integers l) P'))
                     (adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h p P')
                     (w P'))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!P'. prime_ideal (ring_of_integers l) P' /\ IMAGE (h:A->B) p SUBSET P'
         ==> ?f. f IN group_carrier(galois_group(k,l) h) /\ IMAGE f P' = P`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `P':B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->B->B` (LABEL_TAC "tr")) THEN
  SUBGOAL_THEN
   `!P'. prime_ideal (ring_of_integers l) P' /\ IMAGE (h:A->B) p SUBSET P'
         ==> adic_completion_field_hom
              (ring_of_integers l,ring_of_integers l)
              ((t:(B->bool)->B->B) P') P' P (w P') IN
             ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers l) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P':B->bool` THEN STRIP_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC `P':B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P':B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `(t:(B->bool)->B->B) P'`]
      GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`;
      `(t:(B->bool)->B->B) P'`; `P':B->bool`; `P:B->bool`]
     ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P')`
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_product
     (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P))
     {P' | prime_ideal (ring_of_integers l) P' /\ IMAGE (h:A->B) p SUBSET P'}
     (\P'. adic_completion_field_hom
            (ring_of_integers l,ring_of_integers l)
            ((t:(B->bool)->B->B) P') P' P (w P'))` THEN
  REWRITE_TAC[RING_PRODUCT] THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `{P' | prime_ideal (ring_of_integers l) P' /\ IMAGE (h:A->B) p SUBSET P'}`;
    `\P'. adic_completion_field_hom
            (ring_of_integers l,ring_of_integers l)
            ((t:(B->bool)->B->B) P') P' P
            ((w:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P')`]
   ALGEBRA_NORM_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `P':B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  USE_THEN "tr" (MP_TAC o SPEC `P':B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC NUMBER_FIELD_COMPLETION_NORM_CONJUGATE THEN ASM_SIMP_TAC[]);;

let FINITE_ADELE_COMPONENT = prove
 (`!(l:B ring) x P.
     x IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
     prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
     ==> x P IN
         ring_carrier
          (fraction_ring(adic_completion_ring (ring_of_integers l) P))`,
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
              RING_OF_INTEGERS] THEN
  SMT_TAC[]);;

let FINITE_IDELE_GALOIS_LOCAL_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) w Q.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     w IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
     prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
     ==> ?y. y IN ring_carrier
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers l) Q)) /\
             ring_product
              (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
              (group_carrier(galois_group(k,l) h))
              (\f. finite_adele_transport
                    (ring_of_integers l,ring_of_integers l) f w Q) =
             adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q
              (algebra_norm
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k)
                    {a | a IN ring_carrier(ring_of_integers k) /\
                         h a IN Q}),
                 fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h
                  {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q)
                y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `w:(B->bool)->(num->B->bool)#(num->B->bool)->bool`; `Q:B->bool`]
   FINITE_IDELE_GALOIS_NORM_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
    `w:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
   NUMBER_FIELD_COMPLETION_NORM_FIBRE_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P':B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_COMPONENT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P':B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM;
              RING_OF_INTEGERS] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A complex product over a finite set with a fixed point free involution    *)
(* that conjugates the factors is real and not negative.                     *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_CNJ_INVOLUTION = prove
 (`!(t:A->A) (z:A->complex) s.
     FINITE s /\
     (!x. x IN s
          ==> t x IN s /\ t(t x) = x /\ ~(t x = x) /\ z(t x) = cnj(z x))
     ==> real(cproduct s z) /\ &0 <= Re(cproduct s z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  WF_INDUCT_TAC `CARD(s:A->bool)` THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [ASM_REWRITE_TAC[CPRODUCT_CLAUSES; REAL_CX; RE_CX; REAL_POS]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `(t:A->A) a IN s /\ t(t a) = a /\ ~(t a = a) /\ ~(a = t a) /\
    (z:A->complex)(t a) = cnj(z a)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(s DELETE (a:A)) DELETE (t a)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_MESON_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `s = (a:A) INSERT (t a) INSERT ((s DELETE a) DELETE (t a))`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_INSERT; FINITE_DELETE; IN_INSERT;
               IN_DELETE] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW;
              RE_MUL_CX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_CNJ; CNJ_MUL; CNJ_CX] THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[GSYM REAL_CNJ];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]]);;
(* ------------------------------------------------------------------------- *)
(* A commutative square j o f = f' o j of ring homomorphisms of number       *)
(* fields (f on l, f' on m, j : l -> m) gives a commutative square of the    *)
(* completions at a nonzero prime P of m and its preimages.                  *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_HOM_SQUARE = prove
 (`!(l:B ring) (m:C ring) (j:B->C) (f:B->B) (f':C->C) P P' Q Q'.
     number_field l /\ number_field m /\ ring_homomorphism(l,m) j /\
     ring_homomorphism(l,l) f /\ ring_homomorphism(m,m) f' /\
     (!a. a IN ring_carrier l ==> f'(j a) = j(f a)) /\
     prime_ideal (ring_of_integers m) P /\ ~(P = {ring_0 m}) /\
     {y | y IN ring_carrier(ring_of_integers m) /\ f' y IN P} = P' /\
     {b | b IN ring_carrier(ring_of_integers l) /\ j b IN P} = Q /\
     {b | b IN ring_carrier(ring_of_integers l) /\ f b IN Q} = Q'
     ==> {b | b IN ring_carrier(ring_of_integers l) /\ j b IN P'} = Q' /\
         (!x. x IN ring_carrier
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) Q'))
              ==> adic_completion_field_hom
                   (ring_of_integers m,ring_of_integers m) f' P' P
                   (adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers m) j Q' P' x) =
                  adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers m) j Q P
                   (adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f Q' Q x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(ring_of_integers l)
        ==> a IN ring_carrier l /\
            (j:B->C) a IN ring_carrier(ring_of_integers m) /\
            (f:B->B) a IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers (l:B ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers (l:B ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{b | b IN ring_carrier(ring_of_integers l) /\ (j:B->C) b IN P'} = Q'`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q'"; "P'"; "Q"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:B` THEN
    ASM_CASES_TAC `(a:B) IN ring_carrier(ring_of_integers l)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:C ring`; `m:C ring`; `f':C->C`; `P:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `j:B->C`; `P':C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `adic_completion_field_hom (ring_of_integers l,ring_of_integers m)
     ((f':C->C) o (j:B->C)) Q' P x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_TOWER_CONTRACTION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `adic_completion_field_hom (ring_of_integers l,ring_of_integers m)
     ((j:B->C) o (f:B->B)) Q' P x` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_EQ THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; o_THM];
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_TOWER_CONTRACTION THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fibre ring completion_fibre (k,l) h v of a nonzero prime v of k (the  *)
(* product of the completions of l at the primes above v): the components,   *)
(* and for a tower k -> l -> m of number fields and a prime P of m whose     *)
(* trace Q on l lies above v the evaluation of the fibre into the completion *)
(* of m at P.                                                                *)
(* ------------------------------------------------------------------------- *)

let COMPLETION_FIBRE_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) z Q.
     z IN ring_carrier(completion_fibre (k,l) h v) /\
     prime_ideal (ring_of_integers l) Q /\ IMAGE h v SUBSET Q
     ==> z Q IN ring_carrier
                 (fraction_ring(adic_completion_ring (ring_of_integers l) Q))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[completion_fibre; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

let COMPLETION_FIBRE_TOWER_EVAL = prove
 (`!(k:A ring) (l:B ring) (m:C ring) (h:A->B) (j:B->C) v Q P.
     number_field k /\ number_field l /\ number_field m /\
     ring_homomorphism(k,l) h /\ ring_homomorphism(l,m) j /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_ideal (ring_of_integers m) P /\ ~(P = {ring_0 m}) /\
     {b | b IN ring_carrier(ring_of_integers l) /\ j b IN P} = Q /\
     IMAGE h v SUBSET Q
     ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
         IMAGE j Q SUBSET P /\
         ring_homomorphism
          (completion_fibre (k,l) h v,
           fraction_ring(adic_completion_ring (ring_of_integers m) P))
          (\z. adic_completion_field_hom
                (ring_of_integers l,ring_of_integers m) j Q P (z Q)) /\
         (!y. y IN ring_carrier l
              ==> adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers m) j Q P
                   (finite_adele_map (ring_of_integers l,l) I y Q) =
                  finite_adele_map (ring_of_integers m,m) I (j y) P) /\
         (!x. x IN ring_carrier k
              ==> completion_fibre_hom (k,l) h v
                   (finite_adele_map (ring_of_integers k,k) I x v) Q =
                  finite_adele_map (ring_of_integers l,l) I (h x) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `j:B->C`; `P:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `j:B->C`; `Q:B->bool`; `P:C->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\z:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
          adic_completion_field_hom
           (ring_of_integers l,ring_of_integers m) (j:B->C) Q P (z Q)) =
      adic_completion_field_hom
       (ring_of_integers l,ring_of_integers m) j Q P o (\z. z Q)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q)`
    THEN ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[completion_fibre] THEN
    MP_TAC(ISPECL
     [`\P:B->bool.
         fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
      `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
            IMAGE (h:A->B) v SUBSET P}`;
      `Q:B->bool`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[completion_fibre_hom; RESTRICTION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twist sigma_tensor (k,l) h v sg of the fibre ring fixes the image of  *)
(* the completion of k, and its components are the maps of completions       *)
(* induced by sg.                                                            *)
(* ------------------------------------------------------------------------- *)

let SIGMA_TENSOR_COMPLETION_FIBRE_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) z.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k})
       /\
     z IN ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)))
     ==> (sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B))
       ((completion_fibre_hom (k:A ring,l:B ring) (h:A->B) (v:A->bool)) z) =
       (completion_fibre_hom (k:A ring,l:B ring) (h:A->B) (v:A->bool)) z`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  REWRITE_TAC[sigma_tensor; completion_fibre_hom; RESTRICTION;
              prime_fibre; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers (l:B ring)) Q /\
    IMAGE (h:A->B) v SUBSET Q` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `Q:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `Q' = {a | a IN ring_carrier(ring_of_integers (l:B ring)) /\
              (sg:B->B) a IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `Q':B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `RESTRICTION
      {P | prime_ideal (ring_of_integers (l:B ring)) P /\
           IMAGE (h:A->B) v SUBSET P}
      (\P. adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers l) h v P z)`;
    `Q':B->bool`; `Q:B->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_GALOIS THEN ASM_REWRITE_TAC[]);;

let SIGMA_TENSOR_COMPONENT_PREIMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) z Q.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k})
       /\
     prime_ideal (ring_of_integers l) Q /\ IMAGE h v SUBSET Q
     ==> prime_ideal (ring_of_integers l) {b | b IN
       ring_carrier(ring_of_integers (l:B ring)) /\ (sg:B->B) b IN Q} /\
         ~({b | b IN ring_carrier(ring_of_integers (l:B ring)) /\ (sg:B->B) b
           IN Q} = {ring_0 l}) /\
         IMAGE h v SUBSET {b | b IN ring_carrier(ring_of_integers (l:B ring))
           /\ (sg:B->B) b IN Q} /\
         IMAGE sg {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
           (sg:B->B) b IN Q} = Q /\
         (sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B)) z Q
           =
         adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
          sg {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\ (sg:B->B) b
            IN Q} Q (z {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
            (sg:B->B) b IN Q})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `Q:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  ABBREV_TAC `Q' = {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
    (sg:B->B) b IN Q}` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `Q':B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[sigma_tensor; RESTRICTION; prime_fibre; IN_ELIM_THM] THEN
  MATCH_MP_TAC FINITE_ADELE_GALOIS_COMPONENT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The infinite adele ring: the components of the transports. (The           *)
(* evaluation at an embedding is a ring homomorphism and complex conjugation *)
(* acts on the components: RING_HOMOMORPHISM_INFINITE_ADELE_EVAL and         *)
(* INFINITE_ADELE_CNJ of FLT/infinite_adele_mixed.ml.)                       *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_TRANSPORT_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (f:A->B) z e.
     e IN complex_embeddings l
     ==> infinite_adele_transport (k,l) f z e =
         z (RESTRICTION (ring_carrier k) (e o f))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION]);;

let INFINITE_ADELE_TRANSPORT_MAP_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (f:A->B) x e.
     ring_homomorphism(k,l) f /\ x IN ring_carrier k /\
     e IN complex_embeddings l
     ==> infinite_adele_transport (k,l) f (infinite_adele_map k x) e =
         e (f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `f:A->B`; `x:A`]
    INFINITE_ADELE_TRANSPORT_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[infinite_adele_map; RESTRICTION]);;
(* ========================================================================= *)
(* 2. The quadratic matrix algebra r + r c over a commutative ring r:        *)
(*    computations with the elements a 1 + b c, the evaluation at a root of  *)
(*    the characteristic polynomial, and the twisted norm. General           *)
(*    statements as well (some use MAT2_ALGEBRA of Library/mat2_algebra.ml). *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The clauses of a ring homomorphism, in the form used below.               *)
(* ------------------------------------------------------------------------- *)

let ORBL_RING_HOMOMORPHISM_CLAUSES = prove
 (`!(r:A ring) (s:B ring) (j:A->B).
     ring_homomorphism (r,s) j
     ==> (!x. x IN ring_carrier r ==> j x IN ring_carrier s) /\
         j(ring_0 r) = ring_0 s /\
         j(ring_1 r) = ring_1 s /\
         (!x. x IN ring_carrier r ==> j(ring_neg r x) = ring_neg s (j x)) /\
         (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                ==> j(ring_add r x y) = ring_add s (j x) (j y)) /\
         (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                ==> j(ring_sub r x y) = ring_sub s (j x) (j y)) /\
         (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                ==> j(ring_mul r x y) = ring_mul s (j x) (j y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* f x IN ring_carrier r' from a homomorphism f on r among the assumptions. *)

let ORBL_HOM_CARRIER_TAC (r:term) =
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC r THEN
  ASM_REWRITE_TAC[];;

(* Membership of a compound ring expression in the carrier, and such        *)
(* memberships as assumptions (the simplifier solves side conditions only    *)
(* to depth 3).                                                              *)

let ORBL_RING_CARRIER_TAC =
  REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
          MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_NEG) THEN
         TRY CONJ_TAC) THEN
  ASM_REWRITE_TAC[RING_0; RING_1; RING_MATRIX_DET;
                  RING_MATRIX_TRACE_IN_CARRIER];;

let ORBL_CARRIER_ASSUME_TAC tms =
  MAP_EVERY (fun tm ->
    SUBGOAL_THEN tm ASSUME_TAC THENL [ORBL_RING_CARRIER_TAC; ALL_TAC]) tms;;

let ORBL_GL_MUL = prove
 (`!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
              ring_matrix_mul r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let ORBL_GL_ID = prove
 (`!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
              ring_matrix_1 r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices by their entries.                                          *)
(* ------------------------------------------------------------------------- *)

let ORBL_RING_MATRIX_ENTRIES = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c
     ==> c$1$1 IN ring_carrier r /\ c$1$2 IN ring_carrier r /\
         c$2$1 IN ring_carrier r /\ c$2$2 IN ring_carrier r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2]);;

let ORBL_MAT2_SPAN_MAT2 = prove
 (`!(r:A ring) c1 c2 c3 c4 a b.
     c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
     c3 IN ring_carrier r /\ c4 IN ring_carrier r /\
     a IN ring_carrier r /\ b IN ring_carrier r
     ==> ring_matrix_add r (ring_matrix_scalar r a)
           (ring_matrix_mul r (ring_matrix_scalar r b)
                              (ring_mat2 c1 c2 c3 c4)) =
         ring_mat2 (ring_add r a (ring_mul r b c1)) (ring_mul r b c2)
                   (ring_mul r b c3) (ring_add r a (ring_mul r b c4))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0] THEN
  REWRITE_TAC[RING_MATRIX_ADD_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* The tactic for identities between elements a 1 + b c: entries, then the   *)
(* four polynomial identities.                                               *)

let ORBL_SPAN_TAC =
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
  ASM_SIMP_TAC[ORBL_MAT2_SPAN_MAT2; RING_ADD; RING_SUB; RING_MUL; RING_NEG;
               RING_0; RING_1] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_SUB; RING_MUL; RING_NEG;
               RING_0; RING_1] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_ADD_MAT2;
              RING_MAT2_EQ; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN RING_TAC;;

let ORBL_MAT2_SPAN_COMPONENT = prove
 (`!(r:A ring) (c:A^2^2) a b.
     ring_matrix r c /\ a IN ring_carrier r /\ b IN ring_carrier r
     ==> (ring_matrix_add r (ring_matrix_scalar r a)
            (ring_matrix_mul r (ring_matrix_scalar r b) c))$1$1 =
         ring_add r a (ring_mul r b (c$1$1)) /\
         (ring_matrix_add r (ring_matrix_scalar r a)
            (ring_matrix_mul r (ring_matrix_scalar r b) c))$1$2 =
         ring_mul r b (c$1$2)`,
  ORBL_SPAN_TAC);;

let ORBL_MAT2_SPAN_0 = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c
     ==> ring_matrix_scalar r (ring_0 r) =
         ring_matrix_add r (ring_matrix_scalar r (ring_0 r))
           (ring_matrix_mul r (ring_matrix_scalar r (ring_0 r)) c)`,
  ORBL_SPAN_TAC);;

let ORBL_MAT2_SPAN_1 = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c
     ==> ring_matrix_1 r =
         ring_matrix_add r (ring_matrix_scalar r (ring_1 r))
           (ring_matrix_mul r (ring_matrix_scalar r (ring_0 r)) c)`,
  ORBL_SPAN_TAC);;

let ORBL_MAT2_SPAN_SELF = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c
     ==> c =
         ring_matrix_add r (ring_matrix_scalar r (ring_0 r))
           (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r)) c)`,
  ORBL_SPAN_TAC);;

let ORBL_MAT2_SPAN_NEG = prove
 (`!(r:A ring) (c:A^2^2) a b.
     ring_matrix r c /\ a IN ring_carrier r /\ b IN ring_carrier r
     ==> ring_matrix_map (ring_neg r)
          (ring_matrix_add r (ring_matrix_scalar r a)
            (ring_matrix_mul r (ring_matrix_scalar r b) c)) =
         ring_matrix_add r (ring_matrix_scalar r (ring_neg r a))
           (ring_matrix_mul r (ring_matrix_scalar r (ring_neg r b)) c)`,
  ORBL_SPAN_TAC);;

let ORBL_MAT2_SPAN_ADD = prove
 (`!(r:A ring) (c:A^2^2) a b a' b'.
     ring_matrix r c /\ a IN ring_carrier r /\ b IN ring_carrier r /\
     a' IN ring_carrier r /\ b' IN ring_carrier r
     ==> ring_matrix_add r
          (ring_matrix_add r (ring_matrix_scalar r a)
            (ring_matrix_mul r (ring_matrix_scalar r b) c))
          (ring_matrix_add r (ring_matrix_scalar r a')
            (ring_matrix_mul r (ring_matrix_scalar r b') c)) =
         ring_matrix_add r (ring_matrix_scalar r (ring_add r a a'))
           (ring_matrix_mul r (ring_matrix_scalar r (ring_add r b b')) c)`,
  ORBL_SPAN_TAC);;

(* The theorem of Cayley and Hamilton for 2 x 2 matrices, c c = tr(c) c -    *)
(* det(c) 1. (The product of two elements a 1 + b c is MAT2_ALGEBRA_MUL of   *)
(* Library/mat2_algebra.ml.)                                                 *)

let ORBL_MAT2_CAYLEY_HAMILTON = prove
 (`!(r:A ring) (c:A^2^2).
     ring_matrix r c
     ==> ring_matrix_add r (ring_matrix_mul r c c)
           (ring_matrix_scalar r (ring_matrix_det r c)) =
         ring_matrix_mul r (ring_matrix_scalar r (ring_matrix_trace r c)) c`,
  ORBL_SPAN_TAC);;

(* The image of a 1 + b c under a ring homomorphism, entrywise.              *)

let ORBL_MAT2_SPAN_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (c:A^2^2) a b.
     ring_homomorphism (r,r') f /\ ring_matrix r c /\
     a IN ring_carrier r /\ b IN ring_carrier r
     ==> ring_matrix_map f
          (ring_matrix_add r (ring_matrix_scalar r a)
            (ring_matrix_mul r (ring_matrix_scalar r b) c)) =
         ring_matrix_add r' (ring_matrix_scalar r' (f a))
           (ring_matrix_mul r' (ring_matrix_scalar r' (f b))
                               (ring_matrix_map f c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `f:A->B`; `ring_matrix_scalar r a:A^2^2`;
    `ring_matrix_mul r (ring_matrix_scalar r b) (c:A^2^2)`]
   RING_MATRIX_MAP_ADD) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `f:A->B`; `ring_matrix_scalar r b:A^2^2`;
    `c:A^2^2`] RING_MATRIX_MAP_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
   (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Units: the entry c12 of an elliptic matrix over a field is a unit, and    *)
(* units, regular semisimple matrices and the property "c12 is a unit" go    *)
(* over to the image under every ring homomorphism.                          *)
(* ------------------------------------------------------------------------- *)

let ORBL_ELLIPTIC_ENTRY_UNIT = prove
 (`!(k:A ring) (c:A^2^2).
     field k /\ c IN gl2_elliptic_cell k ==> ring_unit k (c$1$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBL_RING_MATRIX_ENTRIES) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`(c:A^2^2)$1$1`; `(c:A^2^2)$2$2`] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  MATCH_MP_TAC(RING_RULE
   `!(r:A ring) x y z.
       x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
       ==> ring_sub r (ring_mul r x y) (ring_mul r (ring_0 r) z) =
           ring_mul r x y`) THEN
  ASM_REWRITE_TAC[]);;

let ORBL_REGULAR_SEMISIMPLE_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (c:A^2^2).
     ring_homomorphism (r,r') f /\ ring_matrix r c /\
     ring_unit r (ring_sub r (ring_pow r (ring_matrix_trace r c) 2)
                    (ring_mul r (ring_of_num r 4) (ring_matrix_det r c)))
     ==> ring_unit r'
          (ring_sub r' (ring_pow r' (ring_matrix_trace r' (ring_matrix_map f
            c)) 2)
             (ring_mul r' (ring_of_num r' 4)
                (ring_matrix_det r' (ring_matrix_map f c))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `c:A^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `c:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `f:A->B`;
    `ring_sub r (ring_pow r (ring_matrix_trace r (c:A^2^2)) 2)
                (ring_mul r (ring_of_num r 4) (ring_matrix_det r c))`]
   RING_UNIT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBL_RING_HOMOMORPHISM_CLAUSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
               RING_MATRIX_TRACE_IN_CARRIER]);;

let ORBL_ENTRY_UNIT_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (c:A^2^2).
     ring_homomorphism (r,r') f /\ ring_unit r (c$1$2)
     ==> ring_unit r' ((ring_matrix_map f c:B^2^2)$1$2)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The evaluation: for a ring homomorphism j : r -> s and a root th in s of  *)
(* the characteristic polynomial of c (transported by j) there is a ring     *)
(* homomorphism of r + r c into s that is j on the scalars and maps c to th, *)
(* provided the entry c12 is a unit (then the coefficients a, b of a 1 + b c *)
(* are determined: b = x12 / c12, a = x11 - b c11).                          *)
(* ------------------------------------------------------------------------- *)

let ORBL_MAT2_ALGEBRA_EVAL = prove
 (`!(r:A ring) (s:B ring) (j:A->B) (c:A^2^2) th.
     ring_homomorphism (r,s) j /\ ring_matrix r c /\ ring_unit r (c$1$2) /\
     th IN ring_carrier s /\
     ring_mul s th th =
     ring_sub s (ring_mul s (j(ring_matrix_trace r c)) th)
                (j(ring_matrix_det r c))
     ==> ?e. ring_homomorphism (mat2_algebra r c,s) e /\
             (!a b. a IN ring_carrier r /\ b IN ring_carrier r
                    ==> e(ring_matrix_add r (ring_matrix_scalar r a)
                           (ring_matrix_mul r (ring_matrix_scalar r b) c)) =
                        ring_add s (j a) (ring_mul s (j b) th))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBL_RING_MATRIX_ENTRIES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBL_RING_HOMOMORPHISM_CLAUSES) THEN
  ABBREV_TAC
   `e = \x:A^2^2.
          ring_add s
           ((j:A->B)(ring_sub r (x$1$1)
               (ring_mul r (ring_div r (x$1$2) ((c:A^2^2)$1$2)) (c$1$1))))
           (ring_mul s (j(ring_div r (x$1$2) (c$1$2))) th)` THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ b IN ring_carrier r
          ==> (e:A^2^2->B)
               (ring_matrix_add r (ring_matrix_scalar r a)
                 (ring_matrix_mul r (ring_matrix_scalar r b) c)) =
              ring_add s ((j:A->B) a) (ring_mul s (j b) th)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "e" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ORBL_MAT2_SPAN_COMPONENT] THEN
    SUBGOAL_THEN
     `ring_div r (ring_mul r b ((c:A^2^2)$1$2)) (c$1$2) = b`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) b u w.
           b IN ring_carrier r /\ u IN ring_carrier r /\
           w IN ring_carrier r /\ ring_mul r u w = ring_1 r
           ==> ring_mul r (ring_mul r b u) w = b`) THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_RINV];
      ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) a b c1.
         a IN ring_carrier r /\ b IN ring_carrier r /\ c1 IN ring_carrier r
         ==> ring_sub r (ring_add r a (ring_mul r b c1)) (ring_mul r b c1) =
             a`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `e:A^2^2->B` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[ring_homomorphism] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:A^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] ORBL_MAT2_SPAN_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_ADD_LZERO];
    MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] ORBL_MAT2_SPAN_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_ADD_RZERO];
    X_GEN_TAC `x:A^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN ASM_SIMP_TAC[ORBL_MAT2_SPAN_NEG; RING_NEG] THEN
    MATCH_MP_TAC(RING_RULE
     `!(s:B ring) p q t.
         p IN ring_carrier s /\ q IN ring_carrier s /\ t IN ring_carrier s
         ==> ring_add s (ring_neg s p) (ring_mul s (ring_neg s q) t) =
             ring_neg s (ring_add s p (ring_mul s q t))`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
     (X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `b':A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))
    THEN ASM_SIMP_TAC[ORBL_MAT2_SPAN_ADD; RING_ADD] THEN
    MATCH_MP_TAC(RING_RULE
     `!(s:B ring) p q p' q' t.
         p IN ring_carrier s /\ q IN ring_carrier s /\
         p' IN ring_carrier s /\ q' IN ring_carrier s /\
         t IN ring_carrier s
         ==> ring_add s (ring_add s p p') (ring_mul s (ring_add s q q') t) =
             ring_add s (ring_add s p (ring_mul s q t))
                        (ring_add s p' (ring_mul s q' t))`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
     (X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `b':A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))
    THEN
    ORBL_CARRIER_ASSUME_TAC
     [`ring_mul r a a' IN ring_carrier (r:A ring)`;
      `ring_mul r b b' IN ring_carrier (r:A ring)`;
      `ring_mul r a b' IN ring_carrier (r:A ring)`;
      `ring_mul r a' b IN ring_carrier (r:A ring)`;
      `ring_mul r (ring_mul r b b') (ring_matrix_det r (c:A^2^2)) IN
       ring_carrier (r:A ring)`;
      `ring_mul r (ring_mul r b b') (ring_matrix_trace r (c:A^2^2)) IN
       ring_carrier (r:A ring)`;
      `ring_add r (ring_mul r a b') (ring_mul r a' b) IN
       ring_carrier (r:A ring)`;
      `ring_sub r (ring_mul r a a')
         (ring_mul r (ring_mul r b b') (ring_matrix_det r (c:A^2^2))) IN
       ring_carrier (r:A ring)`;
      `ring_add r (ring_add r (ring_mul r a b') (ring_mul r a' b))
         (ring_mul r (ring_mul r b b') (ring_matrix_trace r (c:A^2^2))) IN
       ring_carrier (r:A ring)`] THEN
    ASM_SIMP_TAC[MAT2_ALGEBRA_MUL; RING_MATRIX_DET;
                 RING_MATRIX_TRACE_IN_CARRIER] THEN
    MATCH_MP_TAC(RING_RULE
     `!(s:B ring) t p q p' q' u w.
         t IN ring_carrier s /\ p IN ring_carrier s /\
         q IN ring_carrier s /\ p' IN ring_carrier s /\
         q' IN ring_carrier s /\ u IN ring_carrier s /\
         w IN ring_carrier s /\
         ring_mul s t t = ring_sub s (ring_mul s u t) w
         ==> ring_add s
              (ring_sub s (ring_mul s p p')
                          (ring_mul s (ring_mul s q q') w))
              (ring_mul s
                (ring_add s (ring_add s (ring_mul s p q') (ring_mul s p' q))
                            (ring_mul s (ring_mul s q q') u)) t) =
             ring_mul s (ring_add s p (ring_mul s q t))
                        (ring_add s p' (ring_mul s q' t))`) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Every ring homomorphism out of r + r c maps c to a root of the            *)
(* characteristic polynomial of c (coefficients through the scalars).        *)
(* ------------------------------------------------------------------------- *)

let ORBL_MAT2_ALGEBRA_ROOT = prove
 (`!(r:A ring) (s:B ring) (c:A^2^2) (lam:A^2^2->B).
     ring_matrix r c /\ ring_homomorphism (mat2_algebra r c,s) lam
     ==> ring_mul s (lam c) (lam c) =
         ring_sub s
          (ring_mul s (lam(ring_matrix_scalar r (ring_matrix_trace r c)))
                      (lam c))
          (lam(ring_matrix_scalar r (ring_matrix_det r c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [4;5;6]) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar r (ring_matrix_trace r (c:A^2^2)):A^2^2) IN
    ring_carrier(mat2_algebra r c) /\
    (ring_matrix_scalar r (ring_matrix_det r c):A^2^2) IN
    ring_carrier(mat2_algebra r c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (c:A^2^2) c IN ring_carrier(mat2_algebra r c) /\
    ring_matrix_mul r
      (ring_matrix_scalar r (ring_matrix_trace r c):A^2^2) c IN
    ring_carrier(mat2_algebra r c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `c:A^2^2`;
                     `c:A^2^2`] RING_MUL);
      MP_TAC(ISPECL
       [`mat2_algebra (r:A ring) (c:A^2^2)`;
        `ring_matrix_scalar r (ring_matrix_trace r (c:A^2^2)):A^2^2`;
        `c:A^2^2`] RING_MUL)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `s:B ring`;
                 `lam:A^2^2->B`] ORBL_RING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] ORBL_MAT2_CAYLEY_HAMILTON) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `lam:A^2^2->B`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!(s:B ring) t w u.
       t IN ring_carrier s /\ w IN ring_carrier s /\ u IN ring_carrier s /\
       ring_add s (ring_mul s t t) w = ring_mul s u t
       ==> ring_mul s t t = ring_sub s (ring_mul s u t) w`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A ring endomorphism sm of r with sm(c) = c (entrywise) maps r + r c into  *)
(* itself.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBL_MAT2_ALGEBRA_MAP_CLOSED = prove
 (`!(r:A ring) (c:A^2^2) (sm:A->A) x.
     ring_homomorphism (r,r) sm /\ ring_matrix r c /\
     ring_matrix_map sm c = c /\
     x IN ring_carrier(mat2_algebra r c)
     ==> ring_matrix_map sm x IN ring_carrier(mat2_algebra r c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `(x:A^2^2) IN ring_carrier(mat2_algebra r c)` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`(sm:A->A) a`; `(sm:A->A) b`] THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `sm:A->A`; `c:A^2^2`; `a:A`; `b:A`]
    ORBL_MAT2_SPAN_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The twisted norm of an element of r + r c under a ring homomorphism e of  *)
(* r + r c: e(d sm(d) ... sm^(m-1)(d)) is the product of the e(sm^i(d)).     *)
(* ------------------------------------------------------------------------- *)

let ORBL_MAT2_ALGEBRA_SIGMA_NORM_POW = prove
 (`!(r:A ring) (s:B ring) (c:A^2^2) (sm:A->A) (e:A^2^2->B) d m.
     ring_homomorphism (r,r) sm /\ ring_matrix r c /\
     ring_matrix_map sm c = c /\
     ring_homomorphism (mat2_algebra r c,s) e /\
     d IN ring_carrier(mat2_algebra r c) /\
     d IN group_carrier(general_linear_group r)
     ==> sigma_norm_pow (general_linear_group r) (ring_matrix_map sm) m d IN
         ring_carrier(mat2_algebra r c) /\
         e(sigma_norm_pow (general_linear_group r) (ring_matrix_map sm) m d) =
         ring_product s {i | i < m} (\i. e(ITER i (ring_matrix_map sm) d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "one" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "mul" (el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN group_carrier(general_linear_group r)
              ==> ring_matrix_map (sm:A->A) x IN
                  group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `sm:A->A`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group r:(A^2^2)group,general_linear_group r)
     (ring_matrix_map (sm:A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN ring_carrier(mat2_algebra r c)
              ==> ring_matrix_map (sm:A->A) x IN
                  ring_carrier(mat2_algebra r c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`; `sm:A->A`; `x:A^2^2`]
      ORBL_MAT2_ALGEBRA_MAP_CLOSED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ITER i (ring_matrix_map (sm:A->A)) (d:A^2^2) IN
        ring_carrier(mat2_algebra r c) /\
        ITER i (ring_matrix_map sm) d IN
        group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; RING_PRODUCT_CLAUSES_NUMSEG_LT;
                ORBL_GL_ID] THEN
    USE_THEN "one" (SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group r) (ring_matrix_map (sm:A->A))
      (SUC m) (d:A^2^2) =
    ring_mul (mat2_algebra r c)
      (sigma_norm_pow (general_linear_group r) (ring_matrix_map sm) m d)
      (ITER m (ring_matrix_map sm) d)`
  SUBST1_TAC THENL
   [USE_THEN "mul" SUBST1_TAC THEN REWRITE_TAC[sigma_norm_pow] THEN
    MP_TAC(ISPECL
     [`general_linear_group (r:A ring):(A^2^2)group`;
      `ring_matrix_map (sm:A->A):A^2^2->A^2^2`; `m:num`; `d:A^2^2`]
     SIGMA_NORM_POW_COMMUTE) THEN
    ASM_REWRITE_TAC[ORBL_GL_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "mul" (K ALL_TAC) THEN REMOVE_THEN "one" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ITER m (ring_matrix_map (sm:A->A)) (d:A^2^2) IN
    ring_carrier(mat2_algebra r c)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `s:B ring`;
                 `e:A^2^2->B`] RING_HOMOMORPHISM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `(e:A^2^2->B) (ITER m (ring_matrix_map (sm:A->A)) (d:A^2^2)) IN
    ring_carrier s`
  (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `mat2_algebra (r:A ring) (c:A^2^2)` THEN ASM_REWRITE_TAC[]);;
(* ========================================================================= *)
(* 3. The quadratic matrix algebras L = k + k c and M = l + l h(c) of an     *)
(*    elliptic c, and the fibre of a finite prime v of k.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Galois group: two clauses of GALOIS_GROUP alone (rewriting with       *)
(* GALOIS_GROUP would also unfold the carrier).                              *)
(* ------------------------------------------------------------------------- *)

let ORBL_GALOIS_GROUP_ID = prove
 (`!(h:A->B) k l. group_id(galois_group(k,l) h) = I`,
  REWRITE_TAC[GALOIS_GROUP]);;

let ORBL_GALOIS_GROUP_MUL = prove
 (`!(h:A->B) k l. group_mul(galois_group(k,l) h) = (o)`,
  REWRITE_TAC[GALOIS_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The basic facts on L, M and the maps between k, l, L, M (from the         *)
(* theorems of Library/mat2_algebra.ml and FLT/cbd_orb_matalgebra.ml).       *)
(* ------------------------------------------------------------------------- *)

let ORBL_MAT2_ALGEBRA_SETUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) IN gl2_elliptic_cell (l:B ring)
     ==> ring_matrix k c /\ ring_matrix l (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) /\
         c IN group_carrier(general_linear_group k) /\
         (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) IN
           group_carrier(general_linear_group l) /\
         c IN ring_carrier (mat2_algebra (k:A ring) (c:A^2^2)) /\
         (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) IN ring_carrier
           (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))) /\
         ring_homomorphism (k,(mat2_algebra (k:A ring) (c:A^2^2)))
           (ring_matrix_scalar (k:A ring):A->A^2^2) /\
         ring_homomorphism (l,(mat2_algebra (l:B ring) (ring_matrix_map
           (h:A->B) (c:A^2^2)))) (ring_matrix_scalar (l:B ring):B->B^2^2) /\
         (!x. (ring_matrix_map (h:A->B):A^2^2->B^2^2) (ring_matrix_scalar k x)
           = ring_matrix_scalar l (h x)) /\
         ring_homomorphism (l,l) sg /\
         ring_homomorphism ((mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
           (c:A^2^2))),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
           (c:A^2^2)))) (\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
           (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) /\
         (!b. b IN ring_carrier l
              ==> ring_matrix_scalar l b IN ring_carrier (mat2_algebra (l:B
                ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) /\
         (!b. ring_matrix_map sg (ring_matrix_scalar l b:B^2^2) =
              ring_matrix_scalar l (sg b)) /\
         ring_matrix_map sg (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) =
           (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:A^2^2) IN group_carrier(general_linear_group k) /\
    (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) IN
      group_carrier(general_linear_group l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GL2_ELLIPTIC_CELL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (k:A ring) (c:A^2^2) /\ ring_matrix (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`l:B ring`; `(ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)`]
    MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `(ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)`]
    MAT2_ALGEBRA_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    MAT2_ALGEBRA_CYCLIC_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    DISCH_THEN(MP_TAC o SPEC `c:A^2^2` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The matrix cF of c over the fibre ring F of v: it is fixed by the twist,  *)
(* its entry (1,2) and its discriminant are units, and its trace and         *)
(* determinant are the images of those of c.                                 *)
(* ------------------------------------------------------------------------- *)

let ORBL_FIBRE_SETUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (v:A->bool).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ prime_ideal (ring_of_integers
       (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k})
     ==> ring_homomorphism (k,(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) (\x. finite_adele_map
       (ring_of_integers (k:A ring),k) I x (v:A->bool)) /\
         ring_homomorphism ((fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) (v:A->bool))),(completion_fibre (k:A
           ring,l:B ring) (h:A->B) (v:A->bool))) (completion_fibre_hom (k:A
           ring,l:B ring) (h:A->B) (v:A->bool)) /\
         ring_homomorphism ((completion_fibre (k:A ring,l:B ring) (h:A->B)
           (v:A->bool)),(completion_fibre (k:A ring,l:B ring) (h:A->B)
           (v:A->bool))) (sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)
           (sg:B->B)) /\
         ring_matrix (completion_fibre (k:A ring,l:B ring) (h:A->B)
           (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
           ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
           (ring_of_integers (k:A ring),k) I x (v:A->bool))
           (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) /\
         ring_matrix_map (sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)
           (sg:B->B)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
           ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
           (ring_of_integers (k:A ring),k) I x (v:A->bool))
           (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
           (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
           (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
           (ring_of_integers (k:A ring),k) I x (v:A->bool))
           (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) /\
         ring_unit (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
           ((ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
           (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
           (ring_of_integers (k:A ring),k) I x (v:A->bool))
           (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))$1$2) /\
         ring_unit (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      (ring_sub (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
        (ring_pow (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
        (ring_matrix_trace (completion_fibre (k:A ring,l:B ring) (h:A->B)
        (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
        (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
        (ring_of_integers (k:A ring),k) I x (v:A->bool))
        (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))) 2)
         (ring_mul (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
           (ring_of_num (completion_fibre (k:A ring,l:B ring) (h:A->B)
           (v:A->bool)) 4) (ring_matrix_det (completion_fibre (k:A ring,l:B
           ring) (h:A->B) (v:A->bool)) (ring_matrix_map (completion_fibre_hom
           (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x.
           finite_adele_map (ring_of_integers (k:A ring),k) I x (v:A->bool))
           (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))))) /\
         ring_matrix_trace (completion_fibre (k:A ring,l:B ring) (h:A->B)
           (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
           ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
           (ring_of_integers (k:A ring),k) I x (v:A->bool))
           (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
         (completion_fibre_hom (k:A ring,l:B ring) (h:A->B) (v:A->bool))
           (finite_adele_map (ring_of_integers k,k) I
                 (ring_matrix_trace k c) v) /\
         ring_matrix_det (completion_fibre (k:A ring,l:B ring) (h:A->B)
           (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
           ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
           (ring_of_integers (k:A ring),k) I x (v:A->bool))
           (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
         (completion_fibre_hom (k:A ring,l:B ring) (h:A->B) (v:A->bool))
           (finite_adele_map (ring_of_integers k,k) I
                 (ring_matrix_det k c) v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:A^2^2) IN group_carrier(general_linear_group k) /\
    ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
            ring_matrix_trace k c = ring_add k a b /\
            ring_matrix_det k c = ring_mul k a b)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GL2_ELLIPTIC_CELL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (k:A ring) (c:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (k:A ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_matrix (fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) (v:A->bool))) (ring_matrix_map (\x.
    finite_adele_map (ring_of_integers (k:A ring),k) I x (v:A->bool))
    (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (completion_fibre (k:A ring,l:B ring) (h:A->B)
    (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
    (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
    (ring_of_integers (k:A ring),k) I x (v:A->bool))
    (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (v:A->bool)))` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:((num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    MATCH_MP_TAC SIGMA_TENSOR_COMPLETION_FIBRE_HOM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBL_ENTRY_UNIT_MAP THEN EXISTS_TAC
      `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBL_ENTRY_UNIT_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBL_ELLIPTIC_ENTRY_UNIT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBL_REGULAR_SEMISIMPLE_MAP THEN EXISTS_TAC
      `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBL_REGULAR_SEMISIMPLE_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `c:A^2^2`] GL2_ELLIPTIC_REGULAR_SEMISIMPLE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN
    REWRITE_TAC[number_field] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (v:A->bool)))`; `(completion_fibre (k:A ring,l:B ring) (h:A->B)
      (v:A->bool))`; `(completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
      (v:A->bool))`; `(ring_matrix_map (\x. finite_adele_map (ring_of_integers
      (k:A ring),k) I x (v:A->bool))
      (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)`]
      RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))`; `(\x. finite_adele_map
      (ring_of_integers (k:A ring),k) I x (v:A->bool))`; `c:A^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (v:A->bool)))`; `(completion_fibre (k:A ring,l:B ring) (h:A->B)
      (v:A->bool))`; `(completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
      (v:A->bool))`; `(ring_matrix_map (\x. finite_adele_map (ring_of_integers
      (k:A ring),k) I x (v:A->bool))
      (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)`]
      RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))`; `(\x. finite_adele_map
      (ring_of_integers (k:A ring),k) I x (v:A->bool))`; `c:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The preimage of a set of integers of M under the generator SX of the      *)
(* Galois group of M over L, written with the entrywise sg.                  *)
(* ------------------------------------------------------------------------- *)

let ORBL_SX_PREIMAGE = prove
 (`!(l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) P.
     {a | a IN ring_carrier (ring_of_integers (mat2_algebra (l:B ring)
       (ring_matrix_map (h:A->B) (c:A^2^2)))) /\
          (if a IN ring_carrier (mat2_algebra (l:B ring) (ring_matrix_map
            (h:A->B) (c:A^2^2))) then ring_matrix_map sg a else a) IN P} =
     {y | y IN ring_carrier (ring_of_integers (mat2_algebra (l:B ring)
       (ring_matrix_map (h:A->B) (c:A^2^2)))) /\ ring_matrix_map (sg:B->B) y IN
       P}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:B^2^2` THEN
  ASM_CASES_TAC `(a:B^2^2) IN ring_carrier (ring_of_integers (mat2_algebra (l:B
    ring) (ring_matrix_map (h:A->B) (c:A^2^2))))` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:B^2^2) IN ring_carrier (mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))` (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The primes of M above v (through k -> l -> M) and the generator SX.       *)
(* ------------------------------------------------------------------------- *)

let ORBL_SX_PRIME_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (v:A->bool).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) IN gl2_elliptic_cell (l:B ring) /\ prime_ideal
       (ring_of_integers (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k})
     ==> number_field (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
       (c:A^2^2))) /\
         ring_homomorphism (k,(mat2_algebra (l:B ring) (ring_matrix_map
           (h:A->B) (c:A^2^2)))) ((ring_matrix_scalar (l:B ring):B->B^2^2) o
           (h:A->B)) /\
         (\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
           (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) IN
                group_carrier(galois_group ((mat2_algebra (k:A ring)
                (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                (c:A^2^2)))) (ring_matrix_map (h:A->B):A^2^2->B^2^2)) /\
         (\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
           (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) IN
                group_carrier(galois_group (k,(mat2_algebra (l:B ring)
                (ring_matrix_map (h:A->B) (c:A^2^2)))) ((ring_matrix_scalar
                (l:B ring):B->B^2^2) o (h:A->B))) /\
         (!P. (prime_ideal (ring_of_integers (mat2_algebra (l:B ring)
           (ring_matrix_map (h:A->B) (c:A^2^2)))) P /\ IMAGE
           ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B)) (v:A->bool)
           SUBSET P)
              ==> ~(P = {ring_0 (mat2_algebra (l:B ring) (ring_matrix_map
                (h:A->B) (c:A^2^2)))}) /\
                  IMAGE h v SUBSET {b | b IN ring_carrier(ring_of_integers (l:B
                    ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P} /\
                  prime_ideal (ring_of_integers (mat2_algebra (l:B ring)
                    (ring_matrix_map (h:A->B) (c:A^2^2)))) {y | y IN
                    ring_carrier (ring_of_integers (mat2_algebra (l:B ring)
                    (ring_matrix_map (h:A->B) (c:A^2^2)))) /\ ring_matrix_map
                    (sg:B->B) y IN P} /\
                  IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B)) v
                    SUBSET {y | y IN ring_carrier (ring_of_integers
                    (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                    (c:A^2^2)))) /\ ring_matrix_map (sg:B->B) y IN P} /\
                  ~({y | y IN ring_carrier (ring_of_integers (mat2_algebra (l:B
                    ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) /\
                    ring_matrix_map (sg:B->B) y IN P} = {ring_0 (mat2_algebra
                    (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))}) /\
                  IMAGE (\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
                    (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) {y | y IN ring_carrier
                (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map
                (h:A->B) (c:A^2^2)))) /\ ring_matrix_map (sg:B->B) y IN P} =
                P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    MAT2_ALGEBRA_CYCLIC_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [1;5]) THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,(mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))) ((ring_matrix_scalar (l:B
    ring):B->B^2^2) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> (h:A->B) x IN ring_carrier l /\ (sg:B->B) (h x) = h x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ORBL_HOM_CARRIER_TAC `k:A ring`;
      MP_TAC(ISPECL [`h:A->B`; `sg:B->B`; `k:A ring`; `l:B ring`; `x:A`]
        GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) IN
                group_carrier(galois_group (k:A ring,(mat2_algebra (l:B ring)
                (ring_matrix_map (h:A->B) (c:A^2^2)))) ((ring_matrix_scalar
                (l:B ring):B->B^2^2) o (h:A->B)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
      check (fun th -> not (is_forall (concl th)))) THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B^2^2->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(mat2_algebra (l:B ring) (ring_matrix_map
    (h:A->B) (c:A^2^2)))`; `((ring_matrix_scalar (l:B ring):B->B^2^2) o
    (h:A->B))`; `v:A->bool`; `P:B^2^2->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `(mat2_algebra (l:B ring) (ring_matrix_map
    (h:A->B) (c:A^2^2)))`; `((ring_matrix_scalar (l:B ring):B->B^2^2) o
    (h:A->B))`; `(\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`; `v:A->bool`;
                 `P:B^2^2->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM; RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[prime_fibre; IN_ELIM_THM; ORBL_SX_PREIMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
        PRIME_IMP_RING_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
      UNDISCH_TAC `IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B))
        v SUBSET (P:B^2^2->bool)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `(mat2_algebra (l:B ring) (ring_matrix_map
      (h:A->B) (c:A^2^2)))`; `((ring_matrix_scalar (l:B ring):B->B^2^2) o
      (h:A->B))`; `v:A->bool`; `{y | y IN ring_carrier (ring_of_integers
      (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) /\
      ring_matrix_map (sg:B->B) y IN P}`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* The evaluations of the fibre algebra F + F cF at the primes P of M above  *)
(* v: ring homomorphisms into the completions of M that are the natural map  *)
(* on the coefficients and send cF to the image of h(c).                     *)
(* ------------------------------------------------------------------------- *)

let ORBL_FIBRE_EVAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (v:A->bool).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) IN gl2_elliptic_cell (l:B ring) /\ prime_ideal
       (ring_of_integers (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k})
     ==> ?evl:((B^2^2->bool)->
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
       ((num->B^2^2->bool)#(num->B^2^2->bool)->bool)).
           !P. (prime_ideal (ring_of_integers (mat2_algebra (l:B ring)
             (ring_matrix_map (h:A->B) (c:A^2^2)))) P /\ IMAGE
             ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B)) (v:A->bool)
             SUBSET P)
               ==> ring_homomorphism ((mat2_algebra (completion_fibre (k:A
                 ring,l:B ring) (h:A->B) (v:A->bool)) (ring_matrix_map
                 (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
                 (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
                 (ring_of_integers (k:A ring),k) I x (v:A->bool))
                 (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))),
                 (fraction_ring(adic_completion_ring (ring_of_integers
                 (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                 (c:A^2^2)))) P))) (evl P) /\
                   evl P (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
                     ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x.
                     finite_adele_map (ring_of_integers (k:A ring),k) I x
                     (v:A->bool))
                     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
                     (finite_adele_map ((ring_of_integers (mat2_algebra (l:B
                     ring) (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra
                     (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) I
                     (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) P) /\
                   (!a b. a IN ring_carrier (completion_fibre (k:A ring,l:B
                     ring) (h:A->B) (v:A->bool)) /\ b IN ring_carrier
                     (completion_fibre (k:A ring,l:B ring) (h:A->B)
                     (v:A->bool))
                          ==> evl P (ring_matrix_add (completion_fibre (k:A
                            ring,l:B ring) (h:A->B) (v:A->bool))
                            (ring_matrix_scalar (completion_fibre (k:A ring,l:B
                            ring) (h:A->B) (v:A->bool)) a)
       (ring_matrix_mul (completion_fibre (k:A ring,l:B ring) (h:A->B)
         (v:A->bool)) (ring_matrix_scalar (completion_fibre (k:A ring,l:B ring)
         (h:A->B) (v:A->bool)) b) (ring_matrix_map (completion_fibre_hom (k:A
         ring,l:B ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x.
         finite_adele_map (ring_of_integers (k:A ring),k) I x (v:A->bool))
         (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))) =
                              ring_add (fraction_ring(adic_completion_ring
                                (ring_of_integers (mat2_algebra (l:B ring)
                                (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
                               ((adic_completion_field_hom (ring_of_integers
                                 (l:B ring),(ring_of_integers (mat2_algebra
                                 (l:B ring) (ring_matrix_map (h:A->B)
                                 (c:A^2^2))))) (ring_matrix_scalar (l:B
                                 ring):B->B^2^2)
          {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P} P) (a {b | b IN
            ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P}))
                               (ring_mul (fraction_ring(adic_completion_ring
                                 (ring_of_integers (mat2_algebra (l:B ring)
                                 (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
                                 ((adic_completion_field_hom (ring_of_integers
                                   (l:B ring),(ring_of_integers (mat2_algebra
                                   (l:B ring) (ring_matrix_map (h:A->B)
                                   (c:A^2^2))))) (ring_matrix_scalar (l:B
                                   ring):B->B^2^2)
          {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P} P) (b {b | b IN
            ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P}))
                                 (finite_adele_map ((ring_of_integers
                                   (mat2_algebra (l:B ring) (ring_matrix_map
                                   (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B
                                   ring) (ring_matrix_map (h:A->B) (c:A^2^2))))
                                   I (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)
                                   P)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `v:A->bool`] ORBL_FIBRE_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    MAT2_ALGEBRA_CYCLIC_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,(mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))) ((ring_matrix_scalar (l:B
    ring):B->B^2^2) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ORBL_HOM_CARRIER_TAC `k:A ring`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!P. (prime_ideal (ring_of_integers (mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))) P /\ IMAGE ((ring_matrix_scalar
     (l:B ring):B->B^2^2) o (h:A->B)) (v:A->bool) SUBSET P)
        ==> ?e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
          ((num->B^2^2->bool)#(num->B^2^2->bool)->bool).
              ring_homomorphism ((mat2_algebra (completion_fibre (k:A ring,l:B
                ring) (h:A->B) (v:A->bool)) (ring_matrix_map
                (completion_fibre_hom (k:A ring,l:B ring) (h:A->B) (v:A->bool))
                (ring_matrix_map (\x. finite_adele_map (ring_of_integers (k:A
                ring),k) I x (v:A->bool))
                (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))),
                (fraction_ring(adic_completion_ring (ring_of_integers
                (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))))
                P))) e /\
              e (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
                (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
                (ring_of_integers (k:A ring),k) I x (v:A->bool))
                (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
                (finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
                (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
                (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map
                (h:A->B) (c:A^2^2):B^2^2) P) /\
              (!a b. a IN ring_carrier (completion_fibre (k:A ring,l:B ring)
                (h:A->B) (v:A->bool)) /\ b IN ring_carrier (completion_fibre
                (k:A ring,l:B ring) (h:A->B) (v:A->bool))
                     ==> e (ring_matrix_add (completion_fibre (k:A ring,l:B
                       ring) (h:A->B) (v:A->bool)) (ring_matrix_scalar
                       (completion_fibre (k:A ring,l:B ring) (h:A->B)
                       (v:A->bool)) a)
       (ring_matrix_mul (completion_fibre (k:A ring,l:B ring) (h:A->B)
         (v:A->bool)) (ring_matrix_scalar (completion_fibre (k:A ring,l:B ring)
         (h:A->B) (v:A->bool)) b) (ring_matrix_map (completion_fibre_hom (k:A
         ring,l:B ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x.
         finite_adele_map (ring_of_integers (k:A ring),k) I x (v:A->bool))
         (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))) =
                         ring_add (fraction_ring(adic_completion_ring
                           (ring_of_integers (mat2_algebra (l:B ring)
                           (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
                          ((adic_completion_field_hom (ring_of_integers (l:B
                            ring),(ring_of_integers (mat2_algebra (l:B ring)
                            (ring_matrix_map (h:A->B) (c:A^2^2)))))
                            (ring_matrix_scalar (l:B ring):B->B^2^2)
          {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P} P) (a {b | b IN
            ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P}))
                          (ring_mul (fraction_ring(adic_completion_ring
                            (ring_of_integers (mat2_algebra (l:B ring)
                            (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
                            ((adic_completion_field_hom (ring_of_integers (l:B
                              ring),(ring_of_integers (mat2_algebra (l:B ring)
                              (ring_matrix_map (h:A->B) (c:A^2^2)))))
                              (ring_matrix_scalar (l:B ring):B->B^2^2)
          {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P} P) (b {b | b IN
            ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P}))
                            (finite_adele_map ((ring_of_integers (mat2_algebra
                              (l:B ring) (ring_matrix_map (h:A->B)
                              (c:A^2^2)))),(mat2_algebra (l:B ring)
                              (ring_matrix_map (h:A->B) (c:A^2^2)))) I
                              (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) P)))`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  X_GEN_TAC `P:B^2^2->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(mat2_algebra (l:B ring) (ring_matrix_map
    (h:A->B) (c:A^2^2)))`; `((ring_matrix_scalar (l:B ring):B->B^2^2) o
    (h:A->B))`; `v:A->bool`; `P:B^2^2->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `Q = {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P}` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))`; `h:A->B`; `(ring_matrix_scalar (l:B ring):B->B^2^2)`;
     `v:A->bool`;
    `Q:B->bool`; `P:B^2^2->bool`] COMPLETION_FIBRE_TOWER_EVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
        PRIME_IMP_RING_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
      UNDISCH_TAC `IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B))
        v SUBSET (P:B^2^2->bool)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
    (c:A^2^2)))`; `(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
    (c:A^2^2)))`; `I:B^2^2->B^2^2`; `P:B^2^2->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_I]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
    (c:A^2^2):B^2^2) P) IN ring_carrier (fraction_ring(adic_completion_ring
    (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
    (c:A^2^2)))) P))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))`; `(fraction_ring(adic_completion_ring (ring_of_integers
     (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))`;
     `(\a:B^2^2. finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))) I a (P:B^2^2->bool))`;
     `(ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
     (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
     (finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
     (c:A^2^2):B^2^2) P) (finite_adele_map ((ring_of_integers (mat2_algebra
     (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
     (c:A^2^2):B^2^2) P) =
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers
      (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
     (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
       (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
       (finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
         (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
         (ring_matrix_map (h:A->B) (c:A^2^2)))) I
         (ring_matrix_scalar l ((h:A->B) (ring_matrix_trace k (c:A^2^2))))
         P)
       (finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
         (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
         (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
         (c:A^2^2):B^2^2) P))
     (finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
       (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
       (ring_matrix_map (h:A->B) (c:A^2^2)))) I
       (ring_matrix_scalar l ((h:A->B) (ring_matrix_det k (c:A^2^2)))) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(fraction_ring(adic_completion_ring
     (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))) P))`; `(ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)`;
     `(\a:B^2^2. finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))) I a (P:B^2^2->bool))`]
      ORBL_MAT2_ALGEBRA_ROOT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (mat2_algebra (l:B
     ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))`;
     `\z:((B->bool)->(num->B->bool)#(num->B->bool)->bool).
     (adic_completion_field_hom (ring_of_integers (l:B ring),(ring_of_integers
     (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))))
     (ring_matrix_scalar (l:B ring):B->B^2^2) Q P) (z Q)`; `(ring_matrix_map
     (completion_fibre_hom (k:A ring,l:B ring) (h:A->B) (v:A->bool))
     (ring_matrix_map (\x. finite_adele_map (ring_of_integers (k:A ring),k) I x
     (v:A->bool)) (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`;
     `(finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
     (c:A^2^2):B^2^2) P)`]
   ORBL_MAT2_ALGEBRA_EVAL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
    ((num->B^2^2->bool)#(num->B^2^2->bool)->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
    `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
    (v:A->bool)) (ring_matrix_map (\x. finite_adele_map (ring_of_integers (k:A
    ring),k) I x (v:A->bool))
    (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`]
    ORBL_MAT2_SPAN_SELF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[RING_0; RING_1] THEN
  MP_TAC(ISPECL [`(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (mat2_algebra (l:B
    ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))`;
    `\z:((B->bool)->(num->B->bool)#(num->B->bool)->bool).
    (adic_completion_field_hom (ring_of_integers (l:B ring),(ring_of_integers
    (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))))
    (ring_matrix_scalar (l:B ring):B->B^2^2) Q P) (z Q)`]
    ORBL_RING_HOMOMORPHISM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 1 (CONJUNCTS th); el 2 (CONJUNCTS th)]) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_LZERO]);;
(* ------------------------------------------------------------------------- *)
(* The evaluations are compatible with the twists: the entrywise twist of    *)
(* the fibre algebra corresponds to the transport by SX between the          *)
(* completions of M. With ORBL_FIBRE_EVAL this is the homomorphism of the    *)
(* fibre algebra F + F cF into the fibre of M over v, compatible with the    *)
(* twists (bijectivity is not needed below and not proved).                  *)
(* ------------------------------------------------------------------------- *)

let ORBL_FIBRE_BRIDGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (v:A->bool).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) IN gl2_elliptic_cell (l:B ring) /\ prime_ideal
       (ring_of_integers (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k})
     ==> ?evl:((B^2^2->bool)->
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
       ((num->B^2^2->bool)#(num->B^2^2->bool)->bool)).
           !P. (prime_ideal (ring_of_integers (mat2_algebra (l:B ring)
             (ring_matrix_map (h:A->B) (c:A^2^2)))) P /\ IMAGE
             ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B)) (v:A->bool)
             SUBSET P)
               ==> ring_homomorphism ((mat2_algebra (completion_fibre (k:A
                 ring,l:B ring) (h:A->B) (v:A->bool)) (ring_matrix_map
                 (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
                 (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
                 (ring_of_integers (k:A ring),k) I x (v:A->bool))
                 (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))),
                 (fraction_ring(adic_completion_ring (ring_of_integers
                 (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                 (c:A^2^2)))) P))) (evl P) /\
                   evl P (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
                     ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x.
                     finite_adele_map (ring_of_integers (k:A ring),k) I x
                     (v:A->bool))
                     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
                     (finite_adele_map ((ring_of_integers (mat2_algebra (l:B
                     ring) (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra
                     (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) I
                     (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) P) /\
                   (!x. x IN ring_carrier (mat2_algebra (completion_fibre (k:A
                     ring,l:B ring) (h:A->B) (v:A->bool)) (ring_matrix_map
                     (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
                     (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
                     (ring_of_integers (k:A ring),k) I x (v:A->bool))
                     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))
                        ==> evl P (ring_matrix_map (sigma_tensor (k:A ring,l:B
                          ring) (h:A->B) (v:A->bool) (sg:B->B)) x) =
                            (adic_completion_field_hom ((ring_of_integers
                              (mat2_algebra (l:B ring) (ring_matrix_map
                              (h:A->B) (c:A^2^2)))),(ring_of_integers
                              (mat2_algebra (l:B ring) (ring_matrix_map
                              (h:A->B) (c:A^2^2))))) (\x:B^2^2. if x IN
                              ring_carrier(mat2_algebra (l:B ring)
                              (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) {y | y IN ring_carrier
                (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map
                (h:A->B) (c:A^2^2)))) /\ ring_matrix_map (sg:B->B) y IN P} P)
                (evl {y | y IN ring_carrier (ring_of_integers (mat2_algebra
                (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) /\
                ring_matrix_map (sg:B->B) y IN P} x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `v:A->bool`] ORBL_FIBRE_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `evl:((B^2^2->bool)->
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
    ((num->B^2^2->bool)#(num->B^2^2->bool)->bool))` THEN
  DISCH_THEN(LABEL_TAC "ev") THEN
  X_GEN_TAC `P:B^2^2->bool` THEN STRIP_TAC THEN
  USE_THEN "ev" (MP_TAC o SPEC `P:B^2^2->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fP"))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `v:A->bool`] ORBL_FIBRE_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `v:A->bool`] ORBL_SX_PRIME_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:B^2^2->bool` o
    check (fun th -> is_forall(concl th) &&
                     type_of(fst(dest_forall(concl th))) = `:B^2^2->bool`))
                       THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `P' = {y | y IN ring_carrier (ring_of_integers (mat2_algebra (l:B
    ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) /\ ring_matrix_map (sg:B->B) y
    IN P}` THEN
  ABBREV_TAC `Q = {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
          (ring_matrix_scalar l b:B^2^2) IN P}` THEN
  STRIP_TAC THEN
  (* the primes Q of l below P and Q' = sg^-1 Q below P' *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))`; `h:A->B`; `(ring_matrix_scalar (l:B ring):B->B^2^2)`;
     `v:A->bool`;
    `Q:B->bool`; `P:B^2^2->bool`] COMPLETION_FIBRE_TOWER_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `ARB:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`; `Q:B->bool`]
      SIGMA_TENSOR_COMPONENT_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Q' = {b | b IN ring_carrier(ring_of_integers (l:B ring)) /\
    (sg:B->B) b IN Q}` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0;1;2;3]) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))`; `(ring_matrix_scalar (l:B ring):B->B^2^2)`; `sg:B->B`;
     `(\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map
     (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`; `P:B^2^2->bool`;
    `P':B^2^2->bool`; `Q:B->bool`; `Q':B->bool`]
    ADIC_COMPLETION_FIELD_HOM_SQUARE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ORBL_SX_PREIMAGE] THEN
    X_GEN_TAC `b:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))`; `h:A->B`; `(ring_matrix_scalar (l:B ring):B->B^2^2)`;
     `v:A->bool`;
    `Q':B->bool`; `P':B^2^2->bool`] COMPLETION_FIBRE_TOWER_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [2;3]) THEN
  (* the evaluation at P' *)
  USE_THEN "ev" (MP_TAC o SPEC `P':B^2^2->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fP'"))) THEN
  (* the transport by SX from the completion at P' to that at P *)
  MP_TAC(ISPECL [`(ring_matrix_map (h:A->B):A^2^2->B^2^2)`; `(mat2_algebra (k:A
    ring) (c:A^2^2))`; `(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
    (c:A^2^2)))`; `(\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`]
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`(ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2))))`; `(ring_of_integers (mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2))))`; `(\x:B^2^2. if x IN
     ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`; `P':B^2^2->bool`;
                `P:B^2^2->bool`]
   ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`(fraction_ring(adic_completion_ring (ring_of_integers (mat2_algebra (l:B
     ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P'))`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (mat2_algebra (l:B
     ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))`;
     `(adic_completion_field_hom ((ring_of_integers (mat2_algebra (l:B ring)
     (ring_matrix_map (h:A->B) (c:A^2^2)))),(ring_of_integers (mat2_algebra
     (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))))) (\x:B^2^2. if x IN
     ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) P' P)`]
                ORBL_RING_HOMOMORPHISM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [4;6]) THEN
  SUBGOAL_THEN `(adic_completion_field_hom ((ring_of_integers (mat2_algebra
    (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))),(ring_of_integers
    (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))))) (\x:B^2^2.
    if x IN ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
    (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) P' P) (finite_adele_map
                ((ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map
                (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring) (ring_matrix_map
                (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
                (c:A^2^2):B^2^2) P') = (finite_adele_map ((ring_of_integers
                (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                (c:A^2^2)))),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                (c:A^2^2)))) I (ring_matrix_map (h:A->B) (c:A^2^2):B^2^2) P)`
                ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B ring)
       (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
       (h:A->B):A^2^2->B^2^2)`; `(\x:B^2^2. if x IN ring_carrier(mat2_algebra
       (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`;
      `finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
        (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
        (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
        (c:A^2^2):B^2^2)`;
      `P':B^2^2->bool`; `P:B^2^2->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B
      ring) (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
      (h:A->B):A^2^2->B^2^2)`] FINITE_ADELE_GALOIS_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B
      ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)` o
      CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
    (c:A^2^2):B^2^2) P') IN ring_carrier (fraction_ring(adic_completion_ring
    (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
    (c:A^2^2)))) P'))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))`; `(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))`; `I:B^2^2->B^2^2`; `P':B^2^2->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_I]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o SPEC `(ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)` o
      MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:((B->bool)->(num->B->bool)#(num->B->bool)->bool). z IN ring_carrier
     (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
        ==> z (Q':B->bool) IN ring_carrier (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) Q')) /\
            (adic_completion_field_hom (ring_of_integers (l:B
              ring),(ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map
              (h:A->B) (c:A^2^2))))) (ring_matrix_scalar (l:B ring):B->B^2^2)
              Q' P') (z Q') IN ring_carrier (fraction_ring(adic_completion_ring
              (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map
              (h:A->B) (c:A^2^2)))) P')) /\
            (sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B)) z
              IN ring_carrier (completion_fibre (k:A ring,l:B ring) (h:A->B)
              (v:A->bool)) /\
            (sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B)) z
              Q =
            adic_completion_field_hom
             (ring_of_integers l,ring_of_integers l) sg Q' Q (z Q')`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
     DISCH_TAC THEN
    SUBGOAL_THEN `(z:((B->bool)->(num->B->bool)#(num->B->bool)->bool))
      (Q':B->bool) IN ring_carrier (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) Q'))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPLETION_FIBRE_COMPONENT THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC
       `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
       check (fun th -> can (find_term (fun t -> t = `P':B^2^2->bool`))
                            (concl th) &&
                        is_abs(rand(concl th)))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
        `(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
        `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`; `Q:B->bool`]
          SIGMA_TENSOR_COMPONENT_PREIMAGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* the computation *)
  MP_TAC(ISPECL [`(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
    `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
    (v:A->bool)) (ring_matrix_map (\x. finite_adele_map (ring_of_integers (k:A
    ring),k) I x (v:A->bool))
    (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`] MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC
    `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    (X_CHOOSE_THEN `b:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL [`(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
    `(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
    `(sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B))`;
    `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
    (v:A->bool)) (ring_matrix_map (\x. finite_adele_map (ring_of_integers (k:A
    ring),k) I x (v:A->bool))
    (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`;
    `a:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
    `b:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
    ORBL_MAT2_SPAN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "fP" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "fP'" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL]);;
(* ========================================================================= *)
(* 4. The finite primes (step Q4): if c is at v a norm up to conjugacy over  *)
(*    the fibre ring, then the image of c in the completion of L at a prime  *)
(*    p above v is a local norm from the completion of M at a prime above p. *)
(* ========================================================================= *)

let ORB_NORM_LOCAL_FINITE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (v:A->bool)
   (p:A^2^2->bool).
   number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
   galois_extension(k,l) h /\
   sg IN group_carrier(galois_group(k,l) h) /\
   subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
   c IN gl2_elliptic_cell k /\ (ring_matrix_map h:A^2^2->B^2^2) c IN
     gl2_elliptic_cell l /\
   prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
   prime_ideal (ring_of_integers (mat2_algebra k c:(A^2^2)ring)) p /\
   IMAGE (ring_matrix_scalar k) v SUBSET p /\
   (?(d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
     (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     d IN group_carrier (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\ y IN
       group_carrier (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\
     ring_matrix_map (completion_fibre_hom (k,l) h v) ((ring_matrix_map (\x.
       finite_adele_map (ring_of_integers k,k) I x v)
       (c):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
     group_mul (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
       (group_inv (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) (y))
       (group_mul (general_linear_group(completion_fibre (k,l) h
         v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
         (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h
         v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
         (ring_matrix_map (sigma_tensor (k,l) h v sg)) (extension_degree(k,l)
         h) (d)) (y)))
   ==> ?P y. prime_ideal (ring_of_integers (mat2_algebra l (ring_matrix_map h
     c):(B^2^2)ring)) P /\
             IMAGE (ring_matrix_map h:A^2^2->B^2^2) p SUBSET P /\
             y IN ring_carrier
                   (fraction_ring(adic_completion_ring (ring_of_integers
                     (mat2_algebra l (ring_matrix_map h c):(B^2^2)ring)) P)) /\
             algebra_norm
              (fraction_ring(adic_completion_ring (ring_of_integers
                (mat2_algebra k c:(A^2^2)ring)) p),
               fraction_ring(adic_completion_ring (ring_of_integers
                 (mat2_algebra l (ring_matrix_map h c):(B^2^2)ring)) P))
              (adic_completion_field_hom
                (ring_of_integers (mat2_algebra k
                  c:(A^2^2)ring),ring_of_integers (mat2_algebra l
                  (ring_matrix_map h c):(B^2^2)ring)) (ring_matrix_map
                  h:A^2^2->B^2^2) p P) y =
             finite_adele_map (ring_of_integers (mat2_algebra k
               c:(A^2^2)ring),(mat2_algebra k c:(A^2^2)ring)) I c p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `v:A->bool`] ORBL_FIBRE_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    MAT2_ALGEBRA_CYCLIC_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0;1;2;3;4;5;6]) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `v:A->bool`] ORBL_SX_PRIME_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "fib" (el 4 (CONJUNCTS th))) THEN
  (* an exact norm d that commutes with cF, hence lies in F + F cF *)
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                `c:A^2^2`] ORB_NORM_FIBRE_COMMUTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` STRIP_ASSUME_TAC)
    THEN
  SUBGOAL_THEN `(d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
    ring_carrier (mat2_algebra (completion_fibre (k:A ring,l:B ring) (h:A->B)
    (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
    (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
    (ring_of_integers (k:A ring),k) I x (v:A->bool))
    (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(completion_fibre (k:A ring,l:B ring) (h:A->B)
     (v:A->bool))`; `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
     (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
     (ring_of_integers (k:A ring),k) I x (v:A->bool))
     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`] MAT2_ALGEBRA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`(completion_fibre (k:A ring,l:B ring) (h:A->B)
      (v:A->bool))`; `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
      (ring_of_integers (k:A ring),k) I x (v:A->bool))
      (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`;
      `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
      GL2_REGULAR_SEMISIMPLE_CENTRALIZER) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN ring_carrier (mat2_algebra (completion_fibre (k:A ring,l:B ring)
     (h:A->B) (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
     ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
     (ring_of_integers (k:A ring),k) I x (v:A->bool))
     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))
          ==> ITER i (ring_matrix_map (sigma_tensor (k:A ring,l:B ring)
            (h:A->B) (v:A->bool) (sg:B->B))) x IN ring_carrier (mat2_algebra
            (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
            (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
            (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
            (ring_of_integers (k:A ring),k) I x (v:A->bool))
            (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`(completion_fibre (k:A ring,l:B ring) (h:A->B)
      (v:A->bool))`; `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
      (ring_of_integers (k:A ring),k) I x (v:A->bool))
      (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`; `(sigma_tensor
      (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B))`;
                   `ITER i (ring_matrix_map (sigma_tensor (k:A ring,l:B ring)
                     (h:A->B) (v:A->bool) (sg:B->B)))
                     (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`]
      ORBL_MAT2_ALGEBRA_MAP_CLOSED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the evaluations at the primes of M above v *)
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `v:A->bool`] ORBL_FIBRE_BRIDGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `evl:((B^2^2->bool)-> ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
     -> ((num->B^2^2->bool)#(num->B^2^2->bool)->bool))`
   (LABEL_TAC "ev")) THEN
  (* a prime P of M above p; it lies above v *)
  MP_TAC(ISPECL [`k:A ring`; `(mat2_algebra (k:A ring) (c:A^2^2))`;
    `(ring_matrix_scalar (k:A ring):A->A^2^2)`; `v:A->bool`; `p:A^2^2->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B
    ring) (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
    (h:A->B):A^2^2->B^2^2)`; `p:A^2^2->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B)) v
    SUBSET (P:B^2^2->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar l ((h:A->B) x):B^2^2) =
      (ring_matrix_map (h:A->B):A^2^2->B^2^2) (ring_matrix_scalar k x)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `!(f:A->B) (j:B->C) s t u x.
          IMAGE f s SUBSET t /\ IMAGE j t SUBSET u /\ x IN s
                    ==> j (f x) IN u`) THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `p:A^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B
    ring) (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
    (h:A->B):A^2^2->B^2^2)`; `p:A^2^2->bool`; `P:B^2^2->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the finite adele of M that carries the evaluations above v *)
  ABBREV_TAC
   `wad:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
     ((B^2^2->bool)-> (num->B^2^2->bool)#(num->B^2^2->bool)->bool)) =
      \x. RESTRICTION {R | prime_ideal (ring_of_integers (mat2_algebra (l:B
        ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) R /\ ~(R = {ring_0
        (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
        (c:A^2^2))))})}
           (\R. if IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o (h:A->B))
             v SUBSET R then (evl:((B^2^2->bool)->
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
             ((num->B^2^2->bool)#(num->B^2^2->bool)->bool))) R x
                else ring_0 (fraction_ring(adic_completion_ring
                  (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map
                  (h:A->B) (c:A^2^2)))) R)))` THEN
  SUBGOAL_THEN
   `!x R. x IN ring_carrier (mat2_algebra (completion_fibre (k:A ring,l:B ring)
     (h:A->B) (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
     ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
     (ring_of_integers (k:A ring),k) I x (v:A->bool))
     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))) /\ (prime_ideal
     (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))) R /\ IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o
     (h:A->B)) (v:A->bool) SUBSET R)
          ==> (wad:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
            ((B^2^2->bool)-> (num->B^2^2->bool)#(num->B^2^2->bool)->bool))) x R
            = (evl:((B^2^2->bool)->
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
            ((num->B^2^2->bool)#(num->B^2^2->bool)->bool))) R x`
  (LABEL_TAC "wv") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "wad" THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    USE_THEN "fib" (MP_TAC o SPEC `R:B^2^2->bool`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (mat2_algebra (completion_fibre (k:A ring,l:B ring)
     (h:A->B) (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
     ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x. finite_adele_map
     (ring_of_integers (k:A ring),k) I x (v:A->bool))
     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))
        ==> (wad:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
          ((B^2^2->bool)-> (num->B^2^2->bool)#(num->B^2^2->bool)->bool))) x IN
          ring_carrier(finite_adele_ring (ring_of_integers (mat2_algebra (l:B
          ring) (ring_matrix_map (h:A->B) (c:A^2^2)))))`
  (LABEL_TAC "wa") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "wad" THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `R:B^2^2->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `(mat2_algebra
        (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
        (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
        (v:A->bool)) (ring_matrix_map (\x. finite_adele_map (ring_of_integers
        (k:A ring),k) I x (v:A->bool))
        (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2)))` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ev" (MP_TAC o SPEC `R:B^2^2->bool`) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{R | (prime_ideal (ring_of_integers (mat2_algebra (l:B ring)
        (ring_matrix_map (h:A->B) (c:A^2^2)))) R /\ IMAGE ((ring_matrix_scalar
        (l:B ring):B->B^2^2) o (h:A->B)) (v:A->bool) SUBSET R)}` THEN CONJ_TAC
        THENL
       [MP_TAC(ISPECL [`k:A ring`; `(mat2_algebra (l:B ring) (ring_matrix_map
         (h:A->B) (c:A^2^2)))`; `((ring_matrix_scalar (l:B ring):B->B^2^2) o
         (h:A->B))`; `v:A->bool`]
          NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
        ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
        GEN_REWRITE_TAC I [SUBSET] THEN
        REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN
        X_GEN_TAC `R:B^2^2->bool` THEN
        ASM_CASES_TAC `IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o
          (h:A->B)) v SUBSET (R:B^2^2->bool)` THEN
        ASM_REWRITE_TAC[] THENL [SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_0 THEN
        REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]]];
    ALL_TAC] THEN
  (* the Galois conjugates of the adele and the twists of the fibre algebra *)
  SUBGOAL_THEN `!i. ITER i (\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B
    ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) IN group_carrier
                (galois_group ((mat2_algebra (k:A ring)
                (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                (c:A^2^2)))) (ring_matrix_map (h:A->B):A^2^2->B^2^2))`
                ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`(galois_group ((mat2_algebra (k:A ring)
      (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
      (c:A^2^2)))) (ring_matrix_map (h:A->B):A^2^2->B^2^2))`; `(\x:B^2^2. if x
      IN ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
      (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`; `i:num`] GROUP_POW)
                THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B
    ring) (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
    (h:A->B):A^2^2->B^2^2)`] FINITE_ADELE_GALOIS_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_action; ORBL_GALOIS_GROUP_ID; ORBL_GALOIS_GROUP_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2"))) THEN
  SUBGOAL_THEN
   `!i x R. x IN ring_carrier (mat2_algebra (completion_fibre (k:A ring,l:B
     ring) (h:A->B) (v:A->bool)) (ring_matrix_map (completion_fibre_hom (k:A
     ring,l:B ring) (h:A->B) (v:A->bool)) (ring_matrix_map (\x.
     finite_adele_map (ring_of_integers (k:A ring),k) I x (v:A->bool))
     (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))) /\ (prime_ideal
     (ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2)))) R /\ IMAGE ((ring_matrix_scalar (l:B ring):B->B^2^2) o
     (h:A->B)) (v:A->bool) SUBSET R)
            ==> finite_adele_transport ((ring_of_integers (mat2_algebra (l:B
              ring) (ring_matrix_map (h:A->B) (c:A^2^2)))),(ring_of_integers
              (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))))
              (ITER i (\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
              (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x))
                  ((wad:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
                    -> ((B^2^2->bool)->
                    (num->B^2^2->bool)#(num->B^2^2->bool)->bool))) x) R =
                (evl:((B^2^2->bool)->
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
                  ((num->B^2^2->bool)#(num->B^2^2->bool)->bool))) R (ITER i
                  (ring_matrix_map (sigma_tensor (k:A ring,l:B ring) (h:A->B)
                  (v:A->bool) (sg:B->B))) x)`
  (LABEL_TAC "tr") THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `ITER 0 (\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B
       ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) = I` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER; I_THM]; ALL_TAC] THEN
      USE_THEN "a1" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[ITER] THEN
      USE_THEN "wv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ITER (SUC i) (\x:B^2^2. if x IN ring_carrier(mat2_algebra
      (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) = (\x:B^2^2. if x IN
                ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
                (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x) o ITER i (\x:B^2^2. if x
                IN ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map
                (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM]; ALL_TAC] THEN
    USE_THEN "a2" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "fib" (MP_TAC o SPEC `R:B^2^2->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `R' = {y | y IN ring_carrier (ring_of_integers (mat2_algebra
      (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) /\ ring_matrix_map
      (sg:B->B) y IN R}` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B ring)
       (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
       (h:A->B):A^2^2->B^2^2)`; `(\x:B^2^2. if x IN ring_carrier(mat2_algebra
       (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`;
      `finite_adele_transport ((ring_of_integers (mat2_algebra (l:B ring)
        (ring_matrix_map (h:A->B) (c:A^2^2)))),(ring_of_integers (mat2_algebra
        (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))))) (ITER i (\x:B^2^2.
        if x IN ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
        (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x))
         ((wad:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
           ((B^2^2->bool)-> (num->B^2^2->bool)#(num->B^2^2->bool)->bool))) x)`;
      `R':B^2^2->bool`; `R:B^2^2->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
      `R':B^2^2->bool`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> t = `i:num`)) (concl th) &&
                       can (find_term (fun t -> is_var t &&
                               fst(dest_var t) = "wad")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ITER] THEN
    USE_THEN "ev" (MP_TAC o SPEC `R:B^2^2->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]);
    ALL_TAC] THEN
  (* the image of h(c) at P is a product over the Galois group *)
  SUBGOAL_THEN
   `?y. y IN ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers
     (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P)) /\
        (finite_adele_map ((ring_of_integers (mat2_algebra (l:B ring)
          (ring_matrix_map (h:A->B) (c:A^2^2)))),(mat2_algebra (l:B ring)
          (ring_matrix_map (h:A->B) (c:A^2^2)))) I (ring_matrix_map (h:A->B)
          (c:A^2^2):B^2^2) P) =
        adic_completion_field_hom ((ring_of_integers (mat2_algebra (k:A ring)
          (c:A^2^2))),(ring_of_integers (mat2_algebra (l:B ring)
          (ring_matrix_map (h:A->B) (c:A^2^2))))) (ring_matrix_map
          (h:A->B):A^2^2->B^2^2) p P
         (algebra_norm ((fraction_ring(adic_completion_ring (ring_of_integers
           (mat2_algebra (k:A ring) (c:A^2^2)))
           p)),(fraction_ring(adic_completion_ring (ring_of_integers
           (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P)))
           (adic_completion_field_hom ((ring_of_integers (mat2_algebra (k:A
             ring) (c:A^2^2))),(ring_of_integers (mat2_algebra (l:B ring)
             (ring_matrix_map (h:A->B) (c:A^2^2))))) (ring_matrix_map
             (h:A->B):A^2^2->B^2^2) p P) y)`
  MP_TAC THENL
   [USE_THEN "ev" (MP_TAC o SPEC `P:B^2^2->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL
     [`(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (mat2_algebra
       (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))`;
       `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
       (v:A->bool)) (ring_matrix_map (\x. finite_adele_map (ring_of_integers
       (k:A ring),k) I x (v:A->bool))
       (c:A^2^2):((num->A->bool)#(num->A->bool)->bool)^2^2))`; `(sigma_tensor
       (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B))`;
       `(evl:((B^2^2->bool)->
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
       ((num->B^2^2->bool)#(num->B^2^2->bool)->bool))) P`;
       `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
      `(extension_degree(k:A ring,l:B ring) h)`]
        ORBL_MAT2_ALGEBRA_SIGMA_NORM_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_product (fraction_ring(adic_completion_ring (ring_of_integers
       (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P)) {i |
       i < (extension_degree(k:A ring,l:B ring) h)}
        (\i. (evl:((B^2^2->bool)->
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
          ((num->B^2^2->bool)#(num->B^2^2->bool)->bool))) P (ITER i
          (ring_matrix_map (sigma_tensor (k:A ring,l:B ring) (h:A->B)
          (v:A->bool) (sg:B->B))) d)) =
      ring_product (fraction_ring(adic_completion_ring (ring_of_integers
        (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P))
        (group_carrier (galois_group ((mat2_algebra (k:A ring)
        (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
        (c:A^2^2)))) (ring_matrix_map (h:A->B):A^2^2->B^2^2)))
        (\f. finite_adele_transport ((ring_of_integers (mat2_algebra (l:B ring)
          (ring_matrix_map (h:A->B) (c:A^2^2)))),(ring_of_integers
          (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))))) f
          ((wad:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
          ((B^2^2->bool)-> (num->B^2^2->bool)#(num->B^2^2->bool)->bool))) d)
          P)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `finite_extension ((mat2_algebra (k:A ring)
       (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
       (c:A^2^2)))) (ring_matrix_map (h:A->B):A^2^2->B^2^2)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra
         (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
         (h:A->B):A^2^2->B^2^2)`] NUMBER_FIELD_TOWER_LAW) THEN
        ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(galois_group ((mat2_algebra (k:A ring)
        (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
        (c:A^2^2)))) (ring_matrix_map (h:A->B):A^2^2->B^2^2))`; `(\x:B^2^2. if
        x IN ring_carrier(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
        (c:A^2^2)))
              then ring_matrix_map (sg:B->B) x else x)`]
                FINITE_CYCLIC_GROUP_POWERS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
      SUBGOAL_THEN `CARD(group_carrier (galois_group ((mat2_algebra (k:A ring)
        (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
        (c:A^2^2)))) (ring_matrix_map (h:A->B):A^2^2->B^2^2))) =
        (extension_degree(k:A ring,l:B ring) h)` SUBST1_TAC THENL
       [MP_TAC(ISPECL [`(ring_matrix_map (h:A->B):A^2^2->B^2^2)`;
         `(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B ring)
         (ring_matrix_map (h:A->B) (c:A^2^2)))`] GALOIS_EXTENSION_EQ_CARD) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "inj")) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o snd)
      THEN ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `(extension_degree(k:A
          ring,l:B ring) h)` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "inj" (fun th -> REWRITE_TAC[GSYM th]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "tr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B ring)
       (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
       (h:A->B):A^2^2->B^2^2)`;
       `(wad:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2 ->
       ((B^2^2->bool)-> (num->B^2^2->bool)#(num->B^2^2->bool)->bool))) d`;
       `P:B^2^2->bool`]
     FINITE_IDELE_GALOIS_LOCAL_NORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "wa" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the completion map of L at p into M at P is injective *)
  DISCH_THEN(X_CHOOSE_THEN `y:((num->B^2^2->bool)#(num->B^2^2->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P:B^2^2->bool`;
    `y:((num->B^2^2->bool)#(num->B^2^2->bool)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_monomorphism ((fraction_ring(adic_completion_ring (ring_of_integers
     (mat2_algebra (k:A ring) (c:A^2^2)))
     p)),(fraction_ring(adic_completion_ring (ring_of_integers (mat2_algebra
     (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))) P)))
     (adic_completion_field_hom ((ring_of_integers (mat2_algebra (k:A ring)
       (c:A^2^2))),(ring_of_integers (mat2_algebra (l:B ring) (ring_matrix_map
       (h:A->B) (c:A^2^2))))) (ring_matrix_map (h:A->B):A^2^2->B^2^2) p P)`
       THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `(mat2_algebra (l:B
     ring) (ring_matrix_map (h:A->B) (c:A^2^2)))`; `(ring_matrix_map
     (h:A->B):A^2^2->B^2^2)`; `p:A^2^2->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o SPEC `c:A^2^2` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;
(* ========================================================================= *)
(* 5. The real places (step Q5): if c is at infinity a norm up to conjugacy  *)
(*    over the infinite adele ring, then c is positive at every real         *)
(*    embedding of L that has no real extension to M.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A real number that is not negative and not zero is positive.              *)
(* ------------------------------------------------------------------------- *)

let ORBL_COMPLEX_REAL_POS = prove
 (`!z. real z /\ &0 <= Re z /\ ~(z = Cx(&0)) ==> &0 < Re z`,
  GEN_TAC THEN REWRITE_TAC[real; COMPLEX_EQ; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The matrix cA of c over the infinite adele ring of l.                     *)
(* ------------------------------------------------------------------------- *)

let ORBL_ARCH_SETUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring)
     ==> ring_homomorphism ((infinite_adele_ring (l:B
       ring)),(infinite_adele_ring (l:B ring))) (infinite_adele_transport (l:B
       ring,l) (sg:B->B)) /\
         ring_matrix (infinite_adele_ring (l:B ring)) (ring_matrix_map
           (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (ring_matrix_map (infinite_adele_map (k:A ring))
           (c:A^2^2):((A->complex)->complex)^2^2)) /\
         ring_matrix_map (infinite_adele_transport (l:B ring,l) (sg:B->B))
           (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
           (h:A->B)) (ring_matrix_map (infinite_adele_map (k:A ring))
           (c:A^2^2):((A->complex)->complex)^2^2)) = (ring_matrix_map
           (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (ring_matrix_map (infinite_adele_map (k:A ring))
           (c:A^2^2):((A->complex)->complex)^2^2)) /\
         ring_unit (infinite_adele_ring (l:B ring)) ((ring_matrix_map
           (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (ring_matrix_map (infinite_adele_map (k:A ring))
           (c:A^2^2):((A->complex)->complex)^2^2))$1$2) /\
         ring_unit (infinite_adele_ring (l:B ring))
      (ring_sub (infinite_adele_ring (l:B ring)) (ring_pow (infinite_adele_ring
        (l:B ring)) (ring_matrix_trace (infinite_adele_ring (l:B ring))
        (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
        (h:A->B)) (ring_matrix_map (infinite_adele_map (k:A ring))
        (c:A^2^2):((A->complex)->complex)^2^2))) 2)
         (ring_mul (infinite_adele_ring (l:B ring)) (ring_of_num
           (infinite_adele_ring (l:B ring)) 4) (ring_matrix_det
           (infinite_adele_ring (l:B ring)) (ring_matrix_map
           (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (ring_matrix_map (infinite_adele_map (k:A ring))
           (c:A^2^2):((A->complex)->complex)^2^2))))) /\
         ring_matrix_trace (infinite_adele_ring (l:B ring)) (ring_matrix_map
           (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (ring_matrix_map (infinite_adele_map (k:A ring))
           (c:A^2^2):((A->complex)->complex)^2^2)) =
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (infinite_adele_map k (ring_matrix_trace k c)) /\
         ring_matrix_det (infinite_adele_ring (l:B ring)) (ring_matrix_map
           (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (ring_matrix_map (infinite_adele_map (k:A ring))
           (c:A^2^2):((A->complex)->complex)^2^2)) =
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
           (infinite_adele_map k (ring_matrix_det k c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:A^2^2) IN group_carrier(general_linear_group k) /\
    ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
            ring_matrix_trace k c = ring_add k a b /\
            ring_matrix_det k c = ring_mul k a b)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GL2_ELLIPTIC_CELL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (k:A ring) (c:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (k:A ring)`)) THEN
  ASSUME_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
    RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_matrix (infinite_adele_ring (k:A ring)) (ring_matrix_map
    (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (infinite_adele_ring (l:B ring)) (ring_matrix_map
    (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
    (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `(infinite_adele_ring (k:A
     ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `(infinite_adele_ring (k:A ring))` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:((A->complex)->complex)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      INFINITE_ADELE_BASECHANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBL_ENTRY_UNIT_MAP THEN EXISTS_TAC `(infinite_adele_ring (k:A
      ring))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBL_ENTRY_UNIT_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBL_ELLIPTIC_ENTRY_UNIT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBL_REGULAR_SEMISIMPLE_MAP THEN EXISTS_TAC
      `(infinite_adele_ring (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBL_REGULAR_SEMISIMPLE_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `c:A^2^2`] GL2_ELLIPTIC_REGULAR_SEMISIMPLE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN
    REWRITE_TAC[number_field] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(ISPECL [`(infinite_adele_ring (k:A ring))`; `(infinite_adele_ring
      (l:B ring))`; `(infinite_adele_transport (k:A ring,l:B ring) (h:A->B))`;
      `(ring_matrix_map (infinite_adele_map (k:A ring))
      (c:A^2^2):((A->complex)->complex)^2^2)`] RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_TRACE_MAP THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`(infinite_adele_ring (k:A ring))`; `(infinite_adele_ring
      (l:B ring))`; `(infinite_adele_transport (k:A ring,l:B ring) (h:A->B))`;
      `(ring_matrix_map (infinite_adele_map (k:A ring))
      (c:A^2^2):((A->complex)->complex)^2^2)`] RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_DET_MAP THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* A real embedding e of l over the real embedding gr of L (through k)       *)
(* gives a real embedding of M that extends gr: a 1 + b h(c) |-> e(a) +      *)
(* e(b) gr(c).                                                               *)
(* ------------------------------------------------------------------------- *)

let ORBL_REAL_EXTENSION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (gr:A^2^2->complex)
   (e:B->complex).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) IN gl2_elliptic_cell (l:B ring) /\
     gr IN real_embeddings (mat2_algebra (k:A ring) (c:A^2^2)) /\
     e IN (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
       ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
       (ring_matrix_scalar (k:A ring):A->A^2^2))))) /\
     (!y. y IN ring_carrier l ==> real(e y))
     ==> ?gx. gx IN ring_homomorphism_extensions
                     ((mat2_algebra (k:A ring) (c:A^2^2)),(mat2_algebra (l:B
                       ring) (ring_matrix_map (h:A->B)
                       (c:A^2^2))),complex_ring) ((ring_matrix_map
                       (h:A->B):A^2^2->B^2^2),gr) /\
              gx IN real_embeddings (mat2_algebra (l:B ring) (ring_matrix_map
                (h:A->B) (c:A^2^2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    MAT2_ALGEBRA_CYCLIC_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  (* gr is a ring homomorphism of L with real values *)
  SUBGOAL_THEN
   `ring_homomorphism ((mat2_algebra (k:A ring) (c:A^2^2)),complex_ring)
     (gr:A^2^2->complex) /\
    (!x. x IN ring_carrier (mat2_algebra (k:A ring) (c:A^2^2)) ==> real(gr x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(gr:A^2^2->complex) IN real_embeddings (mat2_algebra (k:A
     ring) (c:A^2^2))` THEN
    REWRITE_TAC[real_embeddings; complex_embeddings; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* e is a ring homomorphism of l that restricts to gr on k *)
  SUBGOAL_THEN
   `ring_homomorphism (l:B ring,complex_ring) (e:B->complex) /\
    (!x. x IN ring_carrier k
         ==> e((h:A->B) x) = (gr:A^2^2->complex) (ring_matrix_scalar k x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(e:B->complex) IN (ring_homomorphism_extensions (k:A ring,l:B
     ring,complex_ring) ((h:A->B),(RESTRICTION (ring_carrier (k:A ring))
     ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A ring):A->A^2^2)))))` THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field (l:B ring)`)) THEN
  (* the relation of gr(c) *)
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `c:A^2^2`;
                 `gr:A^2^2->complex`] ORBL_MAT2_ALGEBRA_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `complex_ring`; `e:B->complex`; `(ring_matrix_map (h:A->B)
     (c:A^2^2):B^2^2)`;
    `(gr:A^2^2->complex) c`] ORBL_MAT2_ALGEBRA_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    MATCH_MP_TAC ORBL_ELLIPTIC_ENTRY_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:B^2^2->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION (ring_carrier (mat2_algebra (l:B ring)
    (ring_matrix_map (h:A->B) (c:A^2^2)))) (e0:B^2^2->complex)` THEN
  SUBGOAL_THEN
   `ring_homomorphism ((mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
     (c:A^2^2))),complex_ring)
     (RESTRICTION (ring_carrier (mat2_algebra (l:B ring) (ring_matrix_map
       (h:A->B) (c:A^2^2)))) (e0:B^2^2->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `e0:B^2^2->complex` THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism_extensions; real_embeddings;
              complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
  THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* the extension property: on a 1 + b c *)
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      SUBST1_TAC(el 0 (CONJUNCTS th)) THEN
      ASSUME_TAC(el 4 (CONJUNCTS th)) THEN
      ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN
    SUBGOAL_THEN
     `(ring_matrix_map (h:A->B):A^2^2->B^2^2) (ring_matrix_add (k:A ring)
       (ring_matrix_scalar k a)
       (ring_matrix_mul k (ring_matrix_scalar k b) (c:A^2^2))) IN ring_carrier
         (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2)))`
    (fun th -> REWRITE_TAC[RESTRICTION; th]) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `(mat2_algebra
       (k:A ring) (c:A^2^2))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`; `a:A`; `b:A`]
      ORBL_MAT2_SPAN_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ORBL_HOM_CARRIER_TAC `k:A ring`; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar k a:A^2^2) IN ring_carrier (mat2_algebra (k:A ring)
       (c:A^2^2)) /\
      (ring_matrix_scalar k b:A^2^2) IN ring_carrier (mat2_algebra (k:A ring)
        (c:A^2^2))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ORBL_HOM_CARRIER_TAC `k:A ring`; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k (ring_matrix_scalar k b) (c:A^2^2) IN
      ring_carrier (mat2_algebra (k:A ring) (c:A^2^2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `ring_matrix_scalar
       k b:A^2^2`; `c:A^2^2`]
        RING_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(mat2_algebra (k:A ring) (c:A^2^2))`; `complex_ring`;
      `gr:A^2^2->complex`]
      ORBL_RING_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[el 4 (CONJUNCTS th); el 6 (CONJUNCTS th)]);
    (* real values *)
    X_GEN_TAC `y:B^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`l:B ring`; `(ring_matrix_map (h:A->B) (c:A^2^2):B^2^2)`]
      MAT2_ALGEBRA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B^2^2` o GEN_REWRITE_RULE I [EXTENSION] o
      CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN ASM_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[REAL_CNJ; CNJ_ADD; CNJ_MUL] THEN
    SUBGOAL_THEN
     `cnj((e:B->complex) a) = e a /\ cnj(e b) = e b /\
      cnj((gr:A^2^2->complex) c) = gr c`
    (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM REAL_CNJ] THEN ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The evaluations of the algebra A_l + A_l cA at the embeddings e of l      *)
(* above the restriction of gr to k: a 1 + b cA |-> a(e) + b(e) gr(c).       *)
(* ------------------------------------------------------------------------- *)

let ORBL_ARCH_EVAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (gr:A^2^2->complex).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) IN gl2_elliptic_cell (l:B ring) /\
     gr IN real_embeddings (mat2_algebra (k:A ring) (c:A^2^2))
     ==> ?evl:((B->complex)->((B->complex)->complex)^2^2->complex).
           !e. e IN (ring_homomorphism_extensions (k:A ring,l:B
             ring,complex_ring) ((h:A->B),(RESTRICTION (ring_carrier (k:A
             ring)) ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A
             ring):A->A^2^2)))))
               ==> ring_homomorphism ((mat2_algebra (infinite_adele_ring (l:B
                 ring)) (ring_matrix_map (infinite_adele_transport (k:A
                 ring,l:B ring) (h:A->B)) (ring_matrix_map (infinite_adele_map
                 (k:A ring))
                 (c:A^2^2):((A->complex)->complex)^2^2))),complex_ring) (evl e)
                 /\
                   evl e (ring_matrix_map (infinite_adele_transport (k:A
                     ring,l:B ring) (h:A->B)) (ring_matrix_map
                     (infinite_adele_map (k:A ring))
                     (c:A^2^2):((A->complex)->complex)^2^2)) = gr c /\
                   (!a b. a IN ring_carrier (infinite_adele_ring (l:B ring)) /\
                     b IN ring_carrier (infinite_adele_ring (l:B ring))
                          ==> evl e (ring_matrix_add (infinite_adele_ring (l:B
                            ring)) (ring_matrix_scalar (infinite_adele_ring
                            (l:B ring)) a)
       (ring_matrix_mul (infinite_adele_ring (l:B ring)) (ring_matrix_scalar
         (infinite_adele_ring (l:B ring)) b) (ring_matrix_map
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
         (ring_matrix_map (infinite_adele_map (k:A ring))
         (c:A^2^2):((A->complex)->complex)^2^2)))) = a e + b e * gr c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_ARCH_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism ((mat2_algebra (k:A ring) (c:A^2^2)),complex_ring)
     (gr:A^2^2->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(gr:A^2^2->complex) IN real_embeddings (mat2_algebra (k:A
     ring) (c:A^2^2))` THEN
    REWRITE_TAC[real_embeddings; complex_embeddings; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `c:A^2^2`;
                 `gr:A^2^2->complex`] ORBL_MAT2_ALGEBRA_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
     ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
     (ring_matrix_scalar (k:A ring):A->A^2^2)))))
        ==> ?ee:((B->complex)->complex)^2^2->complex.
              ring_homomorphism ((mat2_algebra (infinite_adele_ring (l:B ring))
                (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
                (h:A->B)) (ring_matrix_map (infinite_adele_map (k:A ring))
                (c:A^2^2):((A->complex)->complex)^2^2))),complex_ring) ee /\
              ee (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
                (h:A->B)) (ring_matrix_map (infinite_adele_map (k:A ring))
                (c:A^2^2):((A->complex)->complex)^2^2)) = (gr:A^2^2->complex) c
                /\
              (!a b. a IN ring_carrier (infinite_adele_ring (l:B ring)) /\ b IN
                ring_carrier (infinite_adele_ring (l:B ring))
                     ==> ee (ring_matrix_add (infinite_adele_ring (l:B ring))
                       (ring_matrix_scalar (infinite_adele_ring (l:B ring)) a)
       (ring_matrix_mul (infinite_adele_ring (l:B ring)) (ring_matrix_scalar
         (infinite_adele_ring (l:B ring)) b) (ring_matrix_map
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
         (ring_matrix_map (infinite_adele_map (k:A ring))
         (c:A^2^2):((A->complex)->complex)^2^2)))) = a e + b e * gr c)`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(e:B->complex) IN complex_embeddings l /\
    (!x. x IN ring_carrier k
         ==> e((h:A->B) x) = (gr:A^2^2->complex) (ring_matrix_scalar k x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(e:B->complex) IN (ring_homomorphism_extensions (k:A ring,l:B
     ring,complex_ring) ((h:A->B),(RESTRICTION (ring_carrier (k:A ring))
     ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A ring):A->A^2^2)))))` THEN
    REWRITE_TAC[ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(infinite_adele_ring (l:B ring))`; `complex_ring`;
     `\z:((B->complex)->complex). z (e:B->complex)`; `(ring_matrix_map
     (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
     (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`;
    `(gr:A^2^2->complex) c`] ORBL_MAT2_ALGEBRA_EVAL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
                 INFINITE_ADELE_TRANSPORT_MAP_COMPONENT;
                 RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `ee:((B->complex)->complex)^2^2->complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(infinite_adele_ring (l:B ring))`; `(ring_matrix_map
    (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
    (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`]
    ORBL_MAT2_SPAN_SELF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[RING_0; RING_1] THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
  CONV_TAC COMPLEX_RING);;
(* ------------------------------------------------------------------------- *)
(* The norm equation at infinity, evaluated: gr(c) is the product over the   *)
(* embeddings e of l above the restriction of gr of the a(e) + b(e) gr(c).   *)
(* ------------------------------------------------------------------------- *)

let ORBL_ARCH_PRODUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (gr:A^2^2->complex)
   (a:((B->complex)->complex)) (b:((B->complex)->complex)) (e:B->complex).
     number_field (k:A ring) /\ number_field (l:B ring) /\
     ring_homomorphism(k,l) (h:A->B) /\ galois_extension(k,l) h /\
     (sg:B->B) IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     (c:A^2^2) IN gl2_elliptic_cell (k:A ring) /\ (ring_matrix_map (h:A->B)
       (c:A^2^2):B^2^2) IN gl2_elliptic_cell (l:B ring) /\
     gr IN real_embeddings (mat2_algebra (k:A ring) (c:A^2^2)) /\
     a IN ring_carrier (infinite_adele_ring (l:B ring)) /\ b IN ring_carrier
       (infinite_adele_ring (l:B ring)) /\
     (ring_matrix_add (infinite_adele_ring (l:B ring)) (ring_matrix_scalar
       (infinite_adele_ring (l:B ring)) a)
       (ring_matrix_mul (infinite_adele_ring (l:B ring)) (ring_matrix_scalar
         (infinite_adele_ring (l:B ring)) b) (ring_matrix_map
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
         (ring_matrix_map (infinite_adele_map (k:A ring))
         (c:A^2^2):((A->complex)->complex)^2^2)))) IN group_carrier
         (general_linear_group (infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\
     sigma_norm_pow (general_linear_group (infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
       (infinite_adele_transport (l:B ring,l) (sg:B->B))) (extension_degree(k:A
       ring,l:B ring) h) (ring_matrix_add (infinite_adele_ring (l:B ring))
       (ring_matrix_scalar (infinite_adele_ring (l:B ring)) a)
       (ring_matrix_mul (infinite_adele_ring (l:B ring)) (ring_matrix_scalar
         (infinite_adele_ring (l:B ring)) b) (ring_matrix_map
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
         (ring_matrix_map (infinite_adele_map (k:A ring))
         (c:A^2^2):((A->complex)->complex)^2^2)))) = (ring_matrix_map
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
         (ring_matrix_map (infinite_adele_map (k:A ring))
         (c:A^2^2):((A->complex)->complex)^2^2)) /\
     e IN (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
       ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
       (ring_matrix_scalar (k:A ring):A->A^2^2)))))
     ==> gr c = cproduct (ring_homomorphism_extensions (k:A ring,l:B
       ring,complex_ring) ((h:A->B),(RESTRICTION (ring_carrier (k:A ring))
       ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A ring):A->A^2^2)))))
       (\e:B->complex. (a:((B->complex)->complex)) e +
       (b:((B->complex)->complex)) e * (gr:A^2^2->complex) (c:A^2^2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_ARCH_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ITER i (sg:B->B) IN group_carrier (galois_group (k:A
    ring,l:B ring) (h:A->B))` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`(galois_group (k:A ring,l:B ring) (h:A->B))`;
     `sg:B->B`; `i:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER];
    ALL_TAC] THEN
  (* the embeddings above the restriction of gr *)
  SUBGOAL_THEN
   `!e. e IN (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
     ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
     (ring_matrix_scalar (k:A ring):A->A^2^2)))))
        ==> e IN complex_embeddings l /\
            e IN EXTENSIONAL (ring_carrier l) /\
            (!x. x IN ring_carrier k
                 ==> e((h:A->B) x) =
                     (gr:A^2^2->complex) (ring_matrix_scalar k x))`
  (LABEL_TAC "xe") THENL
   [REWRITE_TAC[ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e f. e IN (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
     ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
     (ring_matrix_scalar (k:A ring):A->A^2^2))))) /\ f IN group_carrier
     (galois_group (k:A ring,l:B ring) (h:A->B))
          ==> (!y. y IN ring_carrier l ==> f y IN ring_carrier l) /\
              RESTRICTION (ring_carrier l) (e o f) IN
                (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
                ((h:A->B),(RESTRICTION (ring_carrier (k:A ring))
                ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A
                ring):A->A^2^2)))))`
  (LABEL_TAC "xs") THENL
   [MAP_EVERY X_GEN_TAC [`e':B->complex`; `f:B->B`] THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`]
      GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `!y. y IN ring_carrier l ==> (f:B->B) y IN ring_carrier l`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN ORBL_HOM_CARRIER_TAC `l:B ring`;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `(e':B->complex) o (f:B->B)` THEN SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
       [ORBL_HOM_CARRIER_TAC `k:A ring`; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`; `x:A`]
        GALOIS_GROUP_FIXES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM]];
    ALL_TAC] THEN
  (* the evaluations *)
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                `gr:A^2^2->complex`] ORBL_ARCH_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `evl:((B->complex)->((B->complex)->complex)^2^2->complex)`
   (LABEL_TAC "ev")) THEN
  ABBREV_TAC `d:((B->complex)->complex)^2^2 = (ring_matrix_add
    (infinite_adele_ring (l:B ring)) (ring_matrix_scalar (infinite_adele_ring
    (l:B ring)) a)
       (ring_matrix_mul (infinite_adele_ring (l:B ring)) (ring_matrix_scalar
         (infinite_adele_ring (l:B ring)) b) (ring_matrix_map
         (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
         (ring_matrix_map (infinite_adele_map (k:A ring))
         (c:A^2^2):((A->complex)->complex)^2^2))))` THEN
  SUBGOAL_THEN `(d:((B->complex)->complex)^2^2) IN ring_carrier (mat2_algebra
    (infinite_adele_ring (l:B ring)) (ring_matrix_map (infinite_adele_transport
    (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map (infinite_adele_map (k:A
    ring)) (c:A^2^2):((A->complex)->complex)^2^2)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(infinite_adele_ring (l:B ring))`; `(ring_matrix_map
     (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
     (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`]
     MAT2_ALGEBRA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`a:((B->complex)->complex)`;
      `b:((B->complex)->complex)`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN ring_carrier (mat2_algebra (infinite_adele_ring (l:B ring))
     (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
     (ring_matrix_map (infinite_adele_map (k:A ring))
     (c:A^2^2):((A->complex)->complex)^2^2)))
          ==> ITER i (ring_matrix_map (infinite_adele_transport (l:B ring,l)
            (sg:B->B))) x IN ring_carrier (mat2_algebra (infinite_adele_ring
            (l:B ring)) (ring_matrix_map (infinite_adele_transport (k:A
            ring,l:B ring) (h:A->B)) (ring_matrix_map (infinite_adele_map (k:A
            ring)) (c:A^2^2):((A->complex)->complex)^2^2)))`
  (LABEL_TAC "cl") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`(infinite_adele_ring (l:B ring))`; `(ring_matrix_map
      (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
      (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`;
      `(infinite_adele_transport (l:B ring,l) (sg:B->B))`;
                   `ITER i (ring_matrix_map (infinite_adele_transport (l:B
                     ring,l) (sg:B->B))) (x:((B->complex)->complex)^2^2)`]
      ORBL_MAT2_ALGEBRA_MAP_CLOSED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the twist moves the embedding *)
  SUBGOAL_THEN
   `!e x. e IN (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
     ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
     (ring_matrix_scalar (k:A ring):A->A^2^2))))) /\ x IN ring_carrier
     (mat2_algebra (infinite_adele_ring (l:B ring)) (ring_matrix_map
     (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
     (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2)))
          ==> (evl:((B->complex)->((B->complex)->complex)^2^2->complex)) e
            (ring_matrix_map (infinite_adele_transport (l:B ring,l) (sg:B->B))
            x) =
              evl (RESTRICTION (ring_carrier l) (e o (sg:B->B))) x`
  (LABEL_TAC "tw") THENL
   [MAP_EVERY X_GEN_TAC [`e':B->complex`; `x:((B->complex)->complex)^2^2`] THEN
     STRIP_TAC THEN
    USE_THEN "xs" (MP_TAC o SPECL [`e':B->complex`; `sg:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "xe" (MP_TAC o SPEC `e':B->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`(infinite_adele_ring (l:B ring))`; `(ring_matrix_map
      (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
      (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`]
      MAT2_ALGEBRA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((B->complex)->complex)^2^2` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a':((B->complex)->complex)` (X_CHOOSE_THEN
      `b':((B->complex)->complex)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN
    MP_TAC(ISPECL [`(infinite_adele_ring (l:B ring))`; `(infinite_adele_ring
      (l:B ring))`; `(infinite_adele_transport (l:B ring,l) (sg:B->B))`;
      `(ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring) (h:A->B))
      (ring_matrix_map (infinite_adele_map (k:A ring))
      (c:A^2^2):((A->complex)->complex)^2^2))`; `a':((B->complex)->complex)`;
      `b':((B->complex)->complex)`]
      ORBL_MAT2_SPAN_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(infinite_adele_transport (l:B ring,l) (sg:B->B)) a' IN ring_carrier
       (infinite_adele_ring (l:B ring)) /\ (infinite_adele_transport (l:B
       ring,l) (sg:B->B)) b' IN ring_carrier (infinite_adele_ring (l:B ring))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ORBL_HOM_CARRIER_TAC `(infinite_adele_ring (l:B ring))`;
       ALL_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPEC `e':B->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    USE_THEN "ev" (MP_TAC o
      SPEC `RESTRICTION (ring_carrier l) ((e':B->complex) o (sg:B->B))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i e x. e IN (ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
     ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
     (ring_matrix_scalar (k:A ring):A->A^2^2))))) /\ x IN ring_carrier
     (mat2_algebra (infinite_adele_ring (l:B ring)) (ring_matrix_map
     (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
     (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2)))
            ==> (evl:((B->complex)->((B->complex)->complex)^2^2->complex)) e
              (ITER i (ring_matrix_map (infinite_adele_transport (l:B ring,l)
              (sg:B->B))) x) =
                evl (RESTRICTION (ring_carrier l) (e o ITER i (sg:B->B))) x`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THEN
    MAP_EVERY X_GEN_TAC [`e':B->complex`; `x:((B->complex)->complex)^2^2`] THEN
      STRIP_TAC THENL
     [REWRITE_TAC[ITER] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "xe" (MP_TAC o SPEC `e':B->complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM; ITER] THEN
      X_GEN_TAC `y:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ITER] THEN
    USE_THEN "tw" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "xs" (MP_TAC o SPECL [`e':B->complex`; `sg:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`RESTRICTION (ring_carrier l) ((e':B->complex) o (sg:B->B))`;
      `x:((B->complex)->complex)^2^2`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> t = `i:num`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "xs" (MP_TAC o SPECL [`e':B->complex`; `ITER i (sg:B->B)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM; ITER] THEN
    X_GEN_TAC `y:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the computation *)
  USE_THEN "xe" (MP_TAC o SPEC `e:B->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "ev" (MP_TAC o SPEC `e:B->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`(infinite_adele_ring (l:B ring))`; `complex_ring`; `(ring_matrix_map
     (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
     (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`;
     `(infinite_adele_transport (l:B ring,l) (sg:B->B))`;
     `(evl:((B->complex)->((B->complex)->complex)^2^2->complex)) e`;
     `d:((B->complex)->complex)^2^2`;
    `(extension_degree(k:A ring,l:B ring) h)`]
      ORBL_MAT2_ALGEBRA_SIGMA_NORM_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 th]) THEN
  SIMP_TAC[COMPLEX_RING_PRODUCT; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `(ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
     ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
     (ring_matrix_scalar (k:A ring):A->A^2^2))))) =
    ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
     ((h:A->B),RESTRICTION (ring_carrier k) ((e:B->complex) o h))`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION; o_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(\e:B->complex.
    (a:((B->complex)->complex)) e + (b:((B->complex)->complex)) e *
    (gr:A^2^2->complex) (c:A^2^2))`; `e:B->complex`]
    INFINITE_IDELE_GALOIS_NORM_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_adele_transport (k:A ring,l:B ring) (h:A->B)
      (infinite_idelic_norm (k,l) h (\e:B->complex. (a:((B->complex)->complex))
        e + (b:((B->complex)->complex)) e * (gr:A^2^2->complex) (c:A^2^2)))
        (e:B->complex) =
    cproduct
     (ring_homomorphism_extensions (k,l,complex_ring)
       (h,RESTRICTION (ring_carrier k) (e o h))) (\e:B->complex.
         (a:((B->complex)->complex)) e + (b:((B->complex)->complex)) e *
         (gr:A^2^2->complex) (c:A^2^2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_COMPONENT] THEN
    REWRITE_TAC[infinite_idelic_norm; RESTRICTION] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_COMPOSE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  (* the Galois group is the set of the powers of sg *)
  MP_TAC(ISPECL [`(galois_group (k:A ring,l:B ring) (h:A->B))`; `sg:B->B`]
    FINITE_CYCLIC_GROUP_POWERS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier (galois_group (k:A ring,l:B ring) (h:A->B)))
    = (extension_degree(k:A ring,l:B ring) h)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "inj")) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `(extension_degree(k:A ring,l:B
      ring) h)` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "inj" (fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  USE_THEN "it" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_COMPONENT] THEN
  USE_THEN "xs" (MP_TAC o SPECL [`e:B->complex`; `ITER i (sg:B->B)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "ev" (MP_TAC o
    SPEC `RESTRICTION (ring_carrier l) ((e:B->complex) o ITER i (sg:B->B))`)
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:((B->complex)->complex)`;
    `b:((B->complex)->complex)`] o CONJUNCT2 o CONJUNCT2)
  THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The theorem at the real places.                                           *)
(* ------------------------------------------------------------------------- *)

let ORB_NORM_LOCAL_REAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (gr:A^2^2->complex).
   number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
   galois_extension(k,l) h /\
   sg IN group_carrier(galois_group(k,l) h) /\
   subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
   c IN gl2_elliptic_cell k /\ (ring_matrix_map h:A^2^2->B^2^2) c IN
     gl2_elliptic_cell l /\
   (?(d:((B->complex)->complex)^2^2) (y:((B->complex)->complex)^2^2).
     d IN group_carrier (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) /\ y IN group_carrier
       (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) /\
     ring_matrix_map (\a. RESTRICTION (complex_embeddings l)
            (\e. a(RESTRICTION (ring_carrier k) (e o h)))) ((ring_matrix_map
              (infinite_adele_map k) (c):((A->complex)->complex)^2^2)) =
     group_mul (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) (group_inv
       (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) (y))
       (group_mul (general_linear_group(infinite_adele_ring
         l):(((B->complex)->complex)^2^2)group) (sigma_norm_pow
         (general_linear_group(infinite_adele_ring
         l):(((B->complex)->complex)^2^2)group) (ring_matrix_map (\z.
         RESTRICTION (complex_embeddings l)
            (\e. z(RESTRICTION (ring_carrier l) (e o sg)))))
              (extension_degree(k,l) h) (d)) (y))) /\
   gr IN real_embeddings (mat2_algebra k c:(A^2^2)ring) /\
   ring_homomorphism_extensions ((mat2_algebra k c:(A^2^2)ring),(mat2_algebra l
     (ring_matrix_map h c):(B^2^2)ring),complex_ring) ((ring_matrix_map
     h:A^2^2->B^2^2),gr) INTER
   real_embeddings (mat2_algebra l (ring_matrix_map h c):(B^2^2)ring) = {}
   ==> &0 < Re(gr c)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
    `gr:A^2^2->complex`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_MAT2_ALGEBRA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORBL_ARCH_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* an exact norm d that commutes with cA: d = a 1 + b cA *)
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    ORB_NORM_ARCH_COMMUTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:((B->complex)->complex)^2^2` MP_TAC) THEN
  SUBGOAL_THEN `(\a. RESTRICTION (complex_embeddings (l:B ring))
            (\e. a(RESTRICTION (ring_carrier (k:A ring)) (e o (h:A->B))))) =
              (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) /\ (\z.
              RESTRICTION (complex_embeddings (l:B ring))
            (\e. z(RESTRICTION (ring_carrier l) (e o (sg:B->B))))) =
              (infinite_adele_transport (l:B ring,l) (sg:B->B))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; infinite_adele_transport]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`(infinite_adele_ring (l:B ring))`; `(ring_matrix_map
    (infinite_adele_transport (k:A ring,l:B ring) (h:A->B)) (ring_matrix_map
    (infinite_adele_map (k:A ring)) (c:A^2^2):((A->complex)->complex)^2^2))`;
    `d:((B->complex)->complex)^2^2`]
    GL2_REGULAR_SEMISIMPLE_CENTRALIZER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:((B->complex)->complex)` (X_CHOOSE_THEN
    `b:((B->complex)->complex)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
  THEN
  (* gr is a ring homomorphism of L with real values *)
  UNDISCH_TAC `(gr:A^2^2->complex) IN real_embeddings (mat2_algebra (k:A ring)
    (c:A^2^2))` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[real_embeddings; complex_embeddings; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cnj((gr:A^2^2->complex) c) = gr c` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_CNJ] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `RESTRICTION (ring_carrier k) (cnj o (RESTRICTION (ring_carrier
    (k:A ring)) ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A
    ring):A->A^2^2)))) = (RESTRICTION (ring_carrier (k:A ring))
    ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A ring):A->A^2^2)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_CNJ] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the embeddings of l above the restriction of gr to k *)
  SUBGOAL_THEN `FINITE (ring_homomorphism_extensions (k:A ring,l:B
    ring,complex_ring) ((h:A->B),(RESTRICTION (ring_carrier (k:A ring))
    ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A ring):A->A^2^2)))))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `complex_embeddings (l:B ring)` THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((ring_homomorphism_extensions (k:A ring,l:B
    ring,complex_ring) ((h:A->B),(RESTRICTION (ring_carrier (k:A ring))
    ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A ring):A->A^2^2))))) = {})`
    MP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY THEN
    REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `(gr:A^2^2->complex) o (ring_matrix_scalar (k:A
        ring):A->A^2^2)` THEN SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `(mat2_algebra
        (k:A ring) (c:A^2^2))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `e0:B->complex`) THEN
  (* gr(c) is the product over these embeddings *)
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
    `gr:A^2^2->complex`; `a:((B->complex)->complex)`;
      `b:((B->complex)->complex)`; `e0:B->complex`]
   ORBL_ARCH_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  (* complex conjugation is a fixed point free involution of them *)
  MP_TAC(ISPECL [`(\e:B->complex. RESTRICTION (ring_carrier (l:B ring)) (cnj o
    e))`; `(\e:B->complex. (a:((B->complex)->complex)) e +
    (b:((B->complex)->complex)) e * (gr:A^2^2->complex) (c:A^2^2))`;
    `(ring_homomorphism_extensions (k:A ring,l:B ring,complex_ring)
    ((h:A->B),(RESTRICTION (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o
    (ring_matrix_scalar (k:A ring):A->A^2^2)))))`]
    CPRODUCT_CNJ_INVOLUTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:B->complex) IN complex_embeddings l` ASSUME_TAC THENL
     [UNDISCH_TAC `(e:B->complex) IN (ring_homomorphism_extensions (k:A
       ring,l:B ring,complex_ring) ((h:A->B),(RESTRICTION (ring_carrier (k:A
       ring)) ((gr:A^2^2->complex) o (ring_matrix_scalar (k:A
       ring):A->A^2^2)))))` THEN
      REWRITE_TAC[ring_homomorphism_extensions; complex_embeddings;
                  IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(RESTRICTION
       (ring_carrier (k:A ring)) ((gr:A^2^2->complex) o (ring_matrix_scalar
       (k:A ring):A->A^2^2)))`]
        COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `e:B->complex` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ_CNJ THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(SPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
        `gr:A^2^2->complex`; `e:B->complex`] ORBL_REAL_EXTENSION) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_CNJ] THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM `y:B` o check (is_eq o concl)) THEN
        ASM_REWRITE_TAC[RESTRICTION; o_THM];
        ALL_TAC] THEN
      UNDISCH_TAC
       `ring_homomorphism_extensions ((mat2_algebra (k:A ring)
         (c:A^2^2)),(mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
         (c:A^2^2))),complex_ring) ((ring_matrix_map (h:A->B):A^2^2->B^2^2),gr)
         INTER
        real_embeddings (mat2_algebra (l:B ring) (ring_matrix_map (h:A->B)
          (c:A^2^2))) = {}` THEN
      SET_TAC[];
      ASM_SIMP_TAC[INFINITE_ADELE_CNJ] THEN
      ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ORBL_COMPLEX_REAL_POS THEN ASM_REWRITE_TAC[] THEN
  (* gr(c) is not zero: det c is a unit *)
  SUBGOAL_THEN
   `~((gr:A^2^2->complex) (ring_matrix_scalar k (ring_matrix_det k (c:A^2^2)))
     =
      Cx(&0))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`(mat2_algebra (k:A ring) (c:A^2^2))`; `complex_ring`;
       `gr:A^2^2->complex`;
      `ring_matrix_scalar k (ring_matrix_det k (c:A^2^2)):A^2^2`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `c:A^2^2`;
                 `gr:A^2^2->complex`] ORBL_MAT2_ALGEBRA_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB] THEN
  CONV_TAC COMPLEX_RING);;
(* ========================================================================= *)
(* 6. The local-global principle (step Q6): an elliptic c that is at every   *)
(*    finite prime and at infinity a norm up to conjugacy is a norm.         *)
(* ========================================================================= *)

let ORB_NORM_CLASS_IMAGE_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2).
   number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
   galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
   sg IN group_carrier(galois_group(k,l) h) /\
   subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
   c IN gl2_elliptic_cell k /\
   (!v. prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
        ==> (?(d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
          (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     d IN group_carrier (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\ y IN
       group_carrier (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\
     ring_matrix_map (completion_fibre_hom (k,l) h v) ((ring_matrix_map (\x.
       finite_adele_map (ring_of_integers k,k) I x v)
       (c):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
     group_mul (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
       (group_inv (general_linear_group(completion_fibre (k,l) h
       v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) (y))
       (group_mul (general_linear_group(completion_fibre (k,l) h
         v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
         (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h
         v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
         (ring_matrix_map (sigma_tensor (k,l) h v sg)) (extension_degree(k,l)
         h) (d)) (y)))) /\
   (?(d:((B->complex)->complex)^2^2) (y:((B->complex)->complex)^2^2).
     d IN group_carrier (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) /\ y IN group_carrier
       (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) /\
     ring_matrix_map (\a. RESTRICTION (complex_embeddings l)
            (\e. a(RESTRICTION (ring_carrier k) (e o h)))) ((ring_matrix_map
              (infinite_adele_map k) (c):((A->complex)->complex)^2^2)) =
     group_mul (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) (group_inv
       (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group) (y))
       (group_mul (general_linear_group(infinite_adele_ring
         l):(((B->complex)->complex)^2^2)group) (sigma_norm_pow
         (general_linear_group(infinite_adele_ring
         l):(((B->complex)->complex)^2^2)group) (ring_matrix_map (\z.
         RESTRICTION (complex_embeddings l)
            (\e. z(RESTRICTION (ring_carrier l) (e o sg)))))
              (extension_degree(k,l) h) (d)) (y)))
   ==> ?d. d IN group_carrier(general_linear_group l:(B^2^2)group) /\
     is_norm_rep (k,l) h sg c d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN gl2_elliptic_cell k` THEN
    SIMP_TAC[IN_GL2_ELLIPTIC_CELL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (k:A ring) (c:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:A->B) (c:A^2^2) IN
    group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_map (h:A->B) (c:A^2^2) IN
      group_carrier(general_linear_group l)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* an exact norm suffices: the conjugator is the identity *)
  SUBGOAL_THEN
   `?d:B^2^2. d IN group_carrier(general_linear_group l) /\
              sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
                (extension_degree(k:A ring,l) h) d =
              ring_matrix_map h (c:A^2^2)`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[is_norm_rep] THEN
    EXISTS_TAC `group_id(general_linear_group (l:B ring)):B^2^2` THEN
    REWRITE_TAC[GROUP_ID; GROUP_INV_ID; GSYM ORBL_GL_MUL] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]] THEN
  ASM_CASES_TAC `ring_matrix_map (h:A->B) (c:A^2^2) IN gl2_elliptic_cell l`
  THENL
   [ALL_TAC;
    (* case B: the characteristic polynomial has a root in l *)
    MATCH_MP_TAC ORB_NORM_SPLIT_QUADRATIC THEN ASM_REWRITE_TAC[]] THEN
  (* case A: Hasse for the cyclic extension of the matrix algebras *)
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
    MAT2_ALGEBRA_CYCLIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,mat2_algebra k (c:A^2^2))
                      (ring_matrix_scalar k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC MAT2_ALGEBRA_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mat2_algebra (k:A ring) (c:A^2^2)`;
    `mat2_algebra (l:B ring) (ring_matrix_map (h:A->B) (c:A^2^2))`;
    `ring_matrix_map (h:A->B):A^2^2->B^2^2`; `c:A^2^2`]
   NUMBER_FIELD_HASSE_NORM_CYCLIC_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[cyclic_group] THEN
      EXISTS_TAC
       `\x:B^2^2. if x IN ring_carrier(mat2_algebra (l:B ring)
                                        (ring_matrix_map (h:A->B) (c:A^2^2)))
                  then ring_matrix_map (sg:B->B) x else x` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`k:A ring`; `c:A^2^2`; `c:A^2^2`] MAT2_ALGEBRA_UNIT) THEN
      MP_TAC(SPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:A^2^2->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mat2_algebra (k:A ring) (c:A^2^2)`;
        `ring_matrix_scalar (k:A ring):A->A^2^2`; `p:A^2^2->bool`]
       NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
        `{x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
              (ring_matrix_scalar k x:A^2^2) IN p}`;
        `p:A^2^2->bool`] ORB_NORM_LOCAL_FINITE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `gr:A^2^2->complex` THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
        `gr:A^2^2->complex`] ORB_NORM_LOCAL_REAL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:B^2^2` THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ring_matrix_map (h:A->B) (c:A^2^2)`; `y:B^2^2`]
   MAT2_ALGEBRA_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

the_interface := cbd_orb_localglobal_saved_interface;;
type_invention_error := cbd_orb_localglobal_saved_tie;;
