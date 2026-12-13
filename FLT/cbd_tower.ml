(* ========================================================================= *)
(* Langlands-Tunnell at 3: the tower                                         *)
(* Q0 < K < K6 inside L with the copy Qr of the rationals and its two cyclic *)
(* steps, and the Hecke characters of K that are trivial on the norms from   *)
(* K6. Here L is a number field, Galois over Q0 = subfield_generated L {}    *)
(* with group GL2(Z/3) through e (the hypotheses of LT_DIHEDRAL_FORM), K and *)
(* K6 are the fixed fields of lt_det_ker L e and lt_quat_h L e, and Qr =     *)
(* subfield_generated real_ring {}.                                          *)
(*                                                                           *)
(* PART 1, GENERAL LEMMAS.                                                   *)
(*   GALOIS_GROUP_ISOMORPHIC_BASE, EXTENSION_ISOMORPHIC_BASE,                *)
(*     RESIDUE_DEGREE_ISOMORPHIC_BASE: the                                   *)
(*     Galois group, the degree, finiteness, the Galois property and the     *)
(*     residue degree of (k',l) (h o j) for an isomorphism j of k' onto k    *)
(*     are those of (k,l) h (from the library's _EQ_IMAGE theorems)          *)
(*   PRIME_SUBFIELD_RATIONAL_ISOMORPHISM: the                                *)
(*     rationals map isomorphically onto the prime subfield of a field of    *)
(*     characteristic 0                                                      *)
(*   COMPLEX_EMBEDDINGS_CONJUGATE_EXTENSIONS: for                            *)
(*     number fields k -> l, k without real embedding, the complex           *)
(*     embeddings of k extend to l compatibly with complex conjugation       *)
(*   GROUP_HOMOMORPHISM_TRIVIAL_ON_SETMUL,                                   *)
(*     GROUP_POW_INDEX_IN_NORMAL_SUBGROUP,                                   *)
(*     PRIME_ORDER_GROUP_FAITHFUL_CHARACTER: a group of prime order has an   *)
(*     injective homomorphism to the nonzero complex numbers                 *)
(*   GL2_MOD_3_DET_2_SQUARE_QUATERNION:                                      *)
(*     the square of an element of determinant 2 of GL2(Z/3) lies in the     *)
(*     quaternion group                                                      *)
(*                                                                           *)
(* PART 2, GENERAL STATEMENTS OF FLT.                                        *)
(*   ARCH_ALGEBRA_EMBEDDING_EXISTS: a ring homomorphism of l                 *)
(*     into the infinite adeles of k over k exists when k has no real place  *)
(*   HECKE_CHARACTER_TRANSPORT_UNIFORMIZER,                                  *)
(*   HECKE_CHARACTER_TRIVIAL_ON_NORM_GROUP,                                  *)
(*   HECKE_CHARACTER_NORM_TRIVIAL_POW,                                       *)
(*   HECKE_CHARACTER_NORM_TRIVIAL_CONJUGATE,                                 *)
(*   HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_COFINITE:                         *)
(*     a Hecke character om of k that is 1 on the norms                      *)
(*     of a cyclic extension l of degree n has om^n = 1; if the degree is    *)
(*     prime and an automorphism f of k lifts to an automorphism of l that   *)
(*     inverts the Galois group of l over k, then om(f x) om(x) = 1          *)
(*   INFINITE_PLACES_RATIONAL_FIELD: the rationals                           *)
(*     have one infinite place, and it is real                               *)
(*                                                                           *)
(* PART 3, THE TOWER.                                                        *)
(*   LTTW_TOWER_FIELDS      Q0, K, K6 are number fields, each inside the     *)
(*                          next; restriction from L is onto the groups      *)
(*   LT_TOWER_CYCLIC_STEPS  the statement G1_TOWER with the two              *)
(*                          bundles cbd_cyclic_extension and cbd_arch_kind   *)
(*                          unfolded                                         *)
(*   LTTW_K6_INVOLUTION     an element of the Galois group of K6 over Q0     *)
(*                          that does not fix K is an involution             *)
(*   LT_KS_CONJUGATION_INVERTS  it acts on the Galois group of K6 over K by  *)
(*                          inversion                                        *)
(*   G1_OMEGA               the main statement: om^3 = 1, the                *)
(*                          conjugation of K inverts om, and both at the     *)
(*                          uniformizer ideles outside a finite set          *)
(*                                                                           *)
(* The statement G1_TOWER itself contains constants of                       *)
(* FLT/cbd_defs.ml; it follows from LT_TOWER_CYCLIC_STEPS by the two         *)
(* definitions (FLT/cbd_tower_join.ml, which loads cbd_defs.ml).             *)
(*                                                                           *)
(* Method. Degrees and groups of the tower are those of                      *)
(* FLT/ltcuberoots.ml (LT_K6_DEGREES); the group of K6 over K has            *)
(* prime order, so it is cyclic; the step from Qr is the step from Q0        *)
(* carried along an isomorphism of Qr onto Q0. The inversion on the Galois   *)
(* group of K6 over K is read off in GL2(Z/3) modulo the quaternion group    *)
(* through restriction from L. For the characters, one Artin map serves all  *)
(* characters of the Galois group (HCA_ARTIN_MAP_CHARACTERS of               *)
(* FLT/heckecharartin.ml); its kernel is the principal ideles times the      *)
(* norms, and a faithful character of the Galois group of prime order turns  *)
(* the conjugation theorem for characters                                    *)
(* (HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE) into a statement  *)
(* about that kernel.                                                        *)
(*                                                                           *)
(* Loading: the four needs lines below, in this order; the file pins the     *)
(* numeral priorities after them and restores the interface at its           *)
(* end. After FLT/cbd_defs.ml these lines load only between                  *)
(* hide_constant "eta" and unhide_constant "eta".                            *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

let cbd_tower_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ltcentralchar.ml";;
type_invention_error := false;;
needs "FLT/ltcuberoots.ml";;
type_invention_error := false;;
needs "FLT/ltdihedralgalois.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := true;;

let cbd_tower_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* G-a: an extension along an isomorphism of the base.                       *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_ISOMORPHIC_BASE = prove
 (`!(j:C->A) (h:A->B) (k':C ring) (k:A ring) (l:B ring).
        ring_isomorphism (k',k) j
        ==> galois_group (k',l) (h o j) = galois_group (k,l) h`,
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms; ring_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_group] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN ASM_SMT_TAC[]);;

let EXTENSION_ISOMORPHIC_BASE = prove
 (`!(j:C->A) (h:A->B) (k':C ring) (k:A ring) (l:B ring).
        ring_isomorphism (k',k) j /\ field_extension (k,l) h
        ==> field_extension (k',l) (h o j) /\
            extension_degree (k',l) (h o j) = extension_degree (k,l) h /\
            (finite_extension (k,l) h ==> finite_extension (k',l) (h o j)) /\
            (galois_extension (k,l) h ==> galois_extension (k',l) (h o j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE ((h:A->B) o (j:C->A)) (ring_carrier k') = IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k':C ring,l:B ring) ((h:A->B) o (j:C->A))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    ASM_REWRITE_TAC[field_extension] THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FIELDNESS o
        MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`h:A->B`; `(h:A->B) o (j:C->A)`; `k:A ring`; `k':C ring`; `l:B ring`]
     FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
    SUBGOAL_THEN
     `algebraic_extension (k':C ring,l:B ring) ((h:A->B) o (j:C->A))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_EXTENSION_TRANS THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_EXTENSION_ISOMORPHISM THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
    MP_TAC(ISPECL [`(h:A->B) o (j:C->A)`; `k':C ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`j:C->A`; `h:A->B`; `k':C ring`; `k:A ring`; `l:B ring`]
     GALOIS_GROUP_ISOMORPHIC_BASE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* T4: the copy of the rationals in a field of characteristic 0.             *)
(* ------------------------------------------------------------------------- *)

let PRIME_SUBFIELD_RATIONAL_ISOMORPHISM = prove
 (`!(k:A ring).
        field k /\ ring_char k = 0
        ==> ?hq. ring_isomorphism (subfield_generated real_ring {},
                                   subfield_generated k {}) hq`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ISOMORPHIC_PRIME_SUBFIELD_RATIONAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_RING_SYM] THEN
  REWRITE_TAC[isomorphic_ring] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* G-b: the complex embeddings of a number field k without real embedding    *)
(* extend to an extension l compatibly with complex conjugation: an          *)
(* extension is chosen for one embedding of each conjugate pair (the         *)
(* representative is picked by a choice on the unordered pair) and           *)
(* conjugated for the other.                                                 *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_EMBEDDINGS_CONJUGATE_EXTENSIONS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        real_embeddings k = {}
        ==> ?ext. (!g. g IN complex_embeddings k
                       ==> ext g IN complex_embeddings l /\
                           (!x. x IN ring_carrier k ==> ext g (h x) = g x)) /\
                  (!g. g IN complex_embeddings k
                       ==> ext (RESTRICTION (ring_carrier k) (cnj o g)) =
                           RESTRICTION (ring_carrier l) (cnj o ext g))`,
  let lemma = prove
   (`!(c:Z->Z) s.
        (!x. x IN s ==> c x IN s /\ c(c x) = x /\ ~(c x = x))
        ==> ?r. !x. x IN s ==> (r(c x) <=> ~(r x))`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `\x:Z. (@y. y = x \/ y = (c:Z->Z) x) = x` THEN
    X_GEN_TAC `x:Z` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Z`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(@y:Z. y = c x \/ y = x) = (@y. y = x \/ y = c x)`
    SUBST1_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `\y:Z. y = x \/ y = (c:Z->Z) x` SELECT_AX) THEN
    REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:Z`) THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\gk:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o gk)`;
    `complex_embeddings (k:A ring)`] lemma) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ] THEN
    MP_TAC(ISPECL [`k:A ring`; `gk:A->complex`] REAL_EMBEDDINGS_CNJ) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    DISCH_THEN(X_CHOOSE_THEN `r:(A->complex)->bool` (LABEL_TAC "r"))] THEN
  SUBGOAL_THEN
   `?ext0. !gk:A->complex.
        gk IN complex_embeddings k
        ==> ext0 gk IN complex_embeddings (l:B ring) /\
            (!x. x IN ring_carrier k ==> ext0 gk ((h:A->B) x) = gk x)`
  (X_CHOOSE_THEN `ext0:(A->complex)->(B->complex)` (LABEL_TAC "e0")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `gk:A->complex`; `k:A ring`; `l:B ring`; `complex_ring`]
     RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
        UNDISCH_TAC `(gk:A->complex) IN complex_embeddings k` THEN
        SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                  complex_embeddings; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\gk:A->complex.
        if r gk then (ext0:(A->complex)->(B->complex)) gk
        else RESTRICTION (ring_carrier (l:B ring))
               (cnj o ext0 (RESTRICTION (ring_carrier (k:A ring))
                                        (cnj o gk)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THENL
   [COND_CASES_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o (gk:A->complex)) IN
      complex_embeddings k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    USE_THEN "e0" (MP_TAC o SPEC
     `RESTRICTION (ring_carrier k) (cnj o (gk:A->complex))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; CNJ_CNJ];
    USE_THEN "r" (MP_TAC o SPEC `gk:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ] THEN
    ASM_CASES_TAC `(r:(A->complex)->bool) gk` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ_CNJ THEN
    USE_THEN "e0" (MP_TAC o SPEC
     `RESTRICTION (ring_carrier k) (cnj o (gk:A->complex))`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Three group lemmas (the third needs Multivariate/complex_ring.ml and the  *)
(* roots of unity of Multivariate/transcendentals.ml): a homomorphism that   *)
(* is trivial on two sets is trivial on their product; the n-th power of an  *)
(* element lies in a normal subgroup of index n; a group of prime order has  *)
(* a faithful character.                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_TRIVIAL_ON_SETMUL = prove
 (`!G G' (f:A->B) s t.
        group_homomorphism (G,G') f /\
        s SUBSET group_carrier G /\ t SUBSET group_carrier G /\
        (!x. x IN s ==> f x = group_id G') /\
        (!x. x IN t ==> f x = group_id G')
        ==> !x. x IN group_setmul G s t ==> f x = group_id G'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET] THEN
  STRIP_TAC THEN REWRITE_TAC[group_setmul; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

let GROUP_POW_INDEX_IN_NORMAL_SUBGROUP = prove
 (`!(G:A group) N n x.
        N normal_subgroup_of G /\
        group_carrier(quotient_group G N) HAS_SIZE n /\
        x IN group_carrier G
        ==> group_pow G x n IN N`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  MP_TAC(ISPECL [`G:A group`; `N:A->bool`; `x:A`; `n:num`]
    QUOTIENT_GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_POW_GROUP_ORDER THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let PRIME_ORDER_GROUP_FAITHFUL_CHARACTER = prove
 (`!(G:A group) p.
        group_carrier G HAS_SIZE p /\ prime p
        ==> ?psi. group_homomorphism (G,unit_group complex_ring) psi /\
                  !x. x IN group_carrier G /\ psi x = Cx(&1)
                      ==> x = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  SUBGOAL_THEN `?a:A. a IN group_carrier G /\ ~(a = group_id G)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s z:A. ~(s SUBSET {z}) ==> ?a. a IN s /\ ~(a = z)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`group_carrier(G:A group)`; `{group_id G:A}`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated G {a:A} = G` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_PRIME_ORDER_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] GROUP_ELEMENT_ORDER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `y = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &p))` THEN
  SUBGOAL_THEN `y pow p = Cx(&1) /\ ~(y = Cx(&1)) /\ ~(y = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[CEXP_NZ] THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_ROOT_UNITY; COMPLEX_ROOT_UNITY_EQ_1; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `y IN group_carrier(unit_group complex_ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `unit_group complex_ring`; `a:A`; `y:complex`]
    CYCLIC_SUBGROUP_HOMOMORPHISM_EXISTS_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_element_order (unit_group complex_ring) y divides p`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW;
                    UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `psi:A->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`]
    PRIME_ORDER_IMP_NO_PROPER_SUBGROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_kernel (G:A group,unit_group complex_ring) (psi:A->complex)`) THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
  REWRITE_TAC[group_kernel; UNIT_GROUP_COMPLEX_RING] THEN STRIP_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING];
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* In GL2(Z/3) the square of an element of determinant -1 lies in the        *)
(* quaternion group (by computation over the 81 matrices).                   *)
(* So GL2(Z/3) modulo the quaternion group, which has 6 elements, has an     *)
(* involution in every class outside the image of SL2(Z/3): it is not        *)
(* abelian, and these classes invert the subgroup of order 3.                *)
(* ------------------------------------------------------------------------- *)

let GL2_MOD_3_DET_2_SQUARE_QUATERNION = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &2
        ==> ring_matrix_mul (integer_mod_ring 3) x x IN
            {y | y IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                 group_pow (special_linear_group(integer_mod_ring 3)) y 4 =
                 group_id (special_linear_group(integer_mod_ring 3))}`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER; IMP_CONJ] THEN
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[RING_UNIT_INTEGER_MOD_RING_3] THEN
  RING_MAT2_MOD_3_TAC);;

(* ========================================================================= *)
(* PART 2. GENERAL STATEMENTS OF FLT.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* G-b: an extension l of a number field k without real place embeds into    *)
(* the infinite adeles of k over k, by                                       *)
(* y |-> (ext g y) over the complex embeddings g of k.                       *)
(* ------------------------------------------------------------------------- *)

let ARCH_ALGEBRA_EMBEDDING_EXISTS = prove
 (`!(k:A ring) (l:B ring) h.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        real_infinite_places k = {}
        ==> ?iota. arch_algebra_embedding (k,l) h iota`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    COMPLEX_EMBEDDINGS_CONJUGATE_EXTENSIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `real_infinite_places (k:A ring) = {}` THEN
    REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ext:(A->complex)->(B->complex)`
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))) THEN
  SUBGOAL_THEN
   `!gk:A->complex.
        gk IN complex_embeddings k
        ==> (ext:(A->complex)->(B->complex)) gk (ring_0 l) = Cx(&0) /\
            ext gk (ring_1 l) = Cx(&1) /\
            (!x. x IN ring_carrier l
                 ==> ext gk (ring_neg l x) = --(ext gk x)) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> ext gk (ring_add l x y) = ext gk x + ext gk y) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> ext gk (ring_mul l x y) = ext gk x * ext gk y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `gk:A->complex` THEN DISCH_TAC THEN
    USE_THEN "e1" (MP_TAC o SPEC `gk:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; ring_homomorphism;
                COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:B. RESTRICTION (complex_embeddings (k:A ring))
            (\gk. (ext:(A->complex)->(B->complex)) gk y)` THEN
  REWRITE_TAC[arch_algebra_embedding] THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_homomorphism; INFINITE_ADELE_RING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_UNIV;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; o_THM];
    REWRITE_TAC[infinite_adele_map; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke characters that are trivial on the norms of an extension.           *)
(* The transport of a uniformizer idele is the tree's                        *)
(* HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_IDELE read for a Hecke              *)
(* character.                                                                *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_TRANSPORT_UNIFORMIZER = prove
 (`!(k:A ring) (m:B ring) (h:A->B) (f:B->B) om P.
        number_field m /\ f IN group_carrier(galois_group (k,m) h) /\
        hecke_character m om /\
        prime_ideal (ring_of_integers m) P /\ ~(P = {ring_0 m}) /\
        hecke_unramified_at m om (IMAGE f P)
        ==> om(adele_transport (m,m) f (uniformizer_idele m P)) =
            om(uniformizer_idele m (IMAGE f P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_character] THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_IDELE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);;

let HECKE_CHARACTER_TRIVIAL_ON_NORM_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) om.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        hecke_character k om /\
        (!y. ring_unit (adele_ring l) y
             ==> om(idelic_norm (k,l) h y) = Cx(&1))
        ==> !z. z IN group_setmul (unit_group(adele_ring k))
                       (principal_ideles k)
                       (IMAGE (idelic_norm (k,l) h)
                              (group_carrier(unit_group(adele_ring l))))
                ==> om z = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_character] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`principal_ideles (k:A ring)`;
           `IMAGE (idelic_norm (k,l) (h:A->B))
                  (group_carrier(unit_group(adele_ring (l:B ring))))`] o
    MATCH_MP
     (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_TRIVIAL_ON_SETMUL)) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 UNIT_GROUP); COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[group_homomorphism];
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]]);;

let HECKE_CHARACTER_NORM_TRIVIAL_POW = prove
 (`!(k:A ring) (l:B ring) (h:A->B) om.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        galois_extension (k,l) h /\ cyclic_group (galois_group (k,l) h) /\
        hecke_character k om /\
        (!y. ring_unit (adele_ring l) y
             ==> om(idelic_norm (k,l) h y) = Cx(&1))
        ==> !x. ring_unit (adele_ring k) x
                ==> om x pow (extension_degree (k,l) h) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HECKE_CHARACTER_TRIVIAL_ON_NORM_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "N")] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  SUBGOAL_THEN
   `group_setmul (unit_group(adele_ring k)) (principal_ideles (k:A ring))
      (IMAGE (idelic_norm (k,l) (h:A->B))
             (group_carrier(unit_group(adele_ring (l:B ring)))))
    normal_subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
    MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_LEFT THEN
    SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring (l:B ring))` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN group_carrier(unit_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [GSYM(REWRITE_RULE[GROUP_POW_UNIT_GROUP_COMPLEX_RING]
          (MATCH_MP GROUP_HOMOMORPHISM_POW th))]) THEN
  USE_THEN "N" MATCH_MP_TAC THEN
  MATCH_MP_TAC GROUP_POW_INDEX_IN_NORMAL_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IDELE_NORM_INDEX_CYCLIC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism f of the base m that lifts to an automorphism s of l      *)
(* which acts on the Galois group of l over m by inversion inverts every     *)
(* Hecke character of m that is trivial on the norms from l (prime degree).  *)
(* Proof: for the Artin map art of HCA_ARTIN_MAP_CHARACTERS and a faithful   *)
(* character psi of the Galois group, psi o art and (psi conjugated by s) o  *)
(* art are Hecke characters with the local values of                         *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE, so psi(art(f x)) = *)
(* psi(s o art x o inverse s) = inv(psi(art x)); hence art((f x) x) = 1, so  *)
(* (f x) x lies in the kernel of art: the principal ideles times the norms,  *)
(* where the character is 1.                                                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_NORM_TRIVIAL_CONJUGATE = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (f:B->B) (s:B->B) om.
        number_field m /\ number_field l /\ ring_homomorphism (m,l) I /\
        galois_extension (m,l) I /\ prime(extension_degree (m,l) I) /\
        f IN group_carrier(galois_group (k,m) I) /\
        s IN group_carrier(galois_group (k,l) I) /\
        (!x. x IN ring_carrier m ==> s x = f x) /\
        (!g. g IN group_carrier(galois_group (m,l) I)
             ==> s o g o inverse s = group_inv (galois_group (m,l) I) g) /\
        hecke_character m om /\
        (!y. ring_unit (adele_ring l) y
             ==> om(idelic_norm (m,l) I y) = Cx(&1))
        ==> !x. ring_unit (adele_ring m) x
                ==> om(adele_transport (m,m) f x) * om x = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`]
    HECKE_CHARACTER_TRIVIAL_ON_NORM_GROUP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "N")] THEN
  FIRST_X_ASSUM(fun th ->
    LABEL_TAC "ommul"
     (REWRITE_RULE[UNIT_GROUP_COMPLEX_RING]
       (MATCH_MP GROUP_HOMOMORPHISM_MUL
         (CONJUNCT1(GEN_REWRITE_RULE I [hecke_character] th))))) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group (m:B ring,l:B ring) I)) /\
    CARD(group_carrier(galois_group (m:B ring,l:B ring) I)) =
    extension_degree (m,l) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `finite_extension (m:B ring,l:B ring) I` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(galois_group (m:B ring,l:B ring) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (m:B ring,l:B ring) I`;
    `extension_degree (m:B ring,l:B ring) I`]
   PRIME_ORDER_GROUP_FAITHFUL_CHARACTER) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(B->B)->complex`
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                STRIP_ASSUME_TAC(REWRITE_RULE
                 [group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM] th))
     (LABEL_TAC "faith"))) THEN
  MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`]
    HCA_ARTIN_MAP_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `art:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->B->B`
   (X_CHOOSE_THEN `sr:(B->bool)->bool` (X_CHOOSE_THEN `m0:B->bool`
     (fun th ->
        let hom = MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM
                   (CONJUNCT1 th) in
        LABEL_TAC "artmul" (MATCH_MP GROUP_HOMOMORPHISM_MUL hom) THEN
        LABEL_TAC "artin"
         (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
           (CONJUNCT1(REWRITE_RULE[group_homomorphism] hom))) THEN
        LABEL_TAC "ker" (CONJUNCT1(CONJUNCT2 th)) THEN
        ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
        LABEL_TAC "chars" (last(CONJUNCTS th)))))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `m:B ring`; `l:B ring`; `f:B->B`; `s:B->B`;
    `psi:(B->B)->complex`] HCA_GALOIS_CHARACTER_CONJUGATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  USE_THEN "chars" (MP_TAC o SPEC `psi:(B->B)->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[finite_order_hecke_character])
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "loc1")
       (CONJUNCTS_THEN2 (LABEL_TAC "unr1") (K ALL_TAC))))) THEN
  USE_THEN "chars" (MP_TAC o SPEC
   `\u:B->B. (psi:(B->B)->complex) ((s:B->B) o u o inverse s)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[finite_order_hecke_character])
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "loc2" o BETA_RULE)
       (CONJUNCTS_THEN2 (LABEL_TAC "unr2") (K ALL_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `m:B ring`; `l:B ring`; `psi:(B->B)->complex`;
    `f:B->B`; `s:B->B`;
    `(psi:(B->B)->complex) o
     (art:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->B->B)`;
    `(\u:B->B. (psi:(B->B)->complex) ((s:B->B) o u o inverse s)) o
     (art:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->B->B)`;
    `sr:(B->bool)->bool`; `sr:(B->bool)->bool`]
   HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `Q:B->bool` THEN
    STRIP_TAC THEN REWRITE_TAC[o_THM] THENL
     [REMOVE_THEN "unr1" (MP_TAC o SPEC `Q:B->bool`) THEN
      REMOVE_THEN "loc1" (MP_TAC o SPEC `Q:B->bool`);
      REMOVE_THEN "unr2" (MP_TAC o SPEC `Q:B->bool`) THEN
      REMOVE_THEN "loc2" (MP_TAC o SPEC `Q:B->bool`)] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "conj")] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring (m:B ring)))
        ==> adele_transport (m,m) (f:B->B) x IN
            group_carrier(unit_group(adele_ring m))`
  (LABEL_TAC "trin") THENL
   [MP_TAC(ISPECL [`k:B ring`; `m:B ring`; `I:B->B`]
      ADELE_GALOIS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ring_automorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring (m:B ring)))
        ==> art (group_mul (unit_group(adele_ring m))
                   (adele_transport (m,m) (f:B->B) x) x) =
            group_id (galois_group (m,l:B ring) (I:B->B))`
  (LABEL_TAC "key") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `adele_transport (m:B ring,m) (f:B->B) x IN
      group_carrier(unit_group(adele_ring m)) /\
      art x IN group_carrier(galois_group (m,l:B ring) (I:B->B)) /\
      art (adele_transport (m,m) f x) IN
      group_carrier(galois_group (m,l) I)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "trin" MATCH_MP_TAC;
        USE_THEN "artin" MATCH_MP_TAC;
        USE_THEN "artin" MATCH_MP_TAC THEN USE_THEN "trin" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "artmul" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "faith" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; COMPLEX_MUL_LINV];
    ALL_TAC] THEN
  REMOVE_THEN "faith" (K ALL_TAC) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN group_carrier(unit_group(adele_ring (m:B ring)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (m:B ring,m) (f:B->B) x IN
    group_carrier(unit_group(adele_ring m))`
  ASSUME_TAC THENL
   [USE_THEN "trin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ommul" (fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "N" MATCH_MP_TAC THEN
  USE_THEN "ker" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    USE_THEN "key" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Outside a finite set of primes (those P with the character ramified at    *)
(* IMAGE f P) the uniformizer idele is an idele whose transport by f has the *)
(* value of the character at the uniformizer idele of the image prime.       *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_COFINITE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) (f:B->B) om.
        number_field m /\ f IN group_carrier(galois_group (k,m) h) /\
        hecke_character m om
        ==> ?t. FINITE t /\
                !P. prime_ideal (ring_of_integers m) P /\
                    ~(P = {ring_0 m}) /\ ~(P IN t)
                    ==> ring_unit (adele_ring m) (uniformizer_idele m P) /\
                        om(adele_transport (m,m) f (uniformizer_idele m P)) =
                        om(uniformizer_idele m (IMAGE f P))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{Q | IMAGE (f:B->B) Q IN
         {P | prime_ideal (ring_of_integers (m:B ring)) P /\
              ~(P = {ring_0 m}) /\
              ~hecke_unramified_at m om P}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (IMAGE (inverse (f:B->B)))
        {P | prime_ideal (ring_of_integers (m:B ring)) P /\
             ~(P = {ring_0 m}) /\
             ~hecke_unramified_at m om P}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC HECKE_CHARACTER_FINITELY_RAMIFIED THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `IMAGE (f:B->B) Q` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; GSYM IMAGE_o] THEN
      MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `m:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES_o) THEN
      SIMP_TAC[IMAGE_I]];
    X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(ISPECL [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`;
                   `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ring_automorphism;
                    GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:B ring`; `P:B->bool`]
        HCA_UNIFORMIZER_IDELE_VALUATION) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC HECKE_CHARACTER_TRANSPORT_UNIFORMIZER THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* PART 3. THE TOWER Q0 < K < K6 AND THE COPY Qr OF THE RATIONALS.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rationals have one infinite place, and it is real (general; from      *)
(* RATIONAL_FIELD_COMPLEX_EMBEDDINGS of ANT/places.ml).                      *)
(* ------------------------------------------------------------------------- *)

let INFINITE_PLACES_RATIONAL_FIELD = prove
 (`?v. infinite_places (subfield_generated real_ring {}) = {v} /\
       v IN real_infinite_places (subfield_generated real_ring {})`,
  MP_TAC(CONJUNCT1 RATIONAL_FIELD_COMPLEX_EMBEDDINGS) THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  DISCH_THEN(X_CHOOSE_TAC `gq:real->complex`) THEN
  EXISTS_TAC `\x:real. norm((gq:real->complex) x)` THEN
  ASM_REWRITE_TAC[infinite_places; real_infinite_places; IMAGE_CLAUSES] THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `gq:real->complex` THEN
  REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`gq:real->complex`; `x:real`]
    (CONJUNCT2 RATIONAL_FIELD_COMPLEX_EMBEDDINGS)) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_CX]);;

(* ------------------------------------------------------------------------- *)
(* T1: the three fields are number fields, each inside the next (the fixed   *)
(* fields of lt_det_ker and lt_quat_h; no hypothesis on the determinants);   *)
(* their carriers are the fixed fields, and the restrictions from L to K and *)
(* to K6 are onto the Galois groups over Q0 (GALOIS_GROUP_RESTRICTION).      *)
(* ------------------------------------------------------------------------- *)

let LTTW_TOWER_FIELDS = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> field(subfield_generated L {}) /\
            number_field(subfield_generated L {}) /\
            number_field
             (subfield_generated L (fixed_field L (lt_det_ker L e))) /\
            number_field
             (subfield_generated L (fixed_field L (lt_quat_h L e))) /\
            field_extension
             (subfield_generated L {},
              subfield_generated L (fixed_field L (lt_det_ker L e))) I /\
            field_extension
             (subfield_generated L {},
              subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
            field_extension
             (subfield_generated L (fixed_field L (lt_det_ker L e)),
              subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
            ring_carrier
             (subfield_generated L (fixed_field L (lt_det_ker L e))) =
            fixed_field L (lt_det_ker L e) /\
            ring_carrier
             (subfield_generated L (fixed_field L (lt_quat_h L e))) =
            fixed_field L (lt_quat_h L e) /\
            group_epimorphism
             (galois_group(subfield_generated L {},L) I,
              galois_group
               (subfield_generated L {},
                subfield_generated L (fixed_field L (lt_det_ker L e))) I)
             (\f x. if x IN fixed_field L (lt_det_ker L e) then f x else x) /\
            group_epimorphism
             (galois_group(subfield_generated L {},L) I,
              galois_group
               (subfield_generated L {},
                subfield_generated L (fixed_field L (lt_quat_h L e))) I)
             (\f x. if x IN fixed_field L (lt_quat_h L e) then f x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    MATCH_MP LT_DET_KER_NORMAL_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LT_QUAT_H_ID) THEN
  SUBGOAL_THEN
   `field(subfield_generated (L:A ring) {}) /\
    ring_homomorphism(subfield_generated L {},L) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `lt_det_ker (L:A ring) (e:(A->A)->int^2^2)`]
   GALOIS_GROUP_FIXED_FIELD) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `lt_quat_h (L:A ring) (e:(A->A)->int^2^2)`]
   GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `fixed_field (L:A ring) (lt_det_ker L (e:(A->A)->int^2^2))`]
   NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`]
   NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated (L:A ring)
       (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`;
    `L:A ring`;
    `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`]
   NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LT_K6_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring) {}`;
    `subfield_generated (L:A ring)
       (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`;
    `I:A->A`] NUMBER_FIELD_QUADRATIC_IMP_GALOIS_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `fixed_field (L:A ring) (lt_det_ker L (e:(A->A)->int^2^2))`]
   GALOIS_GROUP_RESTRICTION) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`]
   GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MP_TAC(ISPEC `L:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LT_TOWER_CYCLIC_STEPS: the statement G1_TOWER with cbd_cyclic_extension   *)
(* and cbd_arch_kind unfolded. T2: LT_K6_DEGREES. T3:                        *)
(* K6 over K is Galois (an intermediate field of K6 over Q0) of degree 3,    *)
(* so its group has prime order and is cyclic. T4: hq is an isomorphism of   *)
(* Qr onto Q0 read as a map into K; K over Q0 is Galois of degree 2, and     *)
(* the statements G-a carry this over to (Qr,K) hq with the same Galois      *)
(* group. T5: LT_SUBFIELD_NO_REAL_EMBEDDING, LT_K6_NO_REAL_EMBEDDING. T6:    *)
(* ARCH_ALGEBRA_EMBEDDING_EXISTS.                                            *)
(* ------------------------------------------------------------------------- *)

let LT_TOWER_CYCLIC_STEPS = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> number_field (subfield_generated L {}) /\
            number_field
             (subfield_generated L (fixed_field L (lt_det_ker L e))) /\
            number_field
             (subfield_generated L (fixed_field L (lt_quat_h L e))) /\
            number_field (subfield_generated real_ring {}) /\
            real_infinite_places
             (subfield_generated L (fixed_field L (lt_det_ker L e))) = {} /\
            real_infinite_places
             (subfield_generated L (fixed_field L (lt_quat_h L e))) = {} /\
            (?iota. arch_algebra_embedding
                     (subfield_generated L (fixed_field L (lt_det_ker L e)),
                      subfield_generated L (fixed_field L (lt_quat_h L e)))
                     I iota) /\
            ?(sg3:A->A) (hq:real->A) (sgq:A->A).
                ring_homomorphism
                 (subfield_generated L (fixed_field L (lt_det_ker L e)),
                  subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
                galois_extension
                 (subfield_generated L (fixed_field L (lt_det_ker L e)),
                  subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
                extension_degree
                 (subfield_generated L (fixed_field L (lt_det_ker L e)),
                  subfield_generated L (fixed_field L (lt_quat_h L e))) I =
                3 /\
                sg3 IN group_carrier
                 (galois_group
                   (subfield_generated L (fixed_field L (lt_det_ker L e)),
                    subfield_generated L (fixed_field L (lt_quat_h L e)))
                   I) /\
                subgroup_generated
                 (galois_group
                   (subfield_generated L (fixed_field L (lt_det_ker L e)),
                    subfield_generated L (fixed_field L (lt_quat_h L e)))
                   I) {sg3} =
                galois_group
                 (subfield_generated L (fixed_field L (lt_det_ker L e)),
                  subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
                ring_homomorphism
                 (subfield_generated real_ring {},
                  subfield_generated L (fixed_field L (lt_det_ker L e)))
                 hq /\
                galois_extension
                 (subfield_generated real_ring {},
                  subfield_generated L (fixed_field L (lt_det_ker L e)))
                 hq /\
                extension_degree
                 (subfield_generated real_ring {},
                  subfield_generated L (fixed_field L (lt_det_ker L e)))
                 hq = 2 /\
                sgq IN group_carrier
                 (galois_group
                   (subfield_generated real_ring {},
                    subfield_generated L (fixed_field L (lt_det_ker L e)))
                   hq) /\
                subgroup_generated
                 (galois_group
                   (subfield_generated real_ring {},
                    subfield_generated L (fixed_field L (lt_det_ker L e)))
                   hq) {sgq} =
                galois_group
                 (subfield_generated real_ring {},
                  subfield_generated L (fixed_field L (lt_det_ker L e)))
                 hq /\
                (?v. infinite_places (subfield_generated real_ring {}) =
                     {v} /\
                     v IN real_infinite_places
                           (subfield_generated real_ring {})) /\
                sgq IN group_carrier
                 (galois_group
                   (subfield_generated L {},
                    subfield_generated L (fixed_field L (lt_det_ker L e)))
                   I) /\
                (!x. x IN ring_carrier (subfield_generated real_ring {})
                     ==> hq x IN ring_carrier (subfield_generated L {}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTTW_TOWER_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 7 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LT_K6_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`]
    LT_K6_NO_REAL_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`;
    `fixed_field (L:A ring) (lt_det_ker L (e:(A->A)->int^2^2))`]
   LT_SUBFIELD_NO_REAL_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; DISCH_TAC] THEN
  MP_TAC(ISPEC `L:A ring` PRIME_SUBFIELD_RATIONAL_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `hq:real->A`)] THEN
  ASSUME_TAC NUMBER_FIELD_RATIONAL_FIELD THEN
  ASSUME_TAC INFINITE_PLACES_RATIONAL_FIELD THEN
  ABBREV_TAC `qz = subfield_generated (L:A ring) {}` THEN
  ABBREV_TAC
   `k2 = subfield_generated (L:A ring)
           (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))` THEN
  ABBREV_TAC
   `k6 = subfield_generated (L:A ring)
           (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))` THEN
  ABBREV_TAC `qr = subfield_generated real_ring {}` THEN
  SUBGOAL_THEN
   `ring_homomorphism (qz:A ring,k2:A ring) I /\
    ring_homomorphism (k2:A ring,k6:A ring) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (qr:real ring)
        ==> (hq:real->A) x IN ring_carrier (qz:A ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_infinite_places (k2:A ring) = {} /\
    real_infinite_places (k6:A ring) = {}`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[real_infinite_places; IMAGE_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension (k2:A ring,k6:A ring) I` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `qz:A ring`] THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group (galois_group (k2:A ring,k6:A ring) I)`
  MP_TAC THENL
   [MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    SUBGOAL_THEN `finite_extension (k2:A ring,k6:A ring) I` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k2:A ring`; `k6:A ring`; `I:A->A`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    MP_TAC(ISPECL [`I:A->A`; `k2:A ring`; `k6:A ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EQT_ELIM(PRIME_CONV `prime 3`)];
    REWRITE_TAC[cyclic_group] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg3:A->A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`qz:A ring`; `k2:A ring`; `I:A->A`]
    NUMBER_FIELD_QUADRATIC_IMP_GALOIS_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `cyclic_group (galois_group (qz:A ring,k2:A ring) I)`
  MP_TAC THENL
   [MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
    ASM_REWRITE_TAC[EQT_ELIM(PRIME_CONV `prime 2`)];
    REWRITE_TAC[cyclic_group] THEN
    DISCH_THEN(X_CHOOSE_THEN `sgq:A->A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`hq:real->A`; `I:A->A`; `qr:real ring`; `qz:A ring`; `k2:A ring`]
   EXTENSION_ISOMORPHIC_BASE) THEN
  MP_TAC(ISPECL
   [`hq:real->A`; `I:A->A`; `qr:real ring`; `qz:A ring`; `k2:A ring`]
   GALOIS_GROUP_ISOMORPHIC_BASE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (qr:real ring,k2:A ring) (hq:real->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ARCH_ALGEBRA_EMBEDDING_EXISTS THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`sg3:A->A`; `hq:real->A`; `sgq:A->A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group of K over Q0 acts on that of K6 over K by inversion. An  *)
(* element c of the Galois group of K6 over Q0 that does not fix K is an     *)
(* involution: it is the restriction of some c1 in the Galois group of L     *)
(* (GALOIS_GROUP_RESTRICTION), c1 is not in lt_det_ker, so e(c1) has         *)
(* determinant 2 and e(c1 o c1) lies in the quaternion group, that is        *)
(* c1 o c1 lies in lt_quat_h (LTDG_IN_QUAT_H), which fixes K6. For s outside *)
(* and g inside the Galois group of K6 over K, both s and s o g are such     *)
(* elements, and (s o s = I, (s o g) o (s o g) = I) give s o g o s = the     *)
(* inverse of g.                                                             *)
(* ------------------------------------------------------------------------- *)

let LTTW_K6_INVOLUTION = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) c.
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        c IN group_carrier
              (galois_group
                (subfield_generated L {},
                 subfield_generated L (fixed_field L (lt_quat_h L e))) I) /\
        ~(!x. x IN ring_carrier
                    (subfield_generated L (fixed_field L (lt_det_ker L e)))
              ==> c x = x)
        ==> c o c = I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `fixed_field (L:A ring) (lt_det_ker L (e:(A->A)->int^2^2)) SUBSET
    fixed_field L (lt_quat_h L e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LT_QUAT_H_ID);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP LTDG_ISOMORPHISM_FACTS th) in
    LABEL_TAC "into" (el 1 ths) THEN LABEL_TAC "mul" (el 4 ths)) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTTW_TOWER_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 7 ths) THEN ASSUME_TAC(el 8 ths) THEN
    MP_TAC(el 10 ths)) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A->A` o GEN_REWRITE_RULE I [EXTENSION] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A->A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((c1:A->A) IN lt_det_ker L (e:(A->A)->int^2^2))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:A) IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(x:A) IN fixed_field L (lt_det_ker L (e:(A->A)->int^2^2))` THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN
    DISCH_THEN(MP_TAC o SPEC `c1:A->A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) ((e:(A->A)->int^2^2) c1) = &2`
  ASSUME_TAC THENL
   [USE_THEN "into" (MP_TAC o SPEC `c1:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~((c1:A->A) IN lt_det_ker L (e:(A->A)->int^2^2))` THEN
    ASM_REWRITE_TAC[lt_det_ker; IN_ELIM_THM; GENERAL_LINEAR_GROUP;
                    RING_UNIT_INTEGER_MOD_RING_3;
                    INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c1:A->A) o c1 IN lt_quat_h L (e:(A->A)->int^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LTDG_IN_QUAT_H] THEN
    REMOVE_THEN "mul" (MP_TAC o SPECL [`c1:A->A`; `c1:A->A`]) THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (L:A ring) {},L) I`;
      `c1:A->A`; `c1:A->A`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GL2_MOD_3_DET_2_SQUARE_QUATERNION THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "into" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))
          ==> (c1:A->A) x IN fixed_field L (lt_quat_h L e)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o
      check (is_abs o lhand o concl)) THEN
    DISCH_THEN(fun th ->
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(SPEC `x:A` (MATCH_MP PERMUTES_IN_IMAGE th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC
   `(x:A) IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))` THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC
   `(x:A) IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))` THEN
  REWRITE_TAC[IN_FIXED_FIELD] THEN
  DISCH_THEN(MP_TAC o SPEC `(c1:A->A) o c1` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[o_THM]);;

let LT_KS_CONJUGATION_INVERTS = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) s g.
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        s IN group_carrier
              (galois_group
                (subfield_generated L {},
                 subfield_generated L (fixed_field L (lt_quat_h L e))) I) /\
        ~(!x. x IN ring_carrier
                    (subfield_generated L (fixed_field L (lt_det_ker L e)))
              ==> s x = x) /\
        g IN group_carrier
              (galois_group
                (subfield_generated L (fixed_field L (lt_det_ker L e)),
                 subfield_generated L (fixed_field L (lt_quat_h L e))) I)
        ==> s o g o inverse s =
            group_inv
             (galois_group
               (subfield_generated L (fixed_field L (lt_det_ker L e)),
                subfield_generated L (fixed_field L (lt_quat_h L e))) I) g`,
  MAP_EVERY X_GEN_TAC
   [`L:A ring`; `e:(A->A)->int^2^2`; `s:A->A`; `gn:A->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTTW_TOWER_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  ABBREV_TAC `qz = subfield_generated (L:A ring) {}` THEN
  ABBREV_TAC
   `k2 = subfield_generated (L:A ring)
           (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))` THEN
  ABBREV_TAC
   `k6 = subfield_generated (L:A ring)
           (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))` THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier (k2:A ring) ==> (gn:A->A) x = x`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(gn:A->A) IN group_carrier(galois_group (k2:A ring,k6:A ring) I)` THEN
    SIMP_TAC[IN_GALOIS_GROUP; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gn:A->A) IN group_carrier(galois_group (qz:A ring,k6:A ring) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(gn:A->A) IN group_carrier(galois_group (k2:A ring,k6:A ring) I)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`qz:A ring`; `k2:A ring`; `I:A->A`; `x:A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->A) o (gn:A->A) IN
    group_carrier(galois_group (qz:A ring,k6:A ring) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group (qz:A ring,k6:A ring) I`; `s:A->A`; `gn:A->A`]
     GROUP_MUL) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`; `s:A->A`]
    LTTW_K6_INVOLUTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "s2" o REWRITE_RULE[FUN_EQ_THM; o_THM; I_THM])] THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `(s:A->A) o (gn:A->A)`]
   LTTW_K6_INVOLUTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; o_THM] THEN
    EXISTS_TAC `x0:A` THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "sg2" o
      REWRITE_RULE[FUN_EQ_THM; o_THM; I_THM])] THEN
  SUBGOAL_THEN `inverse (s:A->A) = s` SUBST1_TAC THENL
   [MATCH_MP_TAC INVERSE_UNIQUE_o THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM];
    ALL_TAC] THEN
  REWRITE_TAC[el 2 (CONJUNCTS GALOIS_GROUP)] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INVERSE_UNIQUE_o THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN
  USE_THEN "s2" (fun h1 -> USE_THEN "sg2" (fun h2 -> MESON_TAC[h1; h2])));;

(* ------------------------------------------------------------------------- *)
(* G1_OMEGA. A Hecke character om of K that is 1 on the norms from K6 has    *)
(* om^3 = 1 (HECKE_CHARACTER_NORM_TRIVIAL_POW; K6 over K is cyclic of degree *)
(* 3), and the automorphism s of K other than the identity inverts it        *)
(* (HECKE_CHARACTER_NORM_TRIVIAL_CONJUGATE): s is the restriction of some s1 *)
(* in the Galois group of L, the restriction s2 of s1 to K6 lifts s, and s2  *)
(* inverts the Galois group of K6 over K (LT_KS_CONJUGATION_INVERTS). The    *)
(* clause at the uniformizer ideles holds outside the finite set of          *)
(* HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_COFINITE.                           *)
(* ------------------------------------------------------------------------- *)

let G1_OMEGA = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> (!om s.
               hecke_character
                (subfield_generated L (fixed_field L (lt_det_ker L e))) om /\
               (!z. ring_unit
                     (adele_ring
                       (subfield_generated L
                         (fixed_field L (lt_quat_h L e)))) z
                    ==> om(idelic_norm
                            (subfield_generated L
                              (fixed_field L (lt_det_ker L e)),
                             subfield_generated L
                              (fixed_field L (lt_quat_h L e))) I z) =
                        Cx(&1)) /\
               s IN group_carrier
                     (galois_group
                       (subfield_generated L {},
                        subfield_generated L
                         (fixed_field L (lt_det_ker L e))) I) /\
               ~(!x. x IN ring_carrier
                           (subfield_generated L
                             (fixed_field L (lt_det_ker L e)))
                     ==> s x = x)
               ==> (!z. ring_unit
                         (adele_ring
                           (subfield_generated L
                             (fixed_field L (lt_det_ker L e)))) z
                        ==> om z pow 3 = Cx(&1)) /\
                   (!z. ring_unit
                         (adele_ring
                           (subfield_generated L
                             (fixed_field L (lt_det_ker L e)))) z
                        ==> om(adele_transport
                                (subfield_generated L
                                  (fixed_field L (lt_det_ker L e)),
                                 subfield_generated L
                                  (fixed_field L (lt_det_ker L e))) s z) *
                            om z = Cx(&1)) /\
                   ?t. FINITE t /\
                       !P. prime_ideal
                            (ring_of_integers
                              (subfield_generated L
                                (fixed_field L (lt_det_ker L e)))) P /\
                           ~(P = {ring_0
                                   (subfield_generated L
                                     (fixed_field L (lt_det_ker L e)))}) /\
                           ~(P IN t)
                           ==> om(uniformizer_idele
                                   (subfield_generated L
                                     (fixed_field L (lt_det_ker L e)))
                                   (IMAGE s P)) *
                               om(uniformizer_idele
                                   (subfield_generated L
                                     (fixed_field L (lt_det_ker L e))) P) =
                               Cx(&1) /\
                               om(uniformizer_idele
                                   (subfield_generated L
                                     (fixed_field L (lt_det_ker L e))) P)
                               pow 3 = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LT_TOWER_CYCLIC_STEPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 2 ths) THEN MP_TAC(el 7 ths)) THEN
  DISCH_THEN(X_CHOOSE_THEN `sg3:A->A` (X_CHOOSE_THEN `hq:real->A`
   (X_CHOOSE_THEN `sgq:A->A` (fun th ->
      MAP_EVERY ASSUME_TAC (fst(chop_list 5 (CONJUNCTS th))))))) THEN
  SUBGOAL_THEN
   `fixed_field (L:A ring) (lt_det_ker L (e:(A->A)->int^2^2)) SUBSET
    fixed_field L (lt_quat_h L e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LT_QUAT_H_ID);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTTW_TOWER_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "car" (el 7 ths) THEN MP_TAC(el 10 ths) THEN
    MP_TAC(el 9 ths)) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->A` o GEN_REWRITE_RULE I [EXTENSION] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A->A`
   (CONJUNCTS_THEN2
     (LABEL_TAC "sdef" o BETA_RULE o GEN_REWRITE_RULE I [FUN_EQ_THM])
     ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\x:A. if x IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))
          then (s1:A->A) x else x` o
   GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `s1:A->A` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ABBREV_TAC
   `s2 = \x:A. if x IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))
               then (s1:A->A) x else x` THEN
  SUBGOAL_THEN
   `!x:A. (s2:A->A) x =
          if x IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))
          then (s1:A->A) x else x`
  (LABEL_TAC "s2def") THENL
   [EXPAND_TAC "s2" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `qz = subfield_generated (L:A ring) {}` THEN
  ABBREV_TAC
   `k2 = subfield_generated (L:A ring)
           (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))` THEN
  ABBREV_TAC
   `k6 = subfield_generated (L:A ring)
           (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))` THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier (k2:A ring) ==> (s2:A->A) x = (s:A->A) x`
  (LABEL_TAC "agree") THENL
   [X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:A) IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "sdef" (K ALL_TAC) THEN REMOVE_THEN "s2def" (K ALL_TAC) THEN
  REMOVE_THEN "car" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `~(!x:A. x IN ring_carrier (k2:A ring) ==> (s2:A->A) x = x)`
  ASSUME_TAC THENL
   [USE_THEN "agree" (fun a ->
      FIRST_ASSUM(fun h ->
        if is_neg(concl h) then MESON_TAC[a; h] else NO_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group (galois_group (k2:A ring,k6:A ring) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cyclic_group] THEN EXISTS_TAC `sg3:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPECL [`k2:A ring`; `k6:A ring`; `I:A->A`]
    HECKE_CHARACTER_NORM_TRIVIAL_POW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pow3") THEN
  SUBGOAL_THEN
   `!u:A->A. u IN group_carrier(galois_group (k2:A ring,k6:A ring) I)
             ==> (s2:A->A) o u o inverse s2 =
                 group_inv (galois_group (k2,k6) I) u`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `gn:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:A ring`; `e:(A->A)->int^2^2`; `s2:A->A`; `gn:A->A`]
     LT_KS_CONJUGATION_INVERTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPECL
   [`qz:A ring`; `k2:A ring`; `k6:A ring`; `s:A->A`; `s2:A->A`]
   HECKE_CHARACTER_NORM_TRIVIAL_CONJUGATE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EQT_ELIM(PRIME_CONV `prime 3`)]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr") THEN
  MP_TAC(SPEC_ALL(ISPECL [`qz:A ring`; `k2:A ring`; `I:A->A`; `s:A->A`]
    HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_COFINITE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unif"))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pow3" ACCEPT_TAC;
    USE_THEN "tr" ACCEPT_TAC;
    EXISTS_TAC `t:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "unif" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    CONJ_TAC THENL
     [USE_THEN "tr" MATCH_MP_TAC; USE_THEN "pow3" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

the_interface := cbd_tower_saved_interface;;
type_invention_error := cbd_tower_saved_tie;;
