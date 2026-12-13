(* ========================================================================= *)
(* The idelic Artin map of a cyclic extension of number fields at a prime is *)
(* the Artin map of the completions.                                         *)
(*                                                                           *)
(* Let l/k be a cyclic extension of number fields with an idelic Artin map   *)
(* art (a homomorphism of the ideles of k to the Galois group that is        *)
(* trivial on the principal ideles and is the Frobenius map on the ideles    *)
(* adjusted for a modulus), P a nonzero prime of k, W a prime of l over P,   *)
(* K_P and L_W the completions. IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP: for a in   *)
(* K_P^x the Artin element of the idele (a at P, 1 elsewhere) lies in the    *)
(* decomposition group of W, and its map of completions is the Artin element *)
(* of a for the extension L_W of the local field K_P                         *)
(* (local_extension_artin_map, ANT/local_extension_reciprocity.ml).          *)
(*                                                                           *)
(* The proof is by the uniqueness of the local Artin map of an abelian       *)
(* extension (LOCAL_EXTENSION_ARTIN_MAP_UNIQUE): a homomorphism f of the     *)
(* units of the local field into the Galois group is the Artin map if, for a *)
(* root of unity z of order r prime to the residue cardinality q with        *)
(* s^m = 1 whenever q^m == 1 (mod r), every uniformizer acts on z by         *)
(* z |-> z^q and the norms from every intermediate field act trivially on    *)
(* that field. IDELIC_ARTIN_MAP_LOCAL_EXTENSION_ARTIN_MAP states this for an *)
(* abelian extension N/k and the map c |-> art(c at P): the norm condition   *)
(* holds always (IDELIC_ARTIN_MAP_LOCAL_NORM_INTERMEDIATE: a norm from an    *)
(* intermediate field m of the completion is the product of the conjugates   *)
(* over the cosets of the subgroup of the decomposition group that fixes m,  *)
(* and the Artin map sends such products into that subgroup). The cyclotomic *)
(* enlargement N = l(z) of l (CYCLOTOMIC_ENLARGEMENT_SETUP) has the other    *)
(* two properties (IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP_ENLARGEMENT): k(z) is    *)
(* cyclic and unramified over P, so a uniformizer is sent to the Frobenius   *)
(* element, which raises z to the power N(P)                                 *)
(* (IDELIC_ARTIN_MAP_LOCAL_UNIFORMIZER_ROOT_OF_UNITY), and the order of the  *)
(* decomposition group of k(z) is the order of N(P) modulo r and kills the   *)
(* decomposition group of N. The tower rule of the local Artin map           *)
(* (LOCAL_EXTENSION_ARTIN_MAP_TOWER) brings the result from the completion   *)
(* of N down to L_W.                                                         *)
(*                                                                           *)
(* IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS is the form for carry classes: for a   *)
(* generator sg of the decomposition group D of W and b in k^x, if the carry *)
(* class of sg and of the image of b in L_W, in H^2(D,L_W^x), is the m-th    *)
(* power of the class that corresponds to the fundamental class of L_W over  *)
(* K_P, then art of the idele (b at P, 1 elsewhere) is sg^m (the carry       *)
(* formula LOCAL_EXTENSION_ARTIN_MAP_CARRY, transported along the            *)
(* isomorphism of D with the Galois group of L_W over K_P).                  *)
(*                                                                           *)
(* At the top: a uniformizer of the field of fractions of a complete         *)
(* discrete valuation ring with finite residue field has valuation 1         *)
(* (LOCAL_UNIFORMIZER_FRACTION_RING_VALUATION); the images under a group     *)
(* isomorphism of chosen representatives of the left cosets of the preimage  *)
(* of a subgroup form a left transversal of the subgroup                     *)
(* (GROUP_ISOMORPHISM_COSET_TRANSVERSAL); the carry cocycle and the carry    *)
(* class of a generator of a finite cyclic group pull back along an          *)
(* isomorphism to those of the preimage (GROUP_CARRY_COCYCLE_ISOMORPHISM,    *)
(* GROUP_CARRY_CLASS_ISOMORPHISM).                                           *)
(* ========================================================================= *)

let idelic_artin_local_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/idelic_local_norms.ml";;
type_invention_error := false;;
needs "ANT/local_extension_reciprocity.ml";;
type_invention_error := idelic_artin_local_saved_tie;;

let idelic_artin_local_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Names for the types of the elements of the completions: of a field of     *)
(* type A, B, D and of a subfield of the complex numbers. They are removed   *)
(* at the end of the file.                                                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("kcpl",`:(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("lcpl",`:(num->B->bool)#(num->B->bool)->bool`);;
new_type_abbrev("ncpl",`:(num->D->bool)#(num->D->bool)->bool`);;
new_type_abbrev("ccpl",`:(num->complex->bool)#(num->complex->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* In the field of fractions of a complete discrete valuation ring r with    *)
(* finite residue field, a uniformizer of the local field has valuation 1 at *)
(* the maximal ideal of r.                                                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_UNIFORMIZER_FRACTION_RING_VALUATION = prove
 (`!(r:A ring) m t.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        local_uniformizer (fraction_ring r) t
        ==> dedekind_valuation (r,fraction_ring r)
              (ring_fractionate r {a | ring_regular r a}) m t = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
    LOCAL_FIELD_FRACTION_RING_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `r:A ring` FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC `fr = ring_fractionate (r:A ring) {a | ring_regular r a}` THEN
  SUBGOAL_THEN
   `prime_ideal r (m:A->bool) /\ ~(m = {ring_0 r}) /\
    m SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; DVR_MAXIMAL_IDEAL_NONZERO;
                  PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [local_uniformizer]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `?a:A. a IN ring_carrier r /\ (t:A#A->bool) = (fr:A->A#A->bool) a`
  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ideal_generated r {a:A} = m` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `local_integers(fraction_ring (r:A ring))`;
      `fr:A->(A#A->bool)`; `{a:A}`] IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM; SING_SUBSET;
                 IMAGE_CLAUSES] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ideal_generated r {a:A} SUBSET ring_carrier r`
    ASSUME_TAC THENL
     [MESON_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fr:A->A#A->bool`; `ring_carrier (r:A ring)`]
      INJECTIVE_ON_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `fraction_ring (r:A ring)`; `fr:A->(A#A->bool)`;
    `m:A->bool`; `a:A`] DEDEKIND_VALUATION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `m:A->bool`]
    IDEAL_VALUATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For an isomorphism d of D onto G and a subgroup H of G, the images under  *)
(* d of chosen representatives of the left cosets of the preimage of H form  *)
(* a left transversal of H in G.                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_ISOMORPHISM_COSET_TRANSVERSAL = prove
 (`!(D:A group) (G:B group) d H.
        group_isomorphism (D,G) d /\ H subgroup_of G
        ==> {g | g IN group_carrier D /\ d g IN H} subgroup_of D /\
            IMAGE (\X. d(@g. g IN X))
              (IMAGE (\g. left_coset D g
                            {g | g IN group_carrier D /\ d g IN H})
                     (group_carrier D))
            SUBSET group_carrier G /\
            (!X X'. X IN IMAGE (\g. left_coset D g
                                  {g | g IN group_carrier D /\ d g IN H})
                           (group_carrier D) /\
                    X' IN IMAGE (\g. left_coset D g
                                  {g | g IN group_carrier D /\ d g IN H})
                           (group_carrier D) /\
                    d(@g. g IN X) = d(@g. g IN X')
                    ==> X = X') /\
            (!x y x' y'.
                x IN IMAGE (\X. d(@g. g IN X))
                      (IMAGE (\g. left_coset D g
                                    {g | g IN group_carrier D /\ d g IN H})
                             (group_carrier D)) /\
                y IN H /\
                x' IN IMAGE (\X. d(@g. g IN X))
                      (IMAGE (\g. left_coset D g
                                    {g | g IN group_carrier D /\ d g IN H})
                             (group_carrier D)) /\
                y' IN H /\
                group_mul G x y = group_mul G x' y'
                ==> x = x' /\ y = y') /\
            (!s. s IN group_carrier G
                 ==> ?x y. x IN IMAGE (\X. d(@g. g IN X))
                              (IMAGE (\g. left_coset D g
                                       {g | g IN group_carrier D /\
                                            d g IN H})
                                     (group_carrier D)) /\
                           y IN H /\ s = group_mul G x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `H1 = {g:A | g IN group_carrier D /\ (d:A->B) g IN H}` THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(H1:A->bool) subgroup_of D` ASSUME_TAC THENL
   [EXPAND_TAC "H1" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G:B group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier D ==> (d:A->B) x IN group_carrier G) /\
    (!x y. x IN group_carrier D /\ y IN group_carrier D
           ==> d(group_mul D x y) = group_mul G (d x) (d y)) /\
    (!x y. x IN group_carrier D /\ y IN group_carrier D /\ d x = d y
           ==> x = y) /\
    (!s. s IN group_carrier G ==> ?x. x IN group_carrier D /\ d x = s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_isomorphism (D,G) (d:A->B)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(H:B->bool) SUBSET group_carrier G /\ (H1:A->bool) SUBSET group_carrier D`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g:A. g IN H1 ==> g IN group_carrier D /\ (d:A->B) g IN H) /\
    (!g:A. g IN group_carrier D /\ (d:A->B) g IN H ==> g IN H1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H1" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A. g IN group_carrier D
          ==> (@x. x IN left_coset D g H1) IN group_carrier D /\
              left_coset D g H1 =
              left_coset D (@x. x IN left_coset D g H1) H1 /\
              group_mul D (group_inv D g) (@x. x IN left_coset D g H1) IN H1`
  (LABEL_TAC "c") THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@x. x IN left_coset D g H1) IN left_coset D (g:A) H1`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:A` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(@x. x IN left_coset D g H1) IN group_carrier (D:A group)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t y:A. s SUBSET t /\ y IN s ==> y IN t`) THEN
      EXISTS_TAC `left_coset D (g:A) H1` THEN ASM_SIMP_TAC[LEFT_COSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
    UNDISCH_TAC `(@x. x IN left_coset D g H1) IN left_coset D (g:A) H1` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the images of the representatives lie in G *)
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    (* distinct cosets have distinct images *)
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    USE_THEN "c" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(a:A) IN group_carrier D`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(b:A) IN group_carrier D`))) THEN
    ABBREV_TAC `ca = @x:A. x IN left_coset D a H1` THEN
    ABBREV_TAC `cb = @x:A. x IN left_coset D b H1` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ca:A = cb` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `(d:A->B) x = d y`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    (* uniqueness of the decomposition *)
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN X_GEN_TAC `y':B` THEN DISCH_TAC THEN
    DISCH_TAC THEN
    USE_THEN "c" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(a:A) IN group_carrier D`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(b:A) IN group_carrier D`))) THEN
    ABBREV_TAC `ca = @x:A. x IN left_coset D a H1` THEN
    ABBREV_TAC `cb = @x:A. x IN left_coset D b H1` THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `?h h':A. h IN group_carrier D /\ (d:A->B) h = y /\
               h' IN group_carrier D /\ d h' = y'`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A) IN H1 /\ (h':A) IN H1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul D ca (h:A) = group_mul D cb h'` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `(d:A->B) x = d y`)) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul D (group_inv D ca) (cb:A) =
      group_mul D h (group_inv D h')`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_mul D ca (h:A) = group_mul D cb h'` THEN GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `left_coset D (ca:A) H1 = left_coset D cb H1`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
      ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `left_coset D (a:A) H1 = left_coset D b H1`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ca:A = cb` SUBST_ALL_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ca"; "cb"] THEN AP_TERM_TAC THEN ABS_TAC THEN
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN
    MAP_EVERY EXISTS_TAC [`G:B group`; `(d:A->B) cb`] THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    (* existence of the decomposition *)
    X_GEN_TAC `s:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?g:A. g IN group_carrier D /\ (d:A->B) g = s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "c" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(g:A) IN group_carrier D`))) THEN
    ABBREV_TAC `cg = @x:A. x IN left_coset D g H1` THEN STRIP_TAC THEN
    EXISTS_TAC `(d:A->B) cg` THEN
    EXISTS_TAC `(d:A->B) (group_mul D (group_inv D cg) g)` THEN
    SUBGOAL_THEN `group_mul D (group_inv D cg) (g:A) IN H1` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul D (group_inv D cg) (g:A) =
        group_inv D (group_mul D (group_inv D g) cg)`
      SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(d:A->B) g = s`)) THEN
      SUBGOAL_THEN
       `g:A = group_mul D cg (group_mul D (group_inv D cg) g)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [GROUP_TAC; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]]]);;

(* ------------------------------------------------------------------------- *)
(* The carry cocycle of a generator of a finite cyclic group pulls back      *)
(* along an isomorphism to the carry cocycle of the preimage of the          *)
(* generator, and so do the classes, for two actions on one module that      *)
(* correspond along the isomorphism.                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_CARRY_COCYCLE_ISOMORPHISM = prove
 (`!(G':L group) (G:K group) (M:B group#(A->B->B)) (d:L->K) s' m.
        group_isomorphism (G',G) d /\ FINITE(group_carrier G') /\
        s' IN group_carrier G' /\ subgroup_generated G' {s'} = G'
        ==> group_compatible_cochain_map G' 2 d (\x:B. x)
              (group_carry_cocycle G M (d s') m) =
            group_carry_cocycle G' M s' m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_CARRY_COCYCLE_COMPATIBLE_INDEX] THEN
  REWRITE_TAC[group_carry_cocycle; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->L` THEN REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:num->L) 0 IN group_carrier G' /\ t 1 IN group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(G:K group)) = CARD(group_carrier(G':L group))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `group_isomorphism (G',G) (d:L->K)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':L group`; `G:K group`; `d:L->K`; `s':L`]
    GROUP_CYCLIC_INDEX_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;


let GROUP_CARRY_CLASS_ISOMORPHISM = prove
 (`!(G':L group) (G:K group) (M:B group#(int->B->B)) act' act (d:L->K) s' b.
        group_module integer_ring G' M act' /\
        group_module integer_ring G M act /\
        group_isomorphism (G',G) d /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> act (d g) x = act' g x) /\
        FINITE(group_carrier G') /\
        s' IN group_carrier G' /\ subgroup_generated G' {s'} = G' /\
        b IN group_invariants G M act
        ==> group_compatible_cohomology_map G' M act' 2 d (\x. x)
              (group_cohomology_class G M act 2
                (group_carry_cocycle G M (d s') b)) =
            group_cohomology_class G' M act' 2
              (group_carry_cocycle G' M s' b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(G:K group)) /\ (d:L->K) s' IN group_carrier G /\
    subgroup_generated G {d s'} = G`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(G':L group) isomorphic_group (G:K group)` ASSUME_TAC THENL
     [REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ISOMORPHIC_GROUP_FINITENESS];
      ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
      REWRITE_TAC[SET_RULE `{(f:X->Y) x} = IMAGE f {x}`] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_BY_EPIMORPHIC_IMAGE THEN
      EXISTS_TAC `G':L group` THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM; SING_SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[group_cohomology_class] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G':L group`; `G:K group`; `M:B group#(int->B->B)`;
    `act:K->B->B`; `M:B group#(int->B->B)`; `act':L->B->B`; `d:L->K`;
    `\x:B. x`; `2`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_carry_cocycle (G:K group) (M:B group#(int->B->B))
                        ((d:L->K) s') b` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`; `act:K->B->B`;
      `(d:L->K) s'`; `b:B`] GROUP_CARRY_COCYCLE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC GROUP_CARRY_COCYCLE_ISOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Artin map of a cyclic extension e of k that is unramified over P, on  *)
(* the idele that is a uniformizer of the completion at P and 1 elsewhere,   *)
(* raises a root of unity of order prime to P to the power N(P).             *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_UNIFORMIZER_ROOT_OF_UNITY = prove
 (`!k:A ring e:C ring f
   (art2:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->C->C) P z n t.
        number_field k /\ number_field e /\ ring_homomorphism(k,e) f /\
        galois_extension(k,e) f /\ cyclic_group(galois_group(k,e) f) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,e) f)
         art2 /\
        (!x. x IN principal_ideles k
             ==> art2 x = group_id(galois_group(k,e) f)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers e) Q /\ IMAGE f P SUBSET Q
                  ==> group_carrier(inertia_group(k,e) f
                                     (ring_of_integers e) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art2 x = idele_frobenius_outside (k,e) f S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        weakly_unramified (ring_of_integers k,ring_of_integers e) f P /\
        z IN ring_carrier e /\ ~(n = 0) /\ ring_pow e z n = ring_1 e /\
        ~(ring_of_num k n IN P) /\
        local_uniformizer
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) t
        ==> art2 (ring_1(infinite_adele_ring k),
                  RESTRICTION
                   {Q | prime_ideal (ring_of_integers k) Q /\
                        ~(Q = {ring_0 k})}
                   (\Q. if Q = P then t
                        else ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) Q)))) z =
            ring_pow e z (ideal_norm (ring_of_integers k) P)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o check (fun th ->
    concl th = `number_field(k:A ring)`)) THEN
  (* a prime of e over P *)
  MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `f:A->C`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':C->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  (* the completion is a local field and t a unit of valuation 1 *)
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (t:(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS o check
   (fun th -> concl th = `number_field(k:A ring)`)) THEN
  SUBGOAL_THEN `~(P = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_valuation
     (adic_completion_ring (ring_of_integers k) P,
      fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
     (ideal_generated (adic_completion_ring (ring_of_integers k) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
     (t:(num->A->bool)#(num->A->bool)->bool) = &1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LOCAL_UNIFORMIZER_FRACTION_RING_VALUATION THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_RESIDUE_FINITE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  (* the Artin element is the Frobenius element at w' *)
  MP_TAC(ISPECL
   [`k:A ring`; `e:C ring`; `f:A->C`;
    `art2:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->C->C`;
    `P:A->bool`; `w':C->bool`;
    `t:(num->A->bool)#(num->A->bool)->bool`]
    IDELIC_ARTIN_MAP_LOCAL_UNRAMIFIED_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_LOCAL_IDELE] THEN
  MP_TAC(ISPECL [`f:A->C`; `k:A ring`; `e:C ring`; `P:A->bool`;
                 `w':C->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1] THEN
  MATCH_MP_TAC NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Norms from an intermediate field of the completion. Let K/k be abelian    *)
(* with an Artin map art that maps the ideles concentrated at P into the     *)
(* decomposition group D of a prime W over P. If a in k_P is a norm from a   *)
(* field m between k_P and K_W, then art of the idele (a at P, 1 elsewhere)  *)
(* acts trivially on m: the norm is the product of the conjugates over the   *)
(* left cosets of the subgroup of D that fixes m.                            *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_NORM_INTERMEDIATE = prove
 (`!k:A ring N:D ring hN
   (art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D) P WK m a.
        number_field k /\ number_field N /\ ring_homomorphism(k,N) hN /\
        galois_extension(k,N) hN /\ abelian_group(galois_group(k,N) hN) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,N) hN)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,N) hN)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers N) Q /\ IMAGE hN P SUBSET Q
                  ==> group_carrier(inertia_group(k,N) hN
                                     (ring_of_integers N) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,N) hN S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers N) WK /\ IMAGE hN P SUBSET WK /\
        (!c. ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) c
             ==> art (ring_1(infinite_adele_ring k),
                      RESTRICTION
                       {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
                       (\Q. if Q = P then c
                            else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q)))) IN
                 group_carrier(decomposition_group(k,N) hN WK)) /\
        m subfield_of
          fraction_ring(adic_completion_ring (ring_of_integers N) WK) /\
        IMAGE (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers N) hN P WK)
              (ring_carrier
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        SUBSET m /\
        a IN norm_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               subfield_generated
                (fraction_ring(adic_completion_ring (ring_of_integers N) WK))
                m)
              (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers N) hN P WK)
        ==> !y. y IN m
                ==> adic_completion_field_hom
                     (ring_of_integers N,ring_of_integers N)
                     (art (ring_1(infinite_adele_ring k),
                           RESTRICTION
                            {Q | prime_ideal (ring_of_integers k) Q /\
                                 ~(Q = {ring_0 k})}
                            (\Q. if Q = P then a
                                 else ring_1(fraction_ring
                                        (adic_completion_ring
                                          (ring_of_integers k) Q)))))
                     WK WK y = y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `M = fraction_ring(adic_completion_ring (ring_of_integers (N:D ring)) WK)`
  THEN
  ABBREV_TAC
   `iN = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (N:D ring))
          hN P WK` THEN
  ABBREV_TAC `DK = decomposition_group(k:A ring,N:D ring) hN WK` THEN
  ABBREV_TAC
   `dN = \f x. if x IN ring_carrier
                        (M:((num->D->bool)#(num->D->bool)->bool)ring)
               then adic_completion_field_hom
                     (ring_of_integers (N:D ring),ring_of_integers N)
                     f WK WK x
               else x` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g y. y IN ring_carrier (M:((num->D->bool)#(num->D->bool)->bool)ring)
          ==> (dN:(D->D)->((num->D->bool)#(num->D->bool)->bool)->
                  ((num->D->bool)#(num->D->bool)->bool)) g y =
              adic_completion_field_hom
               (ring_of_integers (N:D ring),ring_of_integers N) g WK WK y`
  (LABEL_TAC "dN") THENL
   [EXPAND_TAC "dN" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(K:((num->A->bool)#(num->A->bool)->bool)ring) /\
    field(M:((num->D->bool)#(num->D->bool)->bool)ring) /\
    field_extension (K,M)
     (iN:((num->A->bool)#(num->A->bool)->bool)->
         ((num->D->bool)#(num->D->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated M m) =
    (m:((num->D->bool)#(num->D->bool)->bool)->bool) /\
    m SUBSET ring_carrier M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  (* a is the norm of a unit y0 of m *)
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[norm_group; IN_ELIM_THM] o check
   (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "norm_group"))
        (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:(num->D->bool)#(num->D->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN
   `(y0:(num->D->bool)#(num->D->bool)->bool) IN m /\ ~(y0 = ring_0 M)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subfield_generated M m)
                (y0:(num->D->bool)#(num->D->bool)->bool)` THEN
    ASM_SIMP_TAC[FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
                 CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y0:(num->D->bool)#(num->D->bool)->bool) IN ring_carrier M /\
    ring_unit M y0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit K (a:(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`K:((num->A->bool)#(num->A->bool)->bool)ring`;
      `subfield_generated M
        (m:((num->D->bool)#(num->D->bool)->bool)->bool)`;
      `iN:((num->A->bool)#(num->A->bool)->bool)->
          ((num->D->bool)#(num->D->bool)->bool)`] NORM_GROUP_SUBGROUP) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`iN:((num->A->bool)#(num->A->bool)->bool)->
            ((num->D->bool)#(num->D->bool)->bool)`;
        `I:((num->D->bool)#(num->D->bool)->bool)->
           ((num->D->bool)#(num->D->bool)->bool)`;
        `K:((num->A->bool)#(num->A->bool)->bool)ring`;
        `subfield_generated M
          (m:((num->D->bool)#(num->D->bool)->bool)->bool)`;
        `M:((num->D->bool)#(num->D->bool)->bool)ring`]
       FINITE_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED;
                   FIELD_EXTENSION_INTO_SUBFIELD_GENERATED] THEN
      SIMP_TAC[];
      REWRITE_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the subgroup that fixes m and its preimage in the decomposition group *)
  ABBREV_TAC
   `Hm = group_carrier
          (galois_group
            (subfield_generated M
              (m:((num->D->bool)#(num->D->bool)->bool)->bool),M) I)` THEN
  SUBGOAL_THEN
   `(Hm:(((num->D->bool)#(num->D->bool)->bool)->
         ((num->D->bool)#(num->D->bool)->bool))->bool) subgroup_of
    galois_group (K,M)
     (iN:((num->A->bool)#(num->A->bool)->bool)->
         ((num->D->bool)#(num->D->bool)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Hm" THEN MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN (Hm:(((num->D->bool)#(num->D->bool)->bool)->
                  ((num->D->bool)#(num->D->bool)->bool))->bool)
        ==> !y. y IN m ==> s y = y`
  (LABEL_TAC "Hm") THENL
   [EXPAND_TAC "Hm" THEN GEN_TAC THEN
    MP_TAC(ISPECL
     [`iN:((num->A->bool)#(num->A->bool)->bool)->
          ((num->D->bool)#(num->D->bool)->bool)`;
      `s:((num->D->bool)#(num->D->bool)->bool)->
         ((num->D->bool)#(num->D->bool)->bool)`;
      `K:((num->A->bool)#(num->A->bool)->bool)ring`;
      `M:((num->D->bool)#(num->D->bool)->bool)ring`;
      `m:((num->D->bool)#(num->D->bool)->bool)->bool`]
     IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`DK:(D->D)group`;
    `galois_group (K,M)
      (iN:((num->A->bool)#(num->A->bool)->bool)->
          ((num->D->bool)#(num->D->bool)->bool))`;
    `dN:(D->D)->((num->D->bool)#(num->D->bool)->bool)->
        ((num->D->bool)#(num->D->bool)->bool)`;
    `Hm:(((num->D->bool)#(num->D->bool)->bool)->
         ((num->D->bool)#(num->D->bool)->bool))->bool`]
   GROUP_ISOMORPHISM_COSET_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `H1 = {g | g IN group_carrier (DK:(D->D)group) /\
              (dN:(D->D)->((num->D->bool)#(num->D->bool)->bool)->
                  ((num->D->bool)#(num->D->bool)->bool)) g IN Hm}` THEN
  ABBREV_TAC
   `CS = IMAGE (\g. left_coset (DK:(D->D)group) g H1) (group_carrier DK)`
  THEN
  ABBREV_TAC
   `R = IMAGE (\X. (dN:(D->D)->((num->D->bool)#(num->D->bool)->bool)->
                       ((num->D->bool)#(num->D->bool)->bool))
                   (@g. g IN X))
              (CS:((D->D)->bool)->bool)` THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  STRIP_TAC THEN
  (* the norm of y0 as the product over the transversal *)
  MP_TAC(ISPECL
   [`iN:((num->A->bool)#(num->A->bool)->bool)->
        ((num->D->bool)#(num->D->bool)->bool)`;
    `K:((num->A->bool)#(num->A->bool)->bool)ring`;
    `M:((num->D->bool)#(num->D->bool)->bool)ring`;
    `m:((num->D->bool)#(num->D->bool)->bool)->bool`;
    `R:(((num->D->bool)#(num->D->bool)->bool)->
        ((num->D->bool)#(num->D->bool)->bool))->bool`;
    `y0:(num->D->bool)#(num->D->bool)->bool`]
   ALGEBRA_NORM_GALOIS_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the Artin element lies in H1 *)
  MP_TAC(ISPECL
   [`k:A ring`; `N:D ring`; `hN:A->D`;
    `art:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D`;
    `P:A->bool`; `WK:D->bool`; `H1:(D->D)->bool`;
    `a:(num->A->bool)#(num->A->bool)->bool`]
   IDELIC_ARTIN_MAP_LOCAL_COSET_NORM_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    EXISTS_TAC `y0:(num->D->bool)#(num->D->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "H1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `g:D->D` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        USE_THEN "Hm" (fun hm -> MP_TAC(MATCH_MP hm th))) THEN
      DISCH_THEN(MP_TAC o SPEC `y0:(num->D->bool)#(num->D->bool)->bool`) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "R" THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o snd)
      THEN REWRITE_TAC[] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[o_THM] THEN
      X_GEN_TAC `X:(D->D)->bool` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[] THEN EXPAND_TAC "H1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN X_GEN_TAC `y:(num->D->bool)#(num->D->bool)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:(num->D->bool)#(num->D->bool)->bool) IN ring_carrier M`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      USE_THEN "Hm" (fun hm -> MP_TAC(MATCH_MP hm th))) THEN
    DISCH_THEN(MP_TAC o SPEC `y:(num->D->bool)#(num->D->bool)->bool`) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Artin map of the completions by uniqueness. Let N/k be abelian with   *)
(* an Artin map art, W a prime of N over P, and suppose that c |-> art(c at  *)
(* P, 1 elsewhere) is a homomorphism of k_P^x into the decomposition group D *)
(* of W. If z in N has order prime to N(P), the uniformizers of k_P act on z *)
(* by z |-> z^N(P), and g^m = 1 on D whenever N(P)^m == 1 modulo the order   *)
(* of z, then that homomorphism, read in the Galois group of N_W over k_P,   *)
(* is the Artin map of the extension N_W of the local field k_P.             *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_EXTENSION_ARTIN_MAP = prove
 (`!k:A ring N:D ring hN
   (art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D) P WK z i'.
        number_field k /\ number_field N /\ ring_homomorphism(k,N) hN /\
        galois_extension(k,N) hN /\ abelian_group(galois_group(k,N) hN) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,N) hN)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,N) hN)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers N) Q /\ IMAGE hN P SUBSET Q
                  ==> group_carrier(inertia_group(k,N) hN
                                     (ring_of_integers N) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,N) hN S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers N) WK /\ IMAGE hN P SUBSET WK /\
        group_homomorphism
         (unit_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)),
          decomposition_group(k,N) hN WK)
         (\c. art (ring_1(infinite_adele_ring k),
                   RESTRICTION
                    {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0 k})}
                    (\Q. if Q = P then c
                         else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q))))) /\
        z IN ring_carrier N /\
        coprime(ring_order N z,ideal_norm (ring_of_integers k) P) /\
        (!t. local_uniformizer
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) t
             ==> art (ring_1(infinite_adele_ring k),
                      RESTRICTION
                       {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
                       (\Q. if Q = P then t
                            else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q)))) z =
                 ring_pow N z (ideal_norm (ring_of_integers k) P)) /\
        (!m g. (ideal_norm (ring_of_integers k) P EXP m == 1)
               (mod (ring_order N z)) /\
               g IN group_carrier(decomposition_group(k,N) hN WK)
               ==> group_pow (decomposition_group(k,N) hN WK) g m =
                   group_id(decomposition_group(k,N) hN WK)) /\
        (!x. x IN ring_carrier
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P))
             ==> i' x =
                 adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers N) hN P WK x)
        ==> !a. ring_unit
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 a
                ==> local_extension_artin_map
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P),
                      fraction_ring(adic_completion_ring
                        (ring_of_integers N) WK))
                     i' a =
                    {\x. if x IN ring_carrier
                                  (fraction_ring(adic_completion_ring
                                    (ring_of_integers N) WK))
                         then adic_completion_field_hom
                               (ring_of_integers N,ring_of_integers N)
                               (art (ring_1(infinite_adele_ring k),
                                     RESTRICTION
                                      {Q | prime_ideal
                                            (ring_of_integers k) Q /\
                                           ~(Q = {ring_0 k})}
                                      (\Q. if Q = P then a
                                           else ring_1(fraction_ring
                                                  (adic_completion_ring
                                                    (ring_of_integers k) Q)))))
                               WK WK x
                         else x}`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(N:D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* k_P is a local field with N(P) residue classes *)
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[GSYM ideal_norm] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o CONJUNCT1)))) THEN
  (* N_W is finite Galois over k_P *)
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  (* the decomposition group is its Galois group, compatibly with N -> N_W *)
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP)
  THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  (* N -> N_W is a monomorphism *)
  MP_TAC(ISPECL [`ring_of_integers (N:D ring)`; `N:D ring`; `I:D->D`;
                 `WK:D->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
               RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `M = fraction_ring(adic_completion_ring (ring_of_integers (N:D ring)) WK)`
  THEN
  ABBREV_TAC
   `iN = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (N:D ring))
          hN P WK` THEN
  ABBREV_TAC `DK = decomposition_group(k:A ring,N:D ring) hN WK` THEN
  ABBREV_TAC
   `dN = \f x. if x IN ring_carrier (M:ncpl ring)
               then adic_completion_field_hom
                     (ring_of_integers (N:D ring),ring_of_integers N)
                     f WK WK x
               else x` THEN
  ABBREV_TAC
   `io = fraction_field_map (ring_of_integers (N:D ring),N) I
          (M:ncpl ring)
          (ring_fractionate (adic_completion_ring (ring_of_integers N) WK)
            {a | ring_regular
                  (adic_completion_ring (ring_of_integers N) WK) a} o
           adic_completion_ring_map (ring_of_integers N) WK)` THEN
  ABBREV_TAC `q = ideal_norm (ring_of_integers (k:A ring)) P` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "io0")) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier N ==> (io:D->ncpl) x IN ring_carrier M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. y IN ring_carrier (M:ncpl ring)
          ==> (dN:(D->D)->ncpl->ncpl) g y =
              adic_completion_field_hom
               (ring_of_integers (N:D ring),ring_of_integers N) g WK WK y`
  (LABEL_TAC "dN") THENL
   [EXPAND_TAC "dN" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN group_carrier (DK:(D->D)group) /\ x IN ring_carrier N
          ==> adic_completion_field_hom
               (ring_of_integers (N:D ring),ring_of_integers N) f WK WK
               ((io:D->ncpl) x) =
              io (f x)`
  (LABEL_TAC "io") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "io0" (MP_TAC o SPEC `f:D->D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:D`) THEN ASM_SIMP_TAC[];
    REMOVE_THEN "io0" (K ALL_TAC)] THEN
  (* the local ideles at P go into the decomposition group *)
  SUBGOAL_THEN
   `!c. ring_unit K (c:kcpl)
        ==> (art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D)
            (ring_1(infinite_adele_ring k),
             RESTRICTION
              {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
              (\Q. if Q = P then c
                   else ring_1(fraction_ring(adic_completion_ring
                                 (ring_of_integers k) Q)))) IN
            group_carrier (DK:(D->D)group)`
  (LABEL_TAC "a") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism] o
      check (fun th ->
        can (find_term (fun t -> t = `unit_group (K:kcpl ring)`))
            (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the hypotheses of the uniqueness theorem *)
  SUBGOAL_THEN `abelian_group(galois_group (K,M) (iN:kcpl->ncpl))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`DK:(D->D)group`; `galois_group (K,M) (iN:kcpl->ncpl)`]
      ISOMORPHIC_GROUP_ABELIANNESS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[isomorphic_group] THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    EXPAND_TAC "DK" THEN REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(io:D->ncpl) z IN ring_carrier M /\
    ring_order M (io z) = ring_order N z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_ORDER_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m s. (q EXP m == 1) (mod (ring_order N (z:D))) /\
          s IN group_carrier(galois_group (K,M) (iN:kcpl->ncpl))
          ==> group_pow (galois_group (K,M) iN) s m =
              group_id(galois_group (K,M) iN)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `s:ncpl->ncpl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?g:D->D. g IN group_carrier DK /\ (dN:(D->D)->ncpl->ncpl) g = s`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_isomorphism (DK,galois_group (K,M) (iN:kcpl->ncpl))
         (dN:(D->D)->ncpl->ncpl)` THEN
      REWRITE_TAC[GROUP_ISOMORPHISM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`DK:(D->D)group`; `galois_group (K,M) (iN:kcpl->ncpl)`;
      `dN:(D->D)->ncpl->ncpl`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    SUBGOAL_THEN `group_pow DK (g:D->D) n = group_id DK` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "group_pow"))
            (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_OF_ID;
                    GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group K,galois_group (K,M) (iN:kcpl->ncpl))
     ((dN:(D->D)->ncpl->ncpl) o
      (\c. (art:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D)
           (ring_1(infinite_adele_ring k),
            RESTRICTION
             {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
             (\Q. if Q = P then c
                  else ring_1(fraction_ring(adic_completion_ring
                                (ring_of_integers k) Q))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `DK:(D->D)group` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. local_uniformizer K (t:kcpl)
        ==> (dN:(D->D)->ncpl->ncpl)
            ((art:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D)
             (ring_1(infinite_adele_ring k),
              RESTRICTION
               {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
               (\Q. if Q = P then t
                    else ring_1(fraction_ring(adic_completion_ring
                                  (ring_of_integers k) Q)))))
            ((io:D->ncpl) z) =
            ring_pow M (io z) q`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:kcpl` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit K (t:kcpl)` ASSUME_TAC THENL
     [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m a. m subfield_of (M:ncpl ring) /\
          IMAGE (iN:kcpl->ncpl) (ring_carrier K) SUBSET m /\
          a IN norm_group (K,subfield_generated M m) iN
          ==> !y. y IN m
                  ==> (dN:(D->D)->ncpl->ncpl)
                      ((art:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                        D->D)
                       (ring_1(infinite_adele_ring k),
                        RESTRICTION
                         {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
                         (\Q. if Q = P then a
                              else ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) Q)))))
                      y = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:ncpl->bool`; `a:kcpl`] THEN STRIP_TAC THEN
    X_GEN_TAC `y:ncpl` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:ncpl) IN ring_carrier M` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    USE_THEN "dN" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:D ring`; `hN:A->D`;
      `art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D`;
      `P:A->bool`; `WK:D->bool`; `m:ncpl->bool`; `a:kcpl`]
     IDELIC_ARTIN_MAP_LOCAL_NORM_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the same for a map i' that agrees with iN on k_P *)
  SUBGOAL_THEN
   `IMAGE (i':kcpl->ncpl) (ring_carrier K) =
    IMAGE (iN:kcpl->ncpl) (ring_carrier K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (K,M) (iN:kcpl->ncpl) /\
    field_extension (K,M) (i':kcpl->ncpl)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION];
      DISCH_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_EQ THEN
      EXISTS_TAC `iN:kcpl->ncpl` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`iN:kcpl->ncpl`; `i':kcpl->ncpl`; `K:kcpl ring`; `K:kcpl ring`;
    `M:ncpl ring`] GALOIS_EXTENSION_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `galois_group (K,M) (i':kcpl->ncpl) = galois_group (K,M) (iN:kcpl->ncpl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m a. m subfield_of (M:ncpl ring) /\
          IMAGE (iN:kcpl->ncpl) (ring_carrier K) SUBSET m /\
          a IN norm_group (K,subfield_generated M m) (i':kcpl->ncpl)
          ==> !y. y IN m
                  ==> (dN:(D->D)->ncpl->ncpl)
                      ((art:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                        D->D)
                       (ring_1(infinite_adele_ring k),
                        RESTRICTION
                         {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
                         (\Q. if Q = P then a
                              else ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) Q)))))
                      y = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:ncpl->bool`; `a:kcpl`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "norm_group"))
          (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(a:kcpl) IN norm_group (K,subfield_generated M (m:ncpl->bool))
                             (i':kcpl->ncpl)` THEN
    REWRITE_TAC[norm_group; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y0:ncpl` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_NORM_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`iN:kcpl->ncpl`; `K:kcpl ring`; `M:ncpl ring`; `m:ncpl->bool`]
       FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[field_extension] THEN SIMP_TAC[];
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  (* the uniqueness theorem *)
  MP_TAC(ISPECL
   [`K:kcpl ring`; `M:ncpl ring`; `i':kcpl->ncpl`; `(io:D->ncpl) z`;
    `(dN:(D->D)->ncpl->ncpl) o
     (\c. (art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->D->D)
          (ring_1(infinite_adele_ring k),
           RESTRICTION
            {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
            (\Q. if Q = P then c
                 else ring_1(fraction_ring(adic_completion_ring
                               (ring_of_integers k) Q)))))`]
   LOCAL_EXTENSION_ARTIN_MAP_UNIQUE) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  EXPAND_TAC "dN" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic enlargement of a cyclic extension l/k at a prime W over P  *)
(* has an Artin map artK that restricts to the given Artin map of l, and at  *)
(* a prime WK of l(z) over W the local ideles at P are mapped by artK to the *)
(* Artin map of the completion of l(z) at WK over k_P: the hypotheses of the *)
(* uniqueness theorem hold there (the Frobenius of k(z) on z, the norms from *)
(* intermediate fields, the exponent of the decomposition group).            *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP_ENLARGEMENT = prove
 (`!k:A ring l:B ring h
   (art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) P W.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W
        ==> ?j z
             (artK:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                   complex->complex) WK.
              number_field
               (subfield_generated complex_ring
                 (z INSERT IMAGE j (ring_carrier l))) /\
              ring_homomorphism
               (l,subfield_generated complex_ring
                    (z INSERT IMAGE j (ring_carrier l))) j /\
              galois_extension
               (k,subfield_generated complex_ring
                    (z INSERT IMAGE j (ring_carrier l))) (j o h) /\
              abelian_group
               (galois_group
                 (k,subfield_generated complex_ring
                      (z INSERT IMAGE j (ring_carrier l))) (j o h)) /\
              (!x y. x IN group_carrier(unit_group(adele_ring k)) /\
                     y IN ring_carrier l
                     ==> artK x (j y) = j(art x y)) /\
              prime_ideal
               (ring_of_integers
                 (subfield_generated complex_ring
                   (z INSERT IMAGE j (ring_carrier l)))) WK /\
              IMAGE j W SUBSET WK /\
              !a. ring_unit
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P)) a
                  ==> artK (ring_1(infinite_adele_ring k),
                            RESTRICTION
                             {Q | prime_ideal (ring_of_integers k) Q /\
                                  ~(Q = {ring_0 k})}
                             (\Q. if Q = P then a
                                  else ring_1(fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers k) Q)))) IN
                      group_carrier
                       (decomposition_group
                         (k,subfield_generated complex_ring
                              (z INSERT IMAGE j (ring_carrier l)))
                         (j o h) WK) /\
                      !i'. (!x. x IN ring_carrier
                                  (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P))
                                ==> i' x =
                                    adic_completion_field_hom
                                     (ring_of_integers k,
                                      ring_of_integers
                                       (subfield_generated complex_ring
                                         (z INSERT IMAGE j
                                            (ring_carrier l))))
                                     (j o h) P WK x)
                      ==>
                      local_extension_artin_map
                       (fraction_ring(adic_completion_ring
                          (ring_of_integers k) P),
                        fraction_ring(adic_completion_ring
                          (ring_of_integers
                            (subfield_generated complex_ring
                              (z INSERT IMAGE j (ring_carrier l)))) WK))
                       i' a =
                      {\x. if x IN ring_carrier
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers
                                        (subfield_generated complex_ring
                                          (z INSERT IMAGE j
                                             (ring_carrier l)))) WK))
                           then adic_completion_field_hom
                                 (ring_of_integers
                                   (subfield_generated complex_ring
                                     (z INSERT IMAGE j (ring_carrier l))),
                                  ring_of_integers
                                   (subfield_generated complex_ring
                                     (z INSERT IMAGE j (ring_carrier l))))
                                 (artK (ring_1(infinite_adele_ring k),
                                        RESTRICTION
                                         {Q | prime_ideal
                                               (ring_of_integers k) Q /\
                                              ~(Q = {ring_0 k})}
                                         (\Q. if Q = P then a
                                              else ring_1(fraction_ring
                                                    (adic_completion_ring
                                                      (ring_of_integers k)
                                                      Q)))))
                                 WK WK x
                           else x}`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the cyclotomic enlargement N = l(z) with its Artin map *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
                 `P:A->bool`; `W:B->bool`] CYCLOTOMIC_ENLARGEMENT_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:B->complex` (X_CHOOSE_THEN `z:complex`
   (X_CHOOSE_THEN `p:num`
    (X_CHOOSE_THEN `art2:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`
   (X_CHOOSE_THEN `artK:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC
   [`j:B->complex`; `z:complex`;
    `artK:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`]
  THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,complex_ring) ((j:B->complex) o (h:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `(j:B->complex) o (h:A->B)`;
                 `z:complex`; `p:num`] CYCLOTOMIC_PRIME_SUBFIELD_FACTS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `j:B->complex`;
                 `z:complex`; `p:num`] CYCLOTOMIC_PRIME_SUBFIELD_FACTS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
  ABBREV_TAC
   `E = subfield_generated complex_ring
         (z INSERT IMAGE ((j:B->complex) o (h:A->B)) (ring_carrier k))` THEN
  ABBREV_TAC
   `N = subfield_generated complex_ring
         (z INSERT IMAGE (j:B->complex) (ring_carrier l))` THEN
  SUBGOAL_THEN `ring_homomorphism(k,N) ((j:B->complex) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the restrictions to l and E *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:complex ring`; `N:complex ring`;
                 `h:A->B`; `(j:B->complex) o (h:A->B)`; `j:B->complex`;
                 `I:complex->complex`] GALOIS_COMPOSITUM_RESTRICTIONS) THEN
  ASM_REWRITE_TAC[o_THM; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:(complex->complex)->B->B`
   (X_CHOOSE_THEN `r2:(complex->complex)->complex->complex`
    STRIP_ASSUME_TAC)) THEN
  (* a prime WK of N above W *)
  MP_TAC(ISPECL [`l:B ring`; `N:complex ring`; `j:B->complex`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `WK:complex->bool` STRIP_ASSUME_TAC o CONJUNCT2)
    THEN
  EXISTS_TAC `WK:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `N:complex ring`; `j:B->complex`; `W:B->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o SPEC `WK:complex->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `IMAGE ((j:B->complex) o (h:A->B)) P SUBSET WK` ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (j:B->complex) W` THEN ASM_SIMP_TAC[IMAGE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:complex ring`; `N:complex ring`; `I:complex->complex`;
                 `WK:complex->bool`] FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `w' = {x | x IN ring_carrier(ring_of_integers (E:complex ring)) /\
              I x IN (WK:complex->bool)}` THEN
  SUBGOAL_THEN `IMAGE ((j:B->complex) o (h:A->B)) P SUBSET w'`
  ASSUME_TAC THENL
   [EXPAND_TAC "w'" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; I_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers(k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
        PRIME_IMP_RING_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `IMAGE ((j:B->complex) o (h:A->B)) P SUBSET WK` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* ramification: E unramified at P, N/l unramified at WK *)
  SUBGOAL_THEN `galois_extension(l,N) (j:B->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
    ASM_REWRITE_TAC[field_extension] THEN
    ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING;
                 NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `weakly_unramified (ring_of_integers k,ring_of_integers E)
                 ((j:B->complex) o (h:A->B)) P`
  ASSUME_TAC THENL
   [REWRITE_TAC[weakly_unramified] THEN X_GEN_TAC `Q:complex->bool` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`(j:B->complex) o (h:A->B)`; `k:A ring`; `E:complex ring`;
                   `P:A->bool`; `Q:complex->bool`]
                     NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:complex->bool` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "inertia_group")) (concl th) &&
      can (find_term ((=) `E:complex ring`)) (concl th))) THEN
    ASM_SIMP_TAC[CARD_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers l,ring_of_integers N)
    (j:B->complex) WK = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->complex`; `l:B ring`; `N:complex ring`; `W:B->bool`;
                   `WK:complex->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `WK:complex->bool` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "inertia_group")) (concl th) &&
      can (find_term ((=) `l:B ring`)) (concl th))) THEN
    ASM_SIMP_TAC[CARD_SING];
    ALL_TAC] THEN
  (* the order of the decomposition group of l divides that of E *)
  SUBGOAL_THEN
   `CARD(group_carrier (decomposition_group(k,l) (h:A->B) W)) divides
    CARD(group_carrier(decomposition_group(k,E) ((j:B->complex) o (h:A->B))
      w'))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `w':complex->bool` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "num_divides"))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the Frobenius element at WK *)
  MP_TAC(ISPECL [`(j:B->complex) o (h:A->B)`; `k:A ring`; `N:complex ring`;
                 `P:A->bool`; `WK:complex->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph = frobenius_element (k:A ring,N:complex ring)
          ((j:B->complex) o (h:A->B)) (ring_of_integers N) WK` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(ph:complex->complex) IN group_carrier
     (galois_group(k:A ring,N:complex ring) ((j:B->complex) o (h:A->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(ph:complex->complex) IN group_carrier
       (decomposition_group(k:A ring,N:complex ring)
         ((j:B->complex) o (h:A->B)) WK)` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the local ideles at P map homomorphically into the decomposition group *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:complex ring`; `N:complex ring`;
                 `h:A->B`; `(j:B->complex) o (h:A->B)`; `j:B->complex`;
                 `I:complex->complex`;
                 `artK:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`;
                 `art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
                 `art2:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`;
                 `P:A->bool`; `WK:complex->bool`; `ph:complex->complex`]
    IDELIC_ARTIN_MAP_LOCAL_HOMOMORPHISM_COMPOSITUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ASM_REWRITE_TAC[o_THM; I_THM; I_O_ID];
    DISCH_THEN(LABEL_TAC "hom")] THEN
  (* finiteness and the exponent of the decomposition group of N *)
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
    FINITE(group_carrier(galois_group(k,E) ((j:B->complex) o (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW);
      MP_TAC(ISPECL [`k:A ring`; `E:complex ring`;
                     `(j:B->complex) o (h:A->B)`] NUMBER_FIELD_TOWER_LAW)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = CARD(group_carrier(decomposition_group(k:A ring,E:complex ring)
              ((j:B->complex) o (h:A->B)) w'))` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    MATCH_MP_TAC(MESON[CARD_EQ_0; MEMBER_NOT_EMPTY]
     `!s:(complex->complex)->bool x. FINITE s /\ x IN s
                                      ==> ~(CARD s = 0)`) THEN
    EXISTS_TAC `I:complex->complex` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
       `group_carrier (galois_group(k:A ring,E:complex ring)
                       ((j:B->complex) o (h:A->B)))` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; DECOMPOSITION_GROUP] THEN
      SIMP_TAC[];
      MP_TAC(ISPECL [`decomposition_group(k:A ring,E:complex ring)
                       ((j:B->complex) o (h:A->B)) w'`] GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP)]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `E:complex ring`; `(j:B->complex) o (h:A->B)`;
                 `z:complex`; `p:num`; `P:A->bool`; `w':complex->bool`]
    CYCLOTOMIC_FROBENIUS_DECOMPOSITION_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ord" o CONJUNCT2) THEN
  ABBREV_TAC `q = ideal_norm (ring_of_integers (k:A ring)) P` THEN
  SUBGOAL_THEN `coprime(p:num,q)` ASSUME_TAC THENL
   [USE_THEN "ord" (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN
    MP_TAC(SPEC `n:num` num_CASES) THEN REWRITE_TAC[ASSUME `~(n = 0)`] THEN
    DISCH_THEN(X_CHOOSE_THEN `n':num` SUBST1_TAC) THEN
    REWRITE_TAC[EXP] THEN SPEC_TAC(`q EXP n'`,`x:num`) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m g. (q EXP m == 1) (mod p) /\
          g IN group_carrier
                (decomposition_group(k:A ring,N:complex ring)
                  ((j:B->complex) o (h:A->B)) WK)
          ==> group_pow (decomposition_group(k,N) (j o h) WK) g m =
              group_id(decomposition_group(k,N) (j o h) WK)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `g:complex->complex`] THEN
    USE_THEN "ord" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num` SUBST1_TAC)
      ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(g:complex->complex) IN group_carrier
       (galois_group(k:A ring,N:complex ring) ((j:B->complex) o (h:A->B)))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `(g:complex->complex) IN group_carrier
          (decomposition_group(k:A ring,N:complex ring)
            ((j:B->complex) o (h:A->B)) WK)`)) THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `E:complex ring`; `N:complex ring`;
      `h:A->B`; `(j:B->complex) o (h:A->B)`; `j:B->complex`;
      `I:complex->complex`; `r1:(complex->complex)->B->B`;
      `r2:(complex->complex)->complex->complex`; `WK:complex->bool`;
      `g:complex->complex`] DECOMPOSITION_GROUP_COMPOSITUM_EXPONENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      ASM_REWRITE_TAC[o_THM; I_THM; I_O_ID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(k:A ring,N:complex ring) ((j:B->complex) o (h:A->B))`;
      `c:num`] (GEN_ALL GROUP_POW_ID)) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
    ALL_TAC] THEN
  REMOVE_THEN "ord" (K ALL_TAC) THEN
  (* the uniformizers of k_P act on z through the Frobenius of E *)
  SUBGOAL_THEN
   `!t. local_uniformizer
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
         t
        ==> (artK:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
             complex->complex)
            (ring_1(infinite_adele_ring k),
             RESTRICTION
              {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
              (\Q. if Q = P then t
                   else ring_1(fraction_ring(adic_completion_ring
                                 (ring_of_integers k) Q)))) z =
            ring_pow N z q`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:kcpl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `ring_unit (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)) (t:kcpl)`
    ASSUME_TAC THENL [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:kcpl`] LOCAL_IDELES_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `E:complex ring`; `(j:B->complex) o (h:A->B)`;
      `art2:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`;
      `P:A->bool`; `z:complex`; `p:num`; `t:kcpl`]
     IDELIC_ARTIN_MAP_LOCAL_UNIFORMIZER_ROOT_OF_UNITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_IMP_NZ]; ASM_SMT_TAC[RING_POW_RING_ORDER]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    W(fun (asl,w) ->
      let x = rand(rator(lhand w)) in
      FIRST_X_ASSUM(MP_TAC o SPECL [x; `z:complex`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `art2:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`))
            (concl th) &&
        can (find_term ((=) `artK:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`))
            (concl th)))) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["E"; "N"] THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* the Artin map of the completions by uniqueness *)
  X_GEN_TAC `a:kcpl` THEN DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism])
    THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i':kcpl->(num->complex->bool)#(num->complex->bool)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:complex ring`; `(j:B->complex) o (h:A->B)`;
      `artK:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`;
      `P:A->bool`; `WK:complex->bool`; `z:complex`;
      `i':kcpl->(num->complex->bool)#(num->complex->bool)->bool`]
     IDELIC_ARTIN_MAP_LOCAL_EXTENSION_ARTIN_MAP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The idelic Artin map of a cyclic extension of number fields, on the       *)
(* ideles concentrated at a prime P, is the Artin map of the completions:    *)
(* the Artin element of the idele (a at P, 1 elsewhere) lies in the          *)
(* decomposition group of W, and its map of completions is the Artin element *)
(* of a for the extension L_W of K_P. Proof: the Artin map of the completion *)
(* of the cyclotomic enlargement, and the tower rule down to L_W.            *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP = prove
 (`!k:A ring l:B ring h
   (art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) P W.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W
        ==> !a. ring_unit
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 a
                ==> art (ring_1(infinite_adele_ring k),
                         RESTRICTION
                          {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
                          (\Q. if Q = P then a
                               else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q)))) IN
                    group_carrier(decomposition_group(k,l) h W) /\
                    local_extension_artin_map
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P),
                      fraction_ring(adic_completion_ring
                        (ring_of_integers l) W))
                     (adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h P W) a =
                    {\x. if x IN ring_carrier
                                  (fraction_ring(adic_completion_ring
                                    (ring_of_integers l) W))
                         then adic_completion_field_hom
                               (ring_of_integers l,ring_of_integers l)
                               (art (ring_1(infinite_adele_ring k),
                                     RESTRICTION
                                      {Q | prime_ideal
                                            (ring_of_integers k) Q /\
                                           ~(Q = {ring_0 k})}
                                      (\Q. if Q = P then a
                                           else ring_1(fraction_ring
                                                  (adic_completion_ring
                                                    (ring_of_integers k) Q)))))
                               W W x
                         else x}`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the cyclotomic enlargement and the Artin map of its completion *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
                 `P:A->bool`; `W:B->bool`]
    IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP_ENLARGEMENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:B->complex` (X_CHOOSE_THEN `z:complex`
   (X_CHOOSE_THEN `artK:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex`
    (X_CHOOSE_THEN `WK:complex->bool` MP_TAC)))) THEN
  ABBREV_TAC
   `N = subfield_generated complex_ring
         (z INSERT IMAGE (j:B->complex) (ring_carrier l))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(N:complex ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,N) ((j:B->complex) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `N:complex ring`; `j:B->complex`; `W:B->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o SPEC `WK:complex->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `IMAGE ((j:B->complex) o (h:A->B)) P SUBSET WK` ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (j:B->complex) W` THEN ASM_SIMP_TAC[IMAGE_SUBSET];
    ALL_TAC] THEN
  (* the restriction of the Galois group of N to l, on decomposition groups *)
  MP_TAC(ISPECL [`h:A->B`; `(j:B->complex) o (h:A->B)`; `I:A->A`;
                 `j:B->complex`; `k:A ring`; `l:B ring`; `k:A ring`;
                 `N:complex ring`] GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; RING_HOMOMORPHISM_I; o_THM;
               I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:(complex->complex)->B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r1")
     (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `N:complex ring`; `h:A->B`;
                 `j:B->complex`; `r1:(complex->complex)->B->B`;
                 `WK:complex->bool`] DECOMPOSITION_GROUP_RESTRICTION_ONTO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the completions *)
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:complex ring`; `(j:B->complex) o (h:A->B)`;
                 `P:A->bool`; `WK:complex->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `N:complex ring`; `j:B->complex`; `W:B->bool`;
                 `WK:complex->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) P))
        ==> adic_completion_field_hom (ring_of_integers k,ring_of_integers N)
             ((j:B->complex) o (h:A->B)) P WK x =
            adic_completion_field_hom (ring_of_integers l,ring_of_integers N)
             j W WK
             (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h P W x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `ring_of_integers(l:B ring)`;
      `ring_of_integers(N:complex ring)`; `h:A->B`; `j:B->complex`;
      `P:A->bool`; `W:B->bool`; `WK:complex->bool`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`;
      `fraction_ring(adic_completion_ring
                     (ring_of_integers (N:complex ring)) WK)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring)) W)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) W) a}`;
      `ring_fractionate
       (adic_completion_ring (ring_of_integers (N:complex ring)) WK)
        {a | ring_regular (adic_completion_ring (ring_of_integers N) WK) a}`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
      TRY(MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
          MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
          ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING]) THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[GSYM adic_completion_field_hom]];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `L = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`
  THEN
  ABBREV_TAC
   `M = fraction_ring(adic_completion_ring
          (ring_of_integers (N:complex ring)) WK)` THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`
  THEN
  ABBREV_TAC
   `jW = adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (N:complex ring))
          j W WK` THEN
  ABBREV_TAC
   `iN = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (N:complex ring))
          ((j:B->complex) o (h:A->B)) P WK` THEN
  ABBREV_TAC `DW = decomposition_group(k:A ring,l:B ring) h W` THEN
  ABBREV_TAC
   `DK = decomposition_group(k:A ring,N:complex ring)
          ((j:B->complex) o (h:A->B)) WK` THEN
  ABBREV_TAC
   `dW = \f x. if x IN ring_carrier (L:lcpl ring)
               then adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers l)
                     f W W x
               else x` THEN
  ABBREV_TAC
   `dN = \f x. if x IN ring_carrier (M:ccpl ring)
               then adic_completion_field_hom
                     (ring_of_integers (N:complex ring),ring_of_integers N)
                     f WK WK x
               else x` THEN
  SUBGOAL_THEN
   `(!f y. y IN ring_carrier (L:lcpl ring)
           ==> (dW:(B->B)->lcpl->lcpl) f y =
               adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers l) f W W y) /\
    (!g y. y IN ring_carrier (M:ccpl ring)
           ==> (dN:(complex->complex)->ccpl->ccpl) g y =
               adic_completion_field_hom
                (ring_of_integers (N:complex ring),ring_of_integers N)
                g WK WK y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dW") (LABEL_TAC "dN")) THENL
   [MAP_EVERY EXPAND_TAC ["dW"; "dN"] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (L,M) (jW:lcpl->ccpl) /\
    (!y. y IN ring_carrier L ==> jW y IN ring_carrier M) /\
    field(L:lcpl ring) /\ field(M:ccpl ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; FINITE_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  (* the maps of completions of restricted elements commute with L -> M *)
  SUBGOAL_THEN
   `!g. g IN group_carrier (DK:(complex->complex)group)
        ==> (r1:(complex->complex)->B->B) g IN
            group_carrier (DW:(B->B)group) /\
            (dW:(B->B)->lcpl->lcpl) (r1 g) IN
            group_carrier(galois_group (K,L) (i:kcpl->lcpl)) /\
            !y. y IN ring_carrier L
                ==> (dN:(complex->complex)->ccpl->ccpl) g
                    ((jW:lcpl->ccpl) y) = jW (dW (r1 g) y)`
  (LABEL_TAC "tow") THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(r1:(complex->complex)->B->B) g IN group_carrier (DW:(B->B)group)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        can (find_term ((=) `r1:(complex->complex)->B->B`))
            (lhs(concl th)))) THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `group_isomorphism (DW,galois_group (K,L) (i:kcpl->lcpl))
         (dW:(B->B)->lcpl->lcpl)` THEN
      REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:lcpl` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["jW"] THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_DECOMPOSITION_TOWER THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `(j:B->complex) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    USE_THEN "r1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:complex->complex) IN group_carrier DK` THEN
    EXPAND_TAC "DK" THEN SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* jW o i is the map of completions of k_P into M *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier (K:kcpl ring)
        ==> ((jW:lcpl->ccpl) o (i:kcpl->lcpl)) x = (iN:kcpl->ccpl) x`
  ASSUME_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((jW:lcpl->ccpl) o (i:kcpl->lcpl)) (ring_carrier K) =
    IMAGE (iN:kcpl->ccpl) (ring_carrier K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (K,M) (iN:kcpl->ccpl) /\
    field_extension (K,M) ((jW:lcpl->ccpl) o (i:kcpl->lcpl))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION];
      DISCH_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_EQ THEN
      EXISTS_TAC `iN:kcpl->ccpl` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`iN:kcpl->ccpl`; `(jW:lcpl->ccpl) o (i:kcpl->lcpl)`; `K:kcpl ring`;
    `K:kcpl ring`; `M:ccpl ring`] GALOIS_EXTENSION_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `galois_group (K,M) ((jW:lcpl->ccpl) o (i:kcpl->lcpl)) =
    galois_group (K,M) (iN:kcpl->ccpl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the Galois groups of the completions are abelian *)
  SUBGOAL_THEN
   `abelian_group(galois_group (K,M) (iN:kcpl->ccpl)) /\
    abelian_group(galois_group (K,L) (i:kcpl->lcpl))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`DK:(complex->complex)group`;
                     `galois_group (K,M) (iN:kcpl->ccpl)`]
        ISOMORPHIC_GROUP_ABELIANNESS);
      MP_TAC(ISPECL [`DW:(B->B)group`;
                     `galois_group (K,L) (i:kcpl->lcpl)`]
        ISOMORPHIC_GROUP_ABELIANNESS)] THEN
    (ANTS_TAC THENL
      [REWRITE_TAC[isomorphic_group] THEN ASM_SMT_TAC[];
       DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    MAP_EVERY EXPAND_TAC ["DK"; "DW"] THEN
    REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier(galois_group (K,M) (iN:kcpl->ccpl))
         ==> right_coset (galois_group (K,M) iN)
               (derived_subgroup(galois_group (K,M) iN)) s = {s}) /\
    (!s. s IN group_carrier(galois_group (K,L) (i:kcpl->lcpl))
         ==> right_coset (galois_group (K,L) i)
               (derived_subgroup(galois_group (K,L) i)) s = {s})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN
       `derived_subgroup(galois_group (K,M) (iN:kcpl->ccpl)) =
        {group_id(galois_group (K,M) iN)}`
      SUBST1_TAC;
      SUBGOAL_THEN
       `derived_subgroup(galois_group (K,L) (i:kcpl->lcpl)) =
        {group_id(galois_group (K,L) i)}`
      SUBST1_TAC] THEN
    ASM_SIMP_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL; RIGHT_COSET_TRIVIAL];
    ALL_TAC] THEN
  (* the restriction of the Galois group of M over K to L *)
  ABBREV_TAC
   `rr = \s. @t. t IN group_carrier(galois_group (K,L) (i:kcpl->lcpl)) /\
                 !y. y IN ring_carrier L
                     ==> (s:ccpl->ccpl) ((jW:lcpl->ccpl) y) = jW (t y)` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (DK:(complex->complex)group)
        ==> (rr:(ccpl->ccpl)->lcpl->lcpl)
            ((dN:(complex->complex)->ccpl->ccpl) g) IN
            group_carrier(galois_group (K,L) (i:kcpl->lcpl)) /\
            !y. y IN ring_carrier L
                ==> dN g ((jW:lcpl->ccpl) y) = jW (rr (dN g) y)`
  (LABEL_TAC "rr") THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    EXPAND_TAC "rr" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC
     `(dW:(B->B)->lcpl->lcpl) ((r1:(complex->complex)->B->B) g)` THEN
    USE_THEN "tow" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(g:complex->complex) IN group_carrier DK`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the Artin element at P *)
  X_GEN_TAC `a:kcpl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:kcpl`] LOCAL_IDELES_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `xa = (ring_1(infinite_adele_ring (k:A ring)),
          RESTRICTION
           {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
           (\Q. if Q = P then (a:kcpl)
                else ring_1(fraction_ring(adic_completion_ring
                              (ring_of_integers k) Q))))` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:kcpl` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "local_extension_artin_map")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `(jW:lcpl->ccpl) o (i:kcpl->lcpl)`)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g = (artK:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex->complex)
        xa` THEN
  ABBREV_TAC
   `s = (art:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) xa` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:complex->complex) IN group_carrier
     (galois_group(k:A ring,N:complex ring) ((j:B->complex) o (h:A->B))) /\
    (s:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(g:complex->complex) IN group_carrier DK` THEN
      EXPAND_TAC "DK" THEN SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      EXPAND_TAC "s" THEN
      UNDISCH_TAC
       `group_homomorphism(unit_group(adele_ring k),
                           galois_group(k:A ring,l:B ring) h)
         (art:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the Artin element of l is the restriction of that of N *)
  SUBGOAL_THEN `(r1:(complex->complex)->B->B) g = s` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`h:A->B`; `j:B->complex`; `k:A ring`; `l:B ring`; `N:complex ring`;
      `(r1:(complex->complex)->B->B) g`; `s:B->B`]
     GALOIS_GROUP_EQ_THROUGH_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (galois_group(k:A ring,N:complex ring) ((j:B->complex) o (h:A->B)),
          galois_group(k,l) h) (r1:(complex->complex)->B->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(g:complex->complex) ((j:B->complex) y)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "r1" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY EXPAND_TAC ["g"; "s"] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "tow" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(g:complex->complex) IN group_carrier DK`))) THEN
  USE_THEN "rr" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(g:complex->complex) IN group_carrier DK`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* the tower rule *)
  MP_TAC(ISPECL
   [`K:kcpl ring`; `L:lcpl ring`; `M:ccpl ring`; `i:kcpl->lcpl`;
    `jW:lcpl->ccpl`; `rr:(ccpl->ccpl)->lcpl->lcpl`; `a:kcpl`;
    `(dN:(complex->complex)->ccpl->ccpl) g`]
   LOCAL_EXTENSION_ARTIN_MAP_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(dN:(complex->complex)->ccpl->ccpl) g IN
    group_carrier(galois_group (K,M) (iN:kcpl->ccpl))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_isomorphism (DK,galois_group (K,M) (iN:kcpl->ccpl))
       (dN:(complex->complex)->ccpl->ccpl)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `s':ccpl->ccpl` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `?g':complex->complex.
            g' IN group_carrier DK /\
            (dN:(complex->complex)->ccpl->ccpl) g' = s'`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `group_isomorphism (DK,galois_group (K,M) (iN:kcpl->ccpl))
           (dN:(complex->complex)->ccpl->ccpl)` THEN
        REWRITE_TAC[GROUP_ISOMORPHISM] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      USE_THEN "rr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "dN" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  (* the restricted element is the map of completions of the Artin element *)
  SUBGOAL_THEN
   `(rr:(ccpl->ccpl)->lcpl->lcpl)
    ((dN:(complex->complex)->ccpl->ccpl) g) =
    (dW:(B->B)->lcpl->lcpl) s`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`i:kcpl->lcpl`; `jW:lcpl->ccpl`; `K:kcpl ring`; `L:lcpl ring`;
      `M:ccpl ring`;
      `(rr:(ccpl->ccpl)->lcpl->lcpl)
       ((dN:(complex->complex)->ccpl->ccpl) g)`;
      `(dW:(B->B)->lcpl->lcpl) s`]
     GALOIS_GROUP_EQ_THROUGH_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "dW" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Artin element from a carry class. Let l/k be cyclic with an Artin map *)
(* art, W over P, sg a generator of the decomposition group D of W, and b a  *)
(* nonzero element of k. If the carry class of sg and of the image of b in   *)
(* L_W, in H^2(D,L_W^x), is the m-th power of the class that corresponds to  *)
(* the fundamental class of L_W over K_P, then art of the idele (b at P, 1   *)
(* elsewhere) is sg^m.                                                       *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS = prove
 (`!k:A ring l:B ring h
   (art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) P W sg b m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        sg IN group_carrier(decomposition_group(k,l) h W) /\
        subgroup_generated (decomposition_group(k,l) h W) {sg} =
        decomposition_group(k,l) h W /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        right_coset
         (subgroup_generated
           (FST(group_cochains (decomposition_group(k,l) h W)
                 (unit_group
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers l) W)),
                  \n x. group_zpow
                         (unit_group
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers l) W))) x n) 2))
           (group_cocycles (decomposition_group(k,l) h W)
             (unit_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
              \n x. group_zpow
                     (unit_group
                       (fraction_ring(adic_completion_ring
                         (ring_of_integers l) W))) x n)
             (\f y. adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f W W y) 2))
         (group_coboundaries (decomposition_group(k,l) h W)
           (unit_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
            \n x. group_zpow
                   (unit_group
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) W))) x n)
           (\f y. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W y) 2)
         (group_carry_cocycle (decomposition_group(k,l) h W)
           (unit_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
            \n x. group_zpow
                   (unit_group
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) W))) x n)
           sg (SND (adele_map l (h b)) W)) =
        group_zpow
         (FST(group_cohomology (decomposition_group(k,l) h W)
               (unit_group
                 (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
                \n x. group_zpow
                       (unit_group
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) W))) x n)
               (\f y. adic_completion_field_hom
                       (ring_of_integers l,ring_of_integers l) f W W y) 2))
         (group_compatible_cohomology_map (decomposition_group(k,l) h W)
           (unit_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
            \n x. group_zpow
                   (unit_group
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) W))) x n)
           (\f y. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W y)
           2
           (\f x. if x IN ring_carrier
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers l) W))
                  then adic_completion_field_hom
                        (ring_of_integers l,ring_of_integers l) f W W x
                  else x)
           (\x. x)
           (local_extension_fundamental_class
             (fraction_ring(adic_completion_ring (ring_of_integers k) P),
              fraction_ring(adic_completion_ring (ring_of_integers l) W))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P W))) m
        ==> art (ring_1(infinite_adele_ring k),
                 RESTRICTION
                  {Q | prime_ideal (ring_of_integers k) Q /\
                       ~(Q = {ring_0 k})}
                  (\Q. if Q = P then SND(adele_map k b) P
                       else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))) =
            group_zpow (decomposition_group(k,l) h W) sg m`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring) h W))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[decomposition_group;
                  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  (* the component of b at P is a unit, and its image in L_W *)
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring
                (ring_of_integers (k:A ring)) P))
              (SND(adele_map k b) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `adele_map (k:A ring) b`]
      IDELE_COMPONENT_UNIT) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP; FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `b:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers (k:A ring),k) I b P =
    SND(adele_map k b) P /\
    finite_adele_map (ring_of_integers (l:B ring),l) I ((h:A->B) b) W =
    SND(adele_map l (h b)) W`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[adele_map; SND]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  (* the claim at the component of b *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
                 `P:A->bool`; `W:B->bool`]
    IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `SND(adele_map (k:A ring) b) P`) THEN
  ASM_REWRITE_TAC[] THEN
  (* the local extension *)
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`]
    DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS) THEN
  ASM_REWRITE_TAC[discrete_group_module] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`]
   GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  REWRITE_TAC[zmodule] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`]
   LOCAL_EXTENSION_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology; zmodule] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC
   `(sg:B->B) IN group_carrier(decomposition_group(k:A ring,l:B ring) h W)`
  THEN
  UNDISCH_TAC
   `subgroup_generated (decomposition_group(k:A ring,l:B ring) h W) {sg} =
    decomposition_group(k,l) h W` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "group_carry_cocycle")) (concl th))) THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `L = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`
  THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`
  THEN
  ABBREV_TAC `DW = decomposition_group(k:A ring,l:B ring) h W` THEN
  ABBREV_TAC
   `dW = \f x. if x IN ring_carrier (L:lcpl ring)
               then adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers l)
                     f W W x
               else x` THEN
  ABBREV_TAC
   `acW = \f y. adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l)
                 f W W (y:lcpl)` THEN
  ABBREV_TAC
   `Mz = (unit_group (L:lcpl ring),
          \n x. group_zpow (unit_group (L:lcpl ring)) x n)` THEN
  ABBREV_TAC `G = galois_group (K:kcpl ring,L:lcpl ring) i` THEN
  ABBREV_TAC `a = SND(adele_map (k:A ring) b) P` THEN
  ABBREV_TAC
   `xa = (ring_1(infinite_adele_ring (k:A ring)),
          RESTRICTION
           {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
           (\Q. if Q = P then (a:kcpl)
                else ring_1(fraction_ring(adic_completion_ring
                              (ring_of_integers k) Q))))` THEN
  REWRITE_TAC[GSYM group_cohomology_class] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `!g y. y IN ring_carrier (L:lcpl ring)
          ==> (dW:(B->B)->lcpl->lcpl) g y = (acW:(B->B)->lcpl->lcpl) g y`
  (LABEL_TAC "dW") THENL
   [MAP_EVERY EXPAND_TAC ["dW"; "acW"] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (K,L) (i:kcpl->lcpl) /\ field(L:lcpl ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* the image of a is an invariant unit of L_W *)
  SUBGOAL_THEN
   `(i:kcpl->lcpl) a IN
    group_invariants (G:(lcpl->lcpl)group)
                     (Mz:lcpl group#(int->lcpl->lcpl)) (\f x. f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Mz" THEN
    REWRITE_TAC[group_invariants; IN_ELIM_THM; FST; UNIT_GROUP] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC [`K:kcpl ring`; `L:lcpl ring`] THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier (DW:(B->B)group) /\
          x IN group_carrier(FST(Mz:lcpl group#(int->lcpl->lcpl)))
          ==> (\f x. f x) ((dW:(B->B)->lcpl->lcpl) g) x =
              (acW:(B->B)->lcpl->lcpl) g x`
  ASSUME_TAC THENL
   [EXPAND_TAC "Mz" THEN REWRITE_TAC[FST; UNIT_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN USE_THEN "dW" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* the carry class of the generator dW sg of the Galois group *)
  MP_TAC(ISPECL
   [`DW:(B->B)group`; `G:(lcpl->lcpl)group`;
    `Mz:lcpl group#(int->lcpl->lcpl)`; `acW:(B->B)->lcpl->lcpl`;
    `\(f:lcpl->lcpl) (x:lcpl). f x`; `dW:(B->B)->lcpl->lcpl`; `sg:B->B`;
    `(i:kcpl->lcpl) a`] GROUP_CARRY_CLASS_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E1") THEN
  (* the pull-back along dW is an isomorphism of the cohomology groups *)
  FIRST_ASSUM(X_CHOOSE_TAC `d_inv:(lcpl->lcpl)->B->B` o
    GEN_REWRITE_RULE I [group_isomorphism] o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_isomorphism")) (concl th))) THEN
  MP_TAC(ISPECL
   [`DW:(B->B)group`; `G:(lcpl->lcpl)group`;
    `Mz:lcpl group#(int->lcpl->lcpl)`; `acW:(B->B)->lcpl->lcpl`;
    `\(f:lcpl->lcpl) (x:lcpl). f x`; `dW:(B->B)->lcpl->lcpl`;
    `d_inv:(lcpl->lcpl)->B->B`; `2`]
   GROUP_COHOMOLOGY_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (K ALL_TAC)))) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT2) THEN
  ABBREV_TAC
   `Phi = group_compatible_cohomology_map (DW:(B->B)group)
           (Mz:lcpl group#(int->lcpl->lcpl)) (acW:(B->B)->lcpl->lcpl) 2
           (dW:(B->B)->lcpl->lcpl) (\x:lcpl. x)` THEN
  ABBREV_TAC
   `Psi = group_compatible_cohomology_map (G:(lcpl->lcpl)group)
           (Mz:lcpl group#(int->lcpl->lcpl)) (\(f:lcpl->lcpl) (x:lcpl). f x)
           2 (d_inv:(lcpl->lcpl)->B->B) (\x:lcpl. x)` THEN
  ABBREV_TAC
   `u0 = local_extension_fundamental_class (K:kcpl ring,L:lcpl ring) i` THEN
  ABBREV_TAC
   `cl = group_cohomology_class (G:(lcpl->lcpl)group)
          (Mz:lcpl group#(int->lcpl->lcpl)) (\f x. f x) 2
          (group_carry_cocycle G Mz ((dW:(B->B)->lcpl->lcpl) sg)
                               ((i:kcpl->lcpl) a))` THEN
  (* dW sg generates the Galois group *)
  SUBGOAL_THEN
   `FINITE(group_carrier (G:(lcpl->lcpl)group)) /\
    (dW:(B->B)->lcpl->lcpl) sg IN group_carrier G /\
    subgroup_generated G {dW sg} = G`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(DW:(B->B)group) isomorphic_group (G:(lcpl->lcpl)group)`
    ASSUME_TAC THENL
     [REWRITE_TAC[isomorphic_group] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ISOMORPHIC_GROUP_FINITENESS];
      ASM_SMT_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM; group_homomorphism;
                    SUBSET; FUN_IN_IMAGE];
      REWRITE_TAC[SET_RULE `{(f:X->Y) x} = IMAGE f {x}`] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_BY_EPIMORPHIC_IMAGE THEN
      EXISTS_TAC `DW:(B->B)group` THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM; SING_SUBSET]];
    ALL_TAC] THEN
  (* the class cl is the m-th power of the fundamental class *)
  ABBREV_TAC
   `H2G = FST(group_cohomology (G:(lcpl->lcpl)group)
               (Mz:lcpl group#(int->lcpl->lcpl)) (\f x. f x) 2)` THEN
  ABBREV_TAC
   `H2D = FST(group_cohomology (DW:(B->B)group)
               (Mz:lcpl group#(int->lcpl->lcpl))
               (acW:(B->B)->lcpl->lcpl) 2)` THEN
  SUBGOAL_THEN
   `(cl:((num->lcpl->lcpl)->lcpl)->bool) IN group_carrier H2G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `G:(lcpl->lcpl)group`;
      `Mz:lcpl group#(int->lcpl->lcpl)`; `\(f:lcpl->lcpl) (x:lcpl). f x`;
      `2`] CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "cl" THEN REWRITE_TAC[group_cohomology_class; IN_ELIM_THM] THEN
    EXISTS_TAC
     `group_carry_cocycle (G:(lcpl->lcpl)group)
       (Mz:lcpl group#(int->lcpl->lcpl)) ((dW:(B->B)->lcpl->lcpl) sg)
       ((i:kcpl->lcpl) a)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`integer_ring`; `G:(lcpl->lcpl)group`;
      `Mz:lcpl group#(int->lcpl->lcpl)`; `\(f:lcpl->lcpl) (x:lcpl). f x`;
      `(dW:(B->B)->lcpl->lcpl) sg`; `(i:kcpl->lcpl) a`]
     GROUP_CARRY_COCYCLE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow H2G (u0:((num->lcpl->lcpl)->lcpl)->bool) m IN
    group_carrier H2G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Phi:(((num->lcpl->lcpl)->lcpl)->bool)->((num->B->B)->lcpl)->bool) cl =
    Phi (group_zpow H2G u0 m)`
  (LABEL_TAC "PP") THENL
   [MP_TAC(ISPECL
     [`H2G:(((num->lcpl->lcpl)->lcpl)->bool)group`;
      `H2D:(((num->B->B)->lcpl)->bool)group`;
      `Phi:(((num->lcpl->lcpl)->lcpl)->bool)->((num->B->B)->lcpl)->bool`]
     GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`u0:((num->lcpl->lcpl)->lcpl)->bool`; `m:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "E1" SUBST1_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(i:kcpl->lcpl) a`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cl:((num->lcpl->lcpl)->lcpl)->bool) = group_zpow H2G u0 m`
  ASSUME_TAC THENL
   [USE_THEN "inv" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME
       `(cl:((num->lcpl->lcpl)->lcpl)->bool) IN group_carrier H2G`)) THEN
      MP_TAC(MATCH_MP th (ASSUME
       `group_zpow H2G (u0:((num->lcpl->lcpl)->lcpl)->bool) m IN
        group_carrier H2G`))) THEN
    USE_THEN "PP" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* the carry formula of the local Artin map *)
  MP_TAC(ISPECL
   [`K:kcpl ring`; `L:lcpl ring`; `i:kcpl->lcpl`;
    `(dW:(B->B)->lcpl->lcpl) sg`; `a:kcpl`; `m:int`]
   LOCAL_EXTENSION_ARTIN_MAP_CARRY) THEN
  ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology; zmodule] THEN
  REWRITE_TAC[SET_RULE `{a:X} = {b} <=> a = b`] THEN
  SUBGOAL_THEN
   `(\x. if x IN ring_carrier (L:lcpl ring)
         then adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers l)
               ((art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) xa)
               W W x
         else x) =
    (dW:(B->B)->lcpl->lcpl) (art xa)`
  SUBST1_TAC THENL [EXPAND_TAC "dW" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`DW:(B->B)group`; `G:(lcpl->lcpl)group`;
                 `dW:(B->B)->lcpl->lcpl`] GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_isomorphism")) (concl th))) THEN
  ASM_SIMP_TAC[GROUP_ZPOW]);;

remove_type_abbrev "kcpl";;
remove_type_abbrev "lcpl";;
remove_type_abbrev "ncpl";;
remove_type_abbrev "ccpl";;

the_interface := idelic_artin_local_saved_interface;;
type_invention_error := idelic_artin_local_saved_tie;;
