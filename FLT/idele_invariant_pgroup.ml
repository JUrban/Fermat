(* ========================================================================= *)
(* The invariant map of an extension of number fields whose Galois group is  *)
(* a p-group, p odd.                                                         *)
(*                                                                           *)
(* Let l/k be a Galois extension of number fields whose group G has order    *)
(* q^e, q an odd prime, C_l the idele class group of l, and a(p) a prime of  *)
(* l chosen above each nonzero prime p of k. IDELE_CLASS_INVARIANT_PGROUP:   *)
(* there are local fundamental classes u p at the a(p), each described in an *)
(* algebraic closure of the completion by the carry class of a Frobenius     *)
(* coset and a uniformizer, and an isomorphism iv from H^2(G,C_l) to the     *)
(* integers modulo |G| such that for every class x of H^2 of the ideles      *)
(* whose coordinate at a(p) is (u p)^(n p), almost all n p being 0, iv of    *)
(* the image of x is the sum over p of (|G| DIV |D_(a p)|) n p modulo |G|.   *)
(*                                                                           *)
(* The proof follows Hasse. A cyclic cyclotomic layer L/k of degree q^e and  *)
(* the compositum M = l L, whose group over k is again a q-group, are        *)
(* compared with l: H^2(Gal(M/k),C_M) is cyclic, the inflations from l and   *)
(* from L into it are injective with the same image, and iv is the invariant *)
(* map of the cyclic extension L/k (IDELE_CLASS_INVARIANT_CYCLIC) carried    *)
(* over. For the sum formula the coordinates and the local sum of an         *)
(* inflated class are computed (IDELE_INFLATION_COORDINATE_POWER,            *)
(* IDELE_INFLATION_LOCAL_SUM), and the reciprocity law                       *)
(* IDELE_UNITS_LOCAL_SUM_ZERO_PGROUP is used: the local sum vanishes on the  *)
(* image of every class of H^2(G,l^x). Its proof takes a layer whose local   *)
(* degrees on the support of the class are divisible by q^e, so that the     *)
(* class becomes the inflation of a class of the layer, where the cyclic     *)
(* case applies.                                                             *)
(*                                                                           *)
(* The tools: groups of prime power order and composita of layers; the exact *)
(* sequence of the units, the ideles and the idele classes in cohomology and *)
(* the injectivity of H^2 of the units (IDELE_COHOMOLOGY_UNITS_SEQUENCE,     *)
(* IDELE_COHOMOLOGY_2_UNITS_INJECTIVE); inflation of idele classes and of    *)
(* the coordinates of idele cohomology classes; the class with one           *)
(* prescribed coordinate, as the corestriction of a local class              *)
(* (IDELE_COHOMOLOGY_ONE_PLACE_CLASS).                                       *)
(*                                                                           *)
(* The local theory enters as theorems (LOCAL_FUNDAMENTAL_CLASS_EXISTS,      *)
(* LOCAL_FUNDAMENTAL_CLASS_STRUCTURE, LOCAL_FUNDAMENTAL_CLASS_TOWER,         *)
(* LOCAL_FUNDAMENTAL_CLASS_UNIQUE_CROSS, LOCAL_RECIPROCITY_CARRY).           *)
(*                                                                           *)
(* The theorems are those of FLT/ideleclass_pgroup.ml up to the              *)
(* invariant map, with the same proofs. That file states four of them with   *)
(* the local statements carried as antecedents; here these four have no such *)
(* antecedents and new names (IDELE_INFLATION_COORDINATE_POWER,              *)
(* IDELE_INFLATION_LOCAL_SUM, IDELE_UNITS_LOCAL_SUM_ZERO_PGROUP,             *)
(* IDELE_CLASS_INVARIANT_PGROUP); the other theorems are restated under      *)
(* their names.                                                              *)
(* ========================================================================= *)

let idele_invariant_pgroup_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/idele_invariant_cyclic.ml";;
type_invention_error := false;;
needs "FLT/cyclotomic_layers.ml";;
type_invention_error := false;;
needs "FLT/idele_local_maps.ml";;
type_invention_error := false;;
needs "FLT/idele_class_basechange_maps.ml";;
type_invention_error := idele_invariant_pgroup_saved_tie;;

let idele_invariant_pgroup_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Groups of prime power order, composita of layers, completions in towers.  *)
(* ------------------------------------------------------------------------- *)

let PRIME_POWER_GROUP_JOINT_EMBEDDING = prove
 (`!p G H1 H2 (r1:A->B) (r2:A->C) a b.
        prime p /\ FINITE(group_carrier G) /\
        group_homomorphism(G,H1) r1 /\ group_homomorphism(G,H2) r2 /\
        CARD(group_carrier H1) = p EXP a /\ CARD(group_carrier H2) = p EXP b /\
        FINITE(group_carrier H1) /\ FINITE(group_carrier H2) /\
        (!s t. s IN group_carrier G /\ t IN group_carrier G /\
               r1 s = r1 t /\ r2 s = r2 t
               ==> s = t)
        ==> ?c. CARD(group_carrier G) = p EXP c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(G,prod_group H1 H2) (\x:A. (r1:A->B) x,(r2:A->C) x)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`prod_group (H1:B group) (H2:C group)`;
                 `group_image (G,prod_group (H1:B group) (H2:C group))
                    (\x:A. (r1:A->B) x,(r2:A->C) x)`] LAGRANGE_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PROD_GROUP; FINITE_CROSS] THEN
    MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PROD_GROUP; CARD_CROSS; GSYM EXP_ADD] THEN
  SUBGOAL_THEN
   `CARD(group_image (G,prod_group (H1:B group) (H2:C group))
          (\x:A. (r1:A->B) x,(r2:A->C) x)) =
    CARD(group_carrier G)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN MESON_TAC[]);;

let DIV_MULT_TOWER_INDEX = prove
 (`!n D e d E g.
        D = e * d /\ n = E * g /\ d divides g /\ D divides n /\ ~(d = 0)
        ==> (n DIV D) * e = E * (g DIV d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
  SPEC_TAC(`n DIV D`,`a:num`) THEN SPEC_TAC(`g DIV d`,`b:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[EQ_MULT_RCANCEL]
   `!d a b. ~(d = 0) /\ a * d = b * d ==> a = b`) THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
                (fun th -> concl th = `(D:num) = e * d`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
                (fun th -> concl th = `(n:num) = E * g`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
                (fun th -> concl th = `(b:num) * d = g`)) THEN
  ASM_REWRITE_TAC[GSYM MULT_ASSOC]);;

let DIV_MULT_LAYER_EXPONENT = prove
 (`!kr1 kr2 dl dL dM m.
        kr1 * dl = dM /\ kr2 * dL = dM /\ dl divides dL /\ ~(dl = 0)
        ==> kr1 * m = kr2 * (m * dL DIV dl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
  SPEC_TAC(`dL DIV dl`,`w:num`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(kr1:num) = kr2 * w` SUBST1_TAC THENL
   [MP_TAC(SPECL [`kr1:num`; `kr2 * w:num`; `dl:num`] EQ_MULT_RCANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[GSYM MULT_ASSOC];
    REWRITE_TAC[MULT_AC]]);;

let DIV_MULT_LAYER_INDEX = prove
 (`!qb qe dl dL f m.
        qb = f * qe /\ dl divides qe /\ dl divides dL /\ dL divides qb /\
        ~(dl = 0) /\ ~(dL = 0)
        ==> qb DIV dL * (m * dL DIV dl) = f * (qe DIV dl * m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
  SPEC_TAC(`qb DIV dL`,`X:num`) THEN SPEC_TAC(`dL DIV dl`,`Y:num`) THEN
  SPEC_TAC(`qe DIV dl`,`Z:num`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(X:num) * Y = f * Z` MP_TAC THENL
   [MP_TAC(SPECL [`X * Y:num`; `f * Z:num`; `dl:num`] EQ_MULT_RCANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[GSYM MULT_ASSOC];
    CONV_TAC NUM_RING]);;

let GALOIS_COMPOSITUM_RESTRICTIONS_ONTO = prove
 (`!k:A ring l:B ring e:C ring N:D ring h f j g.
        number_field k /\ number_field l /\ number_field e /\
        number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(k,e) f /\
        ring_homomorphism(l,N) j /\ ring_homomorphism(e,N) g /\
        g o f = j o h /\
        galois_extension(k,l) h /\ galois_extension(k,e) f /\
        galois_extension(k,N) (j o h) /\
        subfield_generated N
         (IMAGE j (ring_carrier l) UNION IMAGE g (ring_carrier e)) = N
        ==> galois_extension(l,N) j /\ galois_extension(e,N) g /\
            ?r1 r2.
              group_epimorphism
               (galois_group(k,N) (j o h),galois_group(k,l) h) r1 /\
              group_epimorphism
               (galois_group(k,N) (j o h),galois_group(k,e) f) r2 /\
              (!s y. s IN group_carrier(galois_group(k,N) (j o h)) /\
                     y IN ring_carrier l
                     ==> s(j y) = j(r1 s y)) /\
              (!s z. s IN group_carrier(galois_group(k,N) (j o h)) /\
                     z IN ring_carrier e
                     ==> s(g z) = g(r2 s z)) /\
              (!s. s IN group_carrier(galois_group(k,N) (j o h))
                   ==> (r1 s = I <=>
                        s IN group_carrier(galois_group(l,N) j))) /\
              (!s. s IN group_carrier(galois_group(k,N) (j o h))
                   ==> (r2 s = I <=>
                        s IN group_carrier(galois_group(e,N) g))) /\
              (!s t. s IN group_carrier(galois_group(k,N) (j o h)) /\
                     t IN group_carrier(galois_group(k,N) (j o h)) /\
                     r1 s = r1 t /\ r2 s = r2 t
                     ==> s = t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ field(e:C ring) /\ field(N:D ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k ==> (j:B->D)((h:A->B) x) = (g:C->D)((f:A->C) x)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:C->D) o (f:A->C) = (j:B->D) o (h:A->B)` THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(k:A ring,l:B ring) h /\ field_extension(l,N:D ring) j /\
    field_extension(k,e:C ring) f /\ field_extension(e,N) g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`f:A->C`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `N:D ring`; `h:A->B`; `j:B->D`]
    GALOIS_GROUP_RESTRICTION_EMBEDDING_ONTO) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:(D->D)->B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `N:D ring`; `f:A->C`; `g:C->D`]
    GALOIS_GROUP_RESTRICTION_EMBEDDING_ONTO) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:(D->D)->C->C` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`r1:(D->D)->B->B`; `r2:(D->D)->C->C`] THEN
  ASM_REWRITE_TAC[] THEN
  (* joint injectivity, through GALOIS_COMPOSITUM_RESTRICTIONS *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `e:C ring`; `N:D ring`;
                 `h:A->B`; `f:A->C`; `j:B->D`; `g:C->D`]
    GALOIS_COMPOSITUM_RESTRICTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:(D->D)->B->B`
    (X_CHOOSE_THEN `q2:(D->D)->C->C` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`s:D->D`; `t:D->D`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
    can (find_term ((=) `q1:(D->D)->B->B`)) (concl th) &&
    can (find_term ((=) `q2:(D->D)->C->C`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(galois_group(k,N) ((j:B->D) o (h:A->B)))
        ==> (q1:(D->D)->B->B) u IN group_carrier(galois_group(k,l) h) /\
            (r1:(D->D)->B->B) u IN group_carrier(galois_group(k,l) h) /\
            (q2:(D->D)->C->C) u IN group_carrier(galois_group(k,e) f) /\
            (r2:(D->D)->C->C) u IN group_carrier(galois_group(k,e) f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:D->D` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
    EXISTS_TAC `galois_group(k:A ring,N:D ring) ((j:B->D) o (h:A->B))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[group_epimorphism];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_THROUGH_MONOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `j:B->D`; `k:A ring`; `l:B ring`;
                          `N:D ring`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(s:D->D)((j:B->D) y)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(t:D->D)((j:B->D) y)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC GALOIS_GROUP_EQ_THROUGH_MONOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`f:A->C`; `g:C->D`; `k:A ring`; `e:C ring`;
                          `N:D ring`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(s:D->D)((g:C->D) z)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(t:D->D)((g:C->D) z)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    ASM_SMT_TAC[]]);;

let COMPOSITUM_LAYER_SETUP = prove
 (`!(k:A ring) (l:B ring) (c:C ring) h j s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ field c /\ ring_homomorphism(l,c) j /\
        s SUBSET ring_carrier c /\
        number_field(subfield_generated c
                     (s UNION IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))) /\
        ring_homomorphism(k,subfield_generated c
                          (s UNION IMAGE (j o h) (ring_carrier k))) (j o h) /\
        galois_extension(k,subfield_generated c
                         (s UNION IMAGE (j o h) (ring_carrier k))) (j o h)
        ==> number_field(subfield_generated c
                         (s UNION IMAGE j (ring_carrier l))) /\
            ring_homomorphism(l,subfield_generated c
                              (s UNION IMAGE j (ring_carrier l))) j /\
            ring_homomorphism(subfield_generated c
                              (s UNION IMAGE (j o h) (ring_carrier k)),
                              subfield_generated c
                              (s UNION IMAGE j (ring_carrier l))) I /\
            galois_extension(k,subfield_generated c
                             (s UNION IMAGE j (ring_carrier l))) (j o h) /\
            subfield_generated
              (subfield_generated c (s UNION IMAGE j (ring_carrier l)))
             (IMAGE j (ring_carrier l) UNION IMAGE I
              (ring_carrier(subfield_generated c
                            (s UNION IMAGE (j o h) (ring_carrier k))))) =
            subfield_generated c (s UNION IMAGE j (ring_carrier l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,c) ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l /\
    IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k) SUBSET
    IMAGE j (ring_carrier l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the image of l *)
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `c:C ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `c:C ring`]
    GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `number_field(subfield_generated c (IMAGE (j:B->C) (ring_carrier l)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`;
                   `subfield_generated c (IMAGE (j:B->C) (ring_carrier l))`;
                   `j:B->C`] NUMBER_FIELD_FINITE_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,subfield_generated c (IMAGE (j:B->C) (ring_carrier l)))
                     (j o (h:A->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS `IMAGE (j:B->C) (ring_carrier l)` THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET];
    ALL_TAC] THEN
  (* the compositum of the two Galois extensions *)
  SUBGOAL_THEN
   `subfield_generated c (IMAGE (j:B->C) (ring_carrier l) UNION
                          ring_carrier(subfield_generated (c:C ring)
                                       ((s:C->bool) UNION IMAGE
                                        ((j:B->C) o (h:A->B))
                                        (ring_carrier (k:A ring))))) =
                            subfield_generated (c:C ring)
                            ((s:C->bool) UNION IMAGE (j:B->C)
                             (ring_carrier (l:B ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_UNION_RIGHT] THEN AP_TERM_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`; `c:C ring`;
                 `IMAGE (j:B->C) (ring_carrier l)`;
                 `ring_carrier(subfield_generated (c:C ring)
                               ((s:C->bool) UNION IMAGE ((j:B->C) o (h:A->B))
                                (ring_carrier (k:A ring))))`]
    GALOIS_EXTENSION_COMPOSITUM) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED_REFL;
               SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:C ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated (c:C ring)
                             ((s:C->bool) UNION IMAGE (j:B->C)
                              (ring_carrier (l:B ring))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `subfield_generated (c:C ring)
                    ((s:C->bool) UNION IMAGE (j:B->C)
                     (ring_carrier (l:B ring)))`;
                   `(j:B->C) o (h:A->B)`]
      NUMBER_FIELD_FINITE_EXTENSION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS
      `(s:C->bool) UNION IMAGE (j:B->C) (ring_carrier l)` THEN
    CONJ_TAC THENL
     [SET_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM SET_TAC[]];
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; IMAGE_I] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[];
    REWRITE_TAC[IMAGE_I] THEN
    MP_TAC(ISPECL [`c:C ring`;
                   `IMAGE (j:B->C) (ring_carrier l) UNION
                    ring_carrier(subfield_generated (c:C ring)
                                 ((s:C->bool) UNION IMAGE ((j:B->C) o (h:A->B))
                                  (ring_carrier (k:A ring))))`;
                   `(s:C->bool) UNION IMAGE (j:B->C) (ring_carrier l)`]
      SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS
        `(s:C->bool) UNION IMAGE (j:B->C) (ring_carrier l)` THEN
        CONJ_TAC THENL
         [SET_TAC[];
          MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
          ASM SET_TAC[]];
        MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

let ADIC_COMPLETION_FIELD_HOM_TOWER = prove
 (`!(k:A ring) (l:B ring) (N:C ring) h j P W W' x.
        number_field k /\ number_field l /\ number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        prime_ideal (ring_of_integers N) W' /\ IMAGE j W SUBSET W' /\
        x IN ring_carrier(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P))
        ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers N)
             j W W'
             (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h P W x) =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers N)
             (j o h) P W' x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B) /\
    ring_monomorphism(ring_of_integers l,ring_of_integers N) (j:B->C)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`; `W:B->bool`; `W':C->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(ring_of_integers k) /\
         ((j:B->C) o (h:A->B)) a IN W'} = P`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B)
                 x IN W}` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `a IN ring_carrier(ring_of_integers(k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier(ring_of_integers l)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism] o
        check (fun th -> concl th =
          `ring_monomorphism(ring_of_integers k,ring_of_integers l)
           (h:A->B)`)) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `{x | x IN ring_carrier(ring_of_integers l) /\ (j:B->C) x IN W'} = W` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(h:A->B) a`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[adic_completion_field_hom] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `ring_of_integers(l:B ring)`;
    `ring_of_integers(N:C ring)`; `h:A->B`; `j:B->C`;
    `P:A->bool`; `W:B->bool`; `W':C->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers(l:B ring)) W)`;
    `fraction_ring(adic_completion_ring (ring_of_integers(N:C ring)) W')`;
    `ring_fractionate (adic_completion_ring (ring_of_integers(k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `ring_fractionate (adic_completion_ring (ring_of_integers(l:B ring)) W)
      {a | ring_regular (adic_completion_ring (ring_of_integers l) W) a}`;
    `ring_fractionate (adic_completion_ring (ring_of_integers(N:C ring)) W')
      {a | ring_regular (adic_completion_ring (ring_of_integers N) W') a}`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let GALOIS_IMAGE_PRIME_ABOVE_UNIQUE = prove
 (`!k l (h:A->B) s p p' W W'.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        s IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) p' /\ ~(p' = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h p SUBSET W /\
        prime_ideal (ring_of_integers l) W' /\ IMAGE h p' SUBSET W' /\
        IMAGE s W = W'
        ==> p = p'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (h:A->B) p SUBSET W'` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (s:B->B) W = W'` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `IMAGE (h:A->B) p SUBSET W` THEN
    UNDISCH_TAC `(s:B->B) IN
                 group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE;
                IN_IMAGE] THEN
    STRIP_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `(h:A->B) x` THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
           PRIME_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_of_integers] THEN
    MESON_TAC[SUBRING_GENERATED_SUBSET_CARRIER; SUBSET;
              RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
         NUMBER_FIELD_PRIMES_ABOVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p':A->bool`]
         NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o SPEC `W':B->bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[]
    THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `W':B->bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[]
    THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cohomology of ideles and idele classes: the units sequence, inflation and *)
(* its coordinates, the class with one prescribed coordinate.                *)
(* ------------------------------------------------------------------------- *)

let IDELE_COHOMOLOGY_UNITS_SEQUENCE = prove
 (`!k l (h:A->B) n.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> module_exactness integer_ring
             (group_cohomology (galois_group(k,l) (h:A->B))
               (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
               (\f:B->B y. f y) n,
              group_cohomology (galois_group(k,l) (h:A->B))
               (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                (unit_group(adele_ring l)) x n)
               (adele_transport (l:B ring,l)) n,
              group_cohomology (galois_group(k,l) (h:A->B))
               (quotient_module
                (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                 (unit_group(adele_ring l)) x n)
                (principal_ideles (l:B ring)))
               (group_quotient_module_action
                (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                 (unit_group(adele_ring l)) x n)
                (principal_ideles (l:B ring))
                (adele_transport (l:B ring,l))) n)
             (group_cohomology_map (galois_group(k,l) (h:A->B))
               (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                (unit_group(adele_ring l)) x n)
               (adele_transport (l:B ring,l)) n (adele_map l),
              group_cohomology_map (galois_group(k,l) (h:A->B))
               (quotient_module
                (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                 (unit_group(adele_ring l)) x n)
                (principal_ideles (l:B ring)))
               (group_quotient_module_action
                (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                 (unit_group(adele_ring l)) x n)
                (principal_ideles (l:B ring))
                (adele_transport (l:B ring,l))) n
               (right_coset (unit_group(adele_ring (l:B ring)))
                (principal_ideles l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GROUP_MODULE_GALOIS_UNIT_GROUP) THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n)) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MODULE_ACTION];
      ASM_SMT_TAC[GROUP_MODULE_ACTION];
      REWRITE_TAC[FST] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (galois_group(k,l) (h:A->B))
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n))
     ((\f:B->B y. f y),(adele_transport (l:B ring,l))) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_module_homomorphism; FST; UNIT_GROUP;
                    IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`] ADELE_BASECHANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `(g:B->B) IN group_carrier (galois_group(k,l) (h:A->B))`)) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism integer_ring
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n)) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; FST; UNIT_GROUP; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `ring_monomorphism(l,adele_ring l) (adele_map (l:B ring))`)) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`; `(\f:B->B y. f y)`;
                 `(adele_transport (l:B ring,l))`; `adele_map (l:B ring)`]
                   GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (FST (unit_group (l:B ring),\n x. group_zpow (unit_group l) x
                      n),FST (unit_group(adele_ring (l:B ring)),\n x.
                        group_zpow
                              (unit_group(adele_ring l)) x n))
    (adele_map (l:B ring)) = principal_ideles l`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image; principal_ideles; FST; UNIT_GROUP]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND]) THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(\f:B->B y. f y)`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`;
                 `(quotient_module
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring l)) x n)
                   (principal_ideles (l:B ring)))`;
                 `(group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring l)) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport (l:B ring,l)))`; `adele_map (l:B ring)`;
                 `(right_coset (unit_group(adele_ring (l:B ring)))
                   (principal_ideles l))`; `n:num`]
                   GROUP_COHOMOLOGY_EXACTNESS_1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let IDELE_COHOMOLOGY_2_UNITS_INJECTIVE = prove
 (`!k l (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        y IN group_carrier(FST(group_cohomology (galois_group(k,l) (h:A->B))
                               (unit_group (l:B ring),\n x. group_zpow
                                (unit_group l) x n) (\f:B->B y. f y) 2)) /\
        group_cohomology_map (galois_group(k,l) (h:A->B))
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring l)) x n) (adele_transport (l:B ring,l)) 2
          (adele_map l) y =
        group_id(FST(group_cohomology (galois_group(k,l) (h:A->B))
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (adele_transport (l:B ring,l)) 2))
        ==> y = group_id(FST(group_cohomology (galois_group(k,l) (h:A->B))
                             (unit_group (l:B ring),\n x. group_zpow
                              (unit_group l) x n) (\f:B->B y. f y) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GROUP_MODULE_GALOIS_UNIT_GROUP) THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n)) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MODULE_ACTION];
      ASM_SMT_TAC[GROUP_MODULE_ACTION];
      REWRITE_TAC[FST] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (galois_group(k,l) (h:A->B))
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n))
     ((\f:B->B y. f y),(adele_transport (l:B ring,l))) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_module_homomorphism; FST; UNIT_GROUP;
                    IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`] ADELE_BASECHANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `(g:B->B) IN group_carrier (galois_group(k,l) (h:A->B))`)) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism integer_ring
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n)) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; FST; UNIT_GROUP; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `ring_monomorphism(l,adele_ring l) (adele_map (l:B ring))`)) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`; `(\f:B->B y. f y)`;
                 `(adele_transport (l:B ring,l))`; `adele_map (l:B ring)`]
                   GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (FST (unit_group (l:B ring),\n x. group_zpow (unit_group l) x
                      n),FST (unit_group(adele_ring (l:B ring)),\n x.
                        group_zpow
                              (unit_group(adele_ring l)) x n))
    (adele_map (l:B ring)) = principal_ideles l`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image; principal_ideles; FST; UNIT_GROUP]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND]) THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(\f:B->B y. f y)`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`;
                 `(quotient_module
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring l)) x n)
                   (principal_ideles (l:B ring)))`;
                 `(group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring l)) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport (l:B ring,l)))`; `adele_map (l:B ring)`;
                 `(right_coset (unit_group(adele_ring (l:B ring)))
                   (principal_ideles l))`; `1`]
    GROUP_COHOMOLOGY_EXACTNESS_3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; ARITH_RULE `SUC 1 = 2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "DH")
             (MP_TAC o SPEC `y:((num->B->B)->B)->bool` o
    GEN_REWRITE_RULE I [EXTENSION] o REWRITE_RULE[group_image; group_kernel] o
      CONJUNCT2)) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; FST] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool)->bool)->bool`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `group_carrier (galois_group(k,l) (h:A->B))`]
    IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; CARRIER_SUBGROUP_OF] THEN
  REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x =
                group_id(FST(group_cohomology (galois_group(k,l) (h:A->B))
                             (quotient_module
                              (unit_group(adele_ring (l:B ring)),\n
                               x. group_zpow (unit_group(adele_ring l)) x n)
                              (principal_ideles (l:B ring)))
                             (group_quotient_module_action
                              (unit_group(adele_ring (l:B ring)),\n
                               x. group_zpow (unit_group(adele_ring l)) x n)
                              (principal_ideles (l:B ring))
                              (adele_transport (l:B ring,l))) 1))`
    SUBST1_TAC THENL
   [UNDISCH_TAC `x IN
                 group_carrier(FST(group_cohomology (galois_group(k,l)
                   (h:A->B))
                                   (quotient_module
                                    (unit_group(adele_ring (l:B ring)),\n
                                     x. group_zpow (unit_group(adele_ring l)) x
                                     n) (principal_ideles (l:B ring)))
                                   (group_quotient_module_action
                                    (unit_group(adele_ring (l:B ring)),\n
                                     x. group_zpow (unit_group(adele_ring l)) x
                                     n) (principal_ideles (l:B ring))
                                    (adele_transport (l:B ring,l))) 1))` THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  USE_THEN "DH" (MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
                 [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[]);;

let IDELE_CLASS_COHOMOLOGY_2_CYCLIC = prove
 (`!(k:A ring) (l:B ring) h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> FINITE(group_carrier(FST (group_cohomology (galois_group(k,l) h)
                                      (quotient_module
                                       (unit_group(adele_ring l),\n
                                        x. group_zpow (unit_group(adele_ring
                                          l))
                                        x n) (principal_ideles l))
                                      (group_quotient_module_action
                                       (unit_group(adele_ring l),\n
                                        x. group_zpow (unit_group(adele_ring
                                          l))
                                        x n) (principal_ideles l)
                                       (adele_transport (l,l))) 2))) /\
            CARD(group_carrier(FST (group_cohomology (galois_group(k,l) h)
                                    (quotient_module
                                     (unit_group(adele_ring l),\n x. group_zpow
                                      (unit_group(adele_ring l)) x n)
                                     (principal_ideles l))
                                    (group_quotient_module_action
                                     (unit_group(adele_ring l),\n x. group_zpow
                                      (unit_group(adele_ring l)) x n)
                                     (principal_ideles l)
                                     (adele_transport (l,l))) 2))) =
            CARD(group_carrier(galois_group(k,l) h)) /\
            cyclic_group(FST (group_cohomology (galois_group(k,l) h)
                              (quotient_module
                               (unit_group(adele_ring l),\n x. group_zpow
                                (unit_group(adele_ring l)) x n)
                               (principal_ideles l))
                              (group_quotient_module_action
                               (unit_group(adele_ring l),\n x. group_zpow
                                (unit_group(adele_ring l)) x n)
                               (principal_ideles l)
                               (adele_transport (l,l))) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_GROUP_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN
`u:((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool)->bool))->bool`
STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `extension_degree(k,l) (h:A->B) = CARD(group_carrier(galois_group(k,l) h))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (rand o rand) GALOIS_EXTENSION_EQ_CARD o snd) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
             NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cyclic_group] THEN EXISTS_TAC
`u:((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool)->bool))->bool`
THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
                `group_carrier(galois_group(k:A ring,l:B ring) h)`) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  SUBGOAL_THEN
   `group_cohomology_restriction (galois_group(k,l) (h:A->B))
     (group_carrier(galois_group(k,l) h))
       (quotient_module
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B
           ring)))
       (group_quotient_module_action
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))
        (adele_transport ((l:B ring),(l:B ring)))) 2 u = u`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_cohomology_restriction;
                SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_ID THEN
    EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                   `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                     (unit_group(adele_ring (l:B ring))) x n)`;
                   `(adele_transport ((l:B ring),(l:B ring)))`;
                   `principal_ideles (l:B ring)`]
      GROUP_MODULE_QUOTIENT_MODULE) THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let IDELE_COHOMOLOGY_INFLATION_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (N:C ring) h j r n.
        number_field k /\ number_field l /\ number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
        galois_extension(k,l) h /\ galois_extension(k,N) (j o h) /\
        group_homomorphism(galois_group(k,N) (j o h),galois_group(k,l) h) r /\
        (!s y. s IN group_carrier(galois_group(k,N) (j o h)) /\
               y IN ring_carrier l
               ==> s(j y) = j(r s y))
        ==> module_homomorphism integer_ring
             (group_cohomology (galois_group(k,l) h)
              (unit_group(adele_ring l),\n x. group_zpow
               (unit_group(adele_ring l)) x n) (adele_transport (l,l)) n,
              group_cohomology (galois_group(k,N) (j o h))
                (unit_group(adele_ring N),\n x. group_zpow
                 (unit_group(adele_ring N)) x n) (adele_transport (N,N)) n)
             (group_compatible_cohomology_map (galois_group(k,N) (j o h))
               (unit_group(adele_ring N),\n x. group_zpow
                (unit_group(adele_ring N)) x n) (adele_transport (N,N)) n r
                 (adele_transport (l,N) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:C ring`; `(j:B->C) o (h:A->B)`]
    GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `galois_group(k:A ring,l:B ring) h`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                   (unit_group(adele_ring (N:C ring))) x n)`;
                 `(adele_transport ((N:C ring),(N:C ring)))`;
                 `r:(C->C)->B->B`;
                 `adele_transport (l:B ring,N:C ring) j`; `n:num`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`] ADELE_BASECHANGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MAP_EVERY X_GEN_TAC
      [`g:C->C`;
 `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADELE_BASECHANGE_TRANSPORT THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(r:(C->C)->B->B) g IN group_carrier(galois_group(k:A ring,l:B ring) h)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
    UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring(l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER]]);;

let IDELE_COHOMOLOGY_INFLATION_COORDINATE = prove
 (`!(k:A ring) (l:B ring) (N:C ring) h j r W W' x.
        number_field k /\ number_field l /\ number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
        galois_extension(k,l) h /\ galois_extension(k,N) (j o h) /\
        group_homomorphism(galois_group(k,N) (j o h),galois_group(k,l) h) r /\
        (!s y. s IN group_carrier(galois_group(k,N) (j o h)) /\
               y IN ring_carrier l
               ==> s(j y) = j(r s y)) /\
        prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l}) /\
        prime_ideal (ring_of_integers N) W' /\ IMAGE j W SUBSET W' /\
        x IN group_carrier(FST (group_cohomology (galois_group(k,l) h)
                                (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                (adele_transport (l,l)) 2))
        ==> (group_compatible_cohomology_map
             (decomposition_group(k,N) (j o h) W')
             (unit_group (fraction_ring(adic_completion_ring
                                        (ring_of_integers N) W')),\n
              x. group_zpow (unit_group
                             (fraction_ring(adic_completion_ring
                                            (ring_of_integers N) W'))) x n)
             (\f y. adic_completion_field_hom
              (ring_of_integers N,ring_of_integers N) f W' W' y) 2
              (\f:C->C. f)
 (\y:((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->bool).
   SND y W') (group_compatible_cohomology_map (galois_group(k,N) (j o h))
   (unit_group(adele_ring N),\n x. group_zpow (unit_group(adele_ring N)) x n)
   (adele_transport (N,N)) 2 r (adele_transport (l,N) j) x)) =
            group_compatible_cohomology_map
              (decomposition_group(k,N) (j o h) W')
             (unit_group (fraction_ring(adic_completion_ring
                                        (ring_of_integers N) W')),\n
              x. group_zpow (unit_group
                             (fraction_ring(adic_completion_ring
                                            (ring_of_integers N) W'))) x n)
               (\f y. adic_completion_field_hom
                (ring_of_integers N,ring_of_integers N) f W' W' y) 2 r
             (adic_completion_field_hom
              (ring_of_integers l,ring_of_integers N) j W W')
             (group_compatible_cohomology_map (decomposition_group(k,l) h W)
              (unit_group (fraction_ring(adic_completion_ring
                                         (ring_of_integers l) W)),\n
               x. group_zpow (unit_group
                              (fraction_ring(adic_completion_ring
                                             (ring_of_integers l) W))) x n)
              (\f y. adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) f W W y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y W) x) /\
            module_homomorphism integer_ring
             ((group_cohomology (decomposition_group(k,l) h W)
               (unit_group (fraction_ring(adic_completion_ring
                                          (ring_of_integers l) W)),\n
                x. group_zpow (unit_group
                               (fraction_ring(adic_completion_ring
                                              (ring_of_integers l) W))) x n)
               (\f y. adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) f W W y) 2),
              (group_cohomology (decomposition_group(k,N) (j o h) W')
               (unit_group (fraction_ring(adic_completion_ring
                                          (ring_of_integers N) W')),\n
                x. group_zpow (unit_group
                               (fraction_ring(adic_completion_ring
                                              (ring_of_integers N) W'))) x n)
               (\f y. adic_completion_field_hom
                (ring_of_integers N,ring_of_integers N) f W' W' y) 2))
             (group_compatible_cohomology_map
              (decomposition_group(k,N) (j o h) W')
               (unit_group (fraction_ring(adic_completion_ring
                                          (ring_of_integers N) W')),\n
                x. group_zpow (unit_group
                               (fraction_ring(adic_completion_ring
                                              (ring_of_integers N) W'))) x n)
                 (\f y. adic_completion_field_hom
                  (ring_of_integers N,ring_of_integers N) f W' W' y) 2 r
               (adic_completion_field_hom
                (ring_of_integers l,ring_of_integers N) j W W'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(N:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  (* W is the contraction of W'; the completion map *)
  MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`; `W:B->bool`; `W':C->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the modules and the coordinate maps *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:C ring`; `(j:B->C) o (h:A->B)`]
    GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`]
    GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:C ring`; `(j:B->C) o (h:A->B)`; `W':C->bool`]
    GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`; `2`]
    LOCAL_COORDINATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:C ring`; `(j:B->C) o (h:A->B)`; `W':C->bool`;
                 `2`] LOCAL_COORDINATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the base change is a module homomorphism compatible with r *)
  SUBGOAL_THEN
   `module_homomorphism integer_ring
    ((unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring (l:B ring))) x n),
     (unit_group(adele_ring (N:C ring)),\n x. group_zpow
      (unit_group(adele_ring (N:C ring))) x n))
     (adele_transport (l,N) (j:B->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`] ADELE_BASECHANGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier(galois_group(k,N) ((j:B->C) o (h:A->B))) /\
          y IN group_carrier(FST (unit_group(adele_ring (l:B ring)),\n
                                  x. group_zpow (unit_group(adele_ring
                                                            (l:B ring))) x n))
          ==> adele_transport (l,N) j
            ((adele_transport ((l:B ring),(l:B ring))) ((r:(C->C)->B->B) g) y)
              =
              (adele_transport ((N:C ring),(N:C ring))) g
                (adele_transport (l,N) j y)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC
    [`g:C->C`;
 `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADELE_BASECHANGE_TRANSPORT THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(r:(C->C)->B->B) g IN
                  group_carrier(galois_group(k:A ring,l:B ring) h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(galois_group(k,N) ((j:B->C) o (h:A->B)),
                                      galois_group(k,l) h)
                                        (r:(C->C)->B->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
    UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring(l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* the completion map is a module homomorphism compatible with r *)
  SUBGOAL_THEN
   `module_homomorphism integer_ring
    ((unit_group (fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) W)),\n
      x. group_zpow (unit_group
                     (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring)) W))) x n),
     (unit_group (fraction_ring(adic_completion_ring
                                (ring_of_integers (N:C ring)) W')),\n
      x. group_zpow (unit_group
                     (fraction_ring(adic_completion_ring
                                    (ring_of_integers (N:C ring)) W'))) x n))
     (adic_completion_field_hom (ring_of_integers l,ring_of_integers N)
      (j:B->C) W W')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(decomposition_group(k,N) ((j:B->C) o (h:A->B)) W',
                       decomposition_group(k,l) h W) (r:(C->C)->B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `N:C ring`; `h:A->B`; `j:B->C`;
                   `r:(C->C)->B->B`; `W':C->bool`]
      DECOMPOSITION_GROUP_RESTRICTION_ONTO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[decomposition_group;
                GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM decomposition_group] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier(decomposition_group(k,N)
                             ((j:B->C) o (h:A->B)) W') /\
          y IN group_carrier(FST (unit_group
                                  (fraction_ring(adic_completion_ring
                                                 (ring_of_integers (l:B ring))
                                                 W)),\n x. group_zpow
                                  (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers
                                                   (l:B ring)) W))) x n))
          ==> adic_completion_field_hom
            (ring_of_integers l,ring_of_integers N) j W W'
               ((\f y. adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f W
                   W
                 y) ((r:(C->C)->B->B) g) y) =
              (\f y. adic_completion_field_hom
               (ring_of_integers (N:C ring),ring_of_integers (N:C ring))
               f W' W' y) g
               (adic_completion_field_hom
                (ring_of_integers l,ring_of_integers N) j W W' y)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:C->C`; `y:(num->B->bool)#(num->B->bool)->bool`]
     THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN BETA_TAC THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_DECOMPOSITION_TOWER THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `decomposition_group(k:A ring,N:C ring)
                  ((j:B->C) o (h:A->B)) W'` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `r:(C->C)->B->B`)) (concl th) &&
        can (find_term ((=) `j:B->C`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `g IN group_carrier(decomposition_group(k:A ring,N:C ring)
                     ((j:B->C) o (h:A->B)) W')` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      UNDISCH_TAC `y IN
                   group_carrier(FST (unit_group
                                      (fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      (l:B ring)) W)),\n
                                      x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) W))) x n))`
                                      THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`integer_ring`;
                   `decomposition_group(k:A ring,N:C ring)
                    ((j:B->C) o (h:A->B)) W'`;
                   `decomposition_group(k:A ring,l:B ring) h W`;
                   `(unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               W)),\n x. group_zpow
                     (unit_group (fraction_ring(adic_completion_ring
                                                (ring_of_integers (l:B ring))
                                                W))) x n)`; `(\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      W W y)`;
                   `(unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (N:C ring))
                                               W')),\n x. group_zpow
                     (unit_group (fraction_ring(adic_completion_ring
                                                (ring_of_integers (N:C ring))
                                                W'))) x n)`; `(\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (N:C ring),ring_of_integers (N:C ring)) f
                                      W' W' y)`;
                   `r:(C->C)->B->B`;
                   `adic_completion_field_hom
                    (ring_of_integers l,ring_of_integers N)
                     (j:B->C) W W'`; `2`]
      GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ASM_SIMP_TAC[]] THEN
  (* the left side as one compatible map *)
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                   (unit_group(adele_ring (N:C ring))) x n)`;
                 `(adele_transport ((N:C ring),(N:C ring)))`;
                 `decomposition_group(k:A ring,N:C ring)
                  ((j:B->C) o (h:A->B)) W'`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (N:C ring))
                                               W')),
                   \n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (N:C ring))
                                              W'))) x n)`; `(\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (N:C ring),ring_of_integers (N:C ring)) f
                                      W' W' y)`;
                 `r:(C->C)->B->B`; `adele_transport (l:B ring,N:C ring) j`;
                 `\f:C->C. f`;
 `\y:((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->bool).
   SND y (W':C->bool)`; `2`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* the right side as one compatible map *)
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `decomposition_group(k:A ring,l:B ring) h W`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring)) W)),
                   \n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                                W)))
                   x n)`; `(\f y. adic_completion_field_hom
                            (ring_of_integers (l:B ring),ring_of_integers
                             (l:B ring)) f W W y)`;
                 `decomposition_group(k:A ring,N:C ring)
                  ((j:B->C) o (h:A->B)) W'`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (N:C ring))
                                               W')),
                   \n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (N:C ring))
                                              W'))) x n)`; `(\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (N:C ring),ring_of_integers (N:C ring)) f
                                      W' W' y)`;
                 `\f:B->B. f`;
 `\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (W:B->bool)`;
                 `r:(C->C)->B->B`;
                 `adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers N)
                   (j:B->C) W W'`; `2`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                        `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring (l:B ring))) x n)`;
                        `(adele_transport ((l:B ring),(l:B ring)))`] THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `decomposition_group(k:A ring,l:B ring) h W` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(unit_group
                 (fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) W)),\n
                 x. group_zpow (unit_group
                                (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               W))) x n)` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
      [`g:C->C`;
 `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(r:(C->C)->B->B) g IN
      group_carrier(decomposition_group(k:A ring,l:B ring) h W)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `decomposition_group(k:A ring,N:C ring)
                  ((j:B->C) o (h:A->B)) W'` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
  `SND
    (y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))
    W IN group_carrier(FST (unit_group (fraction_ring(adic_completion_ring
    (ring_of_integers (l:B ring)) W)),\n x. group_zpow (unit_group
    (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W))) x
    n))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`FST (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                           (unit_group(adele_ring (l:B ring))) x n)`;
                     `FST (unit_group
                           (fraction_ring(adic_completion_ring
                                          (ring_of_integers (l:B ring)) W)),\n
                           x. group_zpow (unit_group
                                          (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) W))) x
                           n)`;
 `\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (W:B->bool)`;
   `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool)`]
        GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
       [`integer_ring`;
        `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
          (unit_group(adele_ring (l:B ring))) x n)`;
        `(unit_group (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring)) W)),\n
          x. group_zpow (unit_group
                         (fraction_ring(adic_completion_ring
                                        (ring_of_integers
                                         (l:B ring)) W))) x n)`;
 `\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (W:B->bool)`]
       MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
                  [`g:C->C`;
  `SND
    (y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))
    W`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `r:(C->C)->B->B`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "adic_completion_field_hom")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN SIMP_TAC[];
    X_GEN_TAC
  `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN DISCH_TAC THEN
    REWRITE_TAC[adele_transport; finite_adele_transport; RESTRICTION;
                IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

let IDELE_CLASS_COHOMOLOGY_2_INFLATION = prove
 (`!(k:A ring) (l:B ring) (N:C ring) h j r.
        number_field k /\ number_field l /\ number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
        galois_extension(k,l) h /\ galois_extension(k,N) (j o h) /\
        galois_extension(l,N) j /\
        group_epimorphism(galois_group(k,N) (j o h),galois_group(k,l) h) r /\
        (!s y. s IN group_carrier(galois_group(k,N) (j o h)) /\
               y IN ring_carrier l
               ==> s(j y) = j(r s y)) /\
        (!s. s IN group_carrier(galois_group(k,N) (j o h))
             ==> (r s = I <=> s IN group_carrier(galois_group(l,N) j)))
        ==> ?bc. module_monomorphism integer_ring
          ((quotient_module
            (unit_group(adele_ring l),\n x. group_zpow
             (unit_group(adele_ring l)) x n) (principal_ideles l)),
           (quotient_module
            (unit_group(adele_ring N),\n x. group_zpow
             (unit_group(adele_ring N)) x n) (principal_ideles N))) bc /\
                 (!a. a IN group_carrier(unit_group(adele_ring l))
                      ==> bc((right_coset (unit_group(adele_ring l))
                              (principal_ideles l)) a) =
                          (right_coset (unit_group(adele_ring N))
                           (principal_ideles N)) (adele_transport (l,N) j a))
                             /\
                 (!s x. s IN group_carrier(galois_group(k,N) (j o h)) /\
                        x IN group_carrier(FST (quotient_module
                                                (unit_group(adele_ring l),\n
                                                 x. group_zpow
                                                 (unit_group(adele_ring l)) x
                                                   n)
                                                (principal_ideles l)))
                        ==> bc((group_quotient_module_action
                                (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                (principal_ideles l) (adele_transport (l,l)))
                               (r s) x) = (group_quotient_module_action
                                           (unit_group(adele_ring N),\n
                                            x. group_zpow
                                              (unit_group(adele_ring
                                                                      N)) x n)
                                           (principal_ideles N)
                                           (adele_transport (N,N))) s (bc x))
                                             /\
                 module_monomorphism integer_ring
                  ((group_cohomology (galois_group(k,l) h)
                    (quotient_module
                     (unit_group(adele_ring l),\n x. group_zpow
                      (unit_group(adele_ring l)) x n) (principal_ideles l))
                    (group_quotient_module_action
                     (unit_group(adele_ring l),\n x. group_zpow
                      (unit_group(adele_ring l)) x n) (principal_ideles l)
                     (adele_transport (l,l))) 2),
                   (group_cohomology (galois_group(k,N) (j o h))
                    (quotient_module
                     (unit_group(adele_ring N),\n x. group_zpow
                      (unit_group(adele_ring N)) x n) (principal_ideles N))
                    (group_quotient_module_action
                     (unit_group(adele_ring N),\n x. group_zpow
                      (unit_group(adele_ring N)) x n) (principal_ideles N)
                     (adele_transport (N,N))) 2))
                  (group_compatible_cohomology_map
                    (galois_group(k,N) (j o h))
                      (quotient_module
                       (unit_group(adele_ring N),\n x. group_zpow
                        (unit_group(adele_ring N)) x n) (principal_ideles N))
                      (group_quotient_module_action
                       (unit_group(adele_ring N),\n x. group_zpow
                        (unit_group(adele_ring N)) x n) (principal_ideles N)
                       (adele_transport (N,N))) 2 r bc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(N:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  (* the modules *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:C ring`; `(j:B->C) o (h:A->B)`]
    GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `principal_ideles (l:B ring)`]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                   (unit_group(adele_ring (N:C ring))) x n)`;
                 `(adele_transport ((N:C ring),(N:C ring)))`;
                 `principal_ideles (N:C ring)`]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(l:B ring,N:C ring) j`;
                 `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                   (unit_group(adele_ring (N:C ring))) x n)`;
                 `(adele_transport ((N:C ring),(N:C ring)))`;
                 `principal_ideles (N:C ring)`]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* S = Gal(N/l) is the kernel of r *)
  SUBGOAL_THEN
   `group_kernel (galois_group(k,N) ((j:B->C) o (h:A->B)),galois_group(k,l) h)
     (r:(C->C)->B->B) = group_carrier(galois_group(l,N) j)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; CONJUNCT2 GALOIS_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:C->C` THEN
    ASM_CASES_TAC
     `g IN group_carrier(galois_group(k,N) ((j:B->C) o (h:A->B)))` THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `~(g IN group_carrier(galois_group(k,N) ((j:B->C) o (h:A->B))))` THEN
    REWRITE_TAC[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(l,N) (j:B->C)) normal_subgroup_of
    galois_group(k,N) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_SMT_TAC[group_epimorphism];
    ALL_TAC] THEN
  (* the base change of idele classes *)
  MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`]
    IDELE_CLASS_BASECHANGE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
`bc:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->
     bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
`bc:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->
     bool)->bool)`
THEN
  ASM_REWRITE_TAC[] THEN
  (* the invariants are a subgroup *)
  SUBGOAL_THEN
   `group_invariants (galois_group(l,N) (j:B->C))
    (quotient_module
     (unit_group(adele_ring (N:C ring)),\n x. group_zpow
      (unit_group(adele_ring (N:C ring))) x n) (principal_ideles (N:C ring)))
     (group_quotient_module_action
      (unit_group(adele_ring (N:C ring)),\n x. group_zpow
       (unit_group(adele_ring (N:C ring))) x n) (principal_ideles (N:C ring))
      (adele_transport ((N:C ring),(N:C ring)))) subgroup_of
       FST (quotient_module
            (unit_group(adele_ring (N:C ring)),\n x. group_zpow
             (unit_group(adele_ring (N:C ring))) x n)
            (principal_ideles (N:C ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `galois_group(l:B ring,N:C ring) j`;
                   `(quotient_module
                     (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                      (unit_group(adele_ring (N:C ring))) x n)
                     (principal_ideles (N:C ring)))`;
                   `(group_quotient_module_action
                     (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                      (unit_group(adele_ring (N:C ring))) x n)
                     (principal_ideles (N:C ring))
                     (adele_transport ((N:C ring),(N:C ring))))`]
      SUBMODULE_GROUP_INVARIANTS) THEN
    ASM_SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  (* (a) bc is a monomorphism onto the invariants *)
  SUBGOAL_THEN
   `group_monomorphism(FST (quotient_module
                            (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                             (unit_group(adele_ring (l:B ring))) x n)
                            (principal_ideles (l:B ring))),
                       FST (quotient_module
                            (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                             (unit_group(adele_ring (N:C ring))) x n)
                            (principal_ideles (N:C ring))))
(bc:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
    bool)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->
        bool)->bool))
/\
    IMAGE bc (group_carrier(FST (quotient_module
                                 (unit_group(adele_ring (l:B ring)),\n
                                  x. group_zpow (unit_group(adele_ring
                                                            (l:B ring))) x n)
                                 (principal_ideles (l:B ring))))) =
    group_invariants (galois_group(l,N) (j:B->C))
      (quotient_module
       (unit_group(adele_ring (N:C ring)),\n x. group_zpow
        (unit_group(adele_ring (N:C ring))) x n) (principal_ideles (N:C ring)))
     (group_quotient_module_action
      (unit_group(adele_ring (N:C ring)),\n x. group_zpow
       (unit_group(adele_ring (N:C ring))) x n) (principal_ideles (N:C ring))
      (adele_transport ((N:C ring),(N:C ring))))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
                check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism")) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN;
                group_monomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism integer_ring
    ((quotient_module
      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
       (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))),
     (quotient_module
      (unit_group(adele_ring (N:C ring)),\n x. group_zpow
       (unit_group(adele_ring (N:C ring))) x n) (principal_ideles (N:C ring))))
(bc:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
    bool)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->
        bool)->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_SMT_TAC[group_module; GROUP_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[group_monomorphism]];
    ALL_TAC] THEN
  (* (c) compatibility *)
  SUBGOAL_THEN
   `!s x. s IN group_carrier(galois_group(k,N) ((j:B->C) o (h:A->B))) /\
          x IN group_carrier(FST (quotient_module
                                  (unit_group(adele_ring (l:B ring)),\n
                                   x. group_zpow (unit_group(adele_ring
                                                             (l:B ring))) x n)
                                  (principal_ideles (l:B ring))))
          ==>
(bc:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
    bool)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->
        bool)->bool))
               ((group_quotient_module_action
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring (l:B ring))) x n)
                 (principal_ideles (l:B ring))
                 (adele_transport ((l:B ring),(l:B ring))))
                ((r:(C->C)->B->B) s) x) =
              (group_quotient_module_action
               (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                (unit_group(adele_ring (N:C ring))) x n)
               (principal_ideles (N:C ring))
               (adele_transport ((N:C ring),(N:C ring)))) s (bc x)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC
    [`s:C->C`;
`x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool`]
THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(r:(C->C)->B->B) s IN group_carrier(galois_group(k:A ring,l:B ring) h)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [group_epimorphism] o
        check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_epimorphism"));
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                   `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                     (unit_group(adele_ring (l:B ring))) x n)`;
                   `(adele_transport ((l:B ring),(l:B ring)))`;
                   `principal_ideles (l:B ring)`]
      GROUP_MODULE_QUOTIENT_MODULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `x IN group_carrier(FST (quotient_module
                              (unit_group(adele_ring (l:B ring)),\n
                               x. group_zpow (unit_group(adele_ring (l:B
                                 ring)))
                               x n) (principal_ideles (l:B ring))))` THEN
     REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN
  `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `adele_transport (l,N) (j:B->C) a IN
      group_carrier(unit_group(adele_ring N)) /\
      (adele_transport ((l:B ring),(l:B ring))) ((r:(C->C)->B->B) s) a IN
        group_carrier(unit_group(adele_ring l))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
        EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
        MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`] ADELE_BASECHANGE) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
                    MATCH_MP GROUP_MODULE_ACTION o
          check (fun th -> concl th =
            `group_module integer_ring (galois_group(k:A ring,l:B ring) h)
              (unit_group(adele_ring (l:B ring)),\n x. group_zpow
               (unit_group(adele_ring (l:B ring))) x n)
                (adele_transport ((l:B ring),(l:B ring)))`)) THEN
        DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[]) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                   `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                     (unit_group(adele_ring (l:B ring))) x n)`;
                   `(adele_transport ((l:B ring),(l:B ring)))`;
                   `principal_ideles (l:B ring)`; `(r:(C->C)->B->B) s`;
 `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
      GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`;
                   `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                   `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                     (unit_group(adele_ring (N:C ring))) x n)`;
                   `(adele_transport ((N:C ring),(N:C ring)))`;
                   `principal_ideles (N:C ring)`; `s:C->C`;
                   `adele_transport (l:B ring,N:C ring) j a`]
      GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ADELE_BASECHANGE_TRANSPORT THEN
    ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
    UNDISCH_TAC `a IN group_carrier(unit_group(adele_ring(l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* (d) G1 *)
  MP_TAC(ISPECL [`integer_ring`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `(quotient_module
                   (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                    (unit_group(adele_ring (N:C ring))) x n)
                   (principal_ideles (N:C ring)))`;
                 `(group_quotient_module_action
                   (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                    (unit_group(adele_ring (N:C ring))) x n)
                   (principal_ideles (N:C ring))
                   (adele_transport ((N:C ring),(N:C ring))))`;
                 `group_carrier(galois_group(l:B ring,N:C ring) j)`;
                 `galois_group(k:A ring,l:B ring) h`;
                 `(quotient_module
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring)))`;
                 `(group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring))))`;
                 `r:(C->C)->B->B`;
`bc:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->
     bool)->bool)`]
    GROUP_COHOMOLOGY_COMPATIBLE_INFLATION_RESTRICTION_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN CONJ_TAC THENL
     [REWRITE_TAC[group_invariants] THEN
      FIRST_ASSUM((fun th ->
                   REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
        (MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP th)]) o check (fun th ->
         fst(dest_const(fst(strip_comb(concl th)))) =
           "normal_subgroup_of")) THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
         with Failure _ -> false))) THEN
      REWRITE_TAC[group_invariants];
      MP_TAC(ISPECL [`k:A ring`; `N:C ring`; `(j:B->C) o (h:A->B)`]
        IDELE_CLASS_GROUP_FUNDAMENTAL_CLASS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
`u0:((num->C->C)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->
 bool)->bool)->bool))->bool`
        (MP_TAC o SPEC `group_carrier(galois_group(l:B ring,N:C ring) j)` o
         CONJUNCT2) o CONJUNCT2) THEN
      ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]];
    SIMP_TAC[]]);;

let IDELE_COHOMOLOGY_INFLATION_PROJECTION = prove
 (`!(k:A ring) (l:B ring) (N:C ring) h j r bc n x.
        number_field k /\ number_field l /\ number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
        galois_extension(k,l) h /\ galois_extension(k,N) (j o h) /\
        group_homomorphism(galois_group(k,N) (j o h),galois_group(k,l) h) r /\
        (!s y. s IN group_carrier(galois_group(k,N) (j o h)) /\
               y IN ring_carrier l
               ==> s(j y) = j(r s y)) /\
        module_homomorphism integer_ring
          ((quotient_module
            (unit_group(adele_ring l),\n x. group_zpow
             (unit_group(adele_ring l)) x n) (principal_ideles l)),
           (quotient_module
            (unit_group(adele_ring N),\n x. group_zpow
             (unit_group(adele_ring N)) x n) (principal_ideles N))) bc /\
        (!a. a IN group_carrier(unit_group(adele_ring l))
             ==> bc((right_coset (unit_group(adele_ring l))
                     (principal_ideles l)) a) =
               (right_coset (unit_group(adele_ring N)) (principal_ideles N))
               (adele_transport (l,N) j a)) /\
        (!s x. s IN group_carrier(galois_group(k,N) (j o h)) /\
               x IN group_carrier(FST (quotient_module
                                       (unit_group(adele_ring l),\n
                                        x. group_zpow (unit_group(adele_ring
                                          l))
                                        x n) (principal_ideles l)))
               ==> bc((group_quotient_module_action
                       (unit_group(adele_ring l),\n x. group_zpow
                        (unit_group(adele_ring l)) x n) (principal_ideles l)
                       (adele_transport (l,l))) (r s) x) =
                 (group_quotient_module_action
                  (unit_group(adele_ring N),\n x. group_zpow
                   (unit_group(adele_ring N)) x n) (principal_ideles N)
                  (adele_transport (N,N))) s (bc x)) /\
        x IN group_carrier(FST(group_cohomology (galois_group(k,l) h)
                               (unit_group(adele_ring l),\n x. group_zpow
                                (unit_group(adele_ring l)) x n)
                               (adele_transport (l,l)) n))
        ==> group_compatible_cohomology_map (galois_group(k,N) (j o h))
             (quotient_module
              (unit_group(adele_ring N),\n x. group_zpow
               (unit_group(adele_ring N)) x n) (principal_ideles N))
               (group_quotient_module_action
                (unit_group(adele_ring N),\n x. group_zpow
                 (unit_group(adele_ring N)) x n) (principal_ideles N)
                (adele_transport (N,N))) n r bc
             (group_cohomology_map (galois_group(k,l) h)
              (quotient_module
               (unit_group(adele_ring l),\n x. group_zpow
                (unit_group(adele_ring l)) x n) (principal_ideles l))
              (group_quotient_module_action
               (unit_group(adele_ring l),\n x. group_zpow
                (unit_group(adele_ring l)) x n) (principal_ideles l)
               (adele_transport (l,l))) n
              (right_coset (unit_group(adele_ring l)) (principal_ideles l)) x)
                =
            group_cohomology_map (galois_group(k,N) (j o h))
              (quotient_module
               (unit_group(adele_ring N),\n x. group_zpow
                (unit_group(adele_ring N)) x n) (principal_ideles N))
              (group_quotient_module_action
               (unit_group(adele_ring N),\n x. group_zpow
                (unit_group(adele_ring N)) x n) (principal_ideles N)
               (adele_transport (N,N))) n
              (right_coset (unit_group(adele_ring N)) (principal_ideles N))
             (group_compatible_cohomology_map (galois_group(k,N) (j o h))
               (unit_group(adele_ring N),\n x. group_zpow
                (unit_group(adele_ring N)) x n) (adele_transport (N,N)) n r
                 (adele_transport (l,N) j) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(N:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:C ring`; `(j:B->C) o (h:A->B)`]
    GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `principal_ideles (l:B ring)`]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                   (unit_group(adele_ring (N:C ring))) x n)`;
                 `(adele_transport ((N:C ring),(N:C ring)))`;
                 `principal_ideles (N:C ring)`]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  REWRITE_TAC[GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  SUBGOAL_THEN `(\x:B->B. x) o (r:(C->C)->B->B) = r /\ r o (\x:C->C. x) = r`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k:A ring,l:B ring) h,galois_group(k,l) h)
     (\x:B->B. x) /\
    group_homomorphism(galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B)),
                       galois_group(k,N) (j o h)) (\x:C->C. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM I_DEF; GROUP_HOMOMORPHISM_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
    ((unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring (l:B ring))) x n),
     (unit_group(adele_ring (N:C ring)),\n x. group_zpow
      (unit_group(adele_ring (N:C ring))) x n))
     (adele_transport (l,N) (j:B->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`] ADELE_BASECHANGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier(galois_group(k,N) ((j:B->C) o (h:A->B))) /\
          y IN group_carrier(FST (unit_group(adele_ring (l:B ring)),\n
                                  x. group_zpow (unit_group(adele_ring
                                                            (l:B ring))) x n))
          ==> adele_transport (l,N) j
            ((adele_transport ((l:B ring),(l:B ring))) ((r:(C->C)->B->B) g) y)
              =
              (adele_transport ((N:C ring),(N:C ring))) g
                (adele_transport (l,N) j y)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC
    [`g:C->C`;
 `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADELE_BASECHANGE_TRANSPORT THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(r:(C->C)->B->B) g IN
                  group_carrier(galois_group(k:A ring,l:B ring) h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(galois_group(k,N) ((j:B->C) o (h:A->B)),
                                      galois_group(k,l) h)
                                        (r:(C->C)->B->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
    UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring(l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* both sides as one compatible map *)
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `galois_group(k:A ring,l:B ring) h`;
                 `(quotient_module
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring)))`;
                 `(group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring))))`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `(quotient_module
                   (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                    (unit_group(adele_ring (N:C ring))) x n)
                   (principal_ideles (N:C ring)))`;
                 `(group_quotient_module_action
                   (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                    (unit_group(adele_ring (N:C ring))) x n)
                   (principal_ideles (N:C ring))
                   (adele_transport ((N:C ring),(N:C ring))))`;
                 `\x:B->B. x`; `(right_coset (unit_group(adele_ring (l:B
                   ring)))
                                 (principal_ideles (l:B ring)))`;
                 `r:(C->C)->B->B`;
`bc:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((C->complex)->complex)#((C->bool)->(num->C->bool)#(num->C->bool)->
     bool)->bool)`;
                 `n:num`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                   (unit_group(adele_ring (N:C ring))) x n)`;
                 `(adele_transport ((N:C ring),(N:C ring)))`;
                 `galois_group(k:A ring,N:C ring) ((j:B->C) o (h:A->B))`;
                 `(quotient_module
                   (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                    (unit_group(adele_ring (N:C ring))) x n)
                   (principal_ideles (N:C ring)))`;
                 `(group_quotient_module_action
                   (unit_group(adele_ring (N:C ring)),\n x. group_zpow
                    (unit_group(adele_ring (N:C ring))) x n)
                   (principal_ideles (N:C ring))
                   (adele_transport ((N:C ring),(N:C ring))))`;
                 `r:(C->C)->B->B`; `adele_transport (l:B ring,N:C ring) j`;
                 `\x:C->C. x`; `(right_coset (unit_group(adele_ring (N:C
                   ring)))
                                 (principal_ideles (N:C ring)))`;
                 `n:num`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                        `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring (l:B ring))) x n)`;
                        `(adele_transport ((l:B ring),(l:B ring)))`] THEN
  ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(unit_group(adele_ring (N:C ring)),\n x. group_zpow
                 (unit_group(adele_ring (N:C ring))) x n)` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
      [`g:C->C`;
 `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `adele_transport (l,N) (j:B->C) y IN
      group_carrier(unit_group(adele_ring N))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`] ADELE_BASECHANGE) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

let SEMILOCAL_TRACE_COMPONENTS = prove
 (`!k (l:B ring) (h:A->B) W f.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l}) /\
        f IN group_carrier(FST(group_coinduced
                               (galois_group(k:A ring,l:B ring) (h:A->B))
                               (group_carrier(decomposition_group(k:A ring,
                                                                  l:B ring)
                                              (h:A->B) W)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) W)),\n x. group_zpow
                                      (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) W))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      W W y)))
        ==> SND (group_sum (unit_group(adele_ring (l:B ring)))
                 {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
                  (group_carrier(decomposition_group(k:A ring,l:B ring)
                    (h:A->B)
                                 W)) |g| g IN group_carrier
                  (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = W then (f x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X))))) W =
                f(group_id (galois_group(k:A ring,l:B ring) (h:A->B))) /\
            (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                 (!s. s IN group_carrier
                  (galois_group(k:A ring,l:B ring) (h:A->B)) ==>
                  ~(IMAGE s W = Q))
                 ==> SND (group_sum (unit_group(adele_ring (l:B ring)))
                          {left_coset (galois_group(k:A ring,l:B ring)
                            (h:A->B))
                           g (group_carrier(decomposition_group(k:A ring,
                                                                l:B ring)
                                            (h:A->B) W)) |g| g IN group_carrier
                           (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = W then (f x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X))))) Q =
                     ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers l) Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier
                       (galois_group(k:A ring,l:B ring) (h:A->B)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:X ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                               (W:B->bool))) subgroup_of
                (galois_group(k:A ring,l:B ring) (h:A->B))` ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  SUBGOAL_THEN `FINITE
                {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
                 (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                                (W:B->bool))) |g| g IN group_carrier
                 (galois_group(k:A ring,l:B ring) (h:A->B))}` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[SET_RULE `{x:B->B | x IN s} = s`];
    ALL_TAC] THEN
  (* the representatives *)
  SUBGOAL_THEN
   `!X. X IN {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
              (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                             (W:B->bool))) |g| g IN group_carrier
              (galois_group(k:A ring,l:B ring) (h:A->B))}
        ==> (@g. g IN X) IN group_carrier
          (galois_group(k:A ring,l:B ring) (h:A->B)) /\
            (@g. g IN X) IN X /\
            left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) (@g. g IN X)
              (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                             (W:B->bool))) = X`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `a:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(galois_group(k:A ring,l:B ring) (h:A->B))`;
                   `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                   (h:A->B) (W:B->bool)))`; `a:B->B`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the coinduced function *)
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
    (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                   (W:B->bool))) =
    decomposition_group(k:A ring,l:B ring) (h:A->B) W`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (W:B->bool))),\n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (W:B->bool)))) x n)`;
                 `(\f y. adic_completion_field_hom
                   (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
                   (W:B->bool) (W:B->bool) y)`;
                 `(group_carrier(decomposition_group(k:A ring,l:B ring)
                   (h:A->B)
                                 (W:B->bool)))`]
    GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
   `(f:(B->B)->(num->B->bool)#(num->B->bool)->bool) IN
    group_carrier(FST(group_coinduced (galois_group(k:A ring,l:B ring)
      (h:A->B))
                      (group_carrier(decomposition_group(k:A ring,l:B ring)
                                     (h:A->B) (W:B->bool)))
                       (unit_group (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool))),\n x.
                                                    group_zpow
                        (unit_group (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool)))) x n)
                         (\f y. adic_completion_field_hom
                          (ring_of_integers (l:B ring),ring_of_integers
                           (l:B ring)) f (W:B->bool) (W:B->bool) y)))` THEN
   REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM; cartesian_product] THEN STRIP_TAC THEN
  (* the ideles of the sum and their components *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[] o
    MATCH_MP GROUP_MODULE_ACTION o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:B ring`; `W:B->bool`] LOCAL_IDELE_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
              (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                             (W:B->bool))) |g| g IN group_carrier
              (galois_group(k:A ring,l:B ring) (h:A->B))}
        ==> adele_transport (l,l) (@g. g IN X)
             (RESTRICTION (group_carrier
                           (galois_group(k:A ring,l:B ring) (h:A->B)))
               (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->(num->B->bool)#(num->B->bool)->bool) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
               (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
                (@g. g IN X))) =
            (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (IMAGE (@g. g IN X) W) then
       (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
        (@g. g IN X) W (IMAGE (@g. g IN X) W)
        (f(group_inv (galois_group(k:A ring,l:B ring) (h:A->B)) (@g. g IN X))))
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))) /\
            adele_transport (l,l) (@g. g IN X)
             (RESTRICTION (group_carrier
                           (galois_group(k:A ring,l:B ring) (h:A->B)))
               (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then (f x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
               (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
                (@g. g IN X))) IN group_carrier(unit_group(adele_ring l))`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:(B->B)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:(B->B)->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "left_coset"))
        (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "@"))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ADELE_TRANSPORT_LOCAL_IDELE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "adele_transport"))
          (concl th) &&
        (let bd = snd(strip_forall(concl th)) in is_imp bd &&
          fst(dest_const(fst(strip_comb(rand bd)))) = "IN"))) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o BETA_RULE o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER) o
          check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_homomorphism" &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "infinite_adele_ring")) (concl th))) THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `f:(B->B)->(num->B->bool)#(num->B->bool)->bool`))
            (concl th) &&
          (let bd = snd(strip_forall(concl th)) in is_imp bd &&
            (try fst(dest_const(fst(strip_comb(rand bd)))) = "IN" with Failure
             _ -> false)))) THEN
        ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  (* the component at a prime Q *)
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> SND (group_sum (unit_group(adele_ring (l:B ring)))
                 {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
                  (group_carrier(decomposition_group(k:A ring,l:B ring)
                    (h:A->B)
                                 (W:B->bool))) |g| g IN group_carrier
                  (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->(num->B->bool)#(num->B->bool)->bool) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X))))) Q =
            group_sum (unit_group(fraction_ring(adic_completion_ring
                                                (ring_of_integers l) Q)))
             {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
              (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                             (W:B->bool))) |g| g IN group_carrier
              (galois_group(k:A ring,l:B ring) (h:A->B))}
             (\X. if Q = IMAGE (@g. g IN X) W
                  then adic_completion_field_hom
                    (ring_of_integers l,ring_of_integers l)
                         (@g. g IN X) W (IMAGE (@g. g IN X) W)
                         (f(group_inv (galois_group(k:A ring,l:B ring)
                           (h:A->B))
                            (@g. g IN X)))
                  else ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers l) Q)))`
  (LABEL_TAC "PRJ") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `2`]
      LOCAL_COORDINATE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (l:B ring))`;
      `unit_group(fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) Q))`;
 `\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (Q:B->bool)`; `{left_coset (galois_group(k:A ring,l:B ring) (h:A->B))
     g
   (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)))
   |g| g IN group_carrier (galois_group(k:A ring,l:B ring) (h:A->B))}`;
      `\X. adele_transport (l:B ring,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
              (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->(num->B->bool)#(num->B->bool)->bool) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X)))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `X:(B->B)->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:(B->B)->bool` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers (l:B ring)) W)) =
                group_id(unit_group(fraction_ring(adic_completion_ring
                                                  (ring_of_integers l) W)))`
  ASSUME_TAC THENL [REWRITE_TAC[UNIT_GROUP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [(* the component at W: only the coset D_W contributes *)
    USE_THEN "PRJ" (MP_TAC o SPEC `W:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (unit_group(fraction_ring(adic_completion_ring
                                          (ring_of_integers (l:B ring)) W)))
       {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
        (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                       (W:B->bool))) |g| g IN group_carrier
        (galois_group(k:A ring,l:B ring) (h:A->B))}
       (\X. if X = (group_carrier(decomposition_group(k:A ring,l:B ring)
                                  (h:A->B) (W:B->bool)))
            then (f:(B->B)->(num->B->bool)#(num->B->bool)->bool)
              (group_id (galois_group(k:A ring,l:B ring) (h:A->B)))
            else group_id(unit_group(fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      l) W))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:(B->B)->bool` THEN
      DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `X:(B->B)->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "left_coset")) (concl th) &&
        not(can (find_term
                 (fun t -> is_const t && fst(dest_const t) =
                   "adele_transport"))
               (concl th)))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `(W = IMAGE (@g. g IN X) W) <=> X =
        (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                       (W:B->bool)))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`(galois_group(k:A ring,l:B ring) (h:A->B))`;
                       `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                       (h:A->B) (W:B->bool)))`;
                       `@g:B->B. g IN X`]
          LEFT_COSET_EQ_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `(@g:B->B. g IN
                     (group_carrier(decomposition_group(k:A ring,l:B ring)
                                    (h:A->B) (W:B->bool)))) IN
                    (group_carrier(decomposition_group(k:A ring,l:B ring)
                                   (h:A->B) (W:B->bool)))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE
                    (@g:B->B. g IN (group_carrier(decomposition_group(k:A ring,
                                                                      l:B ring)
                                                  (h:A->B) (W:B->bool)))) W =
                                                    W`
        SUBST1_TAC THENL
       [UNDISCH_TAC `(@g:B->B. g IN
                      (group_carrier(decomposition_group(k:A ring,l:B ring)
                                     (h:A->B) (W:B->bool)))) IN
                     (group_carrier(decomposition_group(k:A ring,l:B ring)
                                    (h:A->B) (W:B->bool)))` THEN
        REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`@g:B->B. g IN (group_carrier(decomposition_group(k:A ring,l:B ring)
                                      (h:A->B) (W:B->bool)))`;
        `group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
         (@g:B->B. g IN (group_carrier(decomposition_group(k:A ring,l:B ring)
                                       (h:A->B) (W:B->bool))))`] o
          check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "group_mul"))
          (concl th) &&
        can (find_term ((=) `f:(B->B)->(num->B->bool)#(num->B->bool)->bool`))
          (concl th))) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REFL_TAC;
      TRANS_TAC EQ_TRANS
       `group_sum (unit_group(fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring)) W)))
         {(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                         (W:B->bool)))}
         (\X. if X = (group_carrier(decomposition_group(k:A ring,l:B ring)
                                    (h:A->B) (W:B->bool)))
              then (f:(B->B)->(num->B->bool)#(num->B->bool)->bool)
                (group_id (galois_group(k:A ring,l:B ring) (h:A->B)))
              else group_id(unit_group(fraction_ring(adic_completion_ring
                                                       (ring_of_integers
                                                        l) W))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN SIMP_TAC[IN_SING] THEN
        REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN EXISTS_TAC
          `group_id (galois_group(k:A ring,l:B ring) (h:A->B))` THEN
        REWRITE_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
          LEFT_COSET_ID THEN
        ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET];
        REWRITE_TAC[GROUP_SUM_SING] THEN
        SUBGOAL_THEN
         `(f:(B->B)->(num->B->bool)#(num->B->bool)->bool)
          (group_id (galois_group(k:A ring,l:B ring) (h:A->B))) IN
          group_carrier(unit_group(fraction_ring(adic_completion_ring
                                                   (ring_of_integers
                                                    (l:B ring)) W)))`
        (fun th -> REWRITE_TAC[th]) THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `f:(B->B)->(num->B->bool)#(num->B->bool)->bool`))
            (concl th) &&
          (let bd = snd(strip_forall(concl th)) in is_imp bd &&
            (try fst(dest_const(fst(strip_comb(rand bd)))) = "IN" with Failure
             _ -> false)))) THEN
        REWRITE_TAC[GROUP_ID]]];
    (* components outside the orbit of W *)
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    USE_THEN "PRJ" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (unit_group(fraction_ring(adic_completion_ring
                                          (ring_of_integers (l:B ring)) Q)))
       {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
        (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                       (W:B->bool))) |g| g IN group_carrier
        (galois_group(k:A ring,l:B ring) (h:A->B))}
       (\X. group_id(unit_group(fraction_ring(adic_completion_ring
                                                (ring_of_integers l) Q))))`
                                                  THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:(B->B)->bool` THEN
      DISCH_TAC THEN
      REWRITE_TAC[UNIT_GROUP] THEN
      FIRST_ASSUM(MP_TAC o SPEC `X:(B->B)->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "left_coset")) (concl th) &&
        not(can (find_term
                 (fun t -> is_const t && fst(dest_const t) =
                   "adele_transport"))
               (concl th)))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN `~(Q = IMAGE (@g:B->B. g IN X) W)`
        (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `!s. s IN group_carrier
                   (galois_group(k:A ring,l:B ring) (h:A->B)) ==>
                   ~(IMAGE s W = (Q:B->bool))` THEN
      DISCH_THEN(MP_TAC o SPEC `@g:B->B. g IN X`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      REWRITE_TAC[GROUP_SUM_ID; UNIT_GROUP]]]);;

let IDELE_COHOMOLOGY_ONE_PLACE_CLASS = prove
 (`!k (l:B ring) (h:A->B) W u cor.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l}) /\
        u IN group_carrier(FST (group_cohomology (decomposition_group(k,l) h W)
                                (unit_group (fraction_ring(adic_completion_ring
                                                           (ring_of_integers l)
                                                           W)),\n x. group_zpow
                                 (unit_group
                                   (fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              l)
                                                            W))) x n)
                                (\f y. adic_completion_field_hom
                                 (ring_of_integers l,ring_of_integers l) f
                                 W W y) 2)) /\
        (!v. v IN group_carrier(FST(group_cohomology
                                    (galois_group(k:A ring,l:B ring) (h:A->B))
                  (group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
                   (group_carrier(decomposition_group(k:A ring,l:B ring)
                                  (h:A->B) W)) (quotient_module
                                                (unit_group(adele_ring l),\n
                                                 x. group_zpow
                                                 (unit_group(adele_ring l)) x
                                                   n)
                                                (principal_ideles l))
                   (group_quotient_module_action
                    (unit_group(adele_ring l),\n x. group_zpow
                     (unit_group(adele_ring l)) x n) (principal_ideles l)
                    (adele_transport (l,l))))
                  (group_coinduced_action
                   (galois_group(k:A ring,l:B ring) (h:A->B))) 2))
             ==> cor(group_shapiro_map
                     (galois_group(k:A ring,l:B ring) (h:A->B))
                     (group_carrier(decomposition_group(k:A ring,l:B ring)
                                    (h:A->B) W)) (quotient_module
                                                  (unit_group(adele_ring l),\n
                                                   x. group_zpow
                                                   (unit_group(adele_ring l)) x
                                                   n) (principal_ideles l))
                     (group_quotient_module_action
                      (unit_group(adele_ring l),\n x. group_zpow
                       (unit_group(adele_ring l)) x n) (principal_ideles l)
                      (adele_transport (l,l))) 2 v) =
                 group_cohomology_map (galois_group(k:A ring,l:B ring)
                   (h:A->B))
                   (quotient_module
                    (unit_group(adele_ring l),\n x. group_zpow
                     (unit_group(adele_ring l)) x n) (principal_ideles l))
                   (group_quotient_module_action
                    (unit_group(adele_ring l),\n x. group_zpow
                     (unit_group(adele_ring l)) x n) (principal_ideles l)
                    (adele_transport (l,l))) 2
                   (\f. group_sum (FST (quotient_module
                                        (unit_group(adele_ring (l:B ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   (l:B ring)))
                                         x n) (principal_ideles (l:B ring))))
                    {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
                     (group_carrier(decomposition_group(k:A ring,l:B ring)
                                    (h:A->B) W)) |g| g IN group_carrier
                     (galois_group(k:A ring,l:B ring) (h:A->B))}
        (\X. (group_quotient_module_action
              (unit_group(adele_ring (l:B ring)),\n x. group_zpow
               (unit_group(adele_ring (l:B ring))) x n)
              (principal_ideles (l:B ring))
              (adele_transport ((l:B ring),(l:B ring)))) (@g. g IN X)
         (f(group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
            (@g. g IN X))))) v)
        ==> ?x. x IN group_carrier(FST (group_cohomology
                                        (galois_group(k:A ring,l:B ring)
                                         (h:A->B)) (unit_group(adele_ring l),\n
                                                    x. group_zpow
                                                    (unit_group(adele_ring l))
                                                      x
                                                    n) (adele_transport
                                                        (l,l)) 2)) /\
                (group_compatible_cohomology_map (decomposition_group(k,l) h W)
                 (unit_group (fraction_ring(adic_completion_ring
                                            (ring_of_integers l) W)),\n
                  x. group_zpow (unit_group
                                 (fraction_ring(adic_completion_ring
                                                (ring_of_integers l) W))) x n)
                 (\f y. adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y W) x) = u /\
                (!W'. prime_ideal (ring_of_integers l) W' /\
                 ~(W' = {ring_0 l}) /\
                      (!s. s IN group_carrier
                       (galois_group(k:A ring,l:B ring) (h:A->B)) ==>
                       ~(IMAGE s W = W'))
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) h W')
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers l)
                                                        W')),
                            \n x. group_zpow
                            (unit_group (fraction_ring(adic_completion_ring
                                                       (ring_of_integers l)
                                                       W'))) x n)
                           (\f y. adic_completion_field_hom
                            (ring_of_integers l,ring_of_integers l) f W' W' y)
                              2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y W') x) =
                          group_id(FST (group_cohomology
                                        (decomposition_group(k,l) h W')
                                        (unit_group
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers l)
                                                        W')),\n x. group_zpow
                                         (unit_group
                                          (fraction_ring(adic_completion_ring
                                                         (ring_of_integers l)
                                                         W'))) x n)
                                        (\f y. adic_completion_field_hom
                                         (ring_of_integers l,ring_of_integers
                                           l)
                                         f W' W' y) 2))) /\
                cor (group_compatible_cohomology_map
                     (subgroup_generated
                      (galois_group(k:A ring,l:B ring) (h:A->B))
                      (group_carrier(decomposition_group(k:A ring,l:B ring)
                                     (h:A->B) W)))
      (quotient_module
       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
        (group_quotient_module_action
         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
          (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B
            ring))
         (adele_transport ((l:B ring),(l:B ring)))) 2 (\f:B->B. f)
      (\y. (right_coset (unit_group(adele_ring (l:B ring)))
            (principal_ideles (l:B ring)))
       (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = W then y
           else ring_1(fraction_ring(adic_completion_ring (ring_of_integers l)
                                     Q))))) u) = (group_cohomology_map
                                                  (galois_group(k:A ring,
                                                                l:B ring) h)
                                                  (quotient_module
                                                   (unit_group(adele_ring
                                                               (l:B ring)),\n
                                                    x. group_zpow
                                                    (unit_group(adele_ring
                                                                (l:B ring))) x
                                                    n) (principal_ideles
                                                        (l:B ring)))
                                                  (group_quotient_module_action
                                                   (unit_group(adele_ring
                                                               (l:B ring)),\n
                                                    x. group_zpow
                                                    (unit_group(adele_ring
                                                                (l:B ring))) x
                                                    n) (principal_ideles
                                                        (l:B ring))
                                                   (adele_transport
                                                    ((l:B ring),(l:B ring)))) 2
                                                  (right_coset
                                                   (unit_group(adele_ring
                                                               (l:B ring)))
                                                   (principal_ideles
                                                    (l:B ring))) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier
                       (galois_group(k:A ring,l:B ring) (h:A->B)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:X ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                               (W:B->bool))) subgroup_of
                (galois_group(k:A ring,l:B ring) (h:A->B))` ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  SUBGOAL_THEN `FINITE
                {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
                 (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                                (W:B->bool))) |g| g IN group_carrier
                 (galois_group(k:A ring,l:B ring) (h:A->B))}` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[SET_RULE `{x:B->B | x IN s} = s`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
                  (group_carrier(decomposition_group(k:A ring,l:B ring)
                    (h:A->B)
                                 (W:B->bool)))) =
    (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                   (W:B->bool)))`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  (* the modules *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)`;
                 `(adele_transport ((l:B ring),(l:B ring)))`;
                 `principal_ideles (l:B ring)`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o REWRITE_RULE[] o CONJUNCT1 o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `group_module integer_ring
    (subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))))
     (unit_group (fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool))),\n
      x. group_zpow (unit_group
                     (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring))
                                      (W:B->bool))))
      x n) (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (W:B->bool) (W:B->bool) y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP_SUBGROUP_GENERATED_CARRIER] THEN
    MATCH_MP_TAC GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
(* the local idele map iota and the local idele class map lambda are
   D-module maps *)
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring
    (subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))))
     ((unit_group (fraction_ring(adic_completion_ring
                                 (ring_of_integers (l:B ring)) (W:B->bool))),\n
       x. group_zpow (unit_group
                      (fraction_ring(adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                     (W:B->bool)))) x n),
      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
       (unit_group(adele_ring (l:B ring))) x n))
     ((\f y. adic_completion_field_hom
       (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
       (W:B->bool) y),(adele_transport ((l:B ring),(l:B ring))))
     (\y. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then y
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[group_module];
        ASM_SMT_TAC[group_module];
        REWRITE_TAC[] THEN MATCH_MP_TAC LOCAL_IDELE_GROUP_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC
        [`g:B->B`; `y:(num->B->bool)#(num->B->bool)->bool`] THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B->B`; `W:B->bool`;
                     `y:(num->B->bool)#(num->B->bool)->bool`]
        ADELE_TRANSPORT_LOCAL_IDELE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`]
         LOCAL_IDELE_CLASS_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring
    (subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))))
     ((unit_group (fraction_ring(adic_completion_ring
                                 (ring_of_integers (l:B ring)) (W:B->bool))),\n
       x. group_zpow (unit_group
                      (fraction_ring(adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                     (W:B->bool)))) x n),
      (quotient_module
       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B
          ring))))
     ((\f y. adic_completion_field_hom
       (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
       (W:B->bool) y),(group_quotient_module_action
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (principal_ideles (l:B ring))
                       (adele_transport ((l:B ring),(l:B ring)))))
     (\y. (right_coset (unit_group(adele_ring (l:B ring)))
           (principal_ideles (l:B ring)))
      (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then y
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* Shapiro's isomorphism for l_W^x and an inverse *)
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (W:B->bool))),\n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (W:B->bool)))) x n)`;
                 `(\f y. adic_completion_field_hom
                   (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
                   (W:B->bool) (W:B->bool) y)`;
                 `(group_carrier(decomposition_group(k:A ring,l:B ring)
                   (h:A->B)
                                 (W:B->bool)))`; `2`]
    GROUP_SHAPIRO_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `group_cohomology (galois_group(k:A ring,l:B ring) (h:A->B))
      (group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
       (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                      (W:B->bool))) (unit_group
                                     (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring)) (W:B->bool))),
                                     \n x. group_zpow
                                     (unit_group
                                      (fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      (l:B ring))
                                                        (W:B->bool))))
                                     x n)
        (\f y. adic_completion_field_hom
         (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
           (W:B->bool)
         (W:B->bool) y)) (group_coinduced_action
                          (galois_group(k:A ring,l:B ring) (h:A->B))) 2`;
    `group_cohomology
     (subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
      (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                     (W:B->bool))))
      (unit_group (fraction_ring(adic_completion_ring
                                 (ring_of_integers (l:B ring)) (W:B->bool))),\n
       x. group_zpow (unit_group
                      (fraction_ring(adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                     (W:B->bool)))) x n)
        (\f y. adic_completion_field_hom
         (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
           (W:B->bool)
         (W:B->bool) y) 2`;
    `group_shapiro_map (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))) (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool))),\n x.
                                                    group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool)))) x n)
      (\f y. adic_completion_field_hom
       (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
       (W:B->bool) y) 2`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC
    MODULE_GROUP_COHOMOLOGY THEN
    ASM_SIMP_TAC[GROUP_MODULE_COINDUCED];
    DISCH_THEN(X_CHOOSE_THEN
`sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool))`
STRIP_ASSUME_TAC)] THEN
  (* the semilocal trace Psi is a G-module map *)
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring
    (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
      (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                     (W:B->bool))) (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool))),\n
                                    x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
       (\f y. adic_completion_field_hom
        (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
        (W:B->bool) y),(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n))
     (group_coinduced_action (galois_group(k:A ring,l:B ring) (h:A->B)),
      (adele_transport ((l:B ring),(l:B ring))))
     (\f. (group_sum (unit_group(adele_ring (l:B ring)))
           {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
            (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                           (W:B->bool))) |g| g IN group_carrier
            (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X))))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\f. (group_sum (unit_group(adele_ring (l:B ring)))
            {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
             (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                            (W:B->bool))) |g| g IN group_carrier
             (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X)))))) =
      (\f. group_sum (unit_group(adele_ring (l:B ring)))
       {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
        (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                       (W:B->bool))) |g| g IN group_carrier
        (galois_group(k:A ring,l:B ring) (h:A->B))}
             (\X. adele_transport (l,l) (@g. g IN X)
              (f(group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
                 (@g. g IN X))))) o
      (\f. RESTRICTION
       (group_carrier (galois_group(k:A ring,l:B ring) (h:A->B)))
       (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q))))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
                (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                               (W:B->bool))) (unit_group(adele_ring (l:B
                                 ring)),
                                              \n x. group_zpow
                                              (unit_group(adele_ring
                                                          (l:B ring))) x n)
                (adele_transport ((l:B ring),(l:B ring)))` THEN
    EXISTS_TAC `group_coinduced_action
                (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((B->complex)->complex)#((B->bool)->(num->B->
    bool)#(num->B->bool)->bool))->((B->B)->((B->complex)->complex)#((B->bool)->
        (num->B->bool)#(num->B->bool)->bool))`
THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`;
                     `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                     `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                     (h:A->B) (W:B->bool)))`;
                     `(unit_group (fraction_ring(adic_completion_ring
                                                 (ring_of_integers (l:B ring))
                                                 (W:B->bool))),\n x. group_zpow
                       (unit_group (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool)))) x n)`;
                     `(\f y. adic_completion_field_hom
                       (ring_of_integers (l:B ring),ring_of_integers (l:B
                         ring))
                       f (W:B->bool) (W:B->bool) y)`;
                     `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                       (unit_group(adele_ring (l:B ring))) x n)`;
                     `(adele_transport ((l:B ring),(l:B ring)))`;
                     `\y. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then y
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q))))`]
        GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      MP_TAC(ISPECL [`integer_ring`;
                     `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                     `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                       (unit_group(adele_ring (l:B ring))) x n)`;
                     `(adele_transport ((l:B ring),(l:B ring)))`;
                     `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                     (h:A->B) (W:B->bool)))`]
                       GROUP_COINDUCED_TRACE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[] o CONJUNCT1)];
    ALL_TAC] THEN
  (* the class x = Psi_*(sh^-1 u) *)
  SUBGOAL_THEN
   `u IN group_carrier(FST(group_cohomology
                           (subgroup_generated
                            (galois_group(k:A ring,l:B ring) (h:A->B))
                            (group_carrier(decomposition_group(k:A ring,
                                                               l:B ring)
                                           (h:A->B) (W:B->bool))))
          (unit_group (fraction_ring(adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                     (W:B->bool))),\n x. group_zpow
           (unit_group (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
            (\f y. adic_completion_field_hom
             (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
             (W:B->bool) (W:B->bool) y) 2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP_SUBGROUP_GENERATED_CARRIER] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
`(sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u IN group_carrier(FST(group_cohomology (galois_group(k:A ring,l:B ring)
(h:A->B))
      (group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
       (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                      (W:B->bool))) (unit_group
                                     (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring)) (W:B->bool))),
                                     \n x. group_zpow
                                     (unit_group
                                      (fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      (l:B ring))
                                                        (W:B->bool))))
                                     x n)
        (\f y. adic_completion_field_hom
         (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
           (W:B->bool)
         (W:B->bool) y)) (group_coinduced_action
                          (galois_group(k:A ring,l:B ring) (h:A->B))) 2)) /\
    group_shapiro_map (galois_group(k:A ring,l:B ring) (h:A->B))
      (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                     (W:B->bool))) (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool))),\n
                                    x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
      (\f y. adic_completion_field_hom
       (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
       (W:B->bool) y) 2 (sh' u) = u`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "module_isomorphism" &&
        rand(concl th) =
`sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool))`))
THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
    `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))) (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool))),\n x.
                                                    group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool)))) x n)
       (\f y. adic_completion_field_hom
        (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
        (W:B->bool) y)`;
    `group_coinduced_action
     (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`;
    `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring (l:B ring))) x n)`;
    `(adele_transport ((l:B ring),(l:B ring)))`;
    `\f. (group_sum (unit_group(adele_ring (l:B ring)))
          {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
           (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                          (W:B->bool))) |g| g IN group_carrier
           (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X)))))`; `2`] GROUP_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_COINDUCED] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_module_homomorphism] o
              check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "group_module_homomorphism" &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "group_sum"))
      (concl th))) THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (W:B->bool))),\n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (W:B->bool)))) x n)`;
                 `(\f y. adic_completion_field_hom
                   (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
                   (W:B->bool) (W:B->bool) y)`;
                 `(group_carrier(decomposition_group(k:A ring,l:B ring)
                   (h:A->B)
                                 (W:B->bool)))`]
    MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `group_cohomology_map (galois_group(k:A ring,l:B ring) (h:A->B))
    (unit_group(adele_ring (l:B ring)),\n x. group_zpow
     (unit_group(adele_ring (l:B ring))) x n)
    (adele_transport ((l:B ring),(l:B ring))) 2
     (\f. (group_sum (unit_group(adele_ring (l:B ring)))
           {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
            (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                           (W:B->bool))) |g| g IN group_carrier
            (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X))))))
((sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
    B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
             "module_homomorphism" &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "group_sum"))
          (concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "group_cohomology_map")) (concl th))) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`; `2`]
           LOCAL_COORDINATE_MAP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
    MP_TAC(ISPECL
   [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
    `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))) (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool))),\n x.
                                                    group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool)))) x n)
       (\f y. adic_completion_field_hom
        (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
        (W:B->bool) y)`;
    `group_coinduced_action
     (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`;
    `(galois_group(k:A ring,l:B ring) (h:A->B))`;
    `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring (l:B ring))) x n)`;
    `(adele_transport ((l:B ring),(l:B ring)))`;
    `decomposition_group(k:A ring,l:B ring) (h:A->B) W`;
    `(unit_group (fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool))),\n
      x. group_zpow (unit_group
                     (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring))
                                      (W:B->bool))))
      x n)`; `(\f y. adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
               (W:B->bool) (W:B->bool) y)`;
    `\x:B->B. x`; `\f. (group_sum (unit_group(adele_ring (l:B ring)))
                        {left_coset (galois_group(k:A ring,l:B ring) (h:A->B))
                          g
                         (group_carrier(decomposition_group(k:A ring,l:B ring)
                                        (h:A->B) (W:B->bool))) |g| g IN
                         group_carrier (galois_group(k:A ring,
                                                     l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X)))))`;
    `\f:B->B. f`;
 `\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (W:B->bool)`; `2`;
`(sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
      ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_COINDUCED; GROUP_HOMOMORPHISM_ID;
                 GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
                check (fun th ->
    is_eq(concl th) && rhs(concl th) =
      `u:((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`)) THEN
    REWRITE_TAC[group_shapiro_map;
                DECOMPOSITION_GROUP_SUBGROUP_GENERATED_CARRIER] THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
      MAP_EVERY EXISTS_TAC
   [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
    `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))) (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool))),\n x.
                                                    group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool)))) x n)
       (\f y. adic_completion_field_hom
        (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
        (W:B->bool) y)`;
    `group_coinduced_action
     (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`]
THEN
    ASM_SIMP_TAC[GROUP_MODULE_COINDUCED;
                 GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS; o_THM] THEN
    X_GEN_TAC `y:(B->B)->((num->B->bool)#(num->B->bool)->bool)` THEN
    DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`;
                     `y:(B->B)->((num->B->bool)#(num->B->bool)->bool)`]
    SEMILOCAL_TRACE_COMPONENTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `W':B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W':B->bool`; `2`]
             LOCAL_COORDINATE_MAP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W':B->bool`]
    GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
    MP_TAC(ISPECL
   [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
    `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
     (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                    (W:B->bool))) (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool))),\n x.
                                                    group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool)))) x n)
       (\f y. adic_completion_field_hom
        (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W:B->bool)
        (W:B->bool) y)`;
    `group_coinduced_action
     (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`;
    `(galois_group(k:A ring,l:B ring) (h:A->B))`;
    `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring (l:B ring))) x n)`;
    `(adele_transport ((l:B ring),(l:B ring)))`;
    `decomposition_group(k:A ring,l:B ring) (h:A->B) W'`;
    `(unit_group (fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W':B->bool))),\n
      x. group_zpow (unit_group
                     (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring))
                                    (W':B->bool)))) x n)`;
    `(\f y. adic_completion_field_hom
      (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f (W':B->bool)
      (W':B->bool) y)`;
    `\x:B->B. x`; `\f. (group_sum (unit_group(adele_ring (l:B ring)))
                        {left_coset (galois_group(k:A ring,l:B ring) (h:A->B))
                          g
                         (group_carrier(decomposition_group(k:A ring,l:B ring)
                                        (h:A->B) (W:B->bool))) |g| g IN
                         group_carrier (galois_group(k:A ring,
                                                     l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X)))))`;
    `\f:B->B. f`;
 `\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (W':B->bool)`; `2`;
`(sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
      ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_COINDUCED; GROUP_HOMOMORPHISM_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS
   `group_compatible_cohomology_map
    (decomposition_group(k:A ring,l:B ring) (h:A->B) W')
     (unit_group (fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W':B->bool))),\n
      x. group_zpow (unit_group
                     (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring))
                                    (W':B->bool)))) x n)
       (\f y. adic_completion_field_hom
        (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
          (W':B->bool)
        (W':B->bool) y) 2
     ((\x:B->B. x) o (\f:B->B. f))
     (\y:(B->B)->((num->B->bool)#(num->B->bool)->bool). group_id(FST
       (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W':B->bool))),\n x. group_zpow
                                      (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W':B->bool)))) x n)))
((sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
    B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
         (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool))) (unit_group
                                       (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring))
                                                      (W:B->bool))),\n
                                       x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
           (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (W:B->bool) (W:B->bool) y)`;
        `group_coinduced_action
         (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`]
THEN
      ASM_SIMP_TAC[GROUP_MODULE_COINDUCED; o_THM] THEN
      REPEAT CONJ_TAC THENL
   [REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`integer_ring`;
                   `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
                    (group_carrier(decomposition_group(k:A ring,l:B ring)
                                   (h:A->B) (W:B->bool)))
                    (unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               (W:B->bool))),\n x. group_zpow
                     (unit_group (fraction_ring(adic_completion_ring
                                                (ring_of_integers (l:B ring))
                                                (W:B->bool)))) x n)
                      (\f y. adic_completion_field_hom
                       (ring_of_integers (l:B ring),ring_of_integers (l:B
                         ring))
                       f (W:B->bool) (W:B->bool) y)`;
                   `(unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               (W':B->bool))),\n x. group_zpow
                     (unit_group (fraction_ring(adic_completion_ring
                                                (ring_of_integers (l:B ring))
                                                (W':B->bool)))) x n)`]
                     MODULE_HOMOMORPHISM_ZERO) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[] o CONJUNCT1 o
                MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> concl th =
        `group_module integer_ring
         (decomposition_group(k:A ring,l:B ring) (h:A->B) W')
          (unit_group (fraction_ring(adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                     (W':B->bool))),\n x. group_zpow
           (unit_group (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W':B->bool)))) x n)
            (\f y. adic_completion_field_hom
             (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
             (W':B->bool) (W':B->bool) y)`));
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> concl th =
        `group_module integer_ring
         (decomposition_group(k:A ring,l:B ring) (h:A->B) W')
          (unit_group (fraction_ring(adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                     (W':B->bool))),\n x. group_zpow
           (unit_group (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W':B->bool)))) x n)
            (\f y. adic_completion_field_hom
             (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
             (W':B->bool) (W':B->bool) y)`)) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:(B->B)->((num->B->bool)#(num->B->bool)->bool)` THEN
    DISCH_TAC THEN REWRITE_TAC[UNIT_GROUP] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`;
                   `y:(B->B)->((num->B->bool)#(num->B->bool)->bool)`]
      SEMILOCAL_TRACE_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]];
      MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_CONST_ID THEN EXISTS_TAC
        `integer_ring` THEN
  ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
    MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring)
      (h:A->B))`;
                   `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                   (h:A->B) (W:B->bool)))`;
                     `(unit_group (fraction_ring(adic_completion_ring
                                                 (ring_of_integers (l:B ring))
                                                 (W:B->bool))),\n x. group_zpow
                       (unit_group (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool)))) x n)`;
                     `(\f y. adic_completion_field_hom
                       (ring_of_integers (l:B ring),ring_of_integers (l:B
                         ring))
                       f (W:B->bool) (W:B->bool) y)`;
                     `(quotient_module
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (principal_ideles (l:B ring)))`;
                     `(group_quotient_module_action
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (principal_ideles (l:B ring))
                       (adele_transport ((l:B ring),(l:B ring))))`;
                     `\y. (right_coset (unit_group(adele_ring (l:B ring)))
                           (principal_ideles (l:B ring)))
                      (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then y
           else ring_1(fraction_ring(adic_completion_ring (ring_of_integers l)
                                     Q))))`; `2`;
`(sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u`]
        GROUP_SHAPIRO_MAP_NATURAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED
         THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring)
      (h:A->B))`;
                   `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                   (h:A->B) (W:B->bool)))`;
                     `(unit_group (fraction_ring(adic_completion_ring
                                                 (ring_of_integers (l:B ring))
                                                 (W:B->bool))),\n x. group_zpow
                       (unit_group (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (W:B->bool)))) x n)`;
                     `(\f y. adic_completion_field_hom
                       (ring_of_integers (l:B ring),ring_of_integers (l:B
                         ring))
                       f (W:B->bool) (W:B->bool) y)`;
                     `(quotient_module
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (principal_ideles (l:B ring)))`;
                     `(group_quotient_module_action
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (principal_ideles (l:B ring))
                       (adele_transport ((l:B ring),(l:B ring))))`;
                     `\y. (right_coset (unit_group(adele_ring (l:B ring)))
                           (principal_ideles (l:B ring)))
                      (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then y
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q))))`]
        GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED
         THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
    MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring)
      (h:A->B))`;
                   `(quotient_module
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring (l:B ring))) x n)
                     (principal_ideles (l:B ring)))`;
                   `(group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring (l:B ring))) x n)
                     (principal_ideles (l:B ring))
                     (adele_transport ((l:B ring),(l:B ring))))`;
                     `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                     (h:A->B) (W:B->bool)))`]
                       GROUP_MODULE_COINDUCED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED
         THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC] THEN
    FIRST_X_ASSUM(fun th -> W(fun (asl,w) ->
        let tm = rand(lhand w) in
        MP_TAC(SPEC (rand tm) th))) THEN
      ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
         (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool))) (unit_group
                                       (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring))
                                                      (W:B->bool))),\n
                                       x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
           (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (W:B->bool) (W:B->bool) y)`;
        `group_coinduced_action
         (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`;
        `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
         (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool))) (quotient_module
                                       (unit_group(adele_ring (l:B ring)),\n
                                        x. group_zpow (unit_group(adele_ring
                                                                  (l:B ring)))
                                                                    x
                                        n) (principal_ideles (l:B ring)))
         (group_quotient_module_action
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring (l:B ring))) x n)
          (principal_ideles (l:B ring))
          (adele_transport ((l:B ring),(l:B ring))))`;
        `group_coinduced_action
         (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->(((B->complex)->complex)#((B->bool)->(num->B->
    bool)#(num->B->bool)->bool)->bool))->((B->B)->(((B->complex)->
      complex)#((B->
        bool)->(num->B->bool)#(num->B->bool)->bool)->bool))`;
        `\f. RESTRICTION
         (group_carrier (galois_group(k:A ring,l:B ring) (h:A->B)))
              (\x. (right_coset (unit_group(adele_ring (l:B ring)))
                    (principal_ideles (l:B ring)))
               (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring (ring_of_integers l)
                                     Q)))))`; `2`]
       GROUP_COHOMOLOGY_MAP) THEN
      ASM_SIMP_TAC[GROUP_MODULE_COINDUCED] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
                 CONJUNCT1) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
     DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring)
      (h:A->B))`;
                   `(quotient_module
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring (l:B ring))) x n)
                     (principal_ideles (l:B ring)))`;
                   `(group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring (l:B ring))) x n)
                     (principal_ideles (l:B ring))
                     (adele_transport ((l:B ring),(l:B ring))))`;
                     `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                     (h:A->B) (W:B->bool)))`]
                       GROUP_COINDUCED_TRACE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
       [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
         (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool))) (unit_group
                                       (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring))
                                                      (W:B->bool))),\n
                                       x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
           (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (W:B->bool) (W:B->bool) y)`;
        `group_coinduced_action
         (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`;
        `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
         (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool))) (quotient_module
                                       (unit_group(adele_ring (l:B ring)),\n
                                        x. group_zpow (unit_group(adele_ring
                                                                  (l:B ring)))
                                                                    x
                                        n) (principal_ideles (l:B ring)))
         (group_quotient_module_action
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring (l:B ring))) x n)
          (principal_ideles (l:B ring))
          (adele_transport ((l:B ring),(l:B ring))))`;
        `group_coinduced_action
         (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->(((B->complex)->complex)#((B->bool)->(num->B->
    bool)#(num->B->bool)->bool)->bool))->((B->B)->(((B->complex)->
      complex)#((B->
        bool)->(num->B->bool)#(num->B->bool)->bool)->bool))`;
        `(quotient_module
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring (l:B ring))) x n)
          (principal_ideles (l:B ring)))`;
        `(group_quotient_module_action
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring (l:B ring))) x n)
          (principal_ideles (l:B ring))
          (adele_transport ((l:B ring),(l:B ring))))`;
        `\f. RESTRICTION
         (group_carrier (galois_group(k:A ring,l:B ring) (h:A->B)))
              (\x. (right_coset (unit_group(adele_ring (l:B ring)))
                    (principal_ideles (l:B ring)))
               (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))`;
        `(\f. group_sum (FST (quotient_module
                              (unit_group(adele_ring (l:B ring)),\n
                               x. group_zpow (unit_group(adele_ring (l:B
                                 ring)))
                               x n) (principal_ideles (l:B ring))))
          {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
           (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                          (W:B->bool))) |g| g IN group_carrier
           (galois_group(k:A ring,l:B ring) (h:A->B))}
        (\X. (group_quotient_module_action
              (unit_group(adele_ring (l:B ring)),\n x. group_zpow
               (unit_group(adele_ring (l:B ring))) x n)
              (principal_ideles (l:B ring))
              (adele_transport ((l:B ring),(l:B ring)))) (@g. g IN X)
         (f(group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
            (@g. g IN X)))))`; `2`;
`(sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u`]
       GROUP_COHOMOLOGY_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[GROUP_MODULE_COINDUCED] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
       [`integer_ring`; `(galois_group(k:A ring,l:B ring) (h:A->B))`;
        `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
         (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool))) (unit_group
                                       (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring))
                                                      (W:B->bool))),\n
                                       x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
           (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (W:B->bool) (W:B->bool) y)`;
        `group_coinduced_action
         (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`;
        `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
          (unit_group(adele_ring (l:B ring))) x n)`;
        `(adele_transport ((l:B ring),(l:B ring)))`;
        `(quotient_module
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring (l:B ring))) x n)
          (principal_ideles (l:B ring)))`;
        `(group_quotient_module_action
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring (l:B ring))) x n)
          (principal_ideles (l:B ring))
          (adele_transport ((l:B ring),(l:B ring))))`;
        `\f. (group_sum (unit_group(adele_ring (l:B ring)))
              {left_coset (galois_group(k:A ring,l:B ring) (h:A->B)) g
               (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                              (W:B->bool))) |g| g IN group_carrier
               (galois_group(k:A ring,l:B ring) (h:A->B))}
     (\X. adele_transport (l,l) (@g. g IN X)
            (RESTRICTION (group_carrier
                          (galois_group(k:A ring,l:B ring) (h:A->B)))
             (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))
              (group_inv (galois_group(k:A ring,l:B ring) (h:A->B))
               (@g. g IN X)))))`;
              `(right_coset (unit_group(adele_ring (l:B ring)))
                (principal_ideles (l:B ring)))`; `2`;
`(sh':((((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)->(((num->
  B->
 B)->(B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)))
u`]
       GROUP_COHOMOLOGY_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[GROUP_MODULE_COINDUCED] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_COHOMOLOGY_MAP_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`integer_ring`;
        `group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
         (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool))) (unit_group
                                       (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring))
                                                      (W:B->bool))),\n
                                       x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      (W:B->bool)))) x n)
           (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (W:B->bool) (W:B->bool) y)`;
        `group_coinduced_action
         (galois_group(k:A ring,l:B ring)
(h:A->B)):(B->B)->((B->B)->((num->B->bool)#(num->B->bool)->bool))->((B->B)->
    ((num->B->bool)#(num->B->bool)->bool))`]
THEN
      ASM_SIMP_TAC[GROUP_MODULE_COINDUCED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC
          [`(unit_group(adele_ring (l:B ring)),\n x. group_zpow
             (unit_group(adele_ring (l:B ring))) x n)`;
           `(adele_transport ((l:B ring),(l:B ring)))`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    X_GEN_TAC `f:(B->B)->((num->B->bool)#(num->B->bool)->bool)` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
       `RESTRICTION (group_carrier (galois_group(k:A ring,l:B ring) (h:A->B)))
         (\x. (right_coset (unit_group(adele_ring (l:B ring)))
               (principal_ideles (l:B ring)))
               (RESTRICTION (group_carrier
                             (galois_group(k:A ring,l:B ring) (h:A->B)))
                 (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring (ring_of_integers l)
                                     Q))))) x)) =
        RESTRICTION (group_carrier (galois_group(k:A ring,l:B ring) (h:A->B)))
         (\x. (right_coset (unit_group(adele_ring (l:B ring)))
               (principal_ideles (l:B ring)))
          (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))`
      ASSUME_TAC THENL
       [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `(galois_group(k:A ring,l:B ring)
      (h:A->B))`;
                   `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                   (h:A->B) (W:B->bool)))`;
                   `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                     (unit_group(adele_ring (l:B ring))) x n)`;
                     `(adele_transport ((l:B ring),(l:B ring)))`;
                     `(quotient_module
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (principal_ideles (l:B ring)))`;
                     `(group_quotient_module_action
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (principal_ideles (l:B ring))
                       (adele_transport ((l:B ring),(l:B ring))))`;
                     `(right_coset (unit_group(adele_ring (l:B ring)))
                       (principal_ideles (l:B ring)))`;
                     `RESTRICTION (group_carrier
                                   (galois_group(k:A ring,l:B ring) (h:A->B)))
                       (\x. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then
       ((f:(B->B)->((num->B->bool)#(num->B->bool)->bool)) x)
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)))))`]
        GROUP_COINDUCED_TRACE_NATURAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`integer_ring`;
                       `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                       `(group_carrier(decomposition_group(k:A ring,l:B ring)
                                       (h:A->B) (W:B->bool)))`;
                       `(unit_group (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (W:B->bool))),\n
                         x. group_zpow (unit_group
                                        (fraction_ring(adic_completion_ring
                                                       (ring_of_integers
                                                        (l:B ring))
                                                       (W:B->bool)))) x n)`;
                       `(\f y. adic_completion_field_hom
                         (ring_of_integers (l:B ring),ring_of_integers
                          (l:B ring)) f (W:B->bool) (W:B->bool) y)`;
                       `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                         (unit_group(adele_ring (l:B ring))) x n)`;
                       `(adele_transport ((l:B ring),(l:B ring)))`;
                       `\y. (ring_1(infinite_adele_ring (l:B ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
      (\Q. if Q = (W:B->bool) then y
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q))))`]
          GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
          GROUP_MODULE_SUBGROUP_GENERATED THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o BETA_RULE o
                   MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
          CONJUNCT1 o REWRITE_RULE[group_module_homomorphism]) THEN
        DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates and local sums of inflated classes.                           *)
(* ------------------------------------------------------------------------- *)

let IDELE_INFLATION_COORDINATE_POWER = prove
 (`!(k:A ring) (l:B ring) (N:D ring) h j r P W W' (c:C ring) phl u
        (cN:E ring) phiN uN x m.
        number_field k /\ number_field l /\ number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
        galois_extension(k,l) h /\ galois_extension(k,N) (j o h) /\
        group_homomorphism(galois_group(k,N) (j o h),galois_group(k,l) h) r /\
        (!s y. s IN group_carrier(galois_group(k,N) (j o h)) /\
               y IN ring_carrier l
               ==> s(j y) = j(r s y)) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
                  algebraically_closed_field c /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l)
                                                   W)),c) phl /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k)
                                                       P)),c)
                    (phl o (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h P W)) /\
                  u IN group_carrier(FST(group_cohomology
                                         (decomposition_group(k,l) h W)
                                         (unit_group
                                          (fraction_ring(adic_completion_ring
                                                         (ring_of_integers l)
                                                         W)),\n x. group_zpow
                                          (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers l)
                                                          W))) x n)
                                         (\f y. adic_completion_field_hom
                                          (ring_of_integers l,ring_of_integers
                                           l) f W W y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) P)),c)
                     (phl o (adic_completion_field_hom
                             (ring_of_integers k,ring_of_integers l) h P W)))
                    (group_carrier(galois_group((subfield_generated c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier c /\
                                ring_pow c x ((CARD(ring_carrier(quotient_ring
                                    (ring_of_integers k) P))) EXP
                                      CARD(group_carrier
                                      (decomposition_group(k,l) h W)) - 1) =
                                ring_1 c
                                ==> g x = ring_pow c x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     P)))) /\
                         t IN P /\
                         ideal_valuation (ring_of_integers k) P
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        P)),c)
                            (phl o (adic_completion_field_hom
                                    (ring_of_integers k,ring_of_integers l) h P
                                    W)))
                           (krull_topology((fraction_ring(adic_completion_ring
                                                          (ring_of_integers k)
                                                          P)),c)
                            (phl o (adic_completion_field_hom
                                    (ring_of_integers k,ring_of_integers l) h P
                                    W))) (unit_group c,\n x. group_zpow
                                          (unit_group c) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h W) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) W))
                          ==> phl(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers
                                    l) f W W y) =
                              g(phl y)) phl u =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        P)),c)
                            (phl o (adic_completion_field_hom
                                    (ring_of_integers k,ring_of_integers l) h P
                                    W)))
                           (krull_topology((fraction_ring(adic_completion_ring
                                                          (ring_of_integers k)
                                                          P)),c)
                            (phl o (adic_completion_field_hom
                                    (ring_of_integers k,
                                     ring_of_integers l) h P W)))
                           (group_carrier(galois_group((subfield_generated c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I))
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (phl o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h P W)))
                               (group_carrier(galois_group((subfield_generated
                                 c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I))) (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),c)
                    (phl o (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h P W)))
                   (group_carrier(galois_group((subfield_generated c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (phl o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h P W)))
                               (group_carrier(galois_group((subfield_generated
                                 c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I))) (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),c)
                    (phl o (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h P W)))
                   (group_carrier(galois_group((subfield_generated c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            P)),c)
                                (phl o (adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers l)
                                        h P W)))
                               (group_carrier(galois_group((subfield_generated
                                 c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I))) (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),c)
                    (phl o (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h P W)))
                   (group_carrier(galois_group((subfield_generated c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            P)),c)
                                (phl o (adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers l)
                                        h P W)))
                               (group_carrier(galois_group((subfield_generated
                                 c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I))) (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),c)
                    (phl o (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h P W)))
                   (group_carrier(galois_group((subfield_generated c
                 (IMAGE (phl o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P))) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x ((CARD(ring_carrier(quotient_ring
                                                        (ring_of_integers k)
                                                        P))) EXP
                                     CARD(group_carrier
                                          (decomposition_group(k,l) h W)) - 1)
                                            =
                       ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n) s
                (phl((adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h P W)
                     (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) P) a}
                (adic_completion_ring_map (ring_of_integers k) P t))))))) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  prime_ideal (ring_of_integers N) W' /\ IMAGE (j o h)
                    P SUBSET W' /\
                  algebraically_closed_field cN /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers N)
                                                   W')),cN) phiN /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) P)),
                                      cN) (phiN o (adic_completion_field_hom
                                                   (ring_of_integers k,
                                                    ring_of_integers N)
                                                   (j o h) P W')) /\
                  uN IN group_carrier(FST(group_cohomology
                                          (decomposition_group(k,N) (j o h) W')
                                          (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers N)
                                                          W')),\n x. group_zpow
                                           (unit_group
                                            (fraction_ring(adic_completion_ring
                                                           (ring_of_integers N)
                                                           W'))) x n)
                                          (\f y. adic_completion_field_hom
                                           (ring_of_integers N,ring_of_integers
                                            N) f W' W' y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) P)),cN)
                     (phiN o (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers N) (j o h) P
                              W')))
                    (group_carrier(galois_group((subfield_generated cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier cN /\
                                ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                    (ring_of_integers k) P))) EXP
                                      CARD(group_carrier
                                      (decomposition_group(k,N) (j o h) W')) -
                                      1) =
                                ring_1 cN
                                ==> g x = ring_pow cN x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     P)))) /\
                         t IN P /\
                         ideal_valuation (ring_of_integers k) P
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        P)),cN)
                            (phiN o (adic_completion_field_hom
                                     (ring_of_integers k,ring_of_integers N)
                                     (j o h) P W')))
                           (krull_topology((fraction_ring(adic_completion_ring
                                                          (ring_of_integers k)
                                                          P)),cN)
                            (phiN o (adic_completion_field_hom
                                     (ring_of_integers k,ring_of_integers N)
                                     (j o h) P W'))) (unit_group cN,\n
                                                      x. group_zpow (unit_group
                                                                     cN) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,N)
                                           (j o h) W') /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers N) W'))
                          ==> phiN(adic_completion_field_hom
                                   (ring_of_integers N,ring_of_integers N)
                                     f W' W' y) =
                              g(phiN y)) phiN uN =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        P)),cN)
                            (phiN o (adic_completion_field_hom
                                     (ring_of_integers k,ring_of_integers N)
                                     (j o h) P W')))
                           (krull_topology((fraction_ring(adic_completion_ring
                                                          (ring_of_integers k)
                                                          P)),cN)
                            (phiN o (adic_completion_field_hom
                                     (ring_of_integers k,ring_of_integers N)
                                     (j o h) P W')))
                           (group_carrier(galois_group((subfield_generated cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I))
                         (unit_group cN,\n x. group_zpow (unit_group cN) x n)
                         (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),cN) (phiN o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers N) (j o h) P W')))
                               (group_carrier(galois_group((subfield_generated
                               cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I))) (subgroup_generated (unit_group
                         cN)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),cN)
                    (phiN o (adic_completion_field_hom
                             (ring_of_integers k,ring_of_integers N) (j o h) P
                             W')))
                   (group_carrier(galois_group((subfield_generated cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I)))
                  (unit_group cN,\n x. group_zpow (unit_group cN) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group cN) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),cN) (phiN o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers N) (j o h) P W')))
                               (group_carrier(galois_group((subfield_generated
                               cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I))) (subgroup_generated (unit_group
                         cN)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),cN)
                    (phiN o (adic_completion_field_hom
                             (ring_of_integers k,ring_of_integers N) (j o h) P
                             W')))
                   (group_carrier(galois_group((subfield_generated cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I)))
                  (unit_group cN,\n x. group_zpow (unit_group cN) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group cN) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            P)),cN)
                                (phiN o (adic_completion_field_hom
                                         (ring_of_integers k,ring_of_integers
                                           N)
                                         (j o h) P W')))
                               (group_carrier(galois_group((subfield_generated
                                                            cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I))) (subgroup_generated (unit_group
                         cN)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),cN)
                    (phiN o (adic_completion_field_hom
                             (ring_of_integers k,ring_of_integers N) (j o h) P
                             W')))
                   (group_carrier(galois_group((subfield_generated cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I)))
                  (unit_group cN,\n x. group_zpow (unit_group cN) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group cN) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            P)),cN)
                                (phiN o (adic_completion_field_hom
                                         (ring_of_integers k,ring_of_integers
                                           N)
                                         (j o h) P W')))
                               (group_carrier(galois_group((subfield_generated
                                                            cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I))) (subgroup_generated (unit_group
                         cN)
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) P)),cN)
                    (phiN o (adic_completion_field_hom
                             (ring_of_integers k,ring_of_integers N) (j o h) P
                             W')))
                   (group_carrier(galois_group((subfield_generated cN
                 (IMAGE (phiN o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers N) (j o
                                   h)
                                 P W')) (ring_carrier
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         k) P))) UNION
                  {x | x IN ring_carrier cN /\
                       ring_pow cN x ((CARD(ring_carrier(quotient_ring
                                                         (ring_of_integers k)
                                                         P))) EXP
                                      CARD(group_carrier
                                           (decomposition_group(k,N)
                                            (j o h) W')) - 1) =
                       ring_1 cN})),cN) I)))
                  (unit_group cN,\n x. group_zpow (unit_group cN) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group cN) x n) s
                (phiN((adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers N) (j o h) P W')
                      (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) P)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) P) a}
                (adic_completion_ring_map (ring_of_integers k) P t))))))) /\
        IMAGE j W SUBSET W' /\
        x IN group_carrier(FST (group_cohomology (galois_group(k,l) h)
                                (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                (adele_transport (l,l)) 2)) /\
        (group_compatible_cohomology_map (decomposition_group(k,l) h W)
         (unit_group (fraction_ring(adic_completion_ring (ring_of_integers l)
                                    W)),\n x. group_zpow
          (unit_group (fraction_ring(adic_completion_ring (ring_of_integers l)
                                     W))) x n) (\f y. adic_completion_field_hom
                                                (ring_of_integers l,
                                                 ring_of_integers l) f W W y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y W) x) =
        group_zpow (FST (group_cohomology (decomposition_group(k,l) h W)
                         (unit_group (fraction_ring(adic_completion_ring
                                                    (ring_of_integers l) W)),\n
                          x. group_zpow (unit_group
                                         (fraction_ring(adic_completion_ring
                                                        (ring_of_integers l)
                                                        W))) x n)
                         (\f y. adic_completion_field_hom
                          (ring_of_integers l,ring_of_integers l) f W
                          W y) 2)) u m
        ==> (group_compatible_cohomology_map
             (decomposition_group(k,N) (j o h) W')
             (unit_group (fraction_ring(adic_completion_ring
                                        (ring_of_integers N) W')),\n
              x. group_zpow (unit_group
                             (fraction_ring(adic_completion_ring
                                            (ring_of_integers N) W'))) x n)
             (\f y. adic_completion_field_hom
              (ring_of_integers N,ring_of_integers N) f W' W' y) 2
              (\f:D->D. f)
 (\y:((D->complex)->complex)#((D->bool)->(num->D->bool)#(num->D->bool)->bool).
   SND y W') (group_compatible_cohomology_map (galois_group(k,N) (j o h))
   (unit_group(adele_ring N),\n x. group_zpow (unit_group(adele_ring N)) x n)
   (adele_transport (N,N)) 2 r (adele_transport (l,N) j) x)) =
            group_zpow (FST (group_cohomology
                             (decomposition_group(k,N) (j o h) W')
                             (unit_group (fraction_ring(adic_completion_ring
                                                        (ring_of_integers N)
                                                        W')),\n x. group_zpow
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers N)
                                                         W'))) x n)
                             (\f y. adic_completion_field_hom
                              (ring_of_integers N,ring_of_integers N) f W'
                              W' y) 2)) uN
             (&(CARD {s | s IN
                      group_carrier(decomposition_group(k,N) (j o h) W') /\
                          r s = I}) * m)`,
  LABEL_TAC "LT"
   (INST_TYPE [`:E`,`:C`] LOCAL_FUNDAMENTAL_CLASS_TOWER) THEN
  LABEL_TAC "LU"
   (EQT_INTRO(INST_TYPE [`:E`,`:D`] LOCAL_FUNDAMENTAL_CLASS_UNIQUE_CROSS)) THEN
  LABEL_TAC "LE" (INST_TYPE [`:E`,`:C`] LOCAL_FUNDAMENTAL_CLASS_EXISTS) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(N:D ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `N:D ring`; `j:B->D`; `W:B->bool`; `W':D->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the coordinate of the inflation, and the local map is a homomorphism *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `N:D ring`; `h:A->B`; `j:B->D`;
                 `r:(D->D)->B->B`; `W:B->bool`; `W':D->bool`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
    IDELE_COHOMOLOGY_INFLATION_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)) THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
         "group_compatible_cohomology_map" with Failure _ -> false) &&
    can (find_term ((=)
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`))
(lhs(concl th)))) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
  (* the local class for the closure cN along phiN o JW; its uniqueness *)
  USE_THEN "LE" (MP_TAC o SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`; `cN:E ring`;
    `(phiN:((num->D->bool)#(num->D->bool)->bool)->E) o
     adic_completion_field_hom (ring_of_integers l,ring_of_integers N) (j:B->D)
       W W'`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring
                                (ring_of_integers (N:D ring)) W')` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN
      EXISTS_TAC
       `(phiN:((num->D->bool)#(num->D->bool)->bool)->E) o
        adic_completion_field_hom (ring_of_integers k,ring_of_integers N)
         ((j:B->D) o (h:A->B)) P W'` THEN
      ASM_REWRITE_TAC[o_THM] THEN
      X_GEN_TAC `z:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_TOWER THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC
     `u2:((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`)] THEN
  USE_THEN "LU" (MP_TAC o SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`; `c:C ring`;
    `phl:((num->B->bool)#(num->B->bool)->bool)->C`;
    `u:((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`;
    `cN:E ring`;
    `(phiN:((num->D->bool)#(num->D->bool)->bool)->E) o
     adic_completion_field_hom (ring_of_integers l,ring_of_integers N)
       (j:B->D) W W'`;
    `u2:((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`] o
    EQT_ELIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  (* the local classes in the tower *)
  USE_THEN "LT" (MP_TAC o SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`; `cN:E ring`;
    `(phiN:((num->D->bool)#(num->D->bool)->bool)->E) o
     adic_completion_field_hom (ring_of_integers l,ring_of_integers N)
       (j:B->D) W W'`;
    `u:((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`;
    `N:D ring`; `j:B->D`; `W':D->bool`; `cN:E ring`;
    `phiN:((num->D->bool)#(num->D->bool)->bool)->E`;
    `uN:((num->D->D)->((num->D->bool)#(num->D->bool)->bool))->bool`;
    `r:(D->D)->B->B`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:D->D` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
    EXISTS_TAC `galois_group(k:A ring,N:D ring) ((j:B->D) o (h:A->B))` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ZPOW_MUL THEN ASM_REWRITE_TAC[]);;

let IDELE_INFLATION_LOCAL_SUM = prove
 (`!(k:A ring) (l:B ring) (N:D ring) h j r (a:(A->bool)->(B->bool))
        (aN:(A->bool)->(D->bool)) (c:(A->bool)->C ring) phl u lam
        (cN:(A->bool)->E ring) phiN uN lamN.
        number_field k /\ number_field l /\ number_field N /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
        galois_extension(k,l) h /\ galois_extension(k,N) (j o h) /\
        ODD(CARD(group_carrier(galois_group(k,N) (j o h)))) /\
        group_epimorphism(galois_group(k,N) (j o h),galois_group(k,l) h) r /\
        (!s y. s IN group_carrier(galois_group(k,N) (j o h)) /\
               y IN ring_carrier l
               ==> s(j y) = j(r s y)) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> IMAGE j (a p) SUBSET aN p) /\
        ((!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phl p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phl p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phl p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phl p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phl p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phl p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phl p) y)) (phl p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phl p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phl p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phl p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phl p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phl
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phl
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phl p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t))))))))) /\
        (group_homomorphism
               (FST(group_cohomology (galois_group(k,l) (h:A->B))
                    (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                     (unit_group(adele_ring l)) x n)
                    (adele_transport (l:B ring,l)) 2),
                integer_mod_group
                  (CARD(group_carrier (galois_group(k,l) (h:A->B))))) lam /\
              !x t nn.
                 x IN group_carrier(FST(group_cohomology
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group(adele_ring (l:B ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   l)) x n)
                                        (adele_transport (l:B ring,l)) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,l) (h:A->B)
                                            (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,l) (h:A->B) (a p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a
                                                            p))),\n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
                 ==> lam x =
                     isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))) * nn p) rem
                     &(CARD(group_carrier (galois_group(k,l) (h:A->B))))) /\
        ((!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers N) (aN p) /\ IMAGE (j o h)
                    p SUBSET (aN p) /\
                  algebraically_closed_field (cN p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers
                                                    N) (aN p))),
                                    (cN p)) (phiN p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (cN p)) ((phiN p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers N) (j o h)
                                               p (aN p))) /\
                  (uN p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,N)
                                              (j o h) (aN p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers N) (aN p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers N) (aN p)))) x n) (\f
                                        y.
                                      adic_completion_field_hom
                                      (ring_of_integers N,ring_of_integers N) f
                                      (aN p) (aN p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers
                                                  k) p)),(cN p))
                     ((phiN p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers
                                  N) (j o h) p
                                 (aN p))))
                    (group_carrier(galois_group((subfield_generated (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (cN p) /\
                                ring_pow (cN p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,N) (j o h)
                                             (aN p))) - 1) =
                                ring_1 (cN p)
                                ==> g x = ring_pow (cN p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(cN p)) ((phiN p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers N) (j o h) p (aN p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(cN p)) ((phiN p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers N) (j o h) p
                               (aN p)))) (unit_group
                             (cN p),\n x. group_zpow (unit_group (cN p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,N)
                                           (j o h) (aN p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers N) (aN p)))
                          ==> (phiN p)(adic_completion_field_hom
                                   (ring_of_integers N,ring_of_integers N) f
                                     (aN p) (aN p) y) =
                              g((phiN p) y)) (phiN p) (uN p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(cN p)) ((phiN p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers N) (j o h) p (aN p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(cN p)) ((phiN p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers N) (j o h) p (aN p))))
                           (group_carrier(galois_group((subfield_generated
                                                        (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I))
                         (unit_group (cN p),\n x. group_zpow
                          (unit_group (cN p)) x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(cN p)) ((phiN p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers N) (j o h) p (aN p))))
                               (group_carrier(galois_group((subfield_generated
                               (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                         (subgroup_generated (unit_group (cN p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(cN
                                                  p))
                    ((phiN p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers
                                 N) (j o h) p
                                (aN p))))
                   (group_carrier(galois_group((subfield_generated (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                  (unit_group (cN p),\n x. group_zpow (unit_group (cN p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (cN p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(cN p)) ((phiN p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers N) (j o h) p (aN p))))
                               (group_carrier(galois_group((subfield_generated
                               (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                         (subgroup_generated (unit_group (cN p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(cN
                                                  p))
                    ((phiN p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers
                                 N) (j o h) p
                                (aN p))))
                   (group_carrier(galois_group((subfield_generated (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                  (unit_group (cN p),\n x. group_zpow (unit_group (cN p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (cN p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(cN p)) ((phiN
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers N) (j o h) p (aN p))))
                                (group_carrier(galois_group((subfield_generated
                                 (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                         (subgroup_generated (unit_group (cN p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(cN
                                                  p))
                    ((phiN p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers
                                 N) (j o h) p
                                (aN p))))
                   (group_carrier(galois_group((subfield_generated (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                  (unit_group (cN p),\n x. group_zpow (unit_group (cN p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (cN p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(cN p)) ((phiN
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers N) (j o h) p (aN p))))
                                (group_carrier(galois_group((subfield_generated
                                 (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                         (subgroup_generated (unit_group (cN p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(cN
                                                  p))
                    ((phiN p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers
                                 N) (j o h) p
                                (aN p))))
                   (group_carrier(galois_group((subfield_generated (cN p)
                 (IMAGE ((phiN p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (cN p) /\
                       ring_pow (cN p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,N) (j o h)
                                     (aN p))) - 1) =
                       ring_1 (cN p)})),(cN p)) I)))
                  (unit_group (cN p),\n x. group_zpow (unit_group (cN p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (cN p)) x n) s
                ((phiN p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers N)
                            (j o h) p (aN p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t))))))))) /\
        (group_homomorphism
               (FST(group_cohomology (galois_group(k,N) ((j:B->D) o (h:A->B)))
                    (unit_group(adele_ring (N:D ring)),\n x. group_zpow
                     (unit_group(adele_ring N)) x n)
                    (adele_transport (N:D ring,N)) 2),
                integer_mod_group
                  (CARD(group_carrier
                        (galois_group(k,N) ((j:B->D) o (h:A->B)))))) lamN /\
              !x t nn.
                 x IN group_carrier(FST(group_cohomology
                                        (galois_group(k,N)
                                         ((j:B->D) o (h:A->B)))
                                        (unit_group(adele_ring (N:D ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   N)) x n)
                                        (adele_transport (N:D ring,N)) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,N)
                            ((j:B->D) o (h:A->B)) (aN p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (N:D ring)) (aN p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (N:D ring)) (aN
                                                             p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (N:D ring),ring_of_integers
                                   N) f (aN p) (aN p) y) 2
              (\f:D->D. f) (\y:((D->complex)->complex)#
                            ((D->bool)->(num->D->bool)#
                             (num->D->bool)->bool). SND y (aN p)) x) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,N)
                                            ((j:B->D) o (h:A->B))
                                            (aN p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (N:D ring)) (aN p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (N:D ring)) (aN p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (N:D ring),ring_of_integers N) f (aN p)
                                      (aN p) y) 2)) (uN p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,N)
                            ((j:B->D) o (h:A->B)) (aN p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (N:D ring)) (aN p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (N:D ring)) (aN
                                                             p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (N:D ring),ring_of_integers
                                   N) f (aN p) (aN p) y) 2
              (\f:D->D. f) (\y:((D->complex)->complex)#
                            ((D->bool)->(num->D->bool)#
                             (num->D->bool)->bool). SND y (aN p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,N)
                               ((j:B->D) o (h:A->B)) (aN p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (N:D ring)) (aN p))),
                                                          \n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (N:D ring)) (aN p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (N:D ring),ring_of_integers N) f (aN p)
                                      (aN p) y) 2)))
                 ==> lamN x =
                     isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,N)
                                         ((j:B->D) o (h:A->B)))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,N)
                                         ((j:B->D) o (h:A->B))
                                         (aN p)))) * nn p) rem
                     &(CARD(group_carrier
                            (galois_group(k,N) ((j:B->D) o (h:A->B))))))
        ==> !x. x IN group_carrier(FST (group_cohomology (galois_group(k,l) h)
                                        (unit_group(adele_ring l),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   l)) x n)
                                        (adele_transport (l,l)) 2))
                ==> lamN(group_compatible_cohomology_map
                         (galois_group(k,N) (j o h))
                          (unit_group(adele_ring N),\n x. group_zpow
                           (unit_group(adele_ring N)) x n)
                            (adele_transport (N,N)) 2 r
                            (adele_transport (l,N) j) x) =
                    (&(CARD {s | s IN
                             group_carrier(galois_group(k,N) (j o h)) /\
                                 r s = I}) * lam x)
                    rem &(CARD(group_carrier(galois_group(k,N) (j o h))))`,
  LABEL_TAC "LT"
   (INST_TYPE [`:E`,`:C`] LOCAL_FUNDAMENTAL_CLASS_TOWER) THEN
  LABEL_TAC "LC"
   (LOCAL_FUNDAMENTAL_CLASS_STRUCTURE) THEN
  LABEL_TAC "LU"
   (INST_TYPE [`:E`,`:D`] LOCAL_FUNDAMENTAL_CLASS_UNIQUE_CROSS) THEN
  LABEL_TAC "LE" (INST_TYPE [`:E`,`:C`] LOCAL_FUNDAMENTAL_CLASS_EXISTS) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`
THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(N:D ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,N:D ring) ((j:B->D) o (h:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k,N) ((j:B->D) o (h:A->B)),
                       galois_group(k:A ring,l:B ring) h) (r:(D->D)->B->B)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_epimorphism]; ALL_TAC] THEN
  (* finiteness and |G_N| = E |G_l| *)
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h)) /\
    FINITE(group_carrier(galois_group(k:A ring,N:D ring)
                         ((j:B->D) o (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:X ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {s | s IN group_carrier(galois_group(k,N) ((j:B->D) o (h:A->B))) /\
              (r:(D->D)->B->B) s = I} *
    CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) =
    CARD(group_carrier(galois_group(k,N) (j o h)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,N:D ring) ((j:B->D) o (h:A->B))`;
                   `galois_group(k:A ring,l:B ring) h`; `r:(D->D)->B->B`]
      CARD_GROUP_KERNEL_IMAGE) THEN
    ASM_REWRITE_TAC[group_kernel; group_image; CONJUNCT2 GALOIS_GROUP] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I
      [group_epimorphism] th)]) o check (fun th ->
       fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"));
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD(CARD(group_carrier(galois_group(k:A ring,l:B ring) h)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ODD(CARD(group_carrier(galois_group(k:A ring,N:D ring)
                             ((j:B->D) o (h:A->B)))))` THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) && is_binop `( * ):num->num->num` (lhs(concl th)))) THEN
    SIMP_TAC[ODD_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
            IMAGE (h:A->B) p SUBSET a p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
                   `phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->C`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers N) ((aN:(A->bool)->(D->bool)) p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
                  `phiN:(A->bool)->((num->D->bool)#(num->D->bool)->bool)->E`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ~((a:(A->bool)->(B->bool)) p = {ring_0 l})`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`]
                     NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the support t of x *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `a:(A->bool)->(B->bool)`; `2`]
    IDELES_LOCAL_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`
o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `t = {p | p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                       ~(p = {ring_0 k})} /\
             ~((group_compatible_cohomology_map
                (decomposition_group(k,l) (h:A->B) ((a:(A->bool)->(B->bool))
                  p))
                (unit_group (fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring))
                                           (a p))),\n x. group_zpow
                 (unit_group (fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring))
                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (a p)) x) =
               group_id(FST (group_cohomology
                             (decomposition_group(k,l) (h:A->B) (a p))
                             (unit_group (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         (l:B ring)) (a p))),\n
                              x. group_zpow (unit_group
                                            (fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                             (l:B ring))
                                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2)))}` THEN
  DISCH_TAC THEN
  (* the local fundamental classes at the a p and their powers *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?m. (group_compatible_cohomology_map
                 (decomposition_group(k,l) (h:A->B)
                  ((a:(A->bool)->(B->bool)) p))
                 (unit_group (fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring))
                                            (a p))),\n x. group_zpow
                  (unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (a p)) x) =
                group_pow (FST (group_cohomology
                                (decomposition_group(k,l) (h:A->B) (a p))
                                (unit_group (fraction_ring(adic_completion_ring
                                                           (ring_of_integers
                                                            (l:B ring)) (a
                                                              p))),
                                 \n x. group_zpow
                                 (unit_group
                                   (fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                             (l:B ring))
                                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2))
    ((u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)
      p) m`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
                   `phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->C`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
      `(a:(A->bool)->(B->bool)) p`; `(c:(A->bool)->C ring) p`;
      `(phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->C) p`;
      `(u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->
        bool)
       p`]
      LOCAL_FUNDAMENTAL_CLASS_GENERATOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC
     `(group_compatible_cohomology_map
       (decomposition_group(k,l) (h:A->B) ((a:(A->bool)->(B->bool)) p))
       (unit_group (fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring)) (a p))),\n
        x. group_zpow (unit_group
                       (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
        n) (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (a p) (a p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (a p)) x)`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `(a:(A->bool)->(B->bool)) p`; `2`]
        LOCAL_COORDINATE_MAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        last o CONJUNCTS) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
      SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `mm:(A->bool)->num`) THEN
  (* lam x by the local sum of x *)
  FIRST_ASSUM(MP_TAC o SPECL
[`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
  bool)->bool))->bool`;
`t:(A->bool)->bool`;
    `\p:A->bool. &((mm:(A->bool)->num) p):int`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=)
`lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
 bool)->bool))->bool)->int`))
(concl th))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "t" THEN SET_TAC[];
      X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_POW];
      X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SMT_TAC[]];
    DISCH_TAC] THEN
  (* lamN of the inflation by the local sum of the inflation *)
  FIRST_ASSUM(MP_TAC o SPECL
   [`group_compatible_cohomology_map (galois_group(k,N) ((j:B->D) o (h:A->B)))
      (unit_group(adele_ring (N:D ring)),\n x. group_zpow
       (unit_group(adele_ring (N:D ring))) x n)
        (adele_transport ((N:D ring),(N:D ring))) 2 (r:(D->D)->B->B)
      (adele_transport (l:B ring,N:D ring) j)
(x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
    bool)->bool))->bool)`;
    `t:(A->bool)->bool`;
    `\p:A->bool. &(CARD {s | s IN group_carrier(decomposition_group(k,N)
                               ((j:B->D) o (h:A->B))
                                 ((aN:(A->bool)->(D->bool)) p)) /\
                             (r:(D->D)->B->B) s = I}) *
                               &((mm:(A->bool)->num) p):int`] o
    check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=)
`lamN:(((num->D->D)->((D->complex)->complex)#((D->bool)->(num->D->bool)#(num->
 D->bool)->bool))->bool)->int`))
(concl th))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `N:D ring`; `h:A->B`; `j:B->D`;
                     `r:(D->D)->B->B`; `2`]
                       IDELE_COHOMOLOGY_INFLATION_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      EXPAND_TAC "t" THEN SET_TAC[];
      X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=)
                   `phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->C`))
            (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=)
                  `phiN:(A->bool)->((num->D->bool)#(num->D->bool)->bool)->E`))
            (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      (MP_TAC(SPECL
         [`k:A ring`; `l:B ring`; `N:D ring`; `h:A->B`; `j:B->D`;
          `r:(D->D)->B->B`;
          `p:A->bool`; `(a:(A->bool)->(B->bool)) p`;
          `(aN:(A->bool)->(D->bool)) p`;
          `(c:(A->bool)->C ring) p`;
          `(phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->C) p`;
    `(u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)
      p`;
          `(cN:(A->bool)->E ring) p`;
          `(phiN:(A->bool)->((num->D->bool)#(num->D->bool)->bool)->E) p`;
   `(uN:(A->bool)->((num->D->D)->((num->D->bool)#(num->D->bool)->bool))->bool)
     p`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`;
`&((mm:(A->bool)->num) p):int`]
         IDELE_INFLATION_COORDINATE_POWER)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW_POW]; SIMP_TAC[]];
      X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `N:D ring`; `h:A->B`; `j:B->D`;
                     `r:(D->D)->B->B`; `(a:(A->bool)->(B->bool)) p`;
                     `(aN:(A->bool)->(D->bool)) p`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
        IDELE_COHOMOLOGY_INFLATION_COORDINATE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
        (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN))
          THEN
      SUBGOAL_THEN
       `(group_compatible_cohomology_map
         (decomposition_group(k,l) (h:A->B) ((a:(A->bool)->(B->bool)) p))
         (unit_group (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring)) (a p))),\n
          x. group_zpow (unit_group
                         (fraction_ring(adic_completion_ring
                                        (ring_of_integers (l:B ring)) (a p))))
                                          x
          n) (\f y. adic_completion_field_hom
              (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
              (a p) (a p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (a p)) x) =
        group_id(FST (group_cohomology (decomposition_group(k,l) (h:A->B) (a
          p))
                      (unit_group (fraction_ring(adic_completion_ring
                                                 (ring_of_integers (l:B ring))
                                                 (a p))),\n x. group_zpow
                       (unit_group (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[group_homomorphism]]];
    DISCH_THEN SUBST1_TAC] THEN
  (* the arithmetic of the indices *)
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) =
`(lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
 B->bool)->bool))->bool)->int)
(x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
    bool)->bool))->bool)`))
THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  SUBGOAL_THEN
   `!p. p IN t
        ==> CARD(group_carrier(galois_group(k:A ring,N:D ring)
                               ((j:B->D) o (h:A->B)))) DIV
            CARD(group_carrier(decomposition_group(k,N) (j o h)
                   ((aN:(A->bool)->(D->bool)) p))) *
            CARD {s | s IN group_carrier(decomposition_group(k,N)
                                         (j o h) (aN p)) /\
                      (r:(D->D)->B->B) s = I} =
            CARD {s | s IN group_carrier(galois_group(k,N)
                                         (j o h)) /\ r s = I} *
            (CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) DIV
             CARD(group_carrier(decomposition_group(k,l) h
                   ((a:(A->bool)->(B->bool)) p))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM]
     THEN
    STRIP_TAC THEN MATCH_MP_TAC DIV_MULT_TOWER_INDEX THEN
    MP_TAC(ISPECL [`l:B ring`; `N:D ring`; `j:B->D`;
                   `(a:(A->bool)->(B->bool)) p`;
                   `(aN:(A->bool)->(D->bool)) p`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `N:D ring`; `h:A->B`; `j:B->D`;
                   `r:(D->D)->B->B`; `(aN:(A->bool)->(D->bool)) p`]
      DECOMPOSITION_GROUP_RESTRICTION_ONTO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
           MATCH_MP_TAC LAGRANGE_THEOREM THEN
           ASM_REWRITE_TAC[decomposition_group;
                           SUBGROUP_SUBGROUP_GENERATED] THEN
           NO_TAC;
           MATCH_MP_TAC(MESON[CARD_EQ_0; MEMBER_NOT_EMPTY]
            `!s:X->bool x. FINITE s /\ x IN s ==> ~(CARD s = 0)`) THEN
           EXISTS_TAC `group_id(decomposition_group(k:A ring,l:B ring) h
                         ((a:(A->bool)->(B->bool)) p))` THEN
           REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC FINITE_SUBSET THEN
           EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
           ASM_REWRITE_TAC[decomposition_group;
                           GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum t (\p. &(CARD(group_carrier(galois_group(k:A ring,N:D ring)
                    ((j:B->D) o (h:A->B)))) DIV
                  CARD(group_carrier(decomposition_group(k,N) (j o h)
                   ((aN:(A->bool)->(D->bool)) p)))) *
                &(CARD {s | s IN
                        group_carrier(decomposition_group(k,N)
                                      (j o h) (aN p)) /\
                            (r:(D->D)->B->B) s = I}) *
                &((mm:(A->bool)->num) p)) =
    &(CARD {s | s IN group_carrier(galois_group(k,N) (j o h)) /\ r s = I}) *
    isum t (\p. &(CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) DIV
                   CARD(group_carrier(decomposition_group(k,l) h
                     ((a:(A->bool)->(B->bool)) p)))) * &(mm p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[INT_MUL_ASSOC; INT_OF_NUM_MUL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC
                 (RAND_CONV o ONCE_DEPTH_CONV) [SYM th]) o
    check (fun th -> is_eq(concl th) &&
      is_binop `( * ):num->num->num` (lhs(concl th)) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                      "galois_group"))
        (rhs(concl th)))) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(a:int == b) (mod g) ==> (e * a == e * b) (mod (e * g))`) THEN
  REWRITE_TAC[INT_CONG_RREM; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Reciprocity: the local sum vanishes on the global classes.                *)
(* ------------------------------------------------------------------------- *)

let IDELE_UNITS_LOCAL_SUM_ZERO_PGROUP = prove
 (`!(k:A ring) (l:B ring) h (a:(A->bool)->(B->bool))
   (c:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring)
     phl u lam q e.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime q /\ ~(q = 2) /\
        CARD(group_carrier(galois_group(k,l) h)) = q EXP e /\
        ((!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phl p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phl p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phl p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phl p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phl p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phl p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phl p) y)) (phl p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phl p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phl p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phl p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phl p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phl
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phl
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phl p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phl p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phl p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t))))))))) /\
        (group_homomorphism
               (FST(group_cohomology (galois_group(k,l) (h:A->B))
                    (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                     (unit_group(adele_ring l)) x n)
                    (adele_transport (l:B ring,l)) 2),
                integer_mod_group
                  (CARD(group_carrier (galois_group(k,l) (h:A->B))))) lam /\
              !x t nn.
                 x IN group_carrier(FST(group_cohomology
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group(adele_ring (l:B ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   l)) x n)
                                        (adele_transport (l:B ring,l)) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,l) (h:A->B)
                                            (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,l) (h:A->B) (a p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a
                                                            p))),\n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
                 ==> lam x =
                     isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))) * nn p) rem
                     &(CARD(group_carrier (galois_group(k,l) (h:A->B)))))
        ==> !z. z IN group_carrier(FST(group_cohomology (galois_group(k,l) h)
                                        (unit_group l,\n x. group_zpow
                                         (unit_group l) x n)
                                        (\f:B->B y. f y) 2))
                ==> lam(group_cohomology_map (galois_group(k,l) h)
                        (unit_group(adele_ring l),\n x. group_zpow
                         (unit_group(adele_ring l)) x n)
                        (adele_transport (l,l)) 2
                         (adele_map l) z) = &0`,
  (let lel = INST_TYPE
      [`:(((num->complex->bool)#(num->complex->bool)->bool)#num)`,`:C`]
      LOCAL_FUNDAMENTAL_CLASS_EXISTS
    and y2 = INST_TYPE [`:complex`,`:C`]
      CYCLOTOMIC_CYCLIC_PRIME_POWER_LAYER_LOCAL_DEGREES in
    LABEL_TAC "C6"
     (INST_TYPE [`:complex`,`:B`] IDELE_CLASS_INVARIANT_CYCLIC) THEN
    LABEL_TAC "LSUM"
     (INST_TYPE [`:complex`,`:B`] IDELE_COHOMOLOGY_LOCAL_SUM) THEN
    LABEL_TAC "GEN"
     (INST_TYPE
       [`:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:C`]
       LOCAL_FUNDAMENTAL_CLASS_GENERATOR) THEN
    LABEL_TAC "CPl"
     (INST_TYPE
       [`:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:E`;
         `:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:C`;
           `:complex`,`:D`] IDELE_INFLATION_COORDINATE_POWER) THEN
    LABEL_TAC "CPL"
     (INST_TYPE
       [`:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:E`;
         `:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:C`;
           `:complex`,`:D`; `:complex`,`:B`] IDELE_INFLATION_COORDINATE_POWER)
             THEN
    LABEL_TAC "Y2" y2) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `z:((num->B->B)->B)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:X ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD(CARD(group_carrier(galois_group(k:A ring,l:B ring) h)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ODD_EXP] THEN MP_TAC(SPEC `q:num` PRIME_ODD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* x = j_*(z): an idelic class with trivial image in the idele classes *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `2`]
    IDELE_COHOMOLOGY_UNITS_SEQUENCE) THEN
  ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(group_cohomology_map (galois_group(k:A ring,l:B ring) h)
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring (l:B ring))) x n)
     (adele_transport ((l:B ring),(l:B ring))) 2 (adele_map l)
     (z:((num->B->B)->B)->bool)) IN
    group_carrier(FST (group_cohomology (galois_group(k:A ring,l:B ring) h)
                       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                        (unit_group(adele_ring (l:B ring))) x n)
                       (adele_transport ((l:B ring),(l:B ring))) 2))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                       "module_homomorphism" &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "adele_map"))
          (concl th))) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cohomology_map (galois_group(k:A ring,l:B ring) h)
     (quotient_module
      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
       (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
       (group_quotient_module_action
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))
        (adele_transport ((l:B ring),(l:B ring)))) 2
       (right_coset (unit_group(adele_ring (l:B ring)))
        (principal_ideles (l:B ring)))
       (group_cohomology_map (galois_group(k:A ring,l:B ring) h)
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n)
        (adele_transport ((l:B ring),(l:B ring))) 2 (adele_map l)
        (z:((num->B->B)->B)->bool)) =
    group_id(FST (group_cohomology (galois_group(k:A ring,l:B ring) h)
                  (quotient_module
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring)))
                  (group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring)))) 2))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_image"
       with Failure _ -> false))) THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE o SPEC
               `(group_cohomology_map (galois_group(k:A ring,l:B ring) h)
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring (l:B ring))) x n)
                 (adele_transport ((l:B ring),(l:B ring))) 2 (adele_map l)
                 (z:((num->B->B)->B)->bool))`) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `z:((num->B->B)->B)->bool` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `x = (group_cohomology_map (galois_group(k:A ring,l:B ring) h)
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                    (unit_group(adele_ring (l:B ring))) x n)
                   (adele_transport ((l:B ring),(l:B ring))) 2 (adele_map l)
                   (z:((num->B->B)->B)->bool))` THEN
  (* the primes a p and the support t of x *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
            IMAGE (h:A->B) p SUBSET a p /\ ~(a p = {ring_0 l})`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
`phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->complex->
 bool)#(num->complex->bool)->bool)#num)`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`]
                     NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `a:(A->bool)->(B->bool)`; `2`]
    IDELES_LOCAL_COORDINATES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`
o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `t = {p | p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                       ~(p = {ring_0 k})} /\
             ~((group_compatible_cohomology_map
                (decomposition_group(k,l) (h:A->B) ((a:(A->bool)->(B->bool))
                  p))
                (unit_group (fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring))
                                           (a p))),\n x. group_zpow
                 (unit_group (fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring))
                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (a p)) x) =
               group_id(FST (group_cohomology
                             (decomposition_group(k,l) (h:A->B) (a p))
                             (unit_group (fraction_ring(adic_completion_ring
                                                        (ring_of_integers
                                                         (l:B ring)) (a p))),\n
                              x. group_zpow (unit_group
                                            (fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                             (l:B ring))
                                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2)))}` THEN
  DISCH_TAC THEN
  (* the exponents mm p *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?m. (group_compatible_cohomology_map
                 (decomposition_group(k,l) (h:A->B)
                  ((a:(A->bool)->(B->bool)) p))
                 (unit_group (fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring))
                                            (a p))),\n x. group_zpow
                  (unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (a p)) x) =
                group_pow (FST (group_cohomology
                                (decomposition_group(k,l) (h:A->B) (a p))
                                (unit_group (fraction_ring(adic_completion_ring
                                                           (ring_of_integers
                                                            (l:B ring)) (a
                                                              p))),
                                 \n x. group_zpow
                                 (unit_group
                                   (fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                             (l:B ring))
                                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers (l:B ring)) f
                                      (a p) (a p) y) 2))
    ((u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)
      p) m`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
`phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->complex->
 bool)#(num->complex->bool)->bool)#num)`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "GEN" (MP_TAC o SPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
      `(a:(A->bool)->(B->bool)) p`;
  `(c:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring)
    p`;
`(phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->complex->
 bool)#(num->complex->bool)->bool)#num))
p`;
      `(u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->
        bool)
       p`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC
     `(group_compatible_cohomology_map
       (decomposition_group(k,l) (h:A->B) ((a:(A->bool)->(B->bool)) p))
       (unit_group (fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring)) (a p))),\n
        x. group_zpow (unit_group
                       (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
        n) (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            (a p) (a p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y (a p)) x)`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `(a:(A->bool)->(B->bool)) p`; `2`]
        LOCAL_COORDINATE_MAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        last o CONJUNCTS) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
      SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `mm:(A->bool)->num`) THEN
  (* lam x by the local sum of x *)
  FIRST_ASSUM(MP_TAC o SPECL
[`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
  bool)->bool))->bool`;
`t:(A->bool)->bool`;
    `\p:A->bool. &((mm:(A->bool)->num) p):int`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=)
`lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
 bool)->bool))->bool)->int`))
(concl th))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "t" THEN SET_TAC[];
      X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_POW];
      X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  (* the empty support *)
  ASM_CASES_TAC `t:(A->bool)->bool = {}` THENL
   [ASM_REWRITE_TAC[ISUM_CLAUSES; INT_REM_ZERO]; ALL_TAC] THEN
  (* a complex embedding of l and the layer L of Y2 *)
  MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `jl:B->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,complex_ring)
                ((jl:B->complex) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "Y2" (MP_TAC o SPECL
   [`k:A ring`; `complex_ring`; `(jl:B->complex) o (h:A->B)`; `q:num`; `e:num`;
    `t:(A->bool)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    EXPAND_TAC "t" THEN SIMP_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `s:complex->bool` (X_CHOOSE_THEN `b:num`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))] THEN
  (* the compositum M = l L and the restrictions *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `complex_ring`; `h:A->B`;
                 `jl:B->complex`;
                 `s:complex->bool`] COMPOSITUM_LAYER_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex)
                    (ring_carrier (l:B ring))))`; `h:A->B`;
                 `(jl:B->complex) o (h:A->B)`; `jl:B->complex`;
                 `I:complex->complex`]
    GALOIS_COMPOSITUM_RESTRICTIONS_ONTO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r1:(complex->complex)->B->B`
     (X_CHOOSE_THEN `r2:(complex->complex)->complex->complex`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[I_THM]) THEN
  (* orient s z = r2 s z (a looping rewrite) as r2 s z = s z *)
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let bd = snd(strip_forall(concl th)) in
    is_imp bd && is_eq(rand bd) && is_var(rator(lhs(rand bd))) &&
    is_var(rand(lhs(rand bd))))) THEN
  (* Gal(M/k) is a q-group *)
  MP_TAC(ISPECL [`q:num`;
                 `galois_group(k:A ring,
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                  ((jl:B->complex) o (h:A->B))`;
                 `galois_group(k:A ring,l:B ring) h`;
                 `galois_group(k:A ring,
                               (subfield_generated complex_ring
                                (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))
                  ((jl:B->complex) o (h:A->B))`;
                 `r1:(complex->complex)->B->B`;
                 `r2:(complex->complex)->complex->complex`; `e:num`; `b:num`]
    PRIME_POWER_GROUP_JOINT_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [group_epimorphism] o
        check (fun th -> concl th =
          `group_epimorphism(galois_group(k:A ring,
                                          (subfield_generated complex_ring
                                           (s UNION IMAGE (jl:B->complex)
                                            (ring_carrier (l:B ring)))))
                             ((jl:B->complex) o (h:A->B)),
                             galois_group(k,l) h)
                               (r1:(complex->complex)->B->B)`));
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [group_epimorphism] o
        check (fun th -> concl th =
          `group_epimorphism(galois_group(k:A ring,
                                          (subfield_generated complex_ring
                                           (s UNION IMAGE (jl:B->complex)
                                            (ring_carrier (l:B ring)))))
                             ((jl:B->complex) o (h:A->B)),
                             galois_group(k,(subfield_generated complex_ring
                                             (s UNION IMAGE ((jl:B->complex) o
                                                             (h:A->B))
                                              (ring_carrier (k:A ring)))))
                               ((jl:B->complex) o (h:A->B)))
                            (r2:(complex->complex)->complex->complex)`));
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `cq:num`)] THEN
  SUBGOAL_THEN
   `ODD(CARD(group_carrier(galois_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE (jl:B->complex)
                                          (ring_carrier (l:B ring)))))
                           ((jl:B->complex) o (h:A->B))))) /\
    ODD(CARD(group_carrier(galois_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE ((jl:B->complex) o
                                                         (h:A->B))
                                                           (ring_carrier
                                    (k:A ring))))) ((jl:B->complex) o
                                      (h:A->B)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ODD_EXP] THEN MP_TAC(SPEC `q:num` PRIME_ODD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* primes of M above the a p, and their contractions aL p to L *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?W. prime_ideal
          (ring_of_integers
           (subfield_generated complex_ring
            (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))) W /\
                IMAGE (jl:B->complex) ((a:(A->bool)->(B->bool)) p) SUBSET W`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `jl:B->complex`;
                   `(a:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `aM:(A->bool)->(complex->bool)`) THEN
  ABBREV_TAC
   `aL = \p. {y | y IN
              ring_carrier(ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                             (ring_carrier (k:A ring))))) /\
                 I y IN (aM:(A->bool)->(complex->bool)) p}` THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
          ((aM:(A->bool)->(complex->bool)) p) /\
            ~(aM p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))}) /\
            prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                           (ring_carrier (k:A ring)))))
              ((aL:(A->bool)->(complex->bool)) p) /\
            ~(aL p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))}) /\
            IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aL p /\
            IMAGE (I:complex->complex) (aL p) SUBSET aM p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `aM:(A->bool)->(complex->bool)`)) (concl th) &&
      not(can (find_term ((=) `aL:(A->bool)->(complex->bool)`))
          (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`jl:B->complex`; `l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`;
                   `(a:(A->bool)->(B->bool)) p`;
                   `(aM:(A->bool)->(complex->bool)) p`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`(subfield_generated complex_ring
                     (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                      (ring_carrier (k:A ring))))`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `I:complex->complex`;
                   `(aM:(A->bool)->(complex->bool)) p`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    EXPAND_TAC "aL" THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM; I_THM] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(y:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
          PRIME_IDEAL_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                     `ring_of_integers
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))`;
                     `(jl:B->complex) o (h:A->B)`; `y:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `p:A->bool` (ASSUME
       `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
            ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p)
              /\
                IMAGE (h:A->B) p SUBSET a p /\ ~(a p = {ring_0 l})`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      UNDISCH_TAC `IMAGE (jl:B->complex)
                   ((a:(A->bool)->(B->bool)) p) SUBSET aM p` THEN
      UNDISCH_TAC `IMAGE (h:A->B) p SUBSET (a:(A->bool)->(B->bool)) p` THEN
      UNDISCH_TAC `(y:A) IN p` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* homomorphism and finiteness facts for M and L *)
  SUBGOAL_THEN `ring_homomorphism(k:A ring,
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring)))))
                ((jl:B->complex) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring)))))
                        ((jl:B->complex) o (h:A->B))),
                       galois_group(k:A ring,l:B ring) h)
      (r1:(complex->complex)->B->B) /\
    group_homomorphism((galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring)))))
                        ((jl:B->complex) o (h:A->B))),
                       (galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE ((jl:B->complex) o
                                                      (h:A->B)) (ring_carrier
                                                                 (k:A ring)))))
                        ((jl:B->complex) o (h:A->B))))
      (r2:(complex->complex)->complex->complex) /\
    FINITE(group_carrier
           (galois_group(k:A ring,
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
            ((jl:B->complex) o (h:A->B)))) /\
      FINITE(group_carrier
             (galois_group(k:A ring,
                           (subfield_generated complex_ring
                            (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                             (ring_carrier (k:A ring)))))
              ((jl:B->complex) o (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the primes of l, M and L over each p *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
            ~(a p = {ring_0 l}) /\ IMAGE (h:A->B) p SUBSET a p /\
            prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
              ((aM:(A->bool)->(complex->bool)) p) /\
            ~(aM p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))}) /\
            IMAGE (jl:B->complex) (a p) SUBSET aM p /\
            IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aM p /\
            prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                           (ring_carrier (k:A ring)))))
              ((aL:(A->bool)->(complex->bool)) p) /\
            ~(aL p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))}) /\
            IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aL p /\
            IMAGE (I:complex->complex) (aL p) SUBSET aM p /\
            {y | y IN ring_carrier(ring_of_integers l) /\ jl y IN aM p} = a p
              /\
            {y | y IN ring_carrier(ring_of_integers
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                     (ring_carrier (k:A ring))))) /\ I y IN
             aM p} = aL p`
  (LABEL_TAC "PR") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
              IMAGE (h:A->B) p SUBSET a p /\ ~(a p = {ring_0 l})`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE (jl:B->complex)
                             (ring_carrier (l:B ring)))))
            ((aM:(A->bool)->(complex->bool)) p) /\
              IMAGE (jl:B->complex) ((a:(A->bool)->(B->bool)) p) SUBSET
                aM p`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE (jl:B->complex)
                             (ring_carrier (l:B ring)))))
            ((aM:(A->bool)->(complex->bool)) p) /\
              ~(aM p = {ring_0
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring))))}) /\
              prime_ideal (ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                             (ring_carrier (k:A ring)))))
                ((aL:(A->bool)->(complex->bool)) p) /\
              ~(aL p = {ring_0
                        (subfield_generated complex_ring
                         (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                          (ring_carrier (k:A ring))))}) /\
              IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aL p /\
              IMAGE (I:complex->complex) (aL p) SUBSET aM p`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `jl:B->complex`;
                   `(a:(A->bool)->(B->bool)) p`;
                   `(aM:(A->bool)->(complex->bool)) p`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `IMAGE (I:complex->complex)
                   ((aL:(A->bool)->(complex->bool)) p) SUBSET aM p` THEN
      UNDISCH_TAC `IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET
                   (aL:(A->bool)->(complex->bool)) p` THEN
      REWRITE_TAC[IMAGE_I] THEN SET_TAC[];
      EXPAND_TAC "aL" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* local fundamental classes for M at the aM p *)
  USE_THEN "LSUM" (MP_TAC o SPECL
   [`k:A ring`; `(subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
    `((jl:B->complex) o (h:A->B))`; `aM:(A->bool)->(complex->bool)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
  `cM:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
`phiM:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`
    (X_CHOOSE_THEN
`uM:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`
     (X_CHOOSE_THEN
`lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int`
       (LABEL_TAC "LOCM" o CONJUNCT1))))) THEN
  (* the cyclic case for L at the aL p *)
  USE_THEN "C6" (MP_TAC o SPECL
   [`k:A ring`; `(subfield_generated complex_ring
                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                   (ring_carrier (k:A ring))))`; `((jl:B->complex) o
                     (h:A->B))`;
    `aL:(A->bool)->(complex->bool)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
  `cL:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
`phiL:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`
    (X_CHOOSE_THEN
`uL:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`
     (X_CHOOSE_THEN
`iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
 (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int`
       (CONJUNCTS_THEN2 (LABEL_TAC "LOCL")
         (CONJUNCTS_THEN2 (LABEL_TAC "IVI") (LABEL_TAC "IVF"))))))) THEN
  (* the kernels of the restrictions on the decomposition groups of M *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> CARD {g | g IN group_carrier
                  (decomposition_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                   ((jl:B->complex) o (h:A->B))
                   ((aM:(A->bool)->(complex->bool)) p)) /\
                  (r1:(complex->complex)->B->B) g = I} *
            CARD(group_carrier
                 (decomposition_group(k:A ring,l:B ring) (h:A->B)
                  ((a:(A->bool)->(B->bool)) p))) =
              CARD(group_carrier
                   (decomposition_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE (jl:B->complex)
                                          (ring_carrier (l:B ring)))))
                    ((jl:B->complex) o (h:A->B))
                    ((aM:(A->bool)->(complex->bool)) p))) /\
            CARD {g | g IN group_carrier
                  (decomposition_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                   ((jl:B->complex) o (h:A->B))
                   ((aM:(A->bool)->(complex->bool)) p)) /\
                      (r2:(complex->complex)->complex->complex) g = I} *
            CARD(group_carrier
                 (decomposition_group(k:A ring,
                                      (subfield_generated complex_ring
                                       (s UNION IMAGE ((jl:B->complex) o
                                                       (h:A->B)) (ring_carrier
                                                                  (k:A
                                                                    ring)))))
                  ((jl:B->complex) o (h:A->B))
                  ((aL:(A->bool)->(complex->bool)) p))) =
              CARD(group_carrier
                   (decomposition_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE (jl:B->complex)
                                          (ring_carrier (l:B ring)))))
                    ((jl:B->complex) o (h:A->B))
                    ((aM:(A->bool)->(complex->bool)) p)))`
  (LABEL_TAC "KR") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                     `(subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))`; `h:A->B`;
                          `jl:B->complex`;
                     `r1:(complex->complex)->B->B`;
                     `(aM:(A->bool)->(complex->bool)) p`]
        DECOMPOSITION_GROUP_RESTRICTION_ONTO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
        [`k:A ring`; `(subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))`;
         `(subfield_generated complex_ring
           (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
         `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
         `r2:(complex->complex)->complex->complex`;
         `(aM:(A->bool)->(complex->bool)) p`]
        DECOMPOSITION_GROUP_RESTRICTION_ONTO)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[];
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* the local degrees at the primes of the support *)
  SUBGOAL_THEN
   `!p. p IN t
        ==> CARD(group_carrier
                 (decomposition_group(k:A ring,l:B ring) (h:A->B)
                  ((a:(A->bool)->(B->bool)) p))) divides q EXP e /\
            q EXP e divides CARD(group_carrier
                                 (decomposition_group(k:A ring,
                                                      (subfield_generated
                                                       complex_ring (s UNION
                                                                     IMAGE
                                    ((jl:B->complex) o (h:A->B))
                                      (ring_carrier (k:A ring)))))
                                      ((jl:B->complex) o (h:A->B))
                                      ((aL:(A->bool)->(complex->bool)) p))) /\
            CARD(group_carrier
                 (decomposition_group(k:A ring,
                                      (subfield_generated complex_ring
                                       (s UNION IMAGE ((jl:B->complex) o
                                                       (h:A->B)) (ring_carrier
                                                                  (k:A
                                                                    ring)))))
                  ((jl:B->complex) o (h:A->B))
                  ((aL:(A->bool)->(complex->bool)) p))) divides q EXP b /\
            ~(CARD(group_carrier
                   (decomposition_group(k:A ring,l:B ring) (h:A->B)
                    ((a:(A->bool)->(B->bool)) p))) = 0) /\
            ~(CARD(group_carrier
                   (decomposition_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE ((jl:B->complex) o
                                                         (h:A->B))
                                                           (ring_carrier
                                    (k:A ring))))) ((jl:B->complex) o (h:A->B))
                                      ((aL:(A->bool)->(complex->bool)) p))) =
                                      0)`
  (LABEL_TAC "DV") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) (p:A->bool) /\
                  ~(p = {ring_0 k})`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(p:A->bool) IN t` THEN EXPAND_TAC "t" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `~(q EXP e = 0) /\ ~(q EXP b = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[EXP_EQ_0] THEN MP_TAC(SPEC `q:num` PRIME_IMP_NZ) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(group_carrier
           (decomposition_group(k:A ring,l:B ring) (h:A->B)
            ((a:(A->bool)->(B->bool)) p))) divides q EXP e /\
      q EXP e divides CARD(group_carrier
                           (decomposition_group(k:A ring,
                                                (subfield_generated
                                                  complex_ring
                                                 (s UNION IMAGE
                                                  ((jl:B->complex) o (h:A->B))
                                                  (ring_carrier (k:A ring)))))
                            ((jl:B->complex) o (h:A->B))
                            ((aL:(A->bool)->(complex->bool)) p))) /\
      CARD(group_carrier
           (decomposition_group(k:A ring,
                                (subfield_generated complex_ring
                                 (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                  (ring_carrier (k:A ring)))))
            ((jl:B->complex) o (h:A->B)) ((aL:(A->bool)->(complex->bool)) p)))
        divides q EXP b`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) =
                     q EXP e` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC LAGRANGE_THEOREM THEN
        ASM_REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `t:(A->bool)->bool`)) (concl th) &&
          can (find_term (fun t -> is_const t && fst(dest_const t) =
                          "num_divides"))
            (concl th))) THEN
        EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `CARD(group_carrier
                          (galois_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE ((jl:B->complex) o
                                                         (h:A->B))
                                                           (ring_carrier
                                    (k:A ring))))) ((jl:B->complex) o
                                      (h:A->B)))) = q EXP b` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC LAGRANGE_THEOREM THEN
        ASM_REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `CARD(group_carrier
                        (decomposition_group(k:A ring,l:B ring) (h:A->B)
                         ((a:(A->bool)->(B->bool)) p))) divides q EXP e`;
      UNDISCH_TAC `CARD(group_carrier
                        (decomposition_group(k:A ring,
                                             (subfield_generated complex_ring
                                              (s UNION IMAGE ((jl:B->complex) o
                                                              (h:A->B))
                                               (ring_carrier (k:A ring)))))
                         ((jl:B->complex) o (h:A->B))
                         ((aL:(A->bool)->(complex->bool)) p))) divides q
                   EXP b`] THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num) <= b` ASSUME_TAC THENL
   [UNDISCH_TAC `~(t:(A->bool)->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:A->bool`) THEN
    USE_THEN "DV" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `e:num`; `b:num`] DIVIDES_EXP_LE) THEN
    ANTS_TAC THENL [MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC
      `CARD(group_carrier
            (decomposition_group(k:A ring,
                                 (subfield_generated complex_ring
                                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                   (ring_carrier (k:A ring)))))
             ((jl:B->complex) o (h:A->B))
             ((aL:(A->bool)->(complex->bool)) p)))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the idelic class y of L with the adapted coordinates *)
  ABBREV_TAC
   `mmL = \p. (mm:(A->bool)->num) p *
              CARD(group_carrier
                   (decomposition_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE ((jl:B->complex) o
                                                         (h:A->B))
                                                           (ring_carrier
                                    (k:A ring))))) ((jl:B->complex) o (h:A->B))
                                      ((aL:(A->bool)->(complex->bool)) p))) DIV
                                      CARD(group_carrier
                                      (decomposition_group(k:A ring,l:B ring)
                                      (h:A->B) ((a:(A->bool)->(B->bool)) p)))`
                                      THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))`;
                 `((jl:B->complex) o (h:A->B))`;
                 `aL:(A->bool)->(complex->bool)`; `2`]
    IDELES_LOCAL_COORDINATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:(A->bool)->bool`;
    `\p. group_pow (FST (group_cohomology
                         (decomposition_group(k:A ring,
                                              (subfield_generated complex_ring
                                               (s UNION IMAGE ((jl:B->complex)
                                                 o
                                                               (h:A->B))
                                                (ring_carrier (k:A ring)))))
                          ((jl:B->complex) o (h:A->B))
                          ((aL:(A->bool)->(complex->bool)) p))
                         (unit_group (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (subfield_generated
                                                      complex_ring (s UNION
                                                                    IMAGE
                                  ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring)))))
                                    ((aL:(A->bool)->(complex->bool)) p))),\n x.
                                    group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE
                                      ((jl:B->complex)
                                    o (h:A->B)) (ring_carrier (k:A ring)))))
                                    ((aL:(A->bool)->(complex->bool)) p)))) x n)
                                    (\f y. adic_completion_field_hom
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE
                                      ((jl:B->complex)
                                    o (h:A->B))
                                    (ring_carrier (k:A
                                      ring)))),ring_of_integers
                                    (subfield_generated complex_ring (s UNION
                                    IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring))))) f
                                    ((aL:(A->bool)->(complex->bool)) p)
                                    ((aL:(A->bool)->(complex->bool)) p) y) 2))
((uL:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
    bool)->bool))->bool)
p)
          ((mmL:(A->bool)->num) p)`] o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "t" THEN SET_TAC[];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_POW THEN
      SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) (p:A->bool) /\
                    ~(p = {ring_0 k})`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(p:A->bool) IN t` THEN EXPAND_TAC "t" THEN
        SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      USE_THEN "LOCL" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN
`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
 (num->complex->bool)#(num->complex->bool)->bool))->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "YT") (LABEL_TAC "YN"))))] THEN
  (* the two inflations to M agree: inf1 x = inf2 y *)
  SUBGOAL_THEN
   `(group_compatible_cohomology_map
     (galois_group(k:A ring,
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      ((jl:B->complex) o (h:A->B)))
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                    ring))))),\n
      x. group_zpow (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
     (r1:(complex->complex)->B->B)
     (adele_transport
      (l:B ring,(subfield_generated complex_ring
                 (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      (jl:B->complex)) x) IN
    group_carrier(FST (group_cohomology
                       (galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring)))))
                        ((jl:B->complex) o (h:A->B)))
                       (unit_group(adele_ring
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE (jl:B->complex)
                                     (ring_carrier (l:B ring))))),\n
                        x. group_zpow (unit_group(adele_ring
                                                  (subfield_generated
                                                   complex_ring (s UNION IMAGE
                                                                 (jl:B->
                                                                   complex)
                                                                 (ring_carrier
                               (l:B ring)))))) x n) (adele_transport
                                 ((subfield_generated complex_ring (s UNION
                                 IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2)) /\
    (group_compatible_cohomology_map
     (galois_group(k:A ring,
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      ((jl:B->complex) o (h:A->B)))
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                    ring))))),\n
      x. group_zpow (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
     (r2:(complex->complex)->complex->complex)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A
          ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      (I:complex->complex)) y) IN
      group_carrier(FST (group_cohomology
                         (galois_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                          ((jl:B->complex) o (h:A->B)))
                         (unit_group(adele_ring
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring))))),\n
                          x. group_zpow (unit_group(adele_ring
                                                    (subfield_generated
                                                     complex_ring (s UNION
                                                       IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))) x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                     `(subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))`; `h:A->B`;
                          `jl:B->complex`;
                     `r1:(complex->complex)->B->B`; `2`]
        IDELE_COHOMOLOGY_INFLATION_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
        [`k:A ring`; `(subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))`;
         `(subfield_generated complex_ring
           (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
         `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
         `r2:(complex->complex)->complex->complex`; `2`]
        IDELE_COHOMOLOGY_INFLATION_HOMOMORPHISM)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_compatible_cohomology_map
                 (galois_group(k:A ring,
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                  ((jl:B->complex) o (h:A->B)))
                 (unit_group(adele_ring
                             (subfield_generated complex_ring
                              (s UNION IMAGE (jl:B->complex)
                               (ring_carrier (l:B ring))))),\n x. group_zpow
                  (unit_group(adele_ring
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring)))))) x n)
                 (adele_transport
                  ((subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
                 2 (r1:(complex->complex)->B->B)
                 (adele_transport
                  (l:B ring,(subfield_generated complex_ring
                             (s UNION IMAGE (jl:B->complex)
                              (ring_carrier (l:B ring))))) (jl:B->complex)) x)
                                =
                (group_compatible_cohomology_map
                 (galois_group(k:A ring,
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                  ((jl:B->complex) o (h:A->B)))
                 (unit_group(adele_ring
                             (subfield_generated complex_ring
                              (s UNION IMAGE (jl:B->complex)
                               (ring_carrier (l:B ring))))),\n x. group_zpow
                  (unit_group(adele_ring
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring)))))) x n)
                 (adele_transport
                  ((subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
                 2 (r2:(complex->complex)->complex->complex)
                 (adele_transport
                  ((subfield_generated complex_ring
                    (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                     (ring_carrier (k:A ring)))),
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
                  (I:complex->complex)) y)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`FST (group_cohomology
                         (galois_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                          ((jl:B->complex) o (h:A->B)))
                         (unit_group(adele_ring
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring))))),\n
                          x. group_zpow (unit_group(adele_ring
                                                    (subfield_generated
                                                     complex_ring (s UNION
                                                       IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))) x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2)`;
                                 `(group_compatible_cohomology_map
                                 (galois_group(k:A ring,(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) ((jl:B->complex)
                                   o
                                 (h:A->B))) (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B
                                   ring))))),\n
                                 x. group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B ring))))))
                                   x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r1:(complex->complex)->B->B) (adele_transport
                                 (l:B ring,(subfield_generated complex_ring (s
                                 UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) (jl:B->complex))
                                 x)`; `(group_compatible_cohomology_map
                                 (galois_group(k:A ring,(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) ((jl:B->complex)
                                   o
                                 (h:A->B))) (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B
                                   ring))))),\n
                                 x. group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B ring))))))
                                   x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r2:(complex->complex)->complex->complex)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                                 (I:complex->complex)) y)`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`;
                   `((jl:B->complex) o (h:A->B))`;
                   `aM:(A->bool)->(complex->bool)`; `2`]
      IDELES_LOCAL_COORDINATES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(group_compatible_cohomology_map
       (decomposition_group(k:A ring,
                            (subfield_generated complex_ring
                             (s UNION IMAGE (jl:B->complex)
                              (ring_carrier (l:B ring)))))
        ((jl:B->complex) o (h:A->B)) ((aM:(A->bool)->(complex->bool)) p))
       (unit_group (fraction_ring(adic_completion_ring
                                  (ring_of_integers
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE (jl:B->complex)
                                     (ring_carrier (l:B ring)))))
                                  ((aM:(A->bool)->(complex->bool)) p))),\n
        x. group_zpow (unit_group
                       (fraction_ring(adic_completion_ring
                                      (ring_of_integers
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                                      ((aM:(A->bool)->(complex->bool)) p)))) x
        n) (\f y. adic_completion_field_hom
            (ring_of_integers
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
             ring_of_integers
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))) f
            ((aM:(A->bool)->(complex->bool)) p)
            ((aM:(A->bool)->(complex->bool)) p) y) 2
              (\f:complex->complex. f)
(\y:((complex->complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
    complex->bool)->bool).
SND y ((aM:(A->bool)->(complex->bool)) p)) (group_compatible_cohomology_map
(galois_group(k:A ring,(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) ((jl:B->complex) o (h:A->B)))
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2 (r1:(complex->complex)->B->B)
(adele_transport (l:B ring,(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (jl:B->complex)) x)) =
      (group_compatible_cohomology_map
       (decomposition_group(k:A ring,
                            (subfield_generated complex_ring
                             (s UNION IMAGE (jl:B->complex)
                              (ring_carrier (l:B ring)))))
        ((jl:B->complex) o (h:A->B)) ((aM:(A->bool)->(complex->bool)) p))
       (unit_group (fraction_ring(adic_completion_ring
                                  (ring_of_integers
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE (jl:B->complex)
                                     (ring_carrier (l:B ring)))))
                                  ((aM:(A->bool)->(complex->bool)) p))),\n
        x. group_zpow (unit_group
                       (fraction_ring(adic_completion_ring
                                      (ring_of_integers
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                                      ((aM:(A->bool)->(complex->bool)) p)))) x
        n) (\f y. adic_completion_field_hom
            (ring_of_integers
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
             ring_of_integers
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))) f
            ((aM:(A->bool)->(complex->bool)) p)
            ((aM:(A->bool)->(complex->bool)) p) y) 2
              (\f:complex->complex. f)
(\y:((complex->complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
    complex->bool)->bool).
SND y ((aM:(A->bool)->(complex->bool)) p)) (group_compatible_cohomology_map
(galois_group(k:A ring,(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) ((jl:B->complex) o (h:A->B)))
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2
(r2:(complex->complex)->complex->complex) (adele_transport ((subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (I:complex->complex)) y))`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(p:A->bool) IN t` THENL
       [(* the support: both are powers of the local class uM p *)
        FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=)
`phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->complex->
 bool)#(num->complex->bool)->bool)#num)`))
              (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        USE_THEN "LOCM" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        USE_THEN "LOCL" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        USE_THEN "CPl" (MP_TAC o SPECL
         [`k:A ring`; `l:B ring`;
          `(subfield_generated complex_ring
            (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
          `h:A->B`; `jl:B->complex`;
          `r1:(complex->complex)->B->B`;
          `p:A->bool`; `(a:(A->bool)->(B->bool)) p`;
          `(aM:(A->bool)->(complex->bool)) p`;
  `(c:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring)
    p`;
`(phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->complex->
 bool)#(num->complex->bool)->bool)#num))
p`;
    `(u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool)
      p`;
 `(cM:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring)
   p`;
`(phiM:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num))
p`;
`(uM:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool)
p`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`;
`&((mm:(A->bool)->num) p):int`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW_POW]; DISCH_THEN
                        SUBST1_TAC] THEN
        USE_THEN "CPL" (MP_TAC o REWRITE_RULE[I_O_ID] o SPECL
         [`k:A ring`; `(subfield_generated complex_ring
                        (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                         (ring_carrier (k:A ring))))`;
          `(subfield_generated complex_ring
            (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
          `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
          `r2:(complex->complex)->complex->complex`;
          `p:A->bool`; `(aL:(A->bool)->(complex->bool)) p`;
          `(aM:(A->bool)->(complex->bool)) p`;
 `(cL:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring)
   p`;
`(phiL:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num))
p`;
`(uL:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool)
p`;
 `(cM:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring)
   p`;
`(phiM:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num))
p`;
`(uM:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool)
p`;
`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
 (num->complex->bool)#(num->complex->bool)->bool))->bool`;
          `&((mmL:(A->bool)->num) p):int`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[GROUP_ZPOW_POW];
          DISCH_THEN SUBST1_TAC] THEN
        AP_TERM_TAC THEN
        EXPAND_TAC "mmL" THEN REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
        MATCH_MP_TAC DIV_MULT_LAYER_EXPONENT THEN
        EXISTS_TAC `CARD(group_carrier
                         (decomposition_group(k:A ring,
                                              (subfield_generated complex_ring
                                               (s UNION IMAGE (jl:B->complex)
                                                (ring_carrier (l:B ring)))))
                          ((jl:B->complex) o (h:A->B))
                          ((aM:(A->bool)->(complex->bool)) p)))` THEN
        USE_THEN "KR" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "DV" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `q EXP e` THEN
        ASM_REWRITE_TAC[];
        (* outside the support: both are trivial *)
        SUBGOAL_THEN
         `(group_compatible_cohomology_map
           (decomposition_group(k:A ring,l:B ring) (h:A->B)
            ((a:(A->bool)->(B->bool)) p))
           (unit_group (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring))
                                      ((a:(A->bool)->(B->bool)) p))),\n
            x. group_zpow (unit_group
                           (fraction_ring(adic_completion_ring
                                          (ring_of_integers (l:B ring))
                                          ((a:(A->bool)->(B->bool)) p)))) x n)
           (\f y. adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
            ((a:(A->bool)->(B->bool)) p) ((a:(A->bool)->(B->bool)) p) y) 2
              (\f:B->B. f)
 (\y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   SND y ((a:(A->bool)->(B->bool)) p)) x) =
          group_id(FST (group_cohomology
                        (decomposition_group(k:A ring,l:B ring) (h:A->B)
                         ((a:(A->bool)->(B->bool)) p))
                        (unit_group (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   ((a:(A->bool)->(B->bool))
                                                    p))),\n x. group_zpow
                         (unit_group (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring))
                                                    ((a:(A->bool)->(B->bool))
                                                     p)))) x n)
                        (\f y. adic_completion_field_hom
                         (ring_of_integers (l:B ring),ring_of_integers
                          (l:B ring)) f ((a:(A->bool)->(B->bool)) p)
                         ((a:(A->bool)->(B->bool)) p) y) 2)) /\
          (group_compatible_cohomology_map
           (decomposition_group(k:A ring,
                                (subfield_generated complex_ring
                                 (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                  (ring_carrier (k:A ring)))))
            ((jl:B->complex) o (h:A->B)) ((aL:(A->bool)->(complex->bool)) p))
           (unit_group (fraction_ring(adic_completion_ring
                                      (ring_of_integers
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE ((jl:B->complex) o
                                                        (h:A->B)) (ring_carrier
                                  (k:A ring)))))
                                    ((aL:(A->bool)->(complex->bool)) p))),\n x.
                                    group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE
                                      ((jl:B->complex)
                                    o (h:A->B)) (ring_carrier (k:A ring)))))
                                    ((aL:(A->bool)->(complex->bool)) p)))) x n)
                                    (\f y. adic_completion_field_hom
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE
                                      ((jl:B->complex)
                                    o (h:A->B))
                                    (ring_carrier (k:A
                                      ring)))),ring_of_integers
                                    (subfield_generated complex_ring (s UNION
                                    IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring))))) f
                                    ((aL:(A->bool)->(complex->bool)) p)
                                    ((aL:(A->bool)->(complex->bool)) p) y) 2
              (\f:complex->complex. f)
(\y:((complex->complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
    complex->bool)->bool).
SND y ((aL:(A->bool)->(complex->bool)) p)) y) =
          group_id(FST (group_cohomology
                        (decomposition_group(k:A ring,
                                             (subfield_generated complex_ring
                                              (s UNION IMAGE ((jl:B->complex) o
                                                              (h:A->B))
                                               (ring_carrier (k:A ring)))))
                         ((jl:B->complex) o (h:A->B))
                         ((aL:(A->bool)->(complex->bool)) p))
                        (unit_group (fraction_ring(adic_completion_ring
                                                   (ring_of_integers
                                                    (subfield_generated
                                                     complex_ring (s UNION
                                                       IMAGE
                                  ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring)))))
                                    ((aL:(A->bool)->(complex->bool)) p))),\n x.
                                    group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE
                                      ((jl:B->complex)
                                    o (h:A->B)) (ring_carrier (k:A ring)))))
                                    ((aL:(A->bool)->(complex->bool)) p)))) x n)
                                    (\f y. adic_completion_field_hom
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE
                                      ((jl:B->complex)
                                    o (h:A->B))
                                    (ring_carrier (k:A
                                      ring)))),ring_of_integers
                                    (subfield_generated complex_ring (s UNION
                                    IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring))))) f
                                    ((aL:(A->bool)->(complex->bool)) p)
                                    ((aL:(A->bool)->(complex->bool)) p) y) 2))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `~((p:A->bool) IN t)` THEN EXPAND_TAC "t" THEN
            ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
            USE_THEN "YN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
          ALL_TAC] THEN
        MATCH_MP_TAC(MESON[] `!a b c:X. a = c /\ b = c ==> a = b`) THEN
        EXISTS_TAC
         `group_id(FST (group_cohomology
                        (decomposition_group(k:A ring,
                                             (subfield_generated complex_ring
                                              (s UNION IMAGE (jl:B->complex)
                                               (ring_carrier (l:B ring)))))
                         ((jl:B->complex) o (h:A->B))
                         ((aM:(A->bool)->(complex->bool)) p))
                        (unit_group (fraction_ring(adic_completion_ring
                                                   (ring_of_integers
                                                    (subfield_generated
                                                     complex_ring (s UNION
                                                       IMAGE
                                  (jl:B->complex) (ring_carrier (l:B ring)))))
                                    ((aM:(A->bool)->(complex->bool)) p))),\n x.
                                    group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring)))))
                                    ((aM:(A->bool)->(complex->bool)) p)))) x n)
                                    (\f y. adic_completion_field_hom
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B
                                      ring)))),ring_of_integers
                                    (subfield_generated complex_ring (s UNION
                                    IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring))))) f
                                    ((aM:(A->bool)->(complex->bool)) p)
                                    ((aM:(A->bool)->(complex->bool)) p) y) 2))`
                                    THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                         `(subfield_generated complex_ring
                           (s UNION IMAGE (jl:B->complex)
                            (ring_carrier (l:B ring))))`; `h:A->B`;
                         `jl:B->complex`;
                         `r1:(complex->complex)->B->B`;
                         `(a:(A->bool)->(B->bool)) p`;
                         `(aM:(A->bool)->(complex->bool)) p`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
            IDELE_COHOMOLOGY_INFLATION_COORDINATE) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
            (MP_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[group_homomorphism];
          MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
            [`k:A ring`; `(subfield_generated complex_ring
                           (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                            (ring_carrier (k:A ring))))`;
             `(subfield_generated complex_ring
               (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
             `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
             `r2:(complex->complex)->complex->complex`;
             `(aL:(A->bool)->(complex->bool)) p`;
             `(aM:(A->bool)->(complex->bool)) p`;
`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
 (num->complex->bool)#(num->complex->bool)->bool))->bool`]
            IDELE_COHOMOLOGY_INFLATION_COORDINATE)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[];
                          ALL_TAC] THEN
          DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
            (MP_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[group_homomorphism]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`;
                   `((jl:B->complex) o (h:A->B))`;
                   `(aM:(A->bool)->(complex->bool)) p`; `2`]
      LOCAL_COORDINATE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      last o CONJUNCTS) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(group_compatible_cohomology_map
       (decomposition_group(k:A ring,
                            (subfield_generated complex_ring
                             (s UNION IMAGE (jl:B->complex)
                              (ring_carrier (l:B ring)))))
        ((jl:B->complex) o (h:A->B)) ((aM:(A->bool)->(complex->bool)) p))
       (unit_group (fraction_ring(adic_completion_ring
                                  (ring_of_integers
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE (jl:B->complex)
                                     (ring_carrier (l:B ring)))))
                                  ((aM:(A->bool)->(complex->bool)) p))),\n
        x. group_zpow (unit_group
                       (fraction_ring(adic_completion_ring
                                      (ring_of_integers
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                                      ((aM:(A->bool)->(complex->bool)) p)))) x
        n) (\f y. adic_completion_field_hom
            (ring_of_integers
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
             ring_of_integers
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))) f
            ((aM:(A->bool)->(complex->bool)) p)
            ((aM:(A->bool)->(complex->bool)) p) y) 2
              (\f:complex->complex. f)
(\y:((complex->complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
    complex->bool)->bool).
SND y ((aM:(A->bool)->(complex->bool)) p)) (group_compatible_cohomology_map
(galois_group(k:A ring,(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) ((jl:B->complex) o (h:A->B)))
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2
(r2:(complex->complex)->complex->complex) (adele_transport ((subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (I:complex->complex)) y)) IN
      group_carrier(FST (group_cohomology
                         (decomposition_group(k:A ring,
                                              (subfield_generated complex_ring
                                               (s UNION IMAGE (jl:B->complex)
                                                (ring_carrier (l:B ring)))))
                          ((jl:B->complex) o (h:A->B))
                          ((aM:(A->bool)->(complex->bool)) p))
                         (unit_group (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (subfield_generated
                                                      complex_ring (s UNION
                                                                    IMAGE
                                  (jl:B->complex) (ring_carrier (l:B ring)))))
                                    ((aM:(A->bool)->(complex->bool)) p))),\n x.
                                    group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring)))))
                                    ((aM:(A->bool)->(complex->bool)) p)))) x n)
                                    (\f y. adic_completion_field_hom
                                    (ring_of_integers (subfield_generated
                                    complex_ring (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B
                                      ring)))),ring_of_integers
                                    (subfield_generated complex_ring (s UNION
                                    IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring))))) f
                                    ((aM:(A->bool)->(complex->bool)) p)
                                    ((aM:(A->bool)->(complex->bool)) p) y) 2))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th; GROUP_DIV_REFL]);
    ALL_TAC] THEN
  (* the idele class of y is trivial *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
                 `h:A->B`; `jl:B->complex`;
                 `r1:(complex->complex)->B->B`]
                   IDELE_CLASS_COHOMOLOGY_2_INFLATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
`bc1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
  bool)->
 bool)->(((complex->complex)->complex)#((complex->bool)->(num->complex->
     bool)#(num->complex->bool)->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
    [`k:A ring`; `(subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))`;
     `(subfield_generated complex_ring
       (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
     `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
     `r2:(complex->complex)->complex->complex`]
       IDELE_CLASS_COHOMOLOGY_2_INFLATION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
`bc2:(((complex->complex)->complex)#((complex->bool)->(num->complex->
 bool)#(num->complex->bool)->bool)->bool)->(((complex->complex)->
     complex)#((complex->bool)->(num->complex->bool)#(num->complex->bool)->
         bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_cohomology_map
    (galois_group(k:A ring,
                  (subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
     ((jl:B->complex) o (h:A->B)))
    (quotient_module
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                    ring))))),\n
      x. group_zpow (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))
    (group_quotient_module_action
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                    ring))))),\n
      x. group_zpow (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))) 2
    (right_coset (unit_group(adele_ring
                             (subfield_generated complex_ring
                              (s UNION IMAGE (jl:B->complex)
                               (ring_carrier (l:B ring))))))
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))
    (group_compatible_cohomology_map
     (galois_group(k:A ring,
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      ((jl:B->complex) o (h:A->B)))
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                    ring))))),\n
      x. group_zpow (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
     (r2:(complex->complex)->complex->complex)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A
          ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      (I:complex->complex)) y) =
    group_id(FST (group_cohomology
                  (galois_group(k:A ring,
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))
                   ((jl:B->complex) o (h:A->B)))
                  (quotient_module
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))),\n x. group_zpow
                    (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
                   (principal_ideles
                    (subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))))
                  (group_quotient_module_action
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))),\n x. group_zpow
                    (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
                   (principal_ideles
                    (subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                       ring)))))
                   (adele_transport
                    ((subfield_generated complex_ring
                      (s UNION IMAGE (jl:B->complex)
                       (ring_carrier (l:B ring)))),
                     (subfield_generated complex_ring
                      (s UNION IMAGE (jl:B->complex)
                       (ring_carrier (l:B ring))))))) 2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(group_compatible_cohomology_map
                  (galois_group(k:A ring,
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))
                   ((jl:B->complex) o (h:A->B)))
                  (unit_group(adele_ring
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring))))),\n x. group_zpow
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) x n)
                  (adele_transport
                   ((subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                       ring)))),
                    (subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring)))))) 2
                  (r1:(complex->complex)->B->B)
                  (adele_transport
                   (l:B ring,(subfield_generated complex_ring
                              (s UNION IMAGE (jl:B->complex)
                               (ring_carrier (l:B ring))))) (jl:B->complex))
                  x) = (group_compatible_cohomology_map
                        (galois_group(k:A ring,
                                      (subfield_generated complex_ring
                                       (s UNION IMAGE (jl:B->complex)
                                        (ring_carrier (l:B ring)))))
                         ((jl:B->complex) o (h:A->B)))
                        (unit_group(adele_ring
                                    (subfield_generated complex_ring
                                     (s UNION IMAGE (jl:B->complex)
                                      (ring_carrier (l:B ring))))),\n
                         x. group_zpow (unit_group(adele_ring
                                                   (subfield_generated
                                                    complex_ring (s UNION IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))) x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r2:(complex->complex)->complex->complex)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                                 (I:complex->complex)) y)` THEN
                                 DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `h:A->B`; `jl:B->complex`;
                   `r1:(complex->complex)->B->B`;
`bc1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
  bool)->
 bool)->(((complex->complex)->complex)#((complex->bool)->(num->complex->
     bool)#(num->complex->bool)->bool)->bool)`;
`2`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
      IDELE_COHOMOLOGY_INFLATION_PROJECTION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "module_monomorphism" &&
        can (find_term ((=)
`bc1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
  bool)->
 bool)->(((complex->complex)->complex)#((complex->bool)->(num->complex->
     bool)#(num->complex->bool)->bool)->bool)`))
(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_compatible_cohomology_map"))
            (concl th))) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cohomology_map
    (galois_group(k:A ring,
                  (subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))) ((jl:B->complex) o (h:A->B)))
    (quotient_module
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                   (ring_carrier (k:A ring))))),\n x. group_zpow
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring)))))) x n)
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A
         ring))))))
    (group_quotient_module_action
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                   (ring_carrier (k:A ring))))),\n x. group_zpow
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring)))))) x n)
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A
          ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE ((jl:B->complex) o (h:A->B))
         (ring_carrier (k:A ring))))))) 2
    (right_coset (unit_group(adele_ring
                             (subfield_generated complex_ring
                              (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                               (ring_carrier (k:A ring))))))
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
        (ring_carrier (k:A ring)))))) y IN
    group_carrier(FST (group_cohomology
                       (galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE ((jl:B->complex) o
                                                      (h:A->B)) (ring_carrier
                                                                 (k:A ring)))))
                        ((jl:B->complex) o (h:A->B)))
                       (quotient_module
                        (unit_group(adele_ring
                                    (subfield_generated complex_ring
                                     (s UNION IMAGE ((jl:B->complex) o
                                       (h:A->B))
                                      (ring_carrier (k:A ring))))),\n
                         x. group_zpow (unit_group(adele_ring
                                                   (subfield_generated
                                                    complex_ring (s UNION IMAGE
                               ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))) x n)
                                 (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))),\n x.
                                 group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))) x n)
                                 (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring)))))
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))))) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                      (ring_carrier (k:A ring))))`;
                   `((jl:B->complex) o (h:A->B))`; `2`]
      IDELE_COHOMOLOGY_UNITS_SEQUENCE) THEN
    ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "module_homomorphism" &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "right_coset"))
          (concl th) &&
        can (find_term ((=)
                        `(subfield_generated complex_ring
                          (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                           (ring_carrier (k:A ring))))`)) (concl th))) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cohomology_map
    (galois_group(k:A ring,
                  (subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))) ((jl:B->complex) o (h:A->B)))
    (quotient_module
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                   (ring_carrier (k:A ring))))),\n x. group_zpow
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring)))))) x n)
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A
         ring))))))
    (group_quotient_module_action
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                   (ring_carrier (k:A ring))))),\n x. group_zpow
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring)))))) x n)
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A
          ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE ((jl:B->complex) o (h:A->B))
         (ring_carrier (k:A ring))))))) 2
    (right_coset (unit_group(adele_ring
                             (subfield_generated complex_ring
                              (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                               (ring_carrier (k:A ring))))))
     (principal_ideles
      (subfield_generated complex_ring
       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
        (ring_carrier (k:A ring)))))) y =
    group_id(FST (group_cohomology
                  (galois_group(k:A ring,
                                (subfield_generated complex_ring
                                 (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                  (ring_carrier (k:A ring)))))
                   ((jl:B->complex) o (h:A->B)))
                  (quotient_module
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring))))),\n x. group_zpow
                    (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                  (ring_carrier (k:A ring)))))) x n)
                   (principal_ideles
                    (subfield_generated complex_ring
                     (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                      (ring_carrier (k:A ring))))))
                  (group_quotient_module_action
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring))))),\n x. group_zpow
                    (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                  (ring_carrier (k:A ring)))))) x n)
                   (principal_ideles
                    (subfield_generated complex_ring
                     (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                      (ring_carrier (k:A ring)))))
                   (adele_transport
                    ((subfield_generated complex_ring
                      (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                       (ring_carrier (k:A ring)))),
                     (subfield_generated complex_ring
                      (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                       (ring_carrier (k:A ring))))))) 2))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
      [`k:A ring`; `(subfield_generated complex_ring
                     (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                      (ring_carrier (k:A ring))))`;
       `(subfield_generated complex_ring
         (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
       `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
       `r2:(complex->complex)->complex->complex`;
`bc2:(((complex->complex)->complex)#((complex->bool)->(num->complex->
 bool)#(num->complex->bool)->bool)->bool)->(((complex->complex)->
     complex)#((complex->bool)->(num->complex->bool)#(num->complex->bool)->
         bool)->bool)`;
`2`;
`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
 (num->complex->bool)#(num->complex->bool)->bool))->bool`]
      IDELE_COHOMOLOGY_INFLATION_PROJECTION)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM] THEN
      ASM_SIMP_TAC[MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "module_monomorphism" &&
      can (find_term ((=)
`bc2:(((complex->complex)->complex)#((complex->bool)->(num->complex->
 bool)#(num->complex->bool)->bool)->bool)->(((complex->complex)->
     complex)#((complex->bool)->(num->complex->bool)#(num->complex->bool)->
         bool)->bool)`))
(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_compatible_cohomology_map"))
          (concl th))) THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (LABEL_TAC "HOM2" o
       MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
      MATCH_MP_TAC) THEN
    REWRITE_TAC[GROUP_ID] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "HOM2" (MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
                     [group_homomorphism]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* the sum formula for y on the cyclic layer L *)
  SUBGOAL_THEN
`(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
     (group_id(FST (group_cohomology
                    (galois_group(k:A ring,
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring)))))
                     ((jl:B->complex) o (h:A->B)))
                    (quotient_module
                     (unit_group(adele_ring
                                 (subfield_generated complex_ring
                                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                   (ring_carrier (k:A ring))))),\n x.
                                     group_zpow
                      (unit_group(adele_ring
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring)))))) x n)
                     (principal_ideles
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))))
                    (group_quotient_module_action
                     (unit_group(adele_ring
                                 (subfield_generated complex_ring
                                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                   (ring_carrier (k:A ring))))),\n x.
                                     group_zpow
                      (unit_group(adele_ring
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring)))))) x n)
                     (principal_ideles
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring)))))
                     (adele_transport
                      ((subfield_generated complex_ring
                        (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                         (ring_carrier (k:A ring)))),
                       (subfield_generated complex_ring
                        (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                         (ring_carrier (k:A ring))))))) 2))) = &0`
  ASSUME_TAC THENL
   [USE_THEN "IVI" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[INTEGER_MOD_GROUP];
    ALL_TAC] THEN
  USE_THEN "IVF" (MP_TAC o SPECL
[`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
  (num->complex->bool)#(num->complex->bool)->bool))->bool`;
`t:(A->bool)->bool`;
    `\p:A->bool. &((mmL:(A->bool)->num) p):int`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      EXPAND_TAC "t" THEN SET_TAC[];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_POW];
      FIRST [USE_THEN "YN" ACCEPT_TAC; ASM_REWRITE_TAC[]]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM)] THEN
  (* the arithmetic of the indices *)
  SUBGOAL_THEN
   `isum t (\p. &(q EXP b DIV
                  CARD(group_carrier
                       (decomposition_group(k:A ring,
                                            (subfield_generated complex_ring
                                             (s UNION IMAGE ((jl:B->complex) o
                                                             (h:A->B))
                                              (ring_carrier (k:A ring)))))
                        ((jl:B->complex) o (h:A->B))
                        ((aL:(A->bool)->(complex->bool)) p)))) *
                &((mmL:(A->bool)->num) p)) =
    &(q EXP (b - e)) *
    isum t (\p. &(q EXP e DIV
                  CARD(group_carrier
                       (decomposition_group(k:A ring,l:B ring) (h:A->B)
                        ((a:(A->bool)->(B->bool)) p)))) *
            &((mm:(A->bool)->num) p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    EXPAND_TAC "mmL" THEN REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
    USE_THEN "DV" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC DIV_MULT_LAYER_INDEX THEN ASM_REWRITE_TAC[] THEN CONJ_TAC
      THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(e:num) <= b` THEN ARITH_TAC;
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `q EXP e` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `&0:int` &&
    can (find_term ((=) `mmL:(A->bool)->num`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `q EXP b = q EXP (b - e) * q EXP e` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `(e:num) <= b` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_REM_EQ_0; GSYM INT_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(&(q EXP (b - e)):int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; EXP_EQ_0] THEN
    MP_TAC(SPEC `q:num` PRIME_IMP_NZ) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_SIMP_TAC[INT_DIVIDES_LMUL2_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The invariant map.                                                        *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_INVARIANT_PGROUP = prove
 (`!k:A ring l:B ring h (a:(A->bool)->(B->bool)) q e.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime q /\ ~(q = 2) /\
        CARD(group_carrier (galois_group(k,l) (h:A->B))) = q EXP e /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\ IMAGE h p SUBSET a
               p)
        ==> ?(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi
          u iv.
              (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t)))))))) /\
              group_isomorphism
               (FST(group_cohomology (galois_group(k,l) (h:A->B))
                    (quotient_module
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring)))
                    (group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring))
                     (adele_transport (l:B ring,l))) 2),
                integer_mod_group
                  (CARD(group_carrier (galois_group(k,l) (h:A->B))))) iv /\
              !x t nn.
                 x IN group_carrier(FST(group_cohomology
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group(adele_ring (l:B ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   l)) x n)
                                        (adele_transport (l:B ring,l)) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,l) (h:A->B)
                                            (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,l) (h:A->B) (a p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a
                                                            p))),\n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
                 ==> iv(group_cohomology_map (galois_group(k,l) (h:A->B))
                        (quotient_module
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring)))
                        (group_quotient_module_action
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring))
                         (adele_transport (l:B ring,l))) 2
                        (right_coset (unit_group(adele_ring (l:B ring)))
                         (principal_ideles l)) x) =
                     isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))) * nn p) rem
                     &(CARD(group_carrier (galois_group(k,l) (h:A->B))))`,
  (let y1 = INST_TYPE [`:complex`,`:C`] CYCLOTOMIC_CYCLIC_PRIME_POWER_LAYER
    and y2 = INST_TYPE [`:complex`,`:C`]
      CYCLOTOMIC_CYCLIC_PRIME_POWER_LAYER_LOCAL_DEGREES in
    LABEL_TAC "C6"
     (INST_TYPE [`:complex`,`:B`] IDELE_CLASS_INVARIANT_CYCLIC) THEN
    LABEL_TAC "LSUM"
     (INST_TYPE [`:complex`,`:B`] IDELE_COHOMOLOGY_LOCAL_SUM) THEN
    LABEL_TAC "LSUMB" IDELE_COHOMOLOGY_LOCAL_SUM THEN
    LABEL_TAC "R2C" (INST_TYPE [`:complex`,`:B`]
      IDELE_UNITS_LOCAL_SUM_ZERO_PGROUP) THEN
    LABEL_TAC "S2l"
     (INST_TYPE
       [`:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:E`;
         `:((num->B->bool)#(num->B->bool)->bool)#num`,`:C`; `:complex`,`:D`]
           IDELE_INFLATION_LOCAL_SUM) THEN
    LABEL_TAC "S2L"
     (INST_TYPE
       [`:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:E`;
         `:((num->complex->bool)#(num->complex->bool)->bool)#num`,`:C`;
           `:complex`,`:D`; `:complex`,`:B`] IDELE_INFLATION_LOCAL_SUM) THEN
    LABEL_TAC "Y1" y1) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:X ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD(CARD(group_carrier(galois_group(k:A ring,l:B ring) h)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ODD_EXP] THEN MP_TAC(SPEC `q:num` PRIME_ODD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* local classes and the local sum at l *)
  USE_THEN "LSUMB" (MP_TAC o SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
             `c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
`phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->B->bool)#(num->
 B->bool)->bool)#num)`
    (X_CHOOSE_THEN
     `u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`
     (X_CHOOSE_THEN
`lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
 bool)->bool))->bool)->int`
       (CONJUNCTS_THEN2 (LABEL_TAC "LOCl")
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SUMl"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num) ring`;
`phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->B->bool)#(num->
 B->bool)->bool)#num)`;
    `u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`]
      THEN
  GEN_REWRITE_TAC I [RIGHT_EXISTS_AND_THM] THEN
  CONJ_TAC THENL [USE_THEN "LOCl" ACCEPT_TAC; ALL_TAC] THEN
  (* a complex embedding of l and the cyclic layer L of degree q^e (Y1) *)
  MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `jl:B->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,complex_ring)
                ((jl:B->complex) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "Y1" (MP_TAC o SPECL
   [`k:A ring`; `complex_ring`; `(jl:B->complex) o (h:A->B)`; `q:num`;
    `e:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING];
    DISCH_THEN(X_CHOOSE_THEN `s:complex->bool`
               (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  (* the compositum M = l L and the restrictions *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `complex_ring`; `h:A->B`;
                 `jl:B->complex`;
                 `s:complex->bool`] COMPOSITUM_LAYER_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex)
                    (ring_carrier (l:B ring))))`; `h:A->B`;
                 `(jl:B->complex) o (h:A->B)`; `jl:B->complex`;
                 `I:complex->complex`]
    GALOIS_COMPOSITUM_RESTRICTIONS_ONTO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r1:(complex->complex)->B->B`
     (X_CHOOSE_THEN `r2:(complex->complex)->complex->complex`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[I_THM]) THEN
  (* orient s z = r2 s z (a looping rewrite) as r2 s z = s z *)
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let bd = snd(strip_forall(concl th)) in
    is_imp bd && is_eq(rand bd) && is_var(rator(lhs(rand bd))) &&
    is_var(rand(lhs(rand bd))))) THEN
  (* Gal(M/k) is a q-group *)
  MP_TAC(ISPECL [`q:num`;
                 `galois_group(k:A ring,
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                  ((jl:B->complex) o (h:A->B))`;
                 `galois_group(k:A ring,l:B ring) h`;
                 `galois_group(k:A ring,
                               (subfield_generated complex_ring
                                (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))
                  ((jl:B->complex) o (h:A->B))`;
                 `r1:(complex->complex)->B->B`;
                 `r2:(complex->complex)->complex->complex`; `e:num`; `e:num`]
    PRIME_POWER_GROUP_JOINT_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [group_epimorphism] o
        check (fun th -> concl th =
          `group_epimorphism(galois_group(k:A ring,
                                          (subfield_generated complex_ring
                                           (s UNION IMAGE (jl:B->complex)
                                            (ring_carrier (l:B ring)))))
                             ((jl:B->complex) o (h:A->B)),
                             galois_group(k,l) h)
                               (r1:(complex->complex)->B->B)`));
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [group_epimorphism] o
        check (fun th -> concl th =
          `group_epimorphism(galois_group(k:A ring,
                                          (subfield_generated complex_ring
                                           (s UNION IMAGE (jl:B->complex)
                                            (ring_carrier (l:B ring)))))
                             ((jl:B->complex) o (h:A->B)),
                             galois_group(k,(subfield_generated complex_ring
                                             (s UNION IMAGE ((jl:B->complex) o
                                                             (h:A->B))
                                              (ring_carrier (k:A ring)))))
                               ((jl:B->complex) o (h:A->B)))
                            (r2:(complex->complex)->complex->complex)`));
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `cq:num`)] THEN
  SUBGOAL_THEN
   `ODD(CARD(group_carrier(galois_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE (jl:B->complex)
                                          (ring_carrier (l:B ring)))))
                           ((jl:B->complex) o (h:A->B))))) /\
    ODD(CARD(group_carrier(galois_group(k:A ring,
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE ((jl:B->complex) o
                                                         (h:A->B))
                                                           (ring_carrier
                                    (k:A ring))))) ((jl:B->complex) o
                                      (h:A->B)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ODD_EXP] THEN MP_TAC(SPEC `q:num` PRIME_ODD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the primes a p are nonzero *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
            IMAGE (h:A->B) p SUBSET a p /\ ~(a p = {ring_0 l})`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
              IMAGE (h:A->B) p SUBSET a p`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`]
                     NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* primes of M above the a p, and their contractions aL p to L *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?W. prime_ideal
          (ring_of_integers
           (subfield_generated complex_ring
            (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))) W /\
                IMAGE (jl:B->complex) ((a:(A->bool)->(B->bool)) p) SUBSET W`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `jl:B->complex`;
                   `(a:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `aM:(A->bool)->(complex->bool)` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  ABBREV_TAC
   `aL = \p. {y | y IN
              ring_carrier(ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                             (ring_carrier (k:A ring))))) /\
                 I y IN (aM:(A->bool)->(complex->bool)) p}` THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
          ((aM:(A->bool)->(complex->bool)) p) /\
            ~(aM p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))}) /\
            prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                           (ring_carrier (k:A ring)))))
              ((aL:(A->bool)->(complex->bool)) p) /\
            ~(aL p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))}) /\
            IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aL p /\
            IMAGE (I:complex->complex) (aL p) SUBSET aM p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `aM:(A->bool)->(complex->bool)`)) (concl th) &&
      not(can (find_term ((=) `aL:(A->bool)->(complex->bool)`))
          (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`jl:B->complex`; `l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`;
                   `(a:(A->bool)->(B->bool)) p`;
                   `(aM:(A->bool)->(complex->bool)) p`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`(subfield_generated complex_ring
                     (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                      (ring_carrier (k:A ring))))`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `I:complex->complex`;
                   `(aM:(A->bool)->(complex->bool)) p`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    EXPAND_TAC "aL" THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM; I_THM] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(y:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
          PRIME_IDEAL_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                     `ring_of_integers
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))`;
                     `(jl:B->complex) o (h:A->B)`; `y:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `p:A->bool` (ASSUME
       `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
            ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p)
              /\
                IMAGE (h:A->B) p SUBSET a p /\ ~(a p = {ring_0 l})`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      UNDISCH_TAC `IMAGE (jl:B->complex)
                   ((a:(A->bool)->(B->bool)) p) SUBSET aM p` THEN
      UNDISCH_TAC `IMAGE (h:A->B) p SUBSET (a:(A->bool)->(B->bool)) p` THEN
      UNDISCH_TAC `(y:A) IN p` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* homomorphism and finiteness facts for M and L *)
  SUBGOAL_THEN `ring_homomorphism(k:A ring,
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring)))))
                ((jl:B->complex) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring)))))
                        ((jl:B->complex) o (h:A->B))),
                       galois_group(k:A ring,l:B ring) h)
      (r1:(complex->complex)->B->B) /\
    group_homomorphism((galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring)))))
                        ((jl:B->complex) o (h:A->B))),
                       (galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE ((jl:B->complex) o
                                                      (h:A->B)) (ring_carrier
                                                                 (k:A ring)))))
                        ((jl:B->complex) o (h:A->B))))
      (r2:(complex->complex)->complex->complex) /\
    FINITE(group_carrier
           (galois_group(k:A ring,
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
            ((jl:B->complex) o (h:A->B)))) /\
      FINITE(group_carrier
             (galois_group(k:A ring,
                           (subfield_generated complex_ring
                            (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                             (ring_carrier (k:A ring)))))
              ((jl:B->complex) o (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:X ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the primes of l, M and L over each p *)
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
            ~(a p = {ring_0 l}) /\ IMAGE (h:A->B) p SUBSET a p /\
            prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
              ((aM:(A->bool)->(complex->bool)) p) /\
            ~(aM p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))}) /\
            IMAGE (jl:B->complex) (a p) SUBSET aM p /\
            IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aM p /\
            prime_ideal (ring_of_integers
                         (subfield_generated complex_ring
                          (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                           (ring_carrier (k:A ring)))))
              ((aL:(A->bool)->(complex->bool)) p) /\
            ~(aL p = {ring_0
                      (subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))}) /\
            IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aL p /\
            IMAGE (I:complex->complex) (aL p) SUBSET aM p /\
            {y | y IN ring_carrier(ring_of_integers l) /\ jl y IN aM p} = a p
              /\
            {y | y IN ring_carrier(ring_of_integers
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                     (ring_carrier (k:A ring))))) /\ I y IN
             aM p} = aL p`
  (LABEL_TAC "PR") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
              IMAGE (h:A->B) p SUBSET a p /\ ~(a p = {ring_0 l})`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE (jl:B->complex)
                             (ring_carrier (l:B ring)))))
            ((aM:(A->bool)->(complex->bool)) p) /\
              IMAGE (jl:B->complex) ((a:(A->bool)->(B->bool)) p) SUBSET
                aM p`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE (jl:B->complex)
                             (ring_carrier (l:B ring)))))
            ((aM:(A->bool)->(complex->bool)) p) /\
              ~(aM p = {ring_0
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring))))}) /\
              prime_ideal (ring_of_integers
                           (subfield_generated complex_ring
                            (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                             (ring_carrier (k:A ring)))))
                ((aL:(A->bool)->(complex->bool)) p) /\
              ~(aL p = {ring_0
                        (subfield_generated complex_ring
                         (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                          (ring_carrier (k:A ring))))}) /\
              IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET aL p /\
              IMAGE (I:complex->complex) (aL p) SUBSET aM p`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `jl:B->complex`;
                   `(a:(A->bool)->(B->bool)) p`;
                   `(aM:(A->bool)->(complex->bool)) p`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `IMAGE (I:complex->complex)
                   ((aL:(A->bool)->(complex->bool)) p) SUBSET aM p` THEN
      UNDISCH_TAC `IMAGE ((jl:B->complex) o (h:A->B)) p SUBSET
                   (aL:(A->bool)->(complex->bool)) p` THEN
      REWRITE_TAC[IMAGE_I] THEN SET_TAC[];
      EXPAND_TAC "aL" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* local fundamental classes and the local sum for M at the aM p *)
  USE_THEN "LSUM" (MP_TAC o SPECL
   [`k:A ring`; `(subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
    `((jl:B->complex) o (h:A->B))`; `aM:(A->bool)->(complex->bool)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
  `cM:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
`phiM:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`
    (X_CHOOSE_THEN
`uM:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`
     (X_CHOOSE_THEN
`lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int`
       (CONJUNCTS_THEN2 (LABEL_TAC "LOCM")
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SUMM"))))))) THEN
  (* the cyclic case for L at the aL p *)
  USE_THEN "C6" (MP_TAC o SPECL
   [`k:A ring`; `(subfield_generated complex_ring
                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                   (ring_carrier (k:A ring))))`; `((jl:B->complex) o
                     (h:A->B))`;
    `aL:(A->bool)->(complex->bool)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
  `cL:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
`phiL:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`
    (X_CHOOSE_THEN
`uL:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`
     (X_CHOOSE_THEN
`iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
 (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int`
       (CONJUNCTS_THEN2 (LABEL_TAC "LOCL")
         (CONJUNCTS_THEN2 (LABEL_TAC "IVI") (LABEL_TAC "IVF"))))))) THEN
  (* the idele class of y is trivial *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
                 `h:A->B`; `jl:B->complex`;
                 `r1:(complex->complex)->B->B`]
                   IDELE_CLASS_COHOMOLOGY_2_INFLATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
`bc1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
  bool)->
 bool)->(((complex->complex)->complex)#((complex->bool)->(num->complex->
     bool)#(num->complex->bool)->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
    [`k:A ring`; `(subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))`;
     `(subfield_generated complex_ring
       (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
     `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
     `r2:(complex->complex)->complex->complex`]
       IDELE_CLASS_COHOMOLOGY_2_INFLATION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
`bc2:(((complex->complex)->complex)#((complex->bool)->(num->complex->
 bool)#(num->complex->bool)->bool)->bool)->(((complex->complex)->
     complex)#((complex->bool)->(num->complex->bool)#(num->complex->bool)->
         bool)->bool)`
    STRIP_ASSUME_TAC) THEN
(* H^2(Gal(M/k), C_M) is cyclic; H^2(G, C_l) and H^2(Gal(L/k), C_L)
   have q^e elements *)
  MP_TAC(ISPECL [`k:A ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
                 `((jl:B->complex) o (h:A->B))`]
         IDELE_CLASS_COHOMOLOGY_2_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
         IDELE_CLASS_COHOMOLOGY_2_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))`;
                 `((jl:B->complex) o (h:A->B))`]
         IDELE_CLASS_COHOMOLOGY_2_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the two inflations to M have the same image: tr with infL o tr = infF *)
  MP_TAC(ISPECL
   [`FST (group_cohomology (galois_group(k:A ring,l:B ring) h)
          (quotient_module
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring (l:B ring))) x n)
           (principal_ideles (l:B ring)))
          (group_quotient_module_action
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring (l:B ring))) x n)
           (principal_ideles (l:B ring))
           (adele_transport ((l:B ring),(l:B ring)))) 2)`;
    `FST (group_cohomology
          (galois_group(k:A ring,
                        (subfield_generated complex_ring
                         (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                          (ring_carrier (k:A ring)))))
           ((jl:B->complex) o (h:A->B)))
          (quotient_module
           (unit_group(adele_ring
                       (subfield_generated complex_ring
                        (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                         (ring_carrier (k:A ring))))),\n x. group_zpow
            (unit_group(adele_ring
                        (subfield_generated complex_ring
                         (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                          (ring_carrier (k:A ring)))))) x n)
           (principal_ideles
            (subfield_generated complex_ring
             (s UNION IMAGE ((jl:B->complex) o (h:A->B))
              (ring_carrier (k:A ring))))))
          (group_quotient_module_action
           (unit_group(adele_ring
                       (subfield_generated complex_ring
                        (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                         (ring_carrier (k:A ring))))),\n x. group_zpow
            (unit_group(adele_ring
                        (subfield_generated complex_ring
                         (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                          (ring_carrier (k:A ring)))))) x n)
           (principal_ideles
            (subfield_generated complex_ring
             (s UNION IMAGE ((jl:B->complex) o (h:A->B))
              (ring_carrier (k:A ring)))))
           (adele_transport
            ((subfield_generated complex_ring
              (s UNION IMAGE ((jl:B->complex) o (h:A->B))
               (ring_carrier (k:A ring)))),
             (subfield_generated complex_ring
              (s UNION IMAGE ((jl:B->complex) o (h:A->B))
               (ring_carrier (k:A ring))))))) 2)`;
    `FST (group_cohomology
          (galois_group(k:A ring,
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))
           ((jl:B->complex) o (h:A->B)))
          (quotient_module
           (unit_group(adele_ring
                       (subfield_generated complex_ring
                        (s UNION IMAGE (jl:B->complex)
                         (ring_carrier (l:B ring))))),\n x. group_zpow
            (unit_group(adele_ring
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))) x n)
           (principal_ideles
            (subfield_generated complex_ring
             (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))
          (group_quotient_module_action
           (unit_group(adele_ring
                       (subfield_generated complex_ring
                        (s UNION IMAGE (jl:B->complex)
                         (ring_carrier (l:B ring))))),\n x. group_zpow
            (unit_group(adele_ring
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))) x n)
           (principal_ideles
            (subfield_generated complex_ring
             (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
           (adele_transport
            ((subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))))
                2)`;
    `group_compatible_cohomology_map
     (galois_group(k:A ring,
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      ((jl:B->complex) o (h:A->B)))
     (quotient_module
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),
       \n x. group_zpow
       (unit_group(adele_ring
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
       x n) (principal_ideles
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))
     (group_quotient_module_action
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),
       \n x. group_zpow
       (unit_group(adele_ring
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
       x n) (principal_ideles
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      (adele_transport
       ((subfield_generated complex_ring
         (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
        (subfield_generated complex_ring
         (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))) 2
      (r1:(complex->complex)->B->B)
(bc1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
  bool)->
    bool)->(((complex->complex)->complex)#((complex->bool)->(num->complex->
        bool)#(num->complex->bool)->bool)->bool))`;
    `group_compatible_cohomology_map
     (galois_group(k:A ring,
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      ((jl:B->complex) o (h:A->B)))
     (quotient_module
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),
       \n x. group_zpow
       (unit_group(adele_ring
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
       x n) (principal_ideles
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))
     (group_quotient_module_action
      (unit_group(adele_ring
                  (subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),
       \n x. group_zpow
       (unit_group(adele_ring
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
       x n) (principal_ideles
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      (adele_transport
       ((subfield_generated complex_ring
         (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
        (subfield_generated complex_ring
         (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))))) 2
      (r2:(complex->complex)->complex->complex)
(bc2:(((complex->complex)->complex)#((complex->bool)->(num->complex->
    bool)#(num->complex->bool)->bool)->bool)->(((complex->complex)->
        complex)#((complex->bool)->(num->complex->bool)#(num->complex->bool)->
            bool)->bool))`]
    CYCLIC_GROUP_MONOMORPHISMS_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ISPEC `integer_ring`
                 MODULE_MONOMORPHISM_IMP_GROUP_MONOMORPHISM;
                 DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
`tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
 bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->complex)->
     complex)#((complex->bool)->(num->complex->bool)#(num->complex->bool)->
         bool)->bool))->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "TR") ASSUME_TAC))) THEN
  EXISTS_TAC
`(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
o
(tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
    bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
        complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
            complex->bool)->bool)->bool))->bool))`
THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `FST (group_cohomology
                     (galois_group(k:A ring,
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                     (ring_carrier (k:A ring)))))
                      ((jl:B->complex) o (h:A->B)))
                     (quotient_module
                      (unit_group(adele_ring
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring))))),\n
                       x. group_zpow (unit_group(adele_ring
                                                 (subfield_generated
                                                  complex_ring (s UNION IMAGE
                               ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))) x n)
                                 (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))),\n x.
                                 group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))) x n)
                                 (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring)))))
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))))) 2)`
                                 THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "IVI" (ACCEPT_TAC o
      REWRITE_RULE[ASSUME
                   `CARD(group_carrier
                         (galois_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE ((jl:B->complex) o
                                                        (h:A->B)) (ring_carrier
                                    (k:A ring))))) ((jl:B->complex) o
                                      (h:A->B)))) = q EXP e`]);
    ALL_TAC] THEN
  (* the sum formula: iv(tr(pi_l x)) = lam x *)
  REWRITE_TAC[o_THM] THEN
  MAP_EVERY X_GEN_TAC
[`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
  bool)->bool))->bool`;
`t:(A->bool)->bool`; `nn:(A->bool)->int`] THEN
  STRIP_TAC THEN
  USE_THEN "SUMl" (MP_TAC o SPECL
[`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
  bool)->bool))->bool`;
`t:(A->bool)->bool`; `nn:(A->bool)->int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE
     [ASSUME `CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) = q
              EXP e`])] THEN
  (* pi_l x, its transfer and a lift y of the transfer *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `2`]
         IDELE_COHOMOLOGY_UNITS_SEQUENCE) THEN
  ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(group_cohomology_map (galois_group(k:A ring,l:B ring) h)
                 (quotient_module
                  (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)
                  (principal_ideles (l:B ring)))
                 (group_quotient_module_action
                  (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)
                  (principal_ideles (l:B ring))
                  (adele_transport ((l:B ring),(l:B ring)))) 2
                 (right_coset (unit_group(adele_ring (l:B ring)))
                  (principal_ideles (l:B ring))) x) IN
                group_carrier(FST (group_cohomology
                                   (galois_group(k:A ring,l:B ring) h)
                                   (quotient_module
                                    (unit_group(adele_ring (l:B ring)),\n
                                     x. group_zpow (unit_group(adele_ring
                                                               (l:B ring))) x
                                                                 n)
                                    (principal_ideles (l:B ring)))
                                   (group_quotient_module_action
                                    (unit_group(adele_ring (l:B ring)),\n
                                     x. group_zpow (unit_group(adele_ring
                                                               (l:B ring))) x
                                                                 n)
                                    (principal_ideles (l:B ring))
                                    (adele_transport
                                     ((l:B ring),(l:B ring)))) 2))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "module_homomorphism" &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "right_coset"))
          (concl th))) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
`(tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
 B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
     complex)->complex)#((complex->bool)->(num->complex->bool)#(num->complex->
         bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x) IN
group_carrier(FST (group_cohomology (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring))))) ((jl:B->complex) o (h:A->B))) (quotient_module
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) x n)
(principal_ideles (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))))
(group_quotient_module_action (unit_group(adele_ring (subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring))))),\n x. group_zpow (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) x n) (principal_ideles (subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring))))) (adele_transport ((subfield_generated complex_ring
(s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))))) 2))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MONOMORPHISM_IMP_HOMOMORPHISM o
                check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "group_monomorphism" &&
      can (find_term ((=)
`(tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
 B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
     complex)->complex)#((complex->bool)->(num->complex->bool)#(num->complex->
         bool)->bool)->bool))->bool))`))
(concl th))) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                    (ring_carrier (k:A ring))))`;
                 `((jl:B->complex) o (h:A->B))`;
`(tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
 B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
     complex)->complex)#((complex->bool)->(num->complex->bool)#(num->complex->
         bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x)`]
    IDELE_CLASS_COHOMOLOGY_2_LIFT_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
 (num->complex->bool)#(num->complex->bool)->bool))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "PY"))) THEN
  (* the projections of the two inflations to M agree *)
  SUBGOAL_THEN `(group_cohomology_map
                 (galois_group(k:A ring,
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                  ((jl:B->complex) o (h:A->B)))
                 (quotient_module
                  (unit_group(adele_ring
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring))))),\n x. group_zpow
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) x n)
                  (principal_ideles
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
                 (group_quotient_module_action
                  (unit_group(adele_ring
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring))))),\n x. group_zpow
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) x n)
                  (principal_ideles
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
                  (adele_transport
                   ((subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                       ring)))),
                    (subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))))) 2
                 (right_coset (unit_group(adele_ring
                                          (subfield_generated complex_ring
                                           (s UNION IMAGE (jl:B->complex)
                                            (ring_carrier (l:B ring))))))
                  (principal_ideles
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))))
                 (group_compatible_cohomology_map
                  (galois_group(k:A ring,
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))
                   ((jl:B->complex) o (h:A->B)))
                  (unit_group(adele_ring
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring))))),\n x. group_zpow
                   (unit_group(adele_ring
                               (subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) x n)
                  (adele_transport
                   ((subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                       ring)))),
                    (subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring)))))) 2
                  (r1:(complex->complex)->B->B)
                  (adele_transport
                   (l:B ring,(subfield_generated complex_ring
                              (s UNION IMAGE (jl:B->complex)
                               (ring_carrier (l:B ring))))) (jl:B->complex))
                  x)) = (group_cohomology_map
                         (galois_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                          ((jl:B->complex) o (h:A->B)))
                         (quotient_module
                          (unit_group(adele_ring
                                      (subfield_generated complex_ring
                                       (s UNION IMAGE (jl:B->complex)
                                        (ring_carrier (l:B ring))))),\n
                           x. group_zpow (unit_group(adele_ring
                                                     (subfield_generated
                                                      complex_ring (s UNION
                                                                    IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))) x
                                 n) (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))),\n x. group_zpow
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) x n)
                                 (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) (adele_transport
                                 ((subfield_generated complex_ring (s UNION
                                 IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))))) 2 (right_coset
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))))
                                   (principal_ideles
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B ring))))))
                                 (group_compatible_cohomology_map
                                 (galois_group(k:A ring,(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) ((jl:B->complex)
                                   o
                                 (h:A->B))) (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B
                                   ring))))),\n
                                 x. group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B ring))))))
                                   x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r2:(complex->complex)->complex->complex)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                                 (I:complex->complex)) y))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                   `(subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring))))`; `h:A->B`; `jl:B->complex`;
                   `r1:(complex->complex)->B->B`;
`bc1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
  bool)->
 bool)->(((complex->complex)->complex)#((complex->bool)->(num->complex->
     bool)#(num->complex->bool)->bool)->bool)`;
`2`;
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`]
      IDELE_COHOMOLOGY_INFLATION_PROJECTION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
      [`k:A ring`; `(subfield_generated complex_ring
                     (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                      (ring_carrier (k:A ring))))`;
       `(subfield_generated complex_ring
         (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
       `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
       `r2:(complex->complex)->complex->complex`;
`bc2:(((complex->complex)->complex)#((complex->bool)->(num->complex->
 bool)#(num->complex->bool)->bool)->bool)->(((complex->complex)->
     complex)#((complex->bool)->(num->complex->bool)#(num->complex->bool)->
         bool)->bool)`;
`2`;
`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
 (num->complex->bool)#(num->complex->bool)->bool))->bool`]
      IDELE_COHOMOLOGY_INFLATION_PROJECTION)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM] THEN
      ASM_SIMP_TAC[MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "PY" SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "TR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* both inflations lie in H^2(Gal(M/k), I_M) *)
  SUBGOAL_THEN
   `(group_compatible_cohomology_map
     (galois_group(k:A ring,
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      ((jl:B->complex) o (h:A->B)))
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                    ring))))),\n
      x. group_zpow (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
     (r1:(complex->complex)->B->B)
     (adele_transport
      (l:B ring,(subfield_generated complex_ring
                 (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      (jl:B->complex)) x) IN
    group_carrier(FST (group_cohomology
                       (galois_group(k:A ring,
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring)))))
                        ((jl:B->complex) o (h:A->B)))
                       (unit_group(adele_ring
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE (jl:B->complex)
                                     (ring_carrier (l:B ring))))),\n
                        x. group_zpow (unit_group(adele_ring
                                                  (subfield_generated
                                                   complex_ring (s UNION IMAGE
                                                                 (jl:B->
                                                                   complex)
                                                                 (ring_carrier
                               (l:B ring)))))) x n) (adele_transport
                                 ((subfield_generated complex_ring (s UNION
                                 IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2)) /\
    (group_compatible_cohomology_map
     (galois_group(k:A ring,
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      ((jl:B->complex) o (h:A->B)))
     (unit_group(adele_ring
                 (subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                    ring))))),\n
      x. group_zpow (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring)))))) x n)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
     (r2:(complex->complex)->complex->complex)
     (adele_transport
      ((subfield_generated complex_ring
        (s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A
          ring)))),
       (subfield_generated complex_ring
        (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
      (I:complex->complex)) y) IN
      group_carrier(FST (group_cohomology
                         (galois_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                          ((jl:B->complex) o (h:A->B)))
                         (unit_group(adele_ring
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring))))),\n
                          x. group_zpow (unit_group(adele_ring
                                                    (subfield_generated
                                                     complex_ring (s UNION
                                                       IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))) x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                     `(subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))`; `h:A->B`;
                          `jl:B->complex`;
                     `r1:(complex->complex)->B->B`; `2`]
        IDELE_COHOMOLOGY_INFLATION_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
        [`k:A ring`; `(subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))`;
         `(subfield_generated complex_ring
           (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
         `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
         `r2:(complex->complex)->complex->complex`; `2`]
        IDELE_COHOMOLOGY_INFLATION_HOMOMORPHISM)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* their quotient comes from H^2(Gal(M/k), M^x) *)
  MP_TAC(ISPECL [`k:A ring`;
                 `(subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
                 `((jl:B->complex) o (h:A->B))`; `2`]
         IDELE_COHOMOLOGY_UNITS_SEQUENCE) THEN
  ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?zM. zM IN group_carrier(FST(group_cohomology
                                 (galois_group(k:A ring,
                                               (subfield_generated complex_ring
                                                (s UNION IMAGE (jl:B->complex)
                                                 (ring_carrier (l:B ring)))))
                                  ((jl:B->complex) o (h:A->B)))
                (unit_group (subfield_generated complex_ring
                             (s UNION IMAGE (jl:B->complex)
                              (ring_carrier (l:B ring)))),\n x. group_zpow
                 (unit_group (subfield_generated complex_ring
                              (s UNION IMAGE (jl:B->complex)
                               (ring_carrier (l:B ring))))) x n)
                (\f:complex->complex y. f y) 2)) /\
         group_cohomology_map
           (galois_group(k:A ring,
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
            ((jl:B->complex) o (h:A->B)))
           (unit_group(adele_ring
                       (subfield_generated complex_ring
                        (s UNION IMAGE (jl:B->complex)
                         (ring_carrier (l:B ring))))),\n x. group_zpow
            (unit_group(adele_ring
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))) x n)
           (adele_transport
            ((subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
             (subfield_generated complex_ring
              (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
           (adele_map (subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring))))) zM =
         group_div (FST (group_cohomology
                         (galois_group(k:A ring,
                                       (subfield_generated complex_ring
                                        (s UNION IMAGE (jl:B->complex)
                                         (ring_carrier (l:B ring)))))
                          ((jl:B->complex) o (h:A->B)))
                         (unit_group(adele_ring
                                     (subfield_generated complex_ring
                                      (s UNION IMAGE (jl:B->complex)
                                       (ring_carrier (l:B ring))))),\n
                          x. group_zpow (unit_group(adele_ring
                                                    (subfield_generated
                                                     complex_ring (s UNION
                                                       IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))) x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2))
                                 (group_compatible_cohomology_map
                                 (galois_group(k:A ring,(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) ((jl:B->complex)
                                   o
                                 (h:A->B))) (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B
                                   ring))))),\n
                                 x. group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B ring))))))
                                   x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r1:(complex->complex)->B->B) (adele_transport
                                 (l:B ring,(subfield_generated complex_ring (s
                                 UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) (jl:B->complex))
                                 x) (group_compatible_cohomology_map
                                 (galois_group(k:A ring,(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) ((jl:B->complex)
                                   o
                                 (h:A->B))) (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B
                                   ring))))),\n
                                 x. group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 (jl:B->complex) (ring_carrier (l:B ring))))))
                                   x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r2:(complex->complex)->complex->complex)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                                 (I:complex->complex)) y)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_image"
       with Failure _ -> false) &&
      can (find_term ((=)
                      `(subfield_generated complex_ring
                        (s UNION IMAGE (jl:B->complex)
                         (ring_carrier (l:B ring))))`)) (concl th))) THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE o SPEC
     `group_div (FST (group_cohomology
                      (galois_group(k:A ring,
                                    (subfield_generated complex_ring
                                     (s UNION IMAGE (jl:B->complex)
                                      (ring_carrier (l:B ring)))))
                       ((jl:B->complex) o (h:A->B)))
                      (unit_group(adele_ring
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring))))),\n
                       x. group_zpow (unit_group(adele_ring
                                                 (subfield_generated
                                                  complex_ring (s UNION IMAGE
                                                                (jl:B->complex)
                                                                (ring_carrier
                                                                 (l:B
                                                                   ring))))))
                       x n) (adele_transport
                             ((subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring)))),
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring)))))) 2))
      (group_compatible_cohomology_map
       (galois_group(k:A ring,
                     (subfield_generated complex_ring
                      (s UNION IMAGE (jl:B->complex)
                       (ring_carrier (l:B ring)))))
        ((jl:B->complex) o (h:A->B)))
       (unit_group(adele_ring
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))),
        \n x. group_zpow
        (unit_group(adele_ring
                    (subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring)))))) x n)
       (adele_transport
        ((subfield_generated complex_ring
          (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
         (subfield_generated complex_ring
          (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
       (r1:(complex->complex)->B->B)
       (adele_transport
        (l:B ring,(subfield_generated complex_ring
                   (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
        (jl:B->complex)) x)
      (group_compatible_cohomology_map
       (galois_group(k:A ring,
                     (subfield_generated complex_ring
                      (s UNION IMAGE (jl:B->complex)
                       (ring_carrier (l:B ring)))))
        ((jl:B->complex) o (h:A->B)))
       (unit_group(adele_ring
                   (subfield_generated complex_ring
                    (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B
                      ring))))),
        \n x. group_zpow
        (unit_group(adele_ring
                    (subfield_generated complex_ring
                     (s UNION IMAGE (jl:B->complex)
                      (ring_carrier (l:B ring)))))) x n)
       (adele_transport
        ((subfield_generated complex_ring
          (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))),
         (subfield_generated complex_ring
          (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) 2
       (r2:(complex->complex)->complex->complex)
       (adele_transport
        ((subfield_generated complex_ring
          (s UNION IMAGE ((jl:B->complex) o (h:A->B))
           (ring_carrier (k:A ring)))),
         (subfield_generated complex_ring
          (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
        (I:complex->complex)) y)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o
                    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
          check (fun th ->
            fst(dest_const(fst(strip_comb(concl th)))) =
              "module_homomorphism" &&
            can (find_term (fun t -> is_const t && fst(dest_const t) =
                            "right_coset"))
              (concl th) &&
            can (find_term ((=)
                            `(subfield_generated complex_ring
                              (s UNION IMAGE (jl:B->complex)
                               (ring_carrier (l:B ring))))`)) (concl th))) THEN
        DISCH_THEN(fun th ->
                   ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                                GROUP_DIV_REFL;
          MATCH_MP (REWRITE_RULE[IMP_CONJ]
                    GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER) th])];
      SMT_TAC[]];
    ALL_TAC] THEN
  (* reciprocity for M/k: the local sum of the quotient is 0 *)
  USE_THEN "R2C" (MP_TAC o SPECL
   [`k:A ring`; `(subfield_generated complex_ring
                  (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
    `((jl:B->complex) o (h:A->B))`; `aM:(A->bool)->(complex->bool)`;
 `cM:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`;
`phiM:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`;
`uM:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`;
`lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int`;
`q:num`; `cq:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
           REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_SIMP_TAC[] THEN NO_TAC;
           X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
           USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `zM:((num->complex->complex)->complex)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
`(lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int)
(group_compatible_cohomology_map (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
((jl:B->complex) o (h:A->B))) (unit_group(adele_ring (subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),\n x.
group_zpow (unit_group(adele_ring (subfield_generated complex_ring (s UNION
IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2 (r1:(complex->complex)->B->B)
(adele_transport (l:B ring,(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (jl:B->complex)) x) = lamM
(group_compatible_cohomology_map (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
((jl:B->complex) o (h:A->B))) (unit_group(adele_ring (subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),\n x.
group_zpow (unit_group(adele_ring (subfield_generated complex_ring (s UNION
IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2
(r2:(complex->complex)->complex->complex) (adele_transport ((subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (I:complex->complex)) y)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism" &&
      can (find_term ((=)
`lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int`))
        (concl th))) THEN
    DISCH_THEN(fun th ->
      let hd = MATCH_MP GROUP_HOMOMORPHISM_DIV th
      and hc = MATCH_MP
        (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER) th in
      MP_TAC(SPEC `(group_compatible_cohomology_map
                    (galois_group(k:A ring,
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring)))))
                     ((jl:B->complex) o (h:A->B)))
                    (unit_group(adele_ring
                                (subfield_generated complex_ring
                                 (s UNION IMAGE (jl:B->complex)
                                  (ring_carrier (l:B ring))))),\n x. group_zpow
                     (unit_group(adele_ring
                                 (subfield_generated complex_ring
                                  (s UNION IMAGE (jl:B->complex)
                                   (ring_carrier (l:B ring)))))) x n)
                    (adele_transport
                     ((subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring)))),
                      (subfield_generated complex_ring
                       (s UNION IMAGE (jl:B->complex)
                        (ring_carrier (l:B ring)))))) 2
                    (r1:(complex->complex)->B->B)
                    (adele_transport
                     (l:B ring,(subfield_generated complex_ring
                                (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))) (jl:B->complex))
                    x)` hc) THEN MP_TAC(SPEC
                                        `(group_compatible_cohomology_map
                                          (galois_group(k:A ring,
                                                        (subfield_generated
                                                         complex_ring (s UNION
                                                                       IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))
                                 ((jl:B->complex) o (h:A->B)))
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring))))),\n x. group_zpow
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) x n)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r2:(complex->complex)->complex->complex)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                                 (I:complex->complex)) y)` hc) THEN
      MP_TAC(SPECL [`(group_compatible_cohomology_map
                      (galois_group(k:A ring,
                                    (subfield_generated complex_ring
                                     (s UNION IMAGE (jl:B->complex)
                                      (ring_carrier (l:B ring)))))
                       ((jl:B->complex) o (h:A->B)))
                      (unit_group(adele_ring
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE (jl:B->complex)
                                    (ring_carrier (l:B ring))))),\n
                       x. group_zpow (unit_group(adele_ring
                                                 (subfield_generated
                                                  complex_ring (s UNION IMAGE
                                                                (jl:B->complex)
                                                                (ring_carrier
                                                                 (l:B
                                                                   ring))))))
                       x n) (adele_transport
                             ((subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring)))),
                              (subfield_generated complex_ring
                               (s UNION IMAGE (jl:B->complex)
                                (ring_carrier (l:B ring)))))) 2
                      (r1:(complex->complex)->B->B)
                      (adele_transport
                       (l:B ring,(subfield_generated complex_ring
                                  (s UNION IMAGE (jl:B->complex)
                                   (ring_carrier (l:B ring)))))
                                     (jl:B->complex))
                      x)`; `(group_compatible_cohomology_map
                             (galois_group(k:A ring,
                                           (subfield_generated complex_ring
                                            (s UNION IMAGE (jl:B->complex)
                                             (ring_carrier (l:B ring)))))
                              ((jl:B->complex) o (h:A->B)))
                             (unit_group(adele_ring
                                         (subfield_generated complex_ring
                                          (s UNION IMAGE (jl:B->complex)
                                           (ring_carrier (l:B ring))))),\n
                              x. group_zpow (unit_group(adele_ring
                                                        (subfield_generated
                                                         complex_ring (s UNION
                                                                       IMAGE
                               (jl:B->complex) (ring_carrier (l:B ring)))))) x
                                 n) (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))) 2
                                 (r2:(complex->complex)->complex->complex)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE (jl:B->complex)
                                 (ring_carrier (l:B ring)))))
                                 (I:complex->complex)) y)`] hd)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_group(q EXP cq)`;
`(lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int)
(group_compatible_cohomology_map (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
((jl:B->complex) o (h:A->B))) (unit_group(adele_ring (subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),\n x.
group_zpow (unit_group(adele_ring (subfield_generated complex_ring (s UNION
IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2 (r1:(complex->complex)->B->B)
(adele_transport (l:B ring,(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (jl:B->complex)) x)`;
`(lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int)
(group_compatible_cohomology_map (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
((jl:B->complex) o (h:A->B))) (unit_group(adele_ring (subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),\n x.
group_zpow (unit_group(adele_ring (subfield_generated complex_ring (s UNION
IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2
(r2:(complex->complex)->complex->complex) (adele_transport ((subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (I:complex->complex)) y)`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_GROUP];
    ALL_TAC] THEN
  (* the local sums of the inflations (S2 for l -> M and for L -> M) *)
  USE_THEN "S2l" (MP_TAC o SPECL
   [`k:A ring`; `l:B ring`;
    `(subfield_generated complex_ring
      (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`; `h:A->B`;
    `jl:B->complex`;
    `r1:(complex->complex)->B->B`; `a:(A->bool)->(B->bool)`;
    `aM:(A->bool)->(complex->bool)`;
    `c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num) ring`;
`phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->(((num->B->bool)#(num->
 B->bool)->bool)#num)`;
    `u:(A->bool)->((num->B->B)->((num->B->bool)#(num->B->bool)->bool))->bool`;
`lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
 bool)->bool))->bool)->int`;
 `cM:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`;
`phiM:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`;
`uM:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`;
`lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int`])
THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
           REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_SIMP_TAC[] THEN NO_TAC;
           X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
           USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
`x:((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))->bool`)
THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(FST (group_cohomology
                            (galois_group(k:A ring,
                                          (subfield_generated complex_ring
                                           (s UNION IMAGE ((jl:B->complex) o
                                                           (h:A->B))
                                            (ring_carrier (k:A ring)))))
                             ((jl:B->complex) o (h:A->B)))
                            (unit_group(adele_ring
                                        (subfield_generated complex_ring
                                         (s UNION IMAGE ((jl:B->complex) o
                                                         (h:A->B))
                                                           (ring_carrier
                               (k:A ring))))),\n x. group_zpow
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring)))))) x n)
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring)))))) 2),
                       integer_mod_group(CARD(group_carrier
                                              (galois_group(k:A ring,
                                                            (subfield_generated
                                                             complex_ring
                                                             (s UNION IMAGE
                                                              ((jl:B->complex)
                                                                o
                                                               (h:A->B))
                                                              (ring_carrier
                                                               (k:A ring)))))
                                               ((jl:B->complex) o (h:A->B))))))
(\w.
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((group_cohomology_map (galois_group(k:A ring,(subfield_generated complex_ring
(s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))
((jl:B->complex) o (h:A->B))) (quotient_module (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring))))),\n x. group_zpow (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) x n) (principal_ideles (subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) (group_quotient_module_action
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) x n)
(principal_ideles (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))))) 2 (right_coset
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) (principal_ideles
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) w)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
`(\w.
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((group_cohomology_map (galois_group(k:A ring,(subfield_generated complex_ring
(s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))
((jl:B->complex) o (h:A->B))) (quotient_module (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring))))),\n x. group_zpow (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) x n) (principal_ideles (subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) (group_quotient_module_action
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) x n)
(principal_ideles (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))))) 2 (right_coset
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) (principal_ideles
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) w))) =
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
o (group_cohomology_map (galois_group(k:A ring,(subfield_generated complex_ring
(s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))
((jl:B->complex) o (h:A->B))) (quotient_module (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring))))),\n x. group_zpow (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) x n) (principal_ideles (subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) (group_quotient_module_action
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) x n)
(principal_ideles (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))))) 2 (right_coset
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) (principal_ideles
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `FST (group_cohomology
                     (galois_group(k:A ring,
                                   (subfield_generated complex_ring
                                    (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                     (ring_carrier (k:A ring)))))
                      ((jl:B->complex) o (h:A->B)))
                     (quotient_module
                      (unit_group(adele_ring
                                  (subfield_generated complex_ring
                                   (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                                    (ring_carrier (k:A ring))))),\n
                       x. group_zpow (unit_group(adele_ring
                                                 (subfield_generated
                                                  complex_ring (s UNION IMAGE
                               ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))) x n)
                                 (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))),\n x.
                                 group_zpow (unit_group(adele_ring
                                 (subfield_generated complex_ring (s UNION
                                   IMAGE
                                 ((jl:B->complex) o (h:A->B))
                                 (ring_carrier (k:A ring)))))) x n)
                                 (principal_ideles (subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring)))))
                                 (adele_transport ((subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B))
                                 (ring_carrier (k:A
                                   ring)))),(subfield_generated
                                 complex_ring (s UNION IMAGE ((jl:B->complex) o
                                 (h:A->B)) (ring_carrier (k:A ring))))))) 2)`
                                 THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
                     `(subfield_generated complex_ring
                       (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                        (ring_carrier (k:A ring))))`;
                     `((jl:B->complex) o (h:A->B))`; `2`]
             IDELE_COHOMOLOGY_UNITS_SEQUENCE) THEN
      ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
      DISCH_THEN(ACCEPT_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        CONJUNCT1 o CONJUNCT2);
      USE_THEN "IVI" (ACCEPT_TAC o
                      MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM)];
    ALL_TAC] THEN
  USE_THEN "S2L" (MP_TAC o REWRITE_RULE[I_O_ID] o SPECL
   [`k:A ring`; `(subfield_generated complex_ring
                  (s UNION IMAGE ((jl:B->complex) o (h:A->B))
                   (ring_carrier (k:A ring))))`;
    `(subfield_generated complex_ring
      (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))`;
    `((jl:B->complex) o (h:A->B))`; `I:complex->complex`;
    `r2:(complex->complex)->complex->complex`; `aL:(A->bool)->(complex->bool)`;
    `aM:(A->bool)->(complex->bool)`;
 `cL:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`;
`phiL:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`;
`uL:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`;
`\w.
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((group_cohomology_map (galois_group(k:A ring,(subfield_generated complex_ring
(s UNION IMAGE ((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))
((jl:B->complex) o (h:A->B))) (quotient_module (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring))))),\n x. group_zpow (unit_group(adele_ring
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) x n) (principal_ideles (subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) (group_quotient_module_action
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))),\n x. group_zpow
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) x n)
(principal_ideles (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))))) 2 (right_coset
(unit_group(adele_ring (subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring)))))) (principal_ideles
(subfield_generated complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))))) w))`;
 `cM:(A->bool)->(((num->complex->bool)#(num->complex->bool)->bool)#num) ring`;
`phiM:(A->bool)->((num->complex->bool)#(num->complex->bool)->bool)->(((num->
 complex->bool)#(num->complex->bool)->bool)#num)`;
`uM:(A->bool)->((num->complex->complex)->((num->complex->bool)#(num->complex->
 bool)->bool))->bool`;
`lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int`])
THEN
  ANTS_TAC THENL [REWRITE_TAC[I_THM] THEN REPEAT CONJ_TAC THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
           REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_SIMP_TAC[] THEN NO_TAC;
           X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
           USE_THEN "PR" (MP_TAC o SPEC `p:A->bool`) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
`y:((num->complex->complex)->((complex->complex)->complex)#((complex->bool)->
 (num->complex->bool)#(num->complex->bool)->bool))->bool`)
THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* the kernels of the two restrictions have the same order *)
  SUBGOAL_THEN
   `CARD {g | g IN group_carrier
          (galois_group(k:A ring,
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))
           ((jl:B->complex) o (h:A->B))) /\ (r1:(complex->complex)->B->B) g =
          I} * q EXP e =
    CARD(group_carrier
         (galois_group(k:A ring,
                       (subfield_generated complex_ring
                        (s UNION IMAGE (jl:B->complex)
                         (ring_carrier (l:B ring)))))
          ((jl:B->complex) o (h:A->B)))) /\
    CARD {g | g IN group_carrier
          (galois_group(k:A ring,
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))
           ((jl:B->complex) o (h:A->B))) /\
              (r2:(complex->complex)->complex->complex) g = I} * q EXP e =
    CARD(group_carrier
         (galois_group(k:A ring,
                       (subfield_generated complex_ring
                        (s UNION IMAGE (jl:B->complex)
                         (ring_carrier (l:B ring)))))
          ((jl:B->complex) o (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(galois_group(k:A ring,
                                    (subfield_generated complex_ring
                                     (s UNION IMAGE (jl:B->complex)
                                      (ring_carrier (l:B ring)))))
                       ((jl:B->complex) o (h:A->B)))`;
                     `galois_group(k:A ring,l:B ring) h`;
                     `r1:(complex->complex)->B->B`]
                       CARD_GROUP_KERNEL_IMAGE) THEN
      ASM_REWRITE_TAC[group_kernel; group_image; CONJUNCT2 GALOIS_GROUP] THEN
      FIRST_ASSUM((fun th ->
                   REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I
                                         [group_epimorphism] th)]) o
        check (fun th -> concl th =
          `group_epimorphism((galois_group(k:A ring,
                                           (subfield_generated complex_ring
                                            (s UNION IMAGE (jl:B->complex)
                                             (ring_carrier (l:B ring)))))
                              ((jl:B->complex) o (h:A->B))),
                             galois_group(k:A ring,l:B ring) h)
                            (r1:(complex->complex)->B->B)`)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`(galois_group(k:A ring,
                                    (subfield_generated complex_ring
                                     (s UNION IMAGE (jl:B->complex)
                                      (ring_carrier (l:B ring)))))
                       ((jl:B->complex) o (h:A->B)))`;
                     `(galois_group(k:A ring,
                                    (subfield_generated complex_ring
                                     (s UNION IMAGE ((jl:B->complex) o
                                       (h:A->B))
                                      (ring_carrier (k:A ring)))))
                       ((jl:B->complex) o (h:A->B)))`;
                     `r2:(complex->complex)->complex->complex`]
                       CARD_GROUP_KERNEL_IMAGE) THEN
      ASM_REWRITE_TAC[group_kernel; group_image; CONJUNCT2 GALOIS_GROUP] THEN
      FIRST_ASSUM((fun th ->
                   REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I
                                         [group_epimorphism] th)]) o
        check (fun th -> concl th =
          `group_epimorphism((galois_group(k:A ring,
                                           (subfield_generated complex_ring
                                            (s UNION IMAGE (jl:B->complex)
                                             (ring_carrier (l:B ring)))))
                              ((jl:B->complex) o (h:A->B))),
                             (galois_group(k:A ring,
                                           (subfield_generated complex_ring
                                            (s UNION IMAGE ((jl:B->complex) o
                                                            (h:A->B))
                                             (ring_carrier (k:A ring)))))
                              ((jl:B->complex) o (h:A->B))))
           (r2:(complex->complex)->complex->complex)`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ 0 < q EXP e` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[LT_NZ; EXP_EQ_0]
     THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {g | g IN group_carrier
          (galois_group(k:A ring,
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))
           ((jl:B->complex) o (h:A->B))) /\
              (r2:(complex->complex)->complex->complex) g = I} =
    CARD {g | g IN group_carrier
          (galois_group(k:A ring,
                        (subfield_generated complex_ring
                         (s UNION IMAGE (jl:B->complex)
                          (ring_carrier (l:B ring)))))
           ((jl:B->complex) o (h:A->B))) /\
          (r1:(complex->complex)->B->B) g = I}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[EQ_MULT_RCANCEL]
                 `!a b c:num. ~(c = 0) /\ a * c = b * c ==> a = b`) THEN
    EXISTS_TAC `q EXP e` THEN ASM_REWRITE_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(&(CARD {g | g IN group_carrier
              (galois_group(k:A ring,
                            (subfield_generated complex_ring
                             (s UNION IMAGE (jl:B->complex)
                              (ring_carrier (l:B ring)))))
               ((jl:B->complex) o (h:A->B))) /\ (r1:(complex->complex)->B->B)
              g = I}):int =
      &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `CARD {g | g IN group_carrier
            (galois_group(k:A ring,
                          (subfield_generated complex_ring
                           (s UNION IMAGE (jl:B->complex)
                            (ring_carrier (l:B ring)))))
             ((jl:B->complex) o (h:A->B))) /\ (r1:(complex->complex)->B->B) g =
            I} * q EXP e =
      CARD(group_carrier
           (galois_group(k:A ring,
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
            ((jl:B->complex) o (h:A->B))))` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_RULE `0 = x <=> x = 0`; EXP_EQ_0];
    ALL_TAC] THEN
  (* the two local sums agree mod |G| *)
  SUBGOAL_THEN
   `(&(CARD {g | g IN group_carrier
             (galois_group(k:A ring,
                           (subfield_generated complex_ring
                            (s UNION IMAGE (jl:B->complex)
                             (ring_carrier (l:B ring)))))
              ((jl:B->complex) o (h:A->B))) /\
             (r1:(complex->complex)->B->B) g = I}) *
(lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
    bool)->bool))->bool)->int)
x) rem &(CARD(group_carrier (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
((jl:B->complex) o (h:A->B))))) =
    (&(CARD {g | g IN group_carrier
             (galois_group(k:A ring,
                           (subfield_generated complex_ring
                            (s UNION IMAGE (jl:B->complex)
                             (ring_carrier (l:B ring)))))
              ((jl:B->complex) o (h:A->B))) /\
             (r1:(complex->complex)->B->B) g = I}) *
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
    B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
        complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
            complex->bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x))) rem
&(CARD(group_carrier (galois_group(k:A ring,(subfield_generated complex_ring (s
UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))) ((jl:B->complex) o
(h:A->B)))))`
  MP_TAC THENL
   [UNDISCH_TAC
`(lamM:(((num->complex->complex)->((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool))->bool)->int)
(group_compatible_cohomology_map (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
((jl:B->complex) o (h:A->B))) (unit_group(adele_ring (subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),\n x.
group_zpow (unit_group(adele_ring (subfield_generated complex_ring (s UNION
IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2 (r1:(complex->complex)->B->B)
(adele_transport (l:B ring,(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (jl:B->complex)) x) = lamM
(group_compatible_cohomology_map (galois_group(k:A ring,(subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))
((jl:B->complex) o (h:A->B))) (unit_group(adele_ring (subfield_generated
complex_ring (s UNION IMAGE (jl:B->complex) (ring_carrier (l:B ring))))),\n x.
group_zpow (unit_group(adele_ring (subfield_generated complex_ring (s UNION
IMAGE (jl:B->complex) (ring_carrier (l:B ring)))))) x n) (adele_transport
((subfield_generated complex_ring (s UNION IMAGE (jl:B->complex)
(ring_carrier (l:B ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring)))))) 2
(r2:(complex->complex)->complex->complex) (adele_transport ((subfield_generated
complex_ring (s UNION IMAGE ((jl:B->complex) o (h:A->B))
(ring_carrier (k:A ring)))),(subfield_generated complex_ring (s UNION IMAGE
(jl:B->complex) (ring_carrier (l:B ring))))) (I:complex->complex)) y)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD(group_carrier
           (galois_group(k:A ring,
                         (subfield_generated complex_ring
                          (s UNION IMAGE (jl:B->complex)
                           (ring_carrier (l:B ring)))))
            ((jl:B->complex) o (h:A->B))))):int =
    &(CARD {g | g IN group_carrier
            (galois_group(k:A ring,
                          (subfield_generated complex_ring
                           (s UNION IMAGE (jl:B->complex)
                            (ring_carrier (l:B ring)))))
             ((jl:B->complex) o (h:A->B))) /\
            (r1:(complex->complex)->B->B) g = I}) *
    &(q EXP e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_REM_EQ; int_congruent; GSYM INT_SUB_LDISTRIB; GSYM
              INT_MUL_ASSOC] THEN
  ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN REWRITE_TAC[GSYM int_congruent] THEN
  DISCH_TAC THEN
  (* both values lie in [0, q^e) *)
  SUBGOAL_THEN
   `&0 <=
(lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
    bool)->bool))->bool)->int)
x /\ lam x < &(q EXP e) /\
    &0 <=
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
    B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
        complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
            complex->bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x)) /\
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
    B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
        complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
            complex->bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x)) <
&(q EXP e)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
`(lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
 B->bool)->bool))->bool)->int)
x IN
      group_carrier(integer_mod_group(CARD(group_carrier(galois_group(k:A ring,
                                                                      l:B ring)
                                                         h)))) /\
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
    B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
        complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
            complex->bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x)) IN
group_carrier(integer_mod_group(CARD(group_carrier
(galois_group(k:A ring,(subfield_generated complex_ring (s UNION IMAGE
((jl:B->complex) o (h:A->B)) (ring_carrier (k:A ring))))) ((jl:B->complex) o
(h:A->B))))))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER) o
            check (fun th ->
          fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism" &&
          can (find_term ((=)
`lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
 bool)->bool))->bool)->int`))
(concl th))) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "IVI" (MATCH_MP_TAC o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER) o
          MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INTEGER_MOD_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&(q EXP e):int` THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&0 <=
(lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
  B->
    bool)->bool))->bool)->int)
x`;
`(lam:(((num->B->B)->((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
 B->bool)->bool))->bool)->int)
x < &(q EXP e)`;
      `&0 <=
(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
  bool)->
    (num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
    B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
        complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
            complex->bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x))`;
`(iv:(((num->complex->complex)->(((complex->complex)->complex)#((complex->
 bool)->(num->complex->bool)#(num->complex->bool)->bool)->bool))->bool)->int)
((tr:(((num->B->B)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
    B->bool)->bool)->bool))->bool)->(((num->complex->complex)->(((complex->
        complex)->complex)#((complex->bool)->(num->complex->bool)#(num->
            complex->bool)->bool)->bool))->bool))
(group_cohomology_map (galois_group(k:A ring,l:B ring) h) (quotient_module
(unit_group(adele_ring (l:B ring)),\n x. group_zpow
(unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
(group_quotient_module_action (unit_group(adele_ring (l:B ring)),\n x.
group_zpow (unit_group(adele_ring (l:B ring))) x n) (principal_ideles
(l:B ring)) (adele_transport ((l:B ring),(l:B ring)))) 2 (right_coset
(unit_group(adele_ring (l:B ring))) (principal_ideles (l:B ring))) x)) <
&(q EXP e)`] THEN
    INT_ARITH_TAC;
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

the_interface := idele_invariant_pgroup_saved_interface;;
type_invention_error := idele_invariant_pgroup_saved_tie;;
