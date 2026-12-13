(* ========================================================================= *)
(* Langlands-Tunnell at 3, the global elliptic comparison: the assembly.     *)
(*                                                                           *)
(* ORB_ELLIPTIC_PURE   for a cyclic extension l/k of number fields of prime  *)
(*    degree n with generator sg, a Hecke character xil of l fixed by sg,    *)
(*    measure data of k and of l and a pair of levels: there is a constant   *)
(*    c, not 0, such that for every pair (ph, f) of matching pure tensors    *)
(*    the twisted elliptic side of ph for xil is c times the sum, over the   *)
(*    Hecke characters xi of k with xi o N = xil, of the elliptic sides of   *)
(*    f for xi.                                                              *)
(* ORB_ELLIPTIC   the same for finite sums of matching pure tensors.         *)
(* ORB_NORM_CLASS_IMAGE   an elliptic element of GL2(k) that is a norm up    *)
(*    to conjugacy at every finite place and at infinity has a norm          *)
(*    representative in GL2(l) (ORB_NORM_CLASS_IMAGE_LOCAL with the local    *)
(*    components written with local_at and adele_map).                       *)
(*                                                                           *)
(* Method (ORB_ELLIPTIC_PURE). The constant is cst / n with cst of           *)
(* ORB_CLASS_COMPARISON. Two relations: d ~ a x^-1 d sg(x) on the twisted    *)
(* elliptic set (a a unit of l, x in GL2(l)) and c ~ N(b) p^-1 c p on the    *)
(* elliptic cell (b a unit of l, p in GL2(k)). The second is an equivalence  *)
(* relation (ORBE_LOWER_RELATION); through norm representatives the first is *)
(* the second (ORB_CLASSES_MOD_CENTRE), so it is one on the twisted elliptic *)
(* set. ORBE_REPRESENTATIVES chooses representatives rl of the first, a norm *)
(* representative nr d in the elliptic cell of every d in rl                 *)
(* (ORB_NORM_CLASS_MAP_EQ), and representatives rk of the second that        *)
(* contain the nr d (EQUIVALENCE_REPRESENTATIVES_EXTEND); nr is injective on *)
(* rl, and an element of rk outside its image has no norm representative.    *)
(* Fundamental domains of the groups of the two unfolding theorems exist by  *)
(* ORB_SLAB_DOMAIN_SUBGROUP: ORBE_DOMAINS_LOWER, ORBE_DOMAINS_UPPER (the     *)
(* scalars of l times a twisted centralizer are a subgroup:                  *)
(* ORBE_UPPER_GROUP). Then: the upper side is the unordered sum over rl of   *)
(* e(d) times the upper term of d (ORB_UNFOLD_UPPER); the sum of the lower   *)
(* sides is n times the sum over rk of e(r) times the lower term of r for    *)
(* the idelic norms (ORB_LOWER_NORM_SUM; the set of the characters is not    *)
(* empty by ORB_XI_SUM); the upper term of d is cst times the lower term of  *)
(* nr d (ORB_CLASS_COMPARISON) and the two weights agree (ORBE_WEIGHT, from  *)
(* ORB_STABILIZER_TWISTED and -1 <> 1); the lower terms outside the image of *)
(* nr are 0 (ORB_CLASS_VANISH); so the sum over rk is the sum over rl of the *)
(* terms at the nr d (USUMS_REINDEX_SUPERSET): ORBE_USUM_COMPARE.            *)
(* ORB_ELLIPTIC follows by additivity of the two sides on test functions     *)
(* (ORB_TWISTED_ELLIPTIC_SIDE_VSUM, ORB_ELLIPTIC_SIDE_VSUM) and the          *)
(* finiteness of the set of characters (ORB_FINITE_XI).                      *)
(*                                                                           *)
(* The file uses ORB_ELLIPTIC_SIDE_VSUM, ORB_TWISTED_ELLIPTIC_SIDE_VSUM      *)
(* (FLT/cbd_orb_integrable.ml);                                              *)
(* ORB_SLAB_DOMAIN_SUBGROUP, ORB_UNFOLD_UPPER (FLT/cbd_orb_unfold.ml);       *)
(* ORB_XI_SUM, ORB_FINITE_XI, ORB_LOWER_NORM_SUM                             *)
(* (FLT/cbd_orb_characters.ml); ORB_CLASS_COMPARISON, ORB_CLASS_VANISH       *)
(* (FLT/cbd_orb_volume.ml); ORB_CLASSES_MOD_CENTRE, ORB_STABILIZER_TWISTED   *)
(* (FLT/cbd_orb_normclass.ml); ORB_NORM_CLASS_IMAGE_LOCAL                    *)
(* (FLT/cbd_orb_localglobal.ml).                                             *)
(* Two files are loaded by needs lines for general lemmas:                   *)
(* FLT/cbd_orb_unfold.ml (EQUIVALENCE_REPRESENTATIVES_EXTEND,                *)
(* ORBU_CYCLIC_FACTS, ORBU_SCALAR_FACTS, ORBU_SG0_FACTS, ORBU_NEG_1_NE_1,    *)
(* ORBU_TWISTED_ELLIPTIC_SET) and FLT/cbd_orb_integrable.ml                  *)
(* (HECKE_CHARACTER_PRINCIPAL_INVARIANT).                                    *)
(*                                                                           *)
(* Loading: the needs lines below (the closure of FLT/cbd_defs.ml); the      *)
(* file pins the numeral priorities after them and restores the interface    *)
(* at its end; type_invention_error is on for its own text.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 13 theorems of this file are kept.  *)

let cbd_orb_elliptic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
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
needs "FLT/cbd_orb_integrable.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_unfold.ml";;
(* ORB_CLASSES_MOD_CENTRE, ORB_STABILIZER_TWISTED.                           *)
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
(* ORB_NORM_CLASS_IMAGE_LOCAL.                                               *)
type_invention_error := false;;
needs "FLT/cbd_orb_localglobal.ml";;
(* ORB_CLASS_COMPARISON, ORB_CLASS_VANISH.                                   *)
type_invention_error := false;;
needs "FLT/cbd_orb_volume.ml";;
(* ORB_XI_SUM, ORB_FINITE_XI, ORB_LOWER_NORM_SUM.                            *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
type_invention_error := true;;

let cbd_orb_elliptic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The types of an adele of a field on the type A and of one on the type B   *)
(* (abbreviations for the parser, for this file only: they are removed at    *)
(* its end; the theorems print with the full types).                         *)

new_type_abbrev("orbe_ak",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("orbe_al",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

(* The assumption labelled s at the terms tms: its hypotheses are            *)
(* assumptions as they stand, its conclusion is given to ttac. (The facts    *)
(* about scalar matrices are kept as labelled assumptions and are never      *)
(* given to the simplifier: the commutation rule would loop.)                *)

let ORBE_USE_THEN (s:string) (tms:term list) (ttac:thm_tactic) : tactic =
  USE_THEN s (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ttac];;

(* The conjuncts of a theorem as labelled assumptions.                       *)

let ORBE_LABELS_TAC (names:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t) (zip names (CONJUNCTS th));;

(* The free variable of the goal (or of its assumptions) with a given name,  *)
(* a theorem specialized to the goal's variables of given names, and         *)
(* witnesses given by name (the statements have many variables of long       *)
(* types).                                                                   *)

let orbe_var (name:string) ((asl,w):goal) =
  find (fun v -> fst(dest_var v) = name)
       (freesl (w :: map (concl o snd) asl));;

let ORBE_ISPECL_TAC (names:string list) (th:thm) : tactic =
  fun gl -> MP_TAC(ISPECL (map (fun n -> orbe_var n gl) names) th) gl;;

let ORBE_EXISTS_TAC (names:string list) : tactic =
  fun gl -> MAP_EVERY EXISTS_TAC (map (fun n -> orbe_var n gl) names) gl;;

(* ========================================================================= *)
(* PART 0. A general lemma (no notion of this proof).                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Unordered sums: reindexing along an injection onto a subset outside       *)
(* which the terms vanish (FAMILY_SUMS_SUPERSET with FAMILY_SUMS_REINDEX).   *)
(* ------------------------------------------------------------------------- *)

let USUMS_REINDEX_SUPERSET = prove
 (`!(h:A->B) s t (f:B->real^N) l.
        (!x y. x IN s /\ y IN s /\ h x = h y ==> x = y) /\
        IMAGE h s SUBSET t /\
        (!y. y IN t /\ ~(y IN IMAGE h s) ==> f y = vec 0)
        ==> ((f family_sums l) t <=> ((f o h) family_sums l) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`t:B->bool`; `IMAGE (h:A->B) s`; `f:B->real^N`; `l:real^N`]
   FAMILY_SUMS_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC FAMILY_SUMS_REINDEX THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 1. Preliminaries.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The relation of the lower side: c2 = N(b) p^-1 c1 p for a unit b of l and *)
(* p in GL2(k) (N the norm of l over k). It is reflexive, symmetric and      *)
(* transitive on GL2(k): the norms of the units of l are a group of scalars. *)
(* ------------------------------------------------------------------------- *)

let ORBE_LOWER_RELATION = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg
     ==> (!c. c IN group_carrier(general_linear_group k:(A^2^2)group)
              ==> ?b p. ring_unit l b /\
                        p IN group_carrier(general_linear_group k) /\
                        c = ring_matrix_mul k
                              (ring_matrix_scalar k (algebra_norm (k,l) h b))
                              (ring_matrix_mul k
                                (ring_matrix_mul k
                                  (group_inv (general_linear_group k) p) c)
                                p)) /\
         (!c1 c2.
              c1 IN group_carrier(general_linear_group k:(A^2^2)group) /\
              (?b p. ring_unit l b /\
                     p IN group_carrier(general_linear_group k) /\
                     c2 = ring_matrix_mul k
                            (ring_matrix_scalar k (algebra_norm (k,l) h b))
                            (ring_matrix_mul k
                              (ring_matrix_mul k
                                (group_inv (general_linear_group k) p) c1)
                              p))
              ==> ?b p. ring_unit l b /\
                        p IN group_carrier(general_linear_group k) /\
                        c1 = ring_matrix_mul k
                               (ring_matrix_scalar k (algebra_norm (k,l) h b))
                               (ring_matrix_mul k
                                 (ring_matrix_mul k
                                   (group_inv (general_linear_group k) p) c2)
                                 p)) /\
         (!c1 c2 c3.
              c1 IN group_carrier(general_linear_group k:(A^2^2)group) /\
              (?b p. ring_unit l b /\
                     p IN group_carrier(general_linear_group k) /\
                     c2 = ring_matrix_mul k
                            (ring_matrix_scalar k (algebra_norm (k,l) h b))
                            (ring_matrix_mul k
                              (ring_matrix_mul k
                                (group_inv (general_linear_group k) p) c1)
                              p)) /\
              (?b p. ring_unit l b /\
                     p IN group_carrier(general_linear_group k) /\
                     c3 = ring_matrix_mul k
                            (ring_matrix_scalar k (algebra_norm (k,l) h b))
                            (ring_matrix_mul k
                              (ring_matrix_mul k
                                (group_inv (general_linear_group k) p) c2)
                              p))
              ==> ?b p. ring_unit l b /\
                        p IN group_carrier(general_linear_group k) /\
                        c3 = ring_matrix_mul k
                               (ring_matrix_scalar k (algebra_norm (k,l) h b))
                               (ring_matrix_mul k
                                 (ring_matrix_mul k
                                   (group_inv (general_linear_group k) p) c1)
                                 p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  REWRITE_TAC[GSYM ORBU_GL_MUL] THEN
  MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:2`,`:N`] ORBU_SCALAR_FACTS)) THEN
  DISCH_THEN(ORBE_LABELS_TAC ["l1"; "l2"; "l3"; "l4"; "l5"; "l6"]) THEN
  SUBGOAL_THEN
   `(!b. ring_unit l b
         ==> ring_unit k (algebra_norm (k:A ring,l:B ring) h b)) /\
    algebra_norm (k:A ring,l:B ring) h (ring_1 l) = ring_1 k /\
    (!b c. ring_unit l b /\ ring_unit l c
           ==> algebra_norm (k:A ring,l:B ring) h (ring_mul l b c) =
               ring_mul k (algebra_norm (k,l) h b) (algebra_norm (k,l) h c)) /\
    (!b. ring_unit l b
         ==> algebra_norm (k:A ring,l:B ring) h (ring_inv l b) =
             ring_inv k (algebra_norm (k,l) h b))`
  (ORBE_LABELS_TAC ["n0"; "n1"; "n2"; "n3"]) THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_NORM_UNIT_IMP THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC ALGEBRA_NORM_1 THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_NORM_MUL THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC RING_UNIT_IN_CARRIER) THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_NORM_INV THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC RING_UNIT_IN_CARRIER) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* reflexive: b = 1, p = 1 *)
    X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 (l:B ring)`;
      `group_id (general_linear_group (k:A ring):(A^2^2)group)`] THEN
    USE_THEN "n1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "l2" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_UNIT_1; GROUP_ID; GROUP_INV_ID] THEN
    FIRST_X_ASSUM(fun th ->
      SIMP_TAC[th; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]);
    (* symmetric: the inverses *)
    MAP_EVERY X_GEN_TAC [`c1:A^2^2`; `c2:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `p:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv l (b:B)`;
      `group_inv (general_linear_group (k:A ring):(A^2^2)group) p`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ORBE_USE_THEN "n3" [`b:B`] SUBST1_TAC THEN
    ORBE_USE_THEN "n0" [`b:B`] ASSUME_TAC THEN
    ORBE_USE_THEN "l4" [`algebra_norm (k:A ring,l:B ring) h b`]
      SUBST1_TAC THEN
    ORBE_USE_THEN "l1" [`algebra_norm (k:A ring,l:B ring) h b`]
      ASSUME_TAC THEN
    ORBE_USE_THEN "l5" [`algebra_norm (k:A ring,l:B ring) h b`; `p:A^2^2`]
      MP_TAC THEN
    ABBREV_TAC
     `a:A^2^2 =
      ring_matrix_scalar k (algebra_norm (k:A ring,l:B ring) h b)` THEN
    ABBREV_TAC `gk = general_linear_group (k:A ring):(A^2^2)group` THEN
    GROUP_TAC;
    (* transitive: the products *)
    MAP_EVERY X_GEN_TAC [`c1:A^2^2`; `c2:A^2^2`; `c3:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `b2:B` (X_CHOOSE_THEN `p2:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:B` (X_CHOOSE_THEN `p1:A^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul l (b2:B) b1`;
      `group_mul (general_linear_group (k:A ring):(A^2^2)group) p1 p2`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ORBE_USE_THEN "n2" [`b2:B`; `b1:B`] SUBST1_TAC THEN
    ORBE_USE_THEN "n0" [`b1:B`] ASSUME_TAC THEN
    ORBE_USE_THEN "n0" [`b2:B`] ASSUME_TAC THEN
    ORBE_USE_THEN "l3"
     [`algebra_norm (k:A ring,l:B ring) h b2`;
      `algebra_norm (k:A ring,l:B ring) h b1`] SUBST1_TAC THEN
    ORBE_USE_THEN "l1" [`algebra_norm (k:A ring,l:B ring) h b1`]
      ASSUME_TAC THEN
    ORBE_USE_THEN "l1" [`algebra_norm (k:A ring,l:B ring) h b2`]
      ASSUME_TAC THEN
    ORBE_USE_THEN "l5" [`algebra_norm (k:A ring,l:B ring) h b1`; `p2:A^2^2`]
      MP_TAC THEN
    ABBREV_TAC
     `a1:A^2^2 =
      ring_matrix_scalar k (algebra_norm (k:A ring,l:B ring) h b1)` THEN
    ABBREV_TAC
     `a2:A^2^2 =
      ring_matrix_scalar k (algebra_norm (k:A ring,l:B ring) h b2)` THEN
    ABBREV_TAC `gk = general_linear_group (k:A ring):(A^2^2)group` THEN
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The group of the upper side: for a ring homomorphism sg of l and r in     *)
(* GL2(l), the products b t of a unit b of l (as a scalar matrix) and an     *)
(* element t of the twisted centralizer of r (t r sg(t)^-1 = r) are a        *)
(* subgroup of GL2(l). (The first clause of ORBU_UPPER_STABILIZER of         *)
(* FLT/cbd_orb_unfold.ml is this statement for a cyclic extension and r in   *)
(* the twisted elliptic set.)                                                *)
(* ------------------------------------------------------------------------- *)

let ORBE_UPPER_GROUP = prove
 (`!(l:B ring) (sg:B->B) (r:B^2^2).
     ring_homomorphism (l,l) sg /\
     r IN group_carrier(general_linear_group l)
     ==> {x | ?b t. ring_unit l b /\
                    t IN {t | t IN group_carrier (general_linear_group l) /\
                              group_mul (general_linear_group l)
                                (group_mul (general_linear_group l) t r)
                                (group_inv (general_linear_group l)
                                   (ring_matrix_map sg t)) = r} /\
                    x = ring_matrix_mul l (ring_matrix_scalar l b) t}
         subgroup_of general_linear_group l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rc")) THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SG0_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ORBE_LABELS_TAC ["o1"; "o0"; "o3"; "o2"; "os"; "og"]) THEN
  MP_TAC(ISPEC `l:B ring` (INST_TYPE [`:2`,`:N`] ORBU_SCALAR_FACTS)) THEN
  DISCH_THEN(ORBE_LABELS_TAC ["l1"; "l2"; "l3"; "l4"; "l5"; "l6"]) THEN
  REWRITE_TAC[GSYM ORBU_GL_MUL] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [(* a subset of GL2(l) *)
    X_GEN_TAC `x:B^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [USE_THEN "l1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    (* the identity *)
    MAP_EVERY EXISTS_TAC
     [`ring_1 (l:B ring)`;
      `group_id (general_linear_group (l:B ring):(B^2^2)group)`] THEN
    USE_THEN "o0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "l2" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_UNIT_1; GROUP_ID; GROUP_INV_ID] THEN
    USE_THEN "rc" (fun th ->
      SIMP_TAC[th; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]);
    (* inverses *)
    X_GEN_TAC `x:B^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv l (b:B)`;
      `group_inv (general_linear_group (l:B ring):(B^2^2)group) t`] THEN
    SUBGOAL_THEN
     `ring_matrix_scalar l b:B^2^2 IN
      group_carrier (general_linear_group l) /\
      ring_matrix_map (sg:B->B) (t:B^2^2) IN
      group_carrier (general_linear_group l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "l1" MATCH_MP_TAC; USE_THEN "o1" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
      ORBE_USE_THEN "o3" [`t:B^2^2`] SUBST1_TAC THEN
      UNDISCH_TAC
       `group_mul (general_linear_group (l:B ring))
          (group_mul (general_linear_group l) (t:B^2^2) r)
          (group_inv (general_linear_group l)
             (ring_matrix_map (sg:B->B) t)) = r` THEN
      USE_THEN "rc" MP_TAC THEN
      ABBREV_TAC `st:B^2^2 = ring_matrix_map (sg:B->B) t` THEN
      ABBREV_TAC `gl = general_linear_group (l:B ring):(B^2^2)group` THEN
      DISCH_TAC THEN GROUP_TAC;
      ASM_REWRITE_TAC[] THEN
      ORBE_USE_THEN "l4" [`b:B`] SUBST1_TAC THEN
      ORBE_USE_THEN "l5" [`b:B`; `t:B^2^2`] MP_TAC THEN
      ABBREV_TAC `sb:B^2^2 = ring_matrix_scalar (l:B ring) b` THEN
      ABBREV_TAC `gl = general_linear_group (l:B ring):(B^2^2)group` THEN
      GROUP_TAC];
    ALL_TAC] THEN
  (* products *)
  MAP_EVERY X_GEN_TAC [`x:B^2^2`; `y:B^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b1:B` (X_CHOOSE_THEN `t1:B^2^2` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `b2:B` (X_CHOOSE_THEN `t2:B^2^2` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul l (b1:B) b2`;
    `group_mul (general_linear_group (l:B ring):(B^2^2)group) t1 t2`] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar l b1:B^2^2 IN
    group_carrier (general_linear_group l) /\
    ring_matrix_scalar l b2:B^2^2 IN
    group_carrier (general_linear_group l) /\
    ring_matrix_map (sg:B->B) (t1:B^2^2) IN
    group_carrier (general_linear_group l) /\
    ring_matrix_map (sg:B->B) (t2:B^2^2) IN
    group_carrier (general_linear_group l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "l1" MATCH_MP_TAC; USE_THEN "l1" MATCH_MP_TAC;
      USE_THEN "o1" MATCH_MP_TAC; USE_THEN "o1" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ORBE_USE_THEN "o2" [`t1:B^2^2`; `t2:B^2^2`] SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_mul (general_linear_group (l:B ring))
        (group_mul (general_linear_group l) (t1:B^2^2)
           (group_mul (general_linear_group l)
              (group_mul (general_linear_group l) t2 r)
              (group_inv (general_linear_group l)
                 (ring_matrix_map (sg:B->B) t2))))
        (group_inv (general_linear_group l)
           (ring_matrix_map (sg:B->B) t1))` THEN
    CONJ_TAC THENL
     [USE_THEN "rc" MP_TAC THEN
      ABBREV_TAC `st1:B^2^2 = ring_matrix_map (sg:B->B) t1` THEN
      ABBREV_TAC `st2:B^2^2 = ring_matrix_map (sg:B->B) t2` THEN
      ABBREV_TAC `gl = general_linear_group (l:B ring):(B^2^2)group` THEN
      DISCH_TAC THEN GROUP_TAC;
      UNDISCH_THEN
       `group_mul (general_linear_group (l:B ring))
          (group_mul (general_linear_group l) (t2:B^2^2) r)
          (group_inv (general_linear_group l)
             (ring_matrix_map (sg:B->B) t2)) = r`
       SUBST1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN
    ORBE_USE_THEN "l3" [`b1:B`; `b2:B`] SUBST1_TAC THEN
    ORBE_USE_THEN "l5" [`b2:B`; `t1:B^2^2`] MP_TAC THEN
    ABBREV_TAC `sb1:B^2^2 = ring_matrix_scalar (l:B ring) b1` THEN
    ABBREV_TAC `sb2:B^2^2 = ring_matrix_scalar (l:B ring) b2` THEN
    ABBREV_TAC `gl = general_linear_group (l:B ring):(B^2^2)group` THEN
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Fundamental domains in the slab for the groups of the two unfolding       *)
(* theorems, as families (ORB_SLAB_DOMAIN_SUBGROUP): the centralizer of r in *)
(* GL2(k), and the scalars of l times the twisted centralizer of r in        *)
(* GL2(l). (The statement is used at the type B too: its type instance is    *)
(* made by INST_TYPE.)                                                       *)
(* ------------------------------------------------------------------------- *)

let ORBE_DOMAINS_LOWER = prove
 (`!(k:A ring) alpha beta s0.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0
     ==> ?ds. !r:A^2^2.
              ds r SUBSET det_norm_slab k alpha beta /\
              fundamental_domain
                (IMAGE (ring_matrix_map (adele_map k))
                       (group_centralizer (general_linear_group k) {r}))
                (\a x. ring_matrix_mul (adele_ring k) a x)
                (restrict_measure
                  (@m. haar_measure (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                            (adele_topology k)) m)
                  (det_norm_slab k alpha beta))
                (ds r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `r:A^2^2` THEN
  MATCH_MP_TAC ORB_SLAB_DOMAIN_SUBGROUP THEN
  EXISTS_TAC `s0:orbe_ak^2^2->bool` THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER]);;

let ORBE_DOMAINS_UPPER = prove
 (`!(l:B ring) (sg:B->B) alpha beta s0.
     number_field l /\ ring_homomorphism (l,l) sg /\
     is_slab_fundamental_domain l alpha beta s0
     ==> ?ds. !r:B^2^2.
              r IN group_carrier(general_linear_group l)
              ==> ds r SUBSET det_norm_slab l alpha beta /\
                  fundamental_domain
                    (IMAGE (ring_matrix_map (adele_map l))
                       {x | ?b t.
                              ring_unit l b /\
                              t IN {t | t IN group_carrier
                                             (general_linear_group l) /\
                                        group_mul (general_linear_group l)
                                          (group_mul (general_linear_group l)
                                             t r)
                                          (group_inv (general_linear_group l)
                                             (ring_matrix_map sg t)) = r} /\
                              x = ring_matrix_mul l
                                    (ring_matrix_scalar l b) t})
                    (\a x. ring_matrix_mul (adele_ring l) a x)
                    (restrict_measure
                      (@m. haar_measure (general_linear_group(adele_ring l))
                             (general_linear_topology (adele_ring l)
                                (adele_topology l)) m)
                      (det_norm_slab l alpha beta))
                    (ds r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  X_GEN_TAC `r:B^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] ORB_SLAB_DOMAIN_SUBGROUP) THEN
  EXISTS_TAC `s0:orbe_al^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ORBE_UPPER_GROUP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The algebra of the comparison of two weighted unordered sums: the terms   *)
(* of the first are cst times terms of the second along an injection nr of   *)
(* the index sets, with the same weights (1/2 or 1), and the terms of the    *)
(* second vanish outside the image of nr.                                    *)
(* ------------------------------------------------------------------------- *)

let ORBE_USUM_COMPARE = prove
 (`!(rl:B->bool) (rk:A->bool) (nr:B->A) (pu:B->bool) (pk:A->bool)
    (fu:B->complex) (fk:A->complex) cst n.
     ~(n = Cx(&0)) /\
     family_summable rk fk /\
     (!d. d IN rl ==> nr d IN rk) /\
     (!d1 d2. d1 IN rl /\ d2 IN rl /\ nr d1 = nr d2 ==> d1 = d2) /\
     (!r. r IN rk /\ ~(r IN IMAGE nr rl) ==> fk r = Cx(&0)) /\
     (!d. d IN rl ==> (pu d <=> pk (nr d)) /\ fu d = cst * fk (nr d))
     ==> family_sum rl (\d. Cx(if pu d then &1 / &2 else &1) * fu d) =
         cst / n *
         (n * family_sum rk (\r. Cx(if pk r then &1 / &2 else &1) * fk r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ORBE_LABELS_TAC ["nz"; "sum"; "sub"; "inj"; "van"; "trm"]) THEN
  SUBGOAL_THEN `!x:complex. cst / n * (n * x) = cst * x`
   (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "nz" MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(ISPECL
   [`rk:A->bool`; `\r:A. Cx(if pk r then &1 / &2 else &1) * fk r`;
    `fk:A->complex`; `&1`] USUMMABLE_COMPARISON) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "sum" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `r:A` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    COND_CASES_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    DISCH_THEN(MP_TAC o MATCH_MP USUMS_USUM)] THEN
  ABBREV_TAC
   `tot = family_sum (rk:A->bool)
            (\r. Cx(if pk r then &1 / &2 else &1) * fk r)` THEN
  (* the sum over rk is the sum over rl of the terms at the nr d *)
  MP_TAC(ISPECL
   [`nr:B->A`; `rl:B->bool`; `rk:A->bool`;
    `\r:A. Cx(if pk r then &1 / &2 else &1) * fk r`; `tot:complex`]
   USUMS_REINDEX_SUPERSET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "inj" ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "sub" ACCEPT_TAC;
      X_GEN_TAC `r:A` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `(fk:A->complex) r = Cx(&0)` SUBST1_TAC THENL
       [USE_THEN "van" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]]];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `cst:complex` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL)
  THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `d:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  ORBE_USE_THEN "trm" [`d:B`]
   (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The weights of the two sides agree: for an elliptic c with norm           *)
(* representative d, some y has y d sg(y)^-1 = b d with N(b) = -1 exactly    *)
(* if c has trace 0 and -1 is a norm (ORB_STABILIZER_TWISTED; -1 is not 1    *)
(* in a number field).                                                       *)
(* ------------------------------------------------------------------------- *)

let ORBE_WEIGHT = prove
 (`!(k:A ring) (l:B ring) h sg (c:A^2^2) (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d
     ==> ((?y b. y IN group_carrier(general_linear_group l) /\
                 ring_unit l b /\
                 algebra_norm (k,l) h b = ring_neg k (ring_1 k) /\
                 group_mul (general_linear_group l)
                   (group_mul (general_linear_group l) y d)
                   (group_inv (general_linear_group l)
                      (ring_matrix_map sg y)) =
                 ring_matrix_mul l (ring_matrix_scalar l b) d) <=>
          ring_matrix_trace k c = ring_0 k /\
          ?b. ring_unit l b /\
              algebra_norm (k,l) h b = ring_neg k (ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`]
   ORB_STABILIZER_TWISTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "st") THEN
  SUBGOAL_THEN `~(ring_neg k (ring_1 k:A) = ring_1 k)` ASSUME_TAC THENL
   [MATCH_MP_TAC ORBU_NEG_1_NE_1 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:B^2^2` (X_CHOOSE_THEN `b:B`
      STRIP_ASSUME_TAC)) THEN
    ORBE_USE_THEN "st" [`b:B`] (MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `y:B^2^2` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
    ORBE_USE_THEN "st" [`b:B`] (MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [DISJ2_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B^2^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`q:B^2^2`; `b:B`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The representatives. rl: one element of every class of the twisted        *)
(* elliptic set under d ~ a x^-1 d sg(x); nr d: a norm representative of d   *)
(* in the elliptic cell; rk: one element of every class of the elliptic cell *)
(* under c ~ N(b) p^-1 c p, with the nr d among them. Then nr is injective   *)
(* on rl, and an element of rk with a norm representative in GL2(l) is some  *)
(* nr d. (ORB_NORM_CLASS_MAP_EQ and ORB_CLASSES_MOD_CENTRE.)                 *)
(* ------------------------------------------------------------------------- *)

let ORBE_REPRESENTATIVES = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg
     ==> ?rl rk (nr:B^2^2->A^2^2).
           rl SUBSET cbd_twisted_elliptic_set (k,l) h sg /\
           (!d. d IN cbd_twisted_elliptic_set (k,l) h sg
                ==> ?!r. r IN rl /\
                         ?a x. ring_unit l a /\
                               x IN group_carrier(general_linear_group l) /\
                               d = ring_matrix_mul l (ring_matrix_scalar l a)
                                     (ring_matrix_mul l
                                       (ring_matrix_mul l
                                         (group_inv (general_linear_group l) x)
                                         r)
                                       (ring_matrix_map sg x))) /\
           rk SUBSET gl2_elliptic_cell k /\
           (!c. c IN gl2_elliptic_cell k
                ==> ?!r. r IN rk /\
                         ?b p. ring_unit l b /\
                               p IN group_carrier(general_linear_group k) /\
                               c = ring_matrix_mul k
                                     (ring_matrix_scalar k
                                        (algebra_norm (k,l) h b))
                                     (ring_matrix_mul k
                                       (ring_matrix_mul k
                                         (group_inv (general_linear_group k) p)
                                         r)
                                       p)) /\
           (!d. d IN rl ==> nr d IN rk /\ is_norm_rep (k,l) h sg (nr d) d) /\
           (!d1 d2. d1 IN rl /\ d2 IN rl /\ nr d1 = nr d2 ==> d1 = d2) /\
           (!r d. r IN rk /\ d IN group_carrier(general_linear_group l) /\
                  is_norm_rep (k,l) h sg r d
                  ==> r IN IMAGE nr rl) /\
           (!d. d IN rl ==> d IN group_carrier(general_linear_group l))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cyc") THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  USE_THEN "cyc" (LABEL_TAC "tes" o MATCH_MP ORBU_TWISTED_ELLIPTIC_SET) THEN
  USE_THEN "cyc" (fun th -> MP_TAC(MATCH_MP ORBE_LOWER_RELATION th)) THEN
  DISCH_THEN(ORBE_LABELS_TAC ["lr"; "ls"; "lt"]) THEN
  SUBGOAL_THEN
   `!c:A^2^2. c IN gl2_elliptic_cell k
              ==> c IN group_carrier(general_linear_group k)`
  (LABEL_TAC "ec") THENL
   [REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B^2^2. d IN cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg
              ==> d IN group_carrier(general_linear_group l)`
  (LABEL_TAC "tc") THENL
   [USE_THEN "tes" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]; ALL_TAC] THEN
  (* norm representatives in the elliptic cell *)
  SUBGOAL_THEN
   `?nr:B^2^2->A^2^2.
      !d. d IN cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg
          ==> nr d IN gl2_elliptic_cell k /\
              is_norm_rep (k,l) h sg (nr d) d`
  (X_CHOOSE_THEN `nr:B^2^2->A^2^2` (LABEL_TAC "nr")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    USE_THEN "tes" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `d:B^2^2` THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  (* the upper relation through the norm representatives *)
  SUBGOAL_THEN
   `!d1 d2:B^2^2.
      d1 IN cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg /\
      d2 IN cbd_twisted_elliptic_set (k,l) h sg
      ==> ((?a x. ring_unit l a /\
                  x IN group_carrier(general_linear_group l) /\
                  d2 = ring_matrix_mul l (ring_matrix_scalar l a)
                         (ring_matrix_mul l
                           (ring_matrix_mul l
                             (group_inv (general_linear_group l) x) d1)
                           (ring_matrix_map sg x))) <=>
           (?b p. ring_unit l b /\
                  p IN group_carrier(general_linear_group k) /\
                  (nr d2:A^2^2) =
                  ring_matrix_mul k
                    (ring_matrix_scalar k (algebra_norm (k,l) h b))
                    (ring_matrix_mul k
                      (ring_matrix_mul k
                        (group_inv (general_linear_group k) p) (nr d1))
                      p)))`
  (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`d1:B^2^2`; `d2:B^2^2`] THEN STRIP_TAC THEN
    ORBE_USE_THEN "nr" [`d1:B^2^2`] STRIP_ASSUME_TAC THEN
    ORBE_USE_THEN "nr" [`d2:B^2^2`] STRIP_ASSUME_TAC THEN
    ORBE_USE_THEN "tc" [`d1:B^2^2`] ASSUME_TAC THEN
    ORBE_USE_THEN "tc" [`d2:B^2^2`] ASSUME_TAC THEN
    MATCH_MP_TAC ORB_CLASSES_MOD_CENTRE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* representatives of the upper classes: the upper relation is an          *)
  (* equivalence on the twisted elliptic set because the lower one is        *)
  MP_TAC(ISPECL
   [`cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg`;
    `\(d:B^2^2) (r:B^2^2).
        ?a x. ring_unit l a /\
              x IN group_carrier(general_linear_group l) /\
              d = ring_matrix_mul l (ring_matrix_scalar l a)
                    (ring_matrix_mul l
                      (ring_matrix_mul l
                        (group_inv (general_linear_group l) x) r)
                      (ring_matrix_map (sg:B->B) x))`;
    `{}:B^2^2->bool`] EQUIVALENCE_REPRESENTATIVES_EXTEND) THEN
  REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `d1:B^2^2` THEN DISCH_TAC THEN
      ORBE_USE_THEN "key" [`d1:B^2^2`; `d1:B^2^2`] SUBST1_TAC THEN
      USE_THEN "lr" MATCH_MP_TAC THEN USE_THEN "ec" MATCH_MP_TAC THEN
      ORBE_USE_THEN "nr" [`d1:B^2^2`] (ACCEPT_TAC o CONJUNCT1);
      MAP_EVERY X_GEN_TAC [`d1:B^2^2`; `d2:B^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ORBE_USE_THEN "key" [`d2:B^2^2`; `d1:B^2^2`] SUBST1_TAC THEN
      ORBE_USE_THEN "key" [`d1:B^2^2`; `d2:B^2^2`] SUBST1_TAC THEN
      DISCH_TAC THEN USE_THEN "ls" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "ec" MATCH_MP_TAC THEN
        ORBE_USE_THEN "nr" [`d2:B^2^2`] (ACCEPT_TAC o CONJUNCT1);
        FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`d1:B^2^2`; `d2:B^2^2`; `d3:B^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
      ORBE_USE_THEN "key" [`d2:B^2^2`; `d1:B^2^2`] SUBST1_TAC THEN
      ORBE_USE_THEN "key" [`d3:B^2^2`; `d2:B^2^2`] SUBST1_TAC THEN
      ORBE_USE_THEN "key" [`d3:B^2^2`; `d1:B^2^2`] SUBST1_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      USE_THEN "lt" MATCH_MP_TAC THEN
      EXISTS_TAC `(nr:B^2^2->A^2^2) d2` THEN CONJ_TAC THENL
       [USE_THEN "ec" MATCH_MP_TAC THEN
        ORBE_USE_THEN "nr" [`d3:B^2^2`] (ACCEPT_TAC o CONJUNCT1);
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rl:B^2^2->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "rls") (LABEL_TAC "rlu"))) THEN
  USE_THEN "rls" (LABEL_TAC "rlt" o REWRITE_RULE[SUBSET]) THEN
  (* two elements of rl with equivalent norm representatives are equal *)
  SUBGOAL_THEN
   `!d1 d2:B^2^2.
      d1 IN rl /\ d2 IN rl /\
      (?b p. ring_unit l b /\
             p IN group_carrier(general_linear_group k) /\
             (nr d1:A^2^2) =
             ring_matrix_mul k
               (ring_matrix_scalar k (algebra_norm (k:A ring,l:B ring) h b))
               (ring_matrix_mul k
                 (ring_matrix_mul k
                   (group_inv (general_linear_group k) p) (nr d2))
                 p))
      ==> d1 = d2`
  (LABEL_TAC "uq") THENL
   [MAP_EVERY X_GEN_TAC [`d1:B^2^2`; `d2:B^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ORBE_USE_THEN "rlt" [`d1:B^2^2`] ASSUME_TAC THEN
    ORBE_USE_THEN "rlt" [`d2:B^2^2`] ASSUME_TAC THEN
    ORBE_USE_THEN "rlu" [`d1:B^2^2`]
     (MP_TAC o SPECL [`d1:B^2^2`; `d2:B^2^2`] o CONJUNCT2 o
      REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ORBE_USE_THEN "key" [`d1:B^2^2`; `d1:B^2^2`] SUBST1_TAC THEN
      USE_THEN "lr" MATCH_MP_TAC THEN USE_THEN "ec" MATCH_MP_TAC THEN
      ORBE_USE_THEN "nr" [`d1:B^2^2`] (ACCEPT_TAC o CONJUNCT1);
      FIRST_ASSUM ACCEPT_TAC;
      ORBE_USE_THEN "key" [`d2:B^2^2`; `d1:B^2^2`] SUBST1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* representatives of the lower classes that contain the nr d *)
  MP_TAC(ISPECL
   [`gl2_elliptic_cell (k:A ring)`;
    `\(c:A^2^2) (r:A^2^2).
        ?b p. ring_unit l b /\
              p IN group_carrier(general_linear_group k) /\
              c = ring_matrix_mul k
                    (ring_matrix_scalar k
                       (algebra_norm (k:A ring,l:B ring) h b))
                    (ring_matrix_mul k
                      (ring_matrix_mul k
                        (group_inv (general_linear_group k) p) r)
                      p)`;
    `IMAGE (nr:B^2^2->A^2^2) rl`] EQUIVALENCE_REPRESENTATIVES_EXTEND) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c1:A^2^2` THEN DISCH_TAC THEN
      USE_THEN "lr" MATCH_MP_TAC THEN USE_THEN "ec" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`c1:A^2^2`; `c2:A^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
      USE_THEN "ls" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`c1:A^2^2`; `c2:A^2^2`; `c3:A^2^2`] THEN
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
      USE_THEN "lt" MATCH_MP_TAC THEN EXISTS_TAC `c2:A^2^2` THEN
      CONJ_TAC THENL
       [USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `d1:B^2^2` THEN DISCH_TAC THEN
      ORBE_USE_THEN "rlt" [`d1:B^2^2`] ASSUME_TAC THEN
      ORBE_USE_THEN "nr" [`d1:B^2^2`] (ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `d1:B^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `d2:B^2^2` THEN DISCH_TAC THEN DISCH_TAC THEN
      AP_TERM_TAC THEN USE_THEN "uq" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rk:A^2^2->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "rki")
     (CONJUNCTS_THEN2 (LABEL_TAC "rks") (LABEL_TAC "rku")))) THEN
  USE_THEN "rki"
   (LABEL_TAC "rkn" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  MAP_EVERY EXISTS_TAC
   [`rl:B^2^2->bool`; `rk:A^2^2->bool`; `nr:B^2^2->A^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "rls" ACCEPT_TAC;
    USE_THEN "rlu" ACCEPT_TAC;
    USE_THEN "rks" ACCEPT_TAC;
    USE_THEN "rku" ACCEPT_TAC;
    (* nr d is in rk and a norm representative of d *)
    X_GEN_TAC `d1:B^2^2` THEN DISCH_TAC THEN
    ORBE_USE_THEN "rlt" [`d1:B^2^2`] ASSUME_TAC THEN CONJ_TAC THENL
     [USE_THEN "rkn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ORBE_USE_THEN "nr" [`d1:B^2^2`] (ACCEPT_TAC o CONJUNCT2)];
    (* nr is injective on rl *)
    MAP_EVERY X_GEN_TAC [`d1:B^2^2`; `d2:B^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ORBE_USE_THEN "rlt" [`d2:B^2^2`] ASSUME_TAC THEN
    USE_THEN "uq" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_THEN `(nr:B^2^2->A^2^2) d1 = nr d2` SUBST1_TAC THEN
      USE_THEN "lr" MATCH_MP_TAC THEN USE_THEN "ec" MATCH_MP_TAC THEN
      ORBE_USE_THEN "nr" [`d2:B^2^2`] (ACCEPT_TAC o CONJUNCT1)];
    (* an element of rk with a norm representative is some nr d *)
    MAP_EVERY X_GEN_TAC [`r:A^2^2`; `d:B^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(r:A^2^2) IN gl2_elliptic_cell k` ASSUME_TAC THENL
     [USE_THEN "rks" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(d:B^2^2) IN cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg`
    ASSUME_TAC THENL
     [USE_THEN "tes" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `r:A^2^2` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ORBE_USE_THEN "rlu" [`d:B^2^2`]
     (MP_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:B^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ORBE_USE_THEN "rlt" [`d0:B^2^2`] ASSUME_TAC THEN
    ORBE_USE_THEN "tc" [`d0:B^2^2`] ASSUME_TAC THEN
    ORBE_USE_THEN "nr" [`d0:B^2^2`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `(nr:B^2^2->A^2^2) d0`; `r:A^2^2`; `d0:B^2^2`; `d:B^2^2`]
     ORB_CLASSES_MOD_CENTRE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN
    ORBE_USE_THEN "rku" [`r:A^2^2`]
     (MP_TAC o SPECL [`r:A^2^2`; `(nr:B^2^2->A^2^2) d0`] o CONJUNCT2 o
      REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "lr" MATCH_MP_TAC THEN USE_THEN "ec" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "rkn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      FIRST_ASSUM ACCEPT_TAC];
    (* rl lies in GL2(l) *)
    X_GEN_TAC `d1:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "tc" MATCH_MP_TAC THEN USE_THEN "rlt" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* PART 2. The comparison for a pair of matching pure tensors.               *)
(* ========================================================================= *)

let ORB_ELLIPTIC_PURE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
    alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul
     ==> ?c. ~(c = Cx(&0)) /\
             !s1 ph f.
                s SUBSET s1 /\
                are_matching_at (k,l) h sg s1 ph f /\
                cbd_pure_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 ph /\
                cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f
                ==> cbd_twisted_elliptic_side (k,l) h sg s0l nuzl omegal
                      xil ph =
                    c * vsum (cbd_norm_characters (k,l) h xil)
                          (\xi. cbd_elliptic_side k s0k nuzk omegak
                                 xi f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ORBE_LABELS_TAC
   ["cyc"; "mk"; "ml"; "hk"; "mod"; "inv"; "nre"; "kind"; "lev"]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  (* the constant of the comparison of the terms, divided by the degree *)
  ORBE_ISPECL_TAC
   ["k"; "l"; "h"; "sg"; "alphak"; "betak"; "s0k"; "nuzk"; "omegak";
    "alphal"; "betal"; "s0l"; "nuzl"; "omegal"; "xil"]
   ORB_CLASS_COMPARISON THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cst:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cmp"))) THEN
  SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) h = 0)`
  ASSUME_TAC THENL
   [USE_THEN "cyc" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ o el 4 o
      CONJUNCTS o GEN_REWRITE_RULE I [cbd_cyclic_extension]);
    ALL_TAC] THEN
  EXISTS_TAC `Cx cst / Cx(&(extension_degree (k:A ring,l:B ring) h))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM CX_DIV; CX_INJ; REAL_DIV_EQ_0; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < cst` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(ORBE_LABELS_TAC ["sub"; "mat"; "pa"; "pf"]) THEN
  (* the clauses of the two test functions and of the set s1 *)
  USE_THEN "pa" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn_above] th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths]) THEN
  USE_THEN "pf" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] th) in
    MAP_EVERY ASSUME_TAC [el 2 ths; el 3 ths]) THEN
  SUBGOAL_THEN
   `!p q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
          ~(p IN s1) /\ q IN prime_fibre (k,l:B ring) h p
          ==> ramification_index (ring_of_integers k,ring_of_integers l) h q
              = 1`
  ASSUME_TAC THENL
   [USE_THEN "lev" (MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
    USE_THEN "sub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* a character of k above xil *)
  SUBGOAL_THEN
   `?chi0:orbe_ak->complex.
      chi0 IN cbd_norm_characters (k:A ring,l:B ring) h xil`
  (X_CHOOSE_THEN `chi0:orbe_ak->complex` ASSUME_TAC) THENL
   [ORBE_ISPECL_TAC ["k"; "l"; "h"; "sg"; "xil"] ORB_XI_SUM THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `~(extension_degree (k:A ring,l:B ring) h = 0)` THEN
    MESON_TAC[HAS_SIZE; CARD_CLAUSES; MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  (* representatives, norm representatives, domains *)
  USE_THEN "cyc" (fun th -> MP_TAC(MATCH_MP ORBE_REPRESENTATIVES th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `rl:B^2^2->bool`
   (X_CHOOSE_THEN `rk:A^2^2->bool` (X_CHOOSE_THEN `nr:B^2^2->A^2^2`
     (ORBE_LABELS_TAC
       ["rls"; "rlu"; "rks"; "rku"; "nrk"; "inj"; "img"; "rlc"])))) THEN
  USE_THEN "mk" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  USE_THEN "ml" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  ORBE_ISPECL_TAC ["k"; "alphak"; "betak"; "s0k"] ORBE_DOMAINS_LOWER THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dsk:A^2^2->orbe_ak^2^2->bool`
   (LABEL_TAC "dk")) THEN
  ORBE_ISPECL_TAC ["l"; "sg"; "alphal"; "betal"; "s0l"]
   ORBE_DOMAINS_UPPER THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dsl:B^2^2->orbe_al^2^2->bool`
   (LABEL_TAC "dl")) THEN
  (* the upper side as a sum over rl *)
  ORBE_ISPECL_TAC ["l"; "xil"] HECKE_CHARACTER_PRINCIPAL_INVARIANT THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ORBE_ISPECL_TAC
   ["k"; "l"; "h"; "sg"; "alphal"; "betal"; "s0l"; "nuzl"; "omegal";
    "xil"; "ph"; "rl"; "dsl"] ORB_UNFOLD_UPPER THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `r:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "dl" MATCH_MP_TAC THEN USE_THEN "rlc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  (* the sum of the lower sides as a sum over rk *)
  ORBE_ISPECL_TAC
   ["k"; "l"; "h"; "sg"; "alphak"; "betak"; "s0k"; "nuzk"; "omegak";
    "xil"; "chi0"; "f"; "rk"; "dsk"] ORB_LOWER_NORM_SUM THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "dk" MATCH_ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sumk") SUBST1_TAC)] THEN
  (* the two sums compared along nr *)
  MATCH_MP_TAC ORBE_USUM_COMPARE THEN
  EXISTS_TAC `nr:B^2^2->A^2^2` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "sumk" ACCEPT_TAC;
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    ORBE_USE_THEN "nrk" [`d:B^2^2`] (ACCEPT_TAC o CONJUNCT1);
    USE_THEN "inj" ACCEPT_TAC;
    ALL_TAC;
    ALL_TAC] THENL
   [(* the lower terms outside the image of nr vanish *)
    X_GEN_TAC `r:A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN BETA_TAC THEN
    SUBGOAL_THEN `(r:A^2^2) IN gl2_elliptic_cell k` ASSUME_TAC THENL
     [USE_THEN "rks" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "dk" (STRIP_ASSUME_TAC o SPEC `r:A^2^2`) THEN
    MATCH_MP_TAC ORB_CLASS_VANISH THEN
    ORBE_EXISTS_TAC
     ["sg"; "alphak"; "betak"; "s0k"; "omegak"; "xil"; "s1"; "ph"] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    UNDISCH_TAC `~((r:A^2^2) IN IMAGE (nr:B^2^2->A^2^2) rl)` THEN
    REWRITE_TAC[] THEN USE_THEN "img" MATCH_MP_TAC THEN
    EXISTS_TAC `d:B^2^2` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* the weights agree and the terms are compared *)
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
    ORBE_USE_THEN "nrk" [`d:B^2^2`] STRIP_ASSUME_TAC THEN
    ORBE_USE_THEN "rlc" [`d:B^2^2`] ASSUME_TAC THEN
    SUBGOAL_THEN `(nr:B^2^2->A^2^2) d IN gl2_elliptic_cell k`
    ASSUME_TAC THENL
     [USE_THEN "rks" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ORBE_USE_THEN "dl" [`d:B^2^2`] STRIP_ASSUME_TAC THEN
    USE_THEN "dk" (STRIP_ASSUME_TAC o SPEC `(nr:B^2^2->A^2^2) d`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
        `(nr:B^2^2->A^2^2) d`; `d:B^2^2`] ORBE_WEIGHT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC];
      USE_THEN "cmp" MATCH_MP_TAC THEN ORBE_EXISTS_TAC ["s1"] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* PART 3. The statements ORB_ELLIPTIC and ORB_NORM_CLASS_IMAGE.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ORB_ELLIPTIC: finite sums of matching pure tensors. Both sides are        *)
(* additive on test functions (ORB_TWISTED_ELLIPTIC_SIDE_VSUM,               *)
(* ORB_ELLIPTIC_SIDE_VSUM), and the set of the characters is finite          *)
(* (ORB_FINITE_XI).                                                          *)
(* ------------------------------------------------------------------------- *)

let ORB_ELLIPTIC = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
   alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul
     ==> ?c. ~(c = Cx(&0)) /\
             !s1 ph f.
                s SUBSET s1 /\
                cbd_matching (k,l) h sg (cbd_ktypes k) (cbd_ktypes l)
                  Uk Ul s1 ph f
                ==> cbd_twisted_elliptic_side (k,l) h sg s0l nuzl omegal
                      xil ph =
                    c * vsum (cbd_norm_characters (k,l) h xil)
                          (\xi. cbd_elliptic_side k s0k nuzk omegak
                                 xi f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP ORB_ELLIPTIC_PURE th) THEN
                       STRIP_ASSUME_TAC th) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pure")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[cbd_matching] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "terms")
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `number_field (k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_cyclic_extension (k:A ring,l:B ring) h sg` THEN
    SIMP_TAC[cbd_cyclic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(cbd_norm_characters (k:A ring,l:B ring) h xil)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ORB_FINITE_XI THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the twisted side of the sum *)
  ORBE_ISPECL_TAC
   ["k"; "l"; "h"; "sg"; "alphal"; "betal"; "s0l"; "nuzl"; "omegal"; "xil";
    "m"; "pj"] ORB_TWISTED_ELLIPTIC_SIDE_VSUM THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(fun jm ->
      USE_THEN "terms" (fun th -> MP_TAC(MATCH_MP th jm))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[cbd_pure_test_fn_above] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_THEN SUBST1_TAC] THEN
  (* each term by the statement for pure tensors *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {j | j < (m:num)}
      (\j. c * vsum (cbd_norm_characters (k:A ring,l:B ring) h xil)
                 (\chi. cbd_elliptic_side k s0k nuzk omegak chi (fj j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pure" MATCH_MP_TAC THEN
    EXISTS_TAC `s1:(A->bool)->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\(j:num) chi. cbd_elliptic_side (k:A ring) s0k nuzk omegak chi (fj j)`;
    `{j:num | j < m}`;
    `cbd_norm_characters (k:A ring,l:B ring) h xil`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN GEN_TAC THEN
  REWRITE_TAC[cbd_norm_characters; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN
  ORBE_ISPECL_TAC
   ["k"; "alphak"; "betak"; "s0k"; "nuzk"; "omegak"; "x"; "m"; "fj"]
   ORB_ELLIPTIC_SIDE_VSUM THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(fun jm ->
      USE_THEN "terms" (fun th -> MP_TAC(MATCH_MP th jm))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* End of the file: the type abbreviations of this file are removed, the     *)
(* interface and type_invention_error are restored.                          *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "orbe_ak";;
remove_type_abbrev "orbe_al";;
the_interface := cbd_orb_elliptic_saved_interface;;
type_invention_error := cbd_orb_elliptic_saved_tie;;
