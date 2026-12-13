(* ========================================================================= *)
(* cbd_lp_unique.ml -- uniqueness of the designated partner at an unramified *)
(* prime (Langlands-Tunnell).                                                *)
(*                                                                           *)
(* LP_PARTNER_UNIQUE: for a cyclic extension l/k of number fields of prime   *)
(*   degree (cbd_cyclic_extension), a nonzero prime v of k unramified in l,  *)
(*   and a spherical function x on GL2 of the fibre ring above v, two        *)
(*   spherical functions y, y' on GL2(K_v) that both match x                 *)
(*   (cbd_local_partner: are_matching_local, FLT/unitfactor.ml) are          *)
(*   equal.                                                                  *)
(*                                                                           *)
(* The proof. The matching predicate (are_matching_on, FLT/                  *)
(* archadelic.ml) is an implication from the existence of orbital integrals, *)
(* so the two sides have to be exhibited.                                    *)
(* 1. For exponents k1 <= k2 and a uniformizer pv of O_v take the regular    *)
(*    diagonal element c = diag(pv^k1,(1 + pv) pv^k2)                        *)
(*    (CBDLP2U_DIAGONAL_ELEMENT). Its centralizer is a closed subgroup of    *)
(*    GL2(K_v), and every closed subgroup of GL_N of the completion has a    *)
(*    Haar measure (GENERAL_LINEAR_ADIC_COMPLETION_CLOSED_SUBGROUP_HAAR_     *)
(*    EXISTS and CLOSED_IN_GROUP_CENTRALIZER_SING of FLT/                    *)
(*    cbd_orb_measure.ml); so a Haar measure nu1 of the centralizer exists   *)
(*    (CBDLP2U_CENTRALIZER_HAAR).                                            *)
(* 2. The orbital integrals of y and y' at c for local_haar and nu1 exist    *)
(*    and are F * CT(y)(k1,k2), F * CT(y')(k1,k2) with the same factor F     *)
(*    (GL2_ORBITAL_INTEGRAL_DIAGONAL of FLT/cbd_inert_hyperbolic.ml,         *)
(*    conjugator 1; CT = gl2_hecke_constant_term), and F is not 0            *)
(*    (CBDLP2U_ORBITAL_FACTOR_NONZERO).                                      *)
(* 3. They are equal (ARE_MATCHING_ON_ORBITAL_INTEGRAL_EQ): either the       *)
(*    twisted side of the first clause of matching exists for c and nu1,     *)
(*    and both integrals are the twisted orbital integral of x, or c is not  *)
(*    a norm and both are 0 by the second clause. Above a prime with more    *)
(*    than one prime of l the twisted side is the theorem                    *)
(*    LS_SPLIT_TWISTED_ORBITAL_EXISTS of FLT/cbd_split_section.ml            *)
(*    (the split primes). Above a prime with one                             *)
(*    prime of l the place is an unramified cyclic extension of complete     *)
(*    discrete valuation rings (INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION) *)
(*    and CBDLP2U_UNRAMIFIED_TWISTED_OR_NOT_NORM applies: if c is the norm   *)
(*    of d up to a conjugator y, then it is the norm of d1 = y^-1 d s(y),    *)
(*    the twisted centralizer of d1 is the image of the centralizer of c     *)
(*    (UNRAMIFIED_TWISTED_CENTRALIZER), the image of nu1 is a Haar measure   *)
(*    of it because GL2(K_v) -> GL2 of the fibre ring is a topological       *)
(*    embedding (EMBEDDING_MAP_GENERAL_LINEAR_RING_MATRIX_MAP,               *)
(*    CBDLP2U_COMPLETION_FIBRE_HOM_EMBEDDING), it is coupled to nu1          *)
(*    (TWISTED_COUPLED_PUSHFORWARD), and the twisted orbital integral of x   *)
(*    at d1 exists (UNRAMIFIED_TWISTED_ORBITAL_INTEGRAL_DIAGONAL).           *)
(* 4. So CT(y) = CT(y') at all (k1,k2), k1 <= k2                             *)
(*    (CBDLP2U_PARTNER_CONSTANT_TERM), and a Hecke function all of whose     *)
(*    constant terms at these exponents vanish is 0                          *)
(*    (GL2_HECKE_CONSTANT_TERM_EQ_0: the matrix of                           *)
(*    GL2_HECKE_CONSTANT_TERM_BASIS is unitriangular).                       *)
(*                                                                           *)
(* The first part of the file holds the general lemmas.                      *)
(* ========================================================================= *)

let cbd_lp_unique_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_measure.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_matching.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_section.ml";;
needs "Library/galois_lemmas.ml";;
type_invention_error := true;;

let cbd_lp_unique_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tools.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* A goal that is a conjunction (disjunction) of assumptions, up to alpha    *)
(* conversion (the tactic cbdm_asm_tac of FLT/cbd_inert_matching.ml).        *)

let cbdlp2u_asm_tac : tactic =
  fun (asl,w) ->
    let ths = map snd asl in
    let rec cp tm =
      try find (fun th -> aconv (concl th) tm) ths
      with Failure _ ->
        if is_conj tm then CONJ (cp (lhand tm)) (cp (rand tm))
        else if is_disj tm then
          (try DISJ1 (cp (lhand tm)) (rand tm)
           with Failure _ -> DISJ2 (lhand tm) (cp (rand tm)))
        else failwith "cbdlp2u_asm_tac" in
    ACCEPT_TAC (cp w) (asl,w);;

(* Membership in the carrier of a group for products, inverses and images    *)
(* under maps whose closure is among the assumptions (cbdm_mem_tac).         *)

let rec cbdlp2u_mem_tac : tactic =
  fun g ->
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN cbdlp2u_mem_tac) ORELSE
    (MATCH_MP_TAC GROUP_INV THEN cbdlp2u_mem_tac) ORELSE
    (FIRST_ASSUM MATCH_MP_TAC THEN cbdlp2u_mem_tac)) g;;

(* Use an implication whose antecedent consists of assumptions.              *)

let cbdlp2u_use (th:thm) : tactic =
  MP_TAC th THEN ANTS_TAC THENL [cbdlp2u_asm_tac; ALL_TAC];;

(* SIMP_TAC with the given theorems and the assumptions that are neither     *)
(* equations nor quantified nor negated (no rewriting with the equations     *)
(* that define a, b, c0, c).                                                 *)

let cbdlp2u_plain_simp_tac (ths:thm list) : tactic =
  fun (asl,w) ->
    let plain = filter (fun th ->
      let t = concl th in
      not(is_eq t) && not(is_forall t) && not(is_neg t)) (map snd asl) in
    SIMP_TAC (ths @ plain) (asl,w);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The pushforward of a Haar measure of a subgroup along a monomorphism of   *)
(* groups that is a topological embedding is a Haar measure of the image.    *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_SUBGROUP_EMBEDDING = prove
 (`!(G:A group) (G':B group) (top:A topology) (top':B topology) (f:A->B)
    (H:A->bool) (nu:A measure_space).
        group_monomorphism (G,G') f /\ embedding_map (top,top') f /\
        topspace top = group_carrier G /\ H subgroup_of G /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu
        ==> haar_measure (subgroup_generated G' (IMAGE f H))
              (subtopology top' (IMAGE f H))
              (pushforward_measure f (IMAGE f H) nu)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `IMAGE (f:A->B) H subgroup_of G'` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (G:A group) H`;
    `subgroup_generated (G':B group) (IMAGE (f:A->B) H)`;
    `subtopology (top:A topology) H`;
    `subtopology (top':B topology) (IMAGE (f:A->B) H)`;
    `f:A->B`; `nu:A measure_space`] HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  UNDISCH_TAC `embedding_map (top,top') (f:A->B)` THEN
  REWRITE_TAC[embedding_map] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`H:A->bool`; `IMAGE (f:A->B) H`]
     (MATCH_MP (REWRITE_RULE[IMP_CONJ] HOMEOMORPHIC_MAP_SUBTOPOLOGIES)
               th)) THEN
    MP_TAC(MATCH_MP HOMEOMORPHIC_IMP_SURJECTIVE_MAP th)) THEN
  ASM_REWRITE_TAC[SUBTOPOLOGY_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) (group_carrier G) INTER IMAGE f H = IMAGE f H`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `h SUBSET c ==> IMAGE (f:A->B) c INTER IMAGE f h = IMAGE f h`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `h SUBSET c /\ IMAGE f c = t INTER IMAGE f c
    ==> IMAGE (f:A->B) (c INTER h) = (t INTER IMAGE f c) INTER IMAGE f h`) THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A map into a product space all of whose components are continuous and     *)
(* one of whose components is an embedding is an embedding.                  *)
(* ------------------------------------------------------------------------- *)

let EMBEDDING_MAP_INTO_PRODUCT_TOPOLOGY = prove
 (`!(top:A topology) (tops:K->B topology) (s:K->bool) (f:A->K->B) (i:K).
        continuous_map (top,product_topology s tops) f /\ i IN s /\
        embedding_map (top,tops i) (\x. f x i)
        ==> embedding_map (top,product_topology s tops) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[embedding_map; HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:B->A` MP_TAC))) THEN
  REWRITE_TAC[homeomorphic_maps; TOPSPACE_SUBTOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  EXISTS_TAC `\y:K->B. (e:B->A) (y i)` THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET_REFL;
              TOPSPACE_SUBTOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `(\y:K->B. (e:B->A) (y i)) = e o (\y. y i)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology ((tops:K->B topology) i)
                 (IMAGE (\x:A. (f:A->K->B) x i) (topspace top))` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IMP_CONJ; IN_INTER] THEN
    X_GEN_TAC `y:K->B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism that is a topological embedding induces a topological *)
(* embedding of the general linear groups (for the topologies generated by   *)
(* the entries of a matrix and of its inverse).                              *)
(* The statement, up to the order of its hypotheses, of the theorem          *)
(* CBDLOC_EMBEDDING_MAP_GENERAL_LINEAR_MATRIX_MAP of                         *)
(* FLT/cbd_bad_localpair.ml, a file that this one does not load.             *)
(* ------------------------------------------------------------------------- *)

let EMBEDDING_MAP_GENERAL_LINEAR_RING_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) (top:A topology) (top':B topology) (j:A->B).
        ring_homomorphism (r,r') j /\
        topspace top = ring_carrier r /\ topspace top' = ring_carrier r' /\
        embedding_map (top,top') j
        ==> embedding_map
             (general_linear_topology r top:(A^N^N)topology,
              general_linear_topology r' top')
             (ring_matrix_map j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[embedding_map; HOMEOMORPHIC_MAP_MAPS; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `j1:B->A` THEN
  ASM_REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
                  TOPSPACE_SUBTOPOLOGY; SUBSET_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cj") (CONJUNCTS_THEN2
   (LABEL_TAC "cj1") (CONJUNCTS_THEN2 (LABEL_TAC "inv") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!m:A^N^N. m IN group_carrier(general_linear_group r)
              ==> ring_matrix r m /\
                  ring_matrix_map (j:A->B) m IN
                  group_carrier(general_linear_group r') /\
                  ring_matrix_map (j1:B->A) (ring_matrix_map j m) = m /\
                  ring_matrix_inv r' (ring_matrix_map j m) =
                  ring_matrix_map j (ring_matrix_inv r m)`
  (LABEL_TAC "gl") THENL
   [X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix r (m:A^N^N)` ASSUME_TAC THENL
     [UNDISCH_TAC `(m:A^N^N) IN group_carrier(general_linear_group r)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:A->B`; `m:A^N^N`]
        RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `\x:A. x`; `j1:B->A`; `j:A->B`; `m:A^N^N`]
        RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_ID];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_map (j1:B->A):B^N^N->A^N^N` THEN
  REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              SUBSET_REFL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC;
    X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_INTER; IMP_CONJ] THEN GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `m:A^N^N` THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`subtopology (general_linear_topology r' top':(B^N^N)topology)
       (IMAGE (ring_matrix_map (j:A->B))
              (group_carrier(general_linear_group r:(A^N^N)group)))`;
    `r:A ring`; `top:A topology`;
    `ring_matrix_map (j1:B->A):B^N^N->A^N^N`]
   CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  SUBGOAL_THEN
   `!P. (!m:A^N^N. m IN group_carrier(general_linear_group r)
                   ==> P(ring_matrix_map (j:A->B) m))
        ==> !y. y IN group_carrier(general_linear_group r') INTER
                     IMAGE (ring_matrix_map j)
                           (group_carrier(general_linear_group r))
                ==> P y`
  (LABEL_TAC "img") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[IN_INTER; IMP_CONJ; FORALL_IN_IMAGE] THEN
    GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`y:B^N^N`,`y:B^N^N`) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "img" MATCH_MP_TAC THEN X_GEN_TAC `m:A^N^N` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:A^N^N. m IN group_carrier(general_linear_group r)
              ==> m$a$b IN ring_carrier r /\
                  (ring_matrix_inv r m)$a$b IN ring_carrier r`
  (LABEL_TAC "ent") THENL
   [X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "gl" (MP_TAC o SPEC `m:A^N^N`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1);
      MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_INV)] THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    SUBGOAL_THEN `(\x:B^N^N. (j1:B->A) (x$a$b)) = j1 o (\x. x$a$b)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology (top':B topology)
                 (IMAGE (j:A->B) (ring_carrier r))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      USE_THEN "img" MATCH_MP_TAC THEN X_GEN_TAC `m:A^N^N` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x:B^N^N. (j1:B->A) ((ring_matrix_inv r' x)$a$b)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      USE_THEN "img" MATCH_MP_TAC THEN X_GEN_TAC `m:A^N^N` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
      SUBGOAL_THEN
       `(\x:B^N^N. (j1:B->A) ((ring_matrix_inv r' x)$a$b)) =
        j1 o (\x. (ring_matrix_inv r' x)$a$b)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `subtopology (top':B topology)
                   (IMAGE (j:A->B) (ring_carrier r))` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        USE_THEN "img" MATCH_MP_TAC THEN X_GEN_TAC `m:A^N^N` THEN
        DISCH_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* A finite nonempty set has an element at which an integer valued function  *)
(* is minimal. The statement of FINITE_INT_MIN_EXISTS of                     *)
(* FLT/curvebcalgclosed.ml, a file that this one does not load.              *)
(* ------------------------------------------------------------------------- *)

let FINITE_INT_MINIMAL_ELEMENT = prove
 (`!(f:A->int) s.
        FINITE s /\ ~(s = {})
        ==> ?a. a IN s /\ !b. b IN s ==> f a <= f b`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  ASM_CASES_TAC `s:A->bool = {}` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[IN_SING] THEN MESON_TAC[INT_LE_REFL];
    REWRITE_TAC[IN_INSERT] THEN
    SMT_TAC[INT_LE_TOTAL; INT_LE_TRANS; INT_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke functions: a linear functional that is the delta function of an     *)
(* index i0 on the members e i of a family that occur in a finite linear     *)
(* combination f takes the value "coefficient of e i0" at f; a combination   *)
(* with zero coefficients is 0.                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_LINEAR_COMBINATION_DELTA = prove
 (`!(G:A group) (u:A->bool) (r0:X ring) (L1:(A->X)->X) (c:K->X)
    (e:K->A->X) (w:K->bool) (i0:K) (f:A->X).
        (!f1 f2. f1 IN hecke_functions G u r0 /\
                 f2 IN hecke_functions G u r0
                 ==> L1(\x. ring_add r0 (f1 x) (f2 x)) =
                     ring_add r0 (L1 f1) (L1 f2)) /\
        (!a f. a IN ring_carrier r0 /\ f IN hecke_functions G u r0
               ==> L1(\x. ring_mul r0 a (f x)) = ring_mul r0 a (L1 f)) /\
        (!f. f IN hecke_functions G u r0 ==> L1 f IN ring_carrier r0) /\
        (!i. i IN w ==> e i IN hecke_functions G u r0) /\
        (!i. c i IN ring_carrier r0) /\
        (!i. ~(i IN w) ==> c i = ring_0 r0) /\
        FINITE {i | ~(c i = ring_0 r0)} /\
        f = (\x. ring_sum r0 w (\i. ring_mul r0 (c i) (e i x))) /\
        (!i. i IN w /\ ~(c i = ring_0 r0)
             ==> L1(e i) = if i = i0 then ring_1 r0 else ring_0 r0)
        ==> L1 f = c i0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->X) =
    (\x. ring_sum r0 {i:K | ~(c i = ring_0 r0)}
           (\i. ring_mul r0 (c i) (e i x)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `u:A->bool`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `r0:X ring`; `L1:(A->X)->X`;
    `{i:K | ~((c:K->X) i = ring_0 r0)}`; `c:K->X`; `e:K->A->X`]
   CBDH_HECKE_LINEAR_RING_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum r0 {i:K | ~(c i = ring_0 r0)}
      (\i. if i = i0 then (c:K->X) i0 else ring_0 r0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:K) IN w` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(c:K->X) i0 = ring_0 r0` THEN ASM_REWRITE_TAC[]]);;

let HECKE_LINEAR_COMBINATION_0 = prove
 (`!(G:A group) (u:A->bool) (r0:X ring) (c:K->X) (e:K->A->X) (w:K->bool).
        (!i. i IN w ==> e i IN hecke_functions G u r0) /\
        (!i. c i = ring_0 r0)
        ==> (\x. ring_sum r0 w (\i. ring_mul r0 (c i) (e i x))) =
            (\x. ring_0 r0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:K` THEN
  REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
  MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `u:A->bool`] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The constant term is injective on the spherical Hecke algebra of GL2 of   *)
(* a discrete valuation ring with finite residue field: a Hecke function     *)
(* all of whose constant terms at the exponents (m,r), m <= r, vanish is 0   *)
(* (the matrix of GL2_HECKE_CONSTANT_TERM_BASIS is unitriangular: among the  *)
(* cells that occur in the function take one with the least first exponent). *)
(* ------------------------------------------------------------------------- *)

let GL2_HECKE_CONSTANT_TERM_EQ_0 =
  let cell =
   `\mn:int#int.
       hecke_indicator (general_linear_group (L:A ring))
         (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring))))
         (r0:X ring)
         (group_mul (general_linear_group L)
           (group_zpow (general_linear_group L)
             (ring_mat2 (h (p:B)) (ring_0 L) (ring_0 L) (ring_1 L)) (FST mn))
           (group_zpow (general_linear_group L)
             (ring_mat2 (ring_1 L) (ring_0 L) (ring_0 L) (h p)) (SND mn)))`
  and wedge = `{mn:int#int | FST mn <= SND mn}`
  and gl = `general_linear_group (L:A ring):(A^2^2)group`
  and uu = `IMAGE (ring_matrix_map (h:B->A))
                  (group_carrier(general_linear_group (R:B ring))):
            A^2^2->bool` in
  prove
   (`!(R:B ring) (L:A ring) (h:B->A) (p:B) (r0:X ring) (f:A^2^2->X).
        DVR R /\ field_of_fractions (R,L) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        f IN hecke_functions (general_linear_group L)
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) r0 /\
        (!m r. m <= r
               ==> gl2_hecke_constant_term L
                     (IMAGE (ring_matrix_map h)
                            (group_carrier(general_linear_group R)))
                     (h p) r0 f (m,r) = ring_0 r0)
        ==> f = (\x. ring_0 r0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "ctz" (last l)) THEN
    MP_TAC(ISPECL [`R:B ring`; `L:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
      GL2_EXISTS_BASIS_HECKE_INDICATOR_ZPOW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
      EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ind")
      (MP_TAC o SPEC `f:A^2^2->X`)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int#int->X` MP_TAC o EXISTENCE) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (CONJUNCTS_THEN2
     (LABEL_TAC "coff") (CONJUNCTS_THEN2 (LABEL_TAC "cfin")
       (LABEL_TAC "feq")))) THEN
    ASM_CASES_TAC `!mn:int#int. (c:int#int->X) mn = ring_0 r0` THENL
     [USE_THEN "feq" SUBST1_TAC THEN
      MP_TAC(ISPECL [gl; uu; `r0:X ring`; `c:int#int->X`; cell; wedge]
        HECKE_LINEAR_COMBINATION_0) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    MP_TAC(ISPECL
     [`FST:int#int->int`; `{mn:int#int | ~((c:int#int->X) mn = ring_0 r0)}`]
     FINITE_INT_MINIMAL_ELEMENT) THEN
    USE_THEN "cfin" (fun th ->
      REWRITE_TAC[th; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM; FST] THEN
    MAP_EVERY X_GEN_TAC [`m0:int`; `k0:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "min")) THEN
    SUBGOAL_THEN `(m0:int) <= k0` ASSUME_TAC THENL
     [USE_THEN "coff" (MP_TAC o SPEC `(m0:int,k0:int)`) THEN
      REWRITE_TAC[FST; SND] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      CONV_TAC TAUT;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `L:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
      CBDH_CONSTANT_TERM_CLAUSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "ctadd" (el 1 (CONJUNCTS th)) THEN
      LABEL_TAC "ctmul" (el 2 (CONJUNCTS th))) THEN
    MP_TAC(ISPECL
     [gl; uu; `r0:X ring`;
      `\f':A^2^2->X.
          gl2_hecke_constant_term (L:A ring)
            (IMAGE (ring_matrix_map (h:B->A))
                   (group_carrier(general_linear_group (R:B ring))))
            (h (p:B)) (r0:X ring) f' (m0:int,k0:int)`;
      `c:int#int->X`; cell; wedge; `(m0:int,k0:int)`; `f:A^2^2->X`]
     HECKE_LINEAR_COMBINATION_DELTA) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[CBDH_CONSTANT_TERM_IN_CARRIER; IN_ELIM_THM] THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `r:int`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`R:B ring`; `L:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
        `m:int`; `r:int`; `m0:int`; `k0:int`]
       GL2_HECKE_CONSTANT_TERM_BASIS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(INT_ARITH
       `(m0:int) <= m /\ m <= r /\ m0 <= k0
        ==> (m0 + k0 = m + r /\ m <= m0 /\ m0 <= r <=>
             m = m0 /\ r = k0)`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "min" MATCH_MP_TAC THEN
        EXISTS_TAC `r:int` THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_CASES_TAC `m:int = m0 /\ r:int = k0` THEN
      ASM_REWRITE_TAC[RING_OF_NUM_1];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    USE_THEN "ctz" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(m0:int) <= k0`)]) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure of a closed subgroup H is finite and not zero on the       *)
(* intersection of H with a compact open subgroup.                           *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_SUBGROUP_INTER_COMPACT_OPEN = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (u:A->bool)
    (nu:A measure_space).
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        H subgroup_of G /\ closed_in top H /\
        u subgroup_of G /\ open_in top u /\ compact_in top u
        ==> (H INTER u) IN measure_finite nu /\
            ~(measure_value nu (H INTER u) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_SIMP_TAC[COMPACT_IN_SUBTOPOLOGY; CLOSED_INTER_COMPACT_IN;
                 INTER_SUBSET];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (G:A group) H`; `subtopology (top:A topology) H`;
      `nu:A measure_space`; `(H:A->bool) INTER u`] HAAR_MEASURE_OPEN_POS) THEN
    ASM_SIMP_TAC[OPEN_IN_SUBTOPOLOGY_INTER_OPEN; measure_null] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[IN_SUBGROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Two functions that match the same function (are_matching_on) have the     *)
(* same orbital integrals at a regular element c for which the twisted side  *)
(* of the first clause of matching exists, or which is not a norm.           *)
(* ------------------------------------------------------------------------- *)

let ARE_MATCHING_ON_ORBITAL_INTEGRAL_EQ = prove
 (`!(rk:A ring) (topk:A topology) (rl:B ring) (topl:B topology) (j:A->B)
    (s:B->B) (n:num) (mul2:(B^2^2)measure_space)
    (muk2:(A^2^2)measure_space) (psi:B^2^2->complex)
    (f1:A^2^2->complex) (f2:A^2^2->complex) (c:A^2^2)
    (nu1:(A^2^2)measure_space) (v1:complex) (v2:complex).
        are_matching_on rk topk rl topl j s n mul2 muk2 psi f1 /\
        are_matching_on rk topk rl topl j s n mul2 muk2 psi f2 /\
        c IN group_carrier(general_linear_group rk) /\
        gl2_regular_semisimple rk c /\
        haar_measure
          (subgroup_generated (general_linear_group rk)
             (group_centralizer (general_linear_group rk) {c}))
          (subtopology (general_linear_topology rk topk)
             (group_centralizer (general_linear_group rk) {c})) nu1 /\
        ((?d y nu2 z.
            d IN group_carrier(general_linear_group rl) /\
            gl2_regular_semisimple rl
              (sigma_norm_pow (general_linear_group rl)
                 (ring_matrix_map s) n d) /\
            y IN group_carrier(general_linear_group rl) /\
            ring_matrix_map j c =
            group_mul (general_linear_group rl)
              (group_inv (general_linear_group rl) y)
              (group_mul (general_linear_group rl)
                 (sigma_norm_pow (general_linear_group rl)
                    (ring_matrix_map s) n d) y) /\
            haar_measure
              (subgroup_generated (general_linear_group rl)
                 {t | t IN group_carrier(general_linear_group rl) /\
                      group_mul (general_linear_group rl)
                        (group_mul (general_linear_group rl) t d)
                        (group_inv (general_linear_group rl)
                           (ring_matrix_map s t)) = d})
              (subtopology (general_linear_topology rl topl)
                 {t | t IN group_carrier(general_linear_group rl) /\
                      group_mul (general_linear_group rl)
                        (group_mul (general_linear_group rl) t d)
                        (group_inv (general_linear_group rl)
                           (ring_matrix_map s t)) = d}) nu2 /\
            twisted_coupled (general_linear_group rl) (ring_matrix_map j)
              y nu1 nu2 /\
            is_twisted_orbital_integral_on (general_linear_group rl)
              (general_linear_topology rl topl) (ring_matrix_map s) d
              mul2 nu2 psi z) \/
         ~(?d y. d IN group_carrier(general_linear_group rl) /\
                 y IN group_carrier(general_linear_group rl) /\
                 ring_matrix_map j c =
                 group_mul (general_linear_group rl)
                   (group_inv (general_linear_group rl) y)
                   (group_mul (general_linear_group rl)
                      (sigma_norm_pow (general_linear_group rl)
                         (ring_matrix_map s) n d) y))) /\
        is_orbital_integral_on (general_linear_group rk)
          (general_linear_topology rk topk) c muk2 nu1 f1 v1 /\
        is_orbital_integral_on (general_linear_group rk)
          (general_linear_topology rk topk) c muk2 nu1 f2 v2
        ==> v1 = v2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[are_matching_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2"))
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2"))
     STRIP_ASSUME_TAC)) THENL
   [USE_THEN "a1" (MP_TAC o SPECL
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v1:complex`; `z:complex`]) THEN
    ANTS_TAC THENL [cbdlp2u_asm_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "b1" (MP_TAC o SPECL
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v2:complex`; `z:complex`]) THEN
    ANTS_TAC THENL [cbdlp2u_asm_tac; DISCH_THEN ACCEPT_TAC];
    USE_THEN "a2" (MP_TAC o SPECL
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v1:complex`]) THEN
    ANTS_TAC THENL [cbdlp2u_asm_tac; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "b2" (MP_TAC o SPECL
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v2:complex`]) THEN
    ANTS_TAC THENL [cbdlp2u_asm_tac; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The image of a measure under a map f into a group is coupled to it for    *)
(* the conjugator 1 (twisted_coupled, FLT/archadelic.ml).                    *)
(* ------------------------------------------------------------------------- *)

let TWISTED_COUPLED_PUSHFORWARD = prove
 (`!(G:B group) (f:A->B) (H:B->bool) (nu:A measure_space).
        (!x. x IN measure_carrier nu ==> f x IN H) /\
        H SUBSET group_carrier G
        ==> twisted_coupled G f (group_id G) nu (pushforward_measure f H nu)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twisted_coupled] THEN
  MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!y:B. y IN H ==> y IN group_carrier G) /\
    (!x:A. x IN measure_carrier nu ==> (f:A->B) x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_ID]);;

(* ========================================================================= *)
(* The proof: local lemmas (prefix CBDLP2U_).                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The regular diagonal elements at which the orbital integrals are taken:   *)
(* over a discrete valuation ring R with field of fractions L and            *)
(* uniformizer p, for k1 <= k2 the elements a = p^k1 and b = (1 + p) p^k2    *)
(* are distinct, b = a c0 with c0 = (1 + p) p^(k2 - k1) in R and 1 - c0      *)
(* nonzero, and diag(a,b) is a regular semisimple element of GL2(L) (the     *)
(* data of GL2_ORBITAL_INTEGRAL_DIAGONAL, FLT/cbd_inert_hyperbolic.ml).      *)
(* ------------------------------------------------------------------------- *)

let CBDLP2U_DIAGONAL_ELEMENT = prove
 (`!(R:B ring) (L:A ring) (h:B->A) (p:B) (k1:int) (k2:int) (a:A) (b:A)
    (c0:B).
        DVR R /\ field_of_fractions (R,L) h /\ ring_irreducible R p /\
        k1 <= k2 /\
        a = ring_mul L (h (ring_1 R))
              (group_zpow (unit_group L) (h p) k1) /\
        b = ring_mul L (h (ring_add R (ring_1 R) p))
              (group_zpow (unit_group L) (h p) k2) /\
        c0 = ring_mul R (ring_add R (ring_1 R) p)
               (ring_pow R p (num_of_int (k2 - k1)))
        ==> ring_unit R (ring_1 R) /\
            ring_unit R (ring_add R (ring_1 R) p) /\
            c0 IN ring_carrier R /\
            b = ring_mul L a (h c0) /\
            ~(a = b) /\
            ~(ring_sub R (ring_1 R) c0 = ring_0 R) /\
            ring_mat2 a (ring_0 L) (ring_0 L) b IN
            group_carrier(general_linear_group L) /\
            gl2_regular_semisimple L (ring_mat2 a (ring_0 L) (ring_0 L) b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l] THEN
    MAP_EVERY SUBST1_TAC [el 4 l; el 5 l; el 6 l]) THEN
  MP_TAC(ISPECL [`R:B ring`; `L:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l; el 4 l]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l]) THEN
  ABBREV_TAC `u2 = ring_add R (ring_1 R) (p:B)` THEN
  ABBREV_TAC `en = num_of_int(k2 - k1)` THEN
  ABBREV_TAC `ez = ring_mul R u2 (ring_pow R (p:B) en)` THEN
  SUBGOAL_THEN `ring_unit R (u2:B)` ASSUME_TAC THENL
   [EXPAND_TAC "u2" THEN MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `DVR (R:B ring)` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u2:B) IN ring_carrier R /\ (h:B->A) u2 IN ring_carrier L /\
    h (ring_1 R) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ez:B) IN ring_carrier R` ASSUME_TAC THENL
   [EXPAND_TAC "ez" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:int. group_zpow (unit_group L) ((h:B->A) p) i IN ring_carrier L /\
            ~(group_zpow (unit_group L) (h p) i = ring_0 L)`
  (LABEL_TAC "zu") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group (L:A ring)`; `(h:B->A) p`; `i:int`]
      GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC
   `ea = ring_mul L ((h:B->A) (ring_1 R))
          (group_zpow (unit_group L) (h p) k1)` THEN
  ABBREV_TAC
   `eb = ring_mul L ((h:B->A) u2) (group_zpow (unit_group L) (h p) k2)` THEN
  W(fun (asl,_) ->
    let th = REWRITE_RULE (RING_UNIT_1 :: map snd asl)
      (ISPECL [`R:B ring`; `L:A ring`; `h:B->A`; `p:B`; `ring_1 R:B`;
               `k1:int`] DVR_UNIT_MUL_UNIFORMIZER_ZPOW) in
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "va" (CONJUNCT2(CONJUNCT2 th))) THEN
  W(fun (asl,_) ->
    let th = REWRITE_RULE (map snd asl)
      (ISPECL [`R:B ring`; `L:A ring`; `h:B->A`; `p:B`; `u2:B`;
               `k2:int`] DVR_UNIT_MUL_UNIFORMIZER_ZPOW) in
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "vb" (CONJUNCT2(CONJUNCT2 th))) THEN
  SUBGOAL_THEN `ring_mul L (ea:A) ((h:B->A) ez) = eb` (LABEL_TAC "beq") THENL
   [MAP_EVERY EXPAND_TAC ["eb"; "ea"; "ez"] THEN CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN
     `group_zpow (unit_group L) ((h:B->A) p) k2 =
      ring_mul L (group_zpow (unit_group L) (h p) k1) (ring_pow L (h p) en)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `k2:int = k1 + &en`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [EXPAND_TAC "en" THEN
        MP_TAC(SPEC `k2 - k1:int` INT_OF_NUM_OF_INT) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[INT_SUB_LE] THEN FIRST_ASSUM ACCEPT_TAC;
          INT_ARITH_TAC];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_ZPOW_ADD; UNIT_GROUP; IN_ELIM_THM; GROUP_NPOW;
                   UNIT_GROUP_POW];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
               MATCH_MP RING_HOMOMORPHISM_MUL th;
               MATCH_MP RING_HOMOMORPHISM_POW th;
               ASSUME `(u2:B) IN ring_carrier R`;
               ASSUME `(p:B) IN ring_carrier R`; RING_POW]) THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) x z w.
          x IN ring_carrier r /\ z IN ring_carrier r /\ w IN ring_carrier r
          ==> ring_mul r x (ring_mul r z w) =
              ring_mul r (ring_mul r (ring_1 r) z) (ring_mul r x w)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ea:A = eb)` (LABEL_TAC "neq") THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `k2:int = k1` SUBST_ALL_TAC THENL
     [USE_THEN "va" (fun va -> USE_THEN "vb" (fun vb ->
        ACCEPT_TAC(TRANS (SYM vb)
         (TRANS (AP_TERM
           `dedekind_valuation (R:B ring,L:A ring) (h:B->A)
              (ideal_generated R {p:B})`
           (SYM(ASSUME `ea:A = eb`))) va))));
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) (ring_1 R) = h u2` ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`L:A ring`; `group_zpow (unit_group L) ((h:B->A) p) k1`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 R:B = u2` MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    EXPAND_TAC "u2" THEN DISCH_TAC THEN
    UNDISCH_TAC `~(p:B = ring_0 R)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) x. x IN ring_carrier r /\
                     ring_1 r = ring_add r (ring_1 r) x
                     ==> x = ring_0 r`) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub R (ring_1 R) (ez:B) = ring_0 R)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    USE_THEN "neq" MP_TAC THEN USE_THEN "beq" (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhand(concl th)) &&
      fst(dest_var(lhand(concl th))) = "ez")) THEN
    FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th; RING_MUL_RID;
               ASSUME `(ea:A) IN ring_carrier L`]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ea:A) (ring_0 L) (ring_0 L) eb IN
    group_carrier(general_linear_group L)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL;
                 FIELD_UNIT; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gl2_regular_semisimple L (ring_mat2 (ea:A) (ring_0 L) (ring_0 L) eb)`
  ASSUME_TAC THENL
   [REWRITE_TAC[gl2_regular_semisimple] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0] THEN
    MP_TAC(ISPECL [`L:A ring`; `ea:A`; `eb:A`] (RING_RULE
     `!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r (ring_pow r (ring_add r x y) 2)
              (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r x y)
                    (ring_mul r (ring_0 r) (ring_0 r)))) =
            ring_mul r (ring_sub r x y) (ring_sub r x y)`)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ASSUME_TAC(ISPEC `R:B ring` RING_UNIT_1) THEN
  USE_THEN "beq" (ASSUME_TAC o SYM) THEN
  cbdlp2u_asm_tac);;

(* ------------------------------------------------------------------------- *)
(* The abstract inert place: in an unramified cyclic extension of complete   *)
(* discrete valuation rings (unramified_cyclic_dvr_extension) whose map of   *)
(* GL2 is a topological embedding, for a regular hyperbolic element c =      *)
(* x0 diag(a,b) x0^-1 and a Haar measure nu1 of its centralizer, either the  *)
(* twisted side of the first clause of matching exists (with conjugator 1:   *)
(* c is the norm of d1 = y^-1 d s(y), the twisted centralizer of d1 is the   *)
(* image of the centralizer of c (UNRAMIFIED_TWISTED_CENTRALIZER), the image *)
(* of nu1 is a Haar measure of it, coupled to nu1, and the twisted orbital   *)
(* integral of a Hecke function exists by                                    *)
(* UNRAMIFIED_TWISTED_ORBITAL_INTEGRAL_DIAGONAL), or c is not a norm.        *)
(* ------------------------------------------------------------------------- *)

let CBDLP2U_UNRAMIFIED_TWISTED_OR_NOT_NORM = prove
 (`!(R:B ring) (L:A ring) (h:B->A) (R':D ring) (L':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
    (top0:(A^2^2)topology) (top1:(C^2^2)topology)
    (mu1:(C^2^2)measure_space) (nu1:(A^2^2)measure_space)
    (x0:A^2^2) a b u1 u2 k1 k2 c0 (c:A^2^2) (psi:C^2^2->complex).
        unramified_cyclic_dvr_extension ((R,L),h) ((R',L'),h') (j,j')
          (s,s') p n /\
        topological_group (general_linear_group L) top0 /\
        embedding_map (top0,top1) (ring_matrix_map j) /\
        haar_measure (general_linear_group L') top1 mu1 /\
        open_in top1
          (IMAGE (ring_matrix_map h')
                 (group_carrier(general_linear_group R'))) /\
        compact_in top1
          (IMAGE (ring_matrix_map h')
                 (group_carrier(general_linear_group R'))) /\
        measure_value mu1
          (IMAGE (ring_matrix_map h')
                 (group_carrier(general_linear_group R'))) = &1 /\
        continuous_map (top1,top1) (ring_matrix_map s) /\
        x0 IN group_carrier(general_linear_group L) /\
        ring_unit R u1 /\
        a = ring_mul L (h u1) (group_zpow (unit_group L) (h p) k1) /\
        ring_unit R u2 /\
        b = ring_mul L (h u2) (group_zpow (unit_group L) (h p) k2) /\
        c0 IN ring_carrier R /\ b = ring_mul L a (h c0) /\ ~(a = b) /\
        c = group_mul (general_linear_group L) x0
              (group_mul (general_linear_group L)
                 (ring_mat2 a (ring_0 L) (ring_0 L) b)
                 (group_inv (general_linear_group L) x0)) /\
        c IN group_carrier(general_linear_group L) /\
        gl2_regular_semisimple L c /\
        haar_measure
          (subgroup_generated (general_linear_group L)
             (group_centralizer (general_linear_group L) {c}))
          (subtopology top0
             (group_centralizer (general_linear_group L) {c})) nu1 /\
        psi IN hecke_functions (general_linear_group L')
                (IMAGE (ring_matrix_map h')
                       (group_carrier(general_linear_group R')))
                complex_ring
        ==> (?d y nu2 z.
               d IN group_carrier(general_linear_group L') /\
               gl2_regular_semisimple L'
                 (sigma_norm_pow (general_linear_group L')
                    (ring_matrix_map s) n d) /\
               y IN group_carrier(general_linear_group L') /\
               ring_matrix_map j c =
               group_mul (general_linear_group L')
                 (group_inv (general_linear_group L') y)
                 (group_mul (general_linear_group L')
                    (sigma_norm_pow (general_linear_group L')
                       (ring_matrix_map s) n d) y) /\
               haar_measure
                 (subgroup_generated (general_linear_group L')
                    {t | t IN group_carrier(general_linear_group L') /\
                         group_mul (general_linear_group L')
                           (group_mul (general_linear_group L') t d)
                           (group_inv (general_linear_group L')
                              (ring_matrix_map s t)) = d})
                 (subtopology top1
                    {t | t IN group_carrier(general_linear_group L') /\
                         group_mul (general_linear_group L')
                           (group_mul (general_linear_group L') t d)
                           (group_inv (general_linear_group L')
                              (ring_matrix_map s t)) = d}) nu2 /\
               twisted_coupled (general_linear_group L')
                 (ring_matrix_map j) y nu1 nu2 /\
               is_twisted_orbital_integral_on (general_linear_group L')
                 top1 (ring_matrix_map s) d mu1 nu2 psi z) \/
            ~(?d y. d IN group_carrier(general_linear_group L') /\
                    y IN group_carrier(general_linear_group L') /\
                    ring_matrix_map j c =
                    group_mul (general_linear_group L')
                      (group_inv (general_linear_group L') y)
                      (group_mul (general_linear_group L')
                         (sigma_norm_pow (general_linear_group L')
                            (ring_matrix_map s) n d) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> p \/ ~q`) THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:C^2^2` (X_CHOOSE_THEN `y0:C^2^2`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["homs"; "homj"; "cls"; "clj"; "iter"; "subu"; "subu1"]
          (CONJUNCTS(MATCH_MP CBDM_UNRAMIFIED_GROUP_FACTS th)))) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhand(concl th)) &&
       fst(dest_var(lhand(concl th))) = "c"
    then LABEL_TAC "ceq" th else NO_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  ABBREV_TAC
   `d1 = group_mul (general_linear_group L')
           (group_mul (general_linear_group L')
              (group_inv (general_linear_group L') y0) d0)
           (ring_matrix_map (s:C->C) y0):C^2^2` THEN
  SUBGOAL_THEN
   `(d1:C^2^2) IN group_carrier(general_linear_group L') /\
    sigma_norm_pow (general_linear_group L') (ring_matrix_map (s:C->C)) n
      d1 = ring_matrix_map (j:A->C) (c:A^2^2)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nd1")) THENL
   [EXPAND_TAC "d1" THEN CONJ_TAC THENL
     [cbdlp2u_mem_tac;
      MP_TAC(ISPECL
       [`general_linear_group (L':C ring):(C^2^2)group`;
        `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `n:num`; `y0:C^2^2`;
        `d0:C^2^2`] CBDM_SIGMA_NORM_POW_SIGMA_CONJ_ITER) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    REWRITE_RULE[MATCH_MP FIELD_UNIT (ASSUME `field (L:A ring)`)] o
    GEN_REWRITE_RULE I [gl2_regular_semisimple]) THEN
  cbdlp2u_use (ISPECL
   [`R:B ring`; `L:A ring`; `h:B->A`; `R':D ring`; `L':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
    `d1:C^2^2`] UNRAMIFIED_TWISTED_CENTRALIZER) THEN
  DISCH_THEN(LABEL_TAC "tc" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_monomorphism
     (general_linear_group (L:A ring):(A^2^2)group,
      general_linear_group (L':C ring)) (ring_matrix_map (j:A->C))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
     [USE_THEN "homj" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`L:A ring`; `L':C ring`; `j:A->C`]
      RING_MATRIX_MAP_INJECTIVE) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL
   [`general_linear_group (L:A ring):(A^2^2)group`; `{c:A^2^2}`]
   SUBGROUP_GROUP_CENTRALIZER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  cbdlp2u_use (ISPECL
   [`general_linear_group (L:A ring):(A^2^2)group`;
    `general_linear_group (L':C ring):(C^2^2)group`;
    `top0:(A^2^2)topology`; `top1:(C^2^2)topology`;
    `ring_matrix_map (j:A->C):A^2^2->C^2^2`;
    `group_centralizer (general_linear_group (L:A ring)) {c:A^2^2}`;
    `nu1:(A^2^2)measure_space`]
   HAAR_MEASURE_PUSHFORWARD_SUBGROUP_EMBEDDING) THEN
  USE_THEN "tc" (fun tc -> DISCH_THEN(fun th ->
    LABEL_TAC "hf" (REWRITE_RULE[SYM tc] th))) THEN
  cbdlp2u_use (ISPECL
   [`general_linear_group (L:A ring):(A^2^2)group`; `top0:(A^2^2)topology`;
    `group_centralizer (general_linear_group (L:A ring)) {c:A^2^2}`;
    `nu1:(A^2^2)measure_space`] CBDM_HAAR_SUBGROUP_CARRIER) THEN
  DISCH_THEN(LABEL_TAC "car") THEN
  MP_TAC(ISPECL
   [`general_linear_group (L':C ring):(C^2^2)group`;
    `ring_matrix_map (j:A->C):A^2^2->C^2^2`;
    `IMAGE (ring_matrix_map (j:A->C))
           (group_centralizer (general_linear_group (L:A ring)) {c:A^2^2})`;
    `nu1:(A^2^2)measure_space`] TWISTED_COUPLED_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[FUN_IN_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "clj" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> can (term_match [] `(s:A^2^2->bool) SUBSET t`)
                           (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "tc" (fun tc -> DISCH_THEN(fun th ->
    LABEL_TAC "cf" (REWRITE_RULE[SYM tc] th))) THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (c:A^2^2) IN
    group_carrier(general_linear_group L')`
  ASSUME_TAC THENL
   [USE_THEN "clj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  cbdlp2u_use (ISPECL [`L:A ring`; `L':C ring`; `j:A->C`; `c:A^2^2`]
    CBDM_REGULAR_SEMISIMPLE_MAP) THEN
  USE_THEN "nd1" (fun nd -> DISCH_THEN(fun rj ->
    ASSUME_TAC(GEN_REWRITE_RULE RAND_CONV [SYM nd] rj))) THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (c:A^2^2) =
    group_mul (general_linear_group L')
      (group_inv (general_linear_group L')
         (group_id (general_linear_group L')))
      (group_mul (general_linear_group L')
         (sigma_norm_pow (general_linear_group L')
            (ring_matrix_map (s:C->C)) n d1)
         (group_id (general_linear_group L')))`
  ASSUME_TAC THENL
   [USE_THEN "nd1" SUBST1_TAC THEN
    SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_ID;
             ASSUME `ring_matrix_map (j:A->C) (c:A^2^2) IN
                     group_carrier(general_linear_group L')`];
    ALL_TAC] THEN
  ASSUME_TAC(ISPEC `general_linear_group (L':C ring):(C^2^2)group`
    GROUP_ID) THEN
  USE_THEN "ceq" (fun ceq -> USE_THEN "nd1" (fun nd ->
    ASSUME_TAC(SUBS [ceq] nd))) THEN
  USE_THEN "hf" (fun hf ->
    cbdlp2u_use (ISPECL
     [`R:B ring`; `L:A ring`; `h:B->A`; `R':D ring`; `L':C ring`;
      `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
      `top1:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
      rand(concl hf); `x0:A^2^2`; `a:A`; `b:A`; `u1:B`; `u2:B`;
      `k1:int`; `k2:int`; `c0:B`; `d1:C^2^2`; `psi:C^2^2->complex`]
     UNRAMIFIED_TWISTED_ORBITAL_INTEGRAL_DIAGONAL)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:int` (X_CHOOSE_THEN `m2:int`
    (LABEL_TAC "toi" o CONJUNCT2 o CONJUNCT2))) THEN
  MAP_EVERY EXISTS_TAC
   [`d1:C^2^2`; `group_id (general_linear_group (L':C ring)):C^2^2`] THEN
  USE_THEN "hf" (fun hf -> EXISTS_TAC (rand(concl hf))) THEN
  USE_THEN "toi" (fun th -> EXISTS_TAC (rand(concl th))) THEN
  cbdlp2u_asm_tac);;

(* ------------------------------------------------------------------------- *)
(* The factor of GL2_ORBITAL_INTEGRAL_DIAGONAL for the conjugator 1 is not   *)
(* zero: the index #(R/(1 - c0)R) is finite and positive, and the measure of *)
(* the intersection of the centralizer with the integral points is not 0.    *)
(* ------------------------------------------------------------------------- *)

let CBDLP2U_ORBITAL_FACTOR_NONZERO = prove
 (`!(R:B ring) (L:A ring) (p:B) (top:(A^2^2)topology) (u:A^2^2->bool)
    (nu:(A^2^2)measure_space) (c:A^2^2) (c0:B).
        DVR R /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        c0 IN ring_carrier R /\ ~(ring_sub R (ring_1 R) c0 = ring_0 R) /\
        topological_group (general_linear_group L) top /\
        hausdorff_space top /\
        c IN group_carrier(general_linear_group L) /\
        u subgroup_of general_linear_group L /\
        open_in top u /\ compact_in top u /\
        haar_measure
          (subgroup_generated (general_linear_group L)
             (group_centralizer (general_linear_group L) {c}))
          (subtopology top
             (group_centralizer (general_linear_group L) {c})) nu
        ==> ~(Cx(&(CARD(ring_carrier(quotient_ring R
                    (ideal_generated R {ring_sub R (ring_1 R) c0})))) /
                 measure_value nu
                  {t | t IN group_centralizer (general_linear_group L) {c} /\
                       group_mul (general_linear_group L)
                         (group_inv (general_linear_group L)
                            (group_id (general_linear_group L)))
                         (group_mul (general_linear_group L) t
                            (group_id (general_linear_group L))) IN u}) =
              Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CX_INJ; REAL_DIV_EQ_0; REAL_OF_NUM_EQ; DE_MORGAN_THM] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `p:B`; `ring_sub R (ring_1 R) (c0:B)`]
      CBDY_DVR_FINITE_QUOTIENT) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; CARD_EQ_0; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL
   [`general_linear_group (L:A ring):(A^2^2)group`; `{c:A^2^2}`]
   SUBGROUP_GROUP_CENTRALIZER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `{t | t IN group_centralizer (general_linear_group L) {c:A^2^2} /\
         group_mul (general_linear_group L)
           (group_inv (general_linear_group L)
              (group_id (general_linear_group L)))
           (group_mul (general_linear_group L) t
              (group_id (general_linear_group L))) IN u} =
    group_centralizer (general_linear_group L) {c} INTER u`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `t:A^2^2` THEN
    ASM_CASES_TAC
     `(t:A^2^2) IN group_centralizer (general_linear_group L) {c}` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:A^2^2) IN group_carrier(general_linear_group L)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (L:A ring):(A^2^2)group`; `top:(A^2^2)topology`;
    `group_centralizer (general_linear_group (L:A ring)) {c:A^2^2}`;
    `u:A^2^2->bool`; `nu:(A^2^2)measure_space`]
   HAAR_MEASURE_SUBGROUP_INTER_COMPACT_OPEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CLOSED_IN_GROUP_CENTRALIZER_SING THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a place: the generator of the Galois group is not the identity; the    *)
(* map of the completion at v into the fibre ring above v is a topological   *)
(* embedding (ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING, FLT/               *)
(* first_inequality.ml, at one prime of the fibre); the centralizer of an    *)
(* element of GL2 of the completion has a Haar measure.                      *)
(* ------------------------------------------------------------------------- *)

let CBDLP2U_CYCLIC_EXTENSION_NOT_ID = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg
     ==> ~(sg = group_id(galois_group (k,l) h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `extension_degree (k:A ring,l:B ring) h`]
    GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL) THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`;
                 `{group_id (galois_group (k:A ring,l:B ring) h)}`]
    TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN
  ASM_MESON_TAC[PRIME_1]);;

let CBDLP2U_COMPLETION_FIBRE_HOM_EMBEDDING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        w IN prime_fibre (k,l) h v
        ==> embedding_map
             (adic_completion_field_topology (ring_of_integers k) v,
              product_topology (prime_fibre (k,l) h v)
                (\P. adic_completion_field_topology (ring_of_integers l) P))
             (completion_fibre_hom (k,l) h v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[prime_fibre; completion_fibre_hom; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) v SUBSET P
        ==> embedding_map
             (adic_completion_field_topology (ring_of_integers (k:A ring)) v,
              adic_completion_field_topology (ring_of_integers (l:B ring)) P)
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h v P) /\
            !x. RESTRICTION
                 {P | prime_ideal (ring_of_integers l) P /\
                      IMAGE h v SUBSET P}
                 (\P. adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h v P x) P =
                adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h v P x`
  (LABEL_TAC "emb") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`]
       ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC EMBEDDING_MAP_INTO_PRODUCT_TOPOLOGY THEN
  EXISTS_TAC `w:B->bool` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
         (h:A->B) v P` THEN
      ASM_SIMP_TAC[EMBEDDING_IMP_CONTINUOUS_MAP]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC EMBEDDING_MAP_EQ THEN
  EXISTS_TAC
   `adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
     (h:A->B) v w` THEN
  ASM_SIMP_TAC[]);;

let CBDLP2U_CENTRALIZER_HAAR = prove
 (`!(k:A ring) (v:A->bool)
    (c:((num->A->bool)#(num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        c IN group_carrier
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
        ==> ?nu1. haar_measure
                   (subgroup_generated
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v)))
                     (group_centralizer
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v)))
                       {c}))
                   (subtopology
                     (general_linear_topology
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))
                       (adic_completion_field_topology
                         (ring_of_integers k) v))
                     (group_centralizer
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v)))
                       {c}))
                   nu1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure] o
    CONJUNCT1) THEN
  MATCH_MP_TAC GENERAL_LINEAR_ADIC_COMPLETION_CLOSED_SUBGROUP_HAAR_EXISTS THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS;
               SUBGROUP_GROUP_CENTRALIZER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    ASM_MESON_TAC[RING_OF_INTEGERS];
    MATCH_MP_TAC CLOSED_IN_GROUP_CENTRALIZER_SING THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The place: two partners have the same constant terms.                     *)
(* ========================================================================= *)

(* The terms of the place (free variables k, l, h, sg, v, w, pv, ...).       *)

let (cbdlp2u_ov:term) =
 `adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)`;;
let (cbdlp2u_kv:term) =
 `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                  (v:A->bool))`;;
let (cbdlp2u_hv:term) =
 `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
                      (v:A->bool))
    {a | ring_regular (adic_completion_ring (ring_of_integers k) v) a}`;;
let (cbdlp2u_mv:term) =
 `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool))
    (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v)`;;
let (cbdlp2u_gk:term) =
 `general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool))):
  (((num->A->bool)#(num->A->bool)->bool)^2^2)group`;;
let (cbdlp2u_topv:term) =
 `adic_completion_field_topology (ring_of_integers (k:A ring)) (v:A->bool)`;;
let (cbdlp2u_tk:term) =
 `general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool)))
    (adic_completion_field_topology (ring_of_integers k) v):
  (((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;;
let (cbdlp2u_uf:term) = `local_integral_set (k:A ring) (v:A->bool)`;;
let (cbdlp2u_lh:term) = `local_haar (k:A ring) (v:A->bool)`;;
let (cbdlp2u_ow:term) =
 `adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool)`;;
let (cbdlp2u_ef:term) =
 `completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)`;;
let (cbdlp2u_jf:term) =
 `completion_fibre_hom (k:A ring,l:B ring) (h:A->B) (v:A->bool)`;;
let (cbdlp2u_sf:term) =
 `sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool) (sg:B->B)`;;
let (cbdlp2u_nn:term) = `extension_degree (k:A ring,l:B ring) (h:A->B)`;;
let (cbdlp2u_tpe:term) =
 `product_topology (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
    (\P. adic_completion_field_topology (ring_of_integers l) P)`;;
let (cbdlp2u_te:term) =
 `general_linear_topology
    (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
    (product_topology (prime_fibre (k,l) h v)
       (\P. adic_completion_field_topology (ring_of_integers l) P)):
  (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology`;;
let (cbdlp2u_sh:term) =
 `semilocal_haar (k:A ring,l:B ring) (h:A->B) (v:A->bool)`;;

(* Templates in the variables ov, kv, hv, gk are instantiated to the place.  *)

let cbdlp2u_inst : term -> term =
  vsubst
   [cbdlp2u_ov,`ov:(num->A->bool)ring`;
    cbdlp2u_kv,`kv:((num->A->bool)#(num->A->bool)->bool)ring`;
    cbdlp2u_hv,`hv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    cbdlp2u_gk,`gk:(((num->A->bool)#(num->A->bool)->bool)^2^2)group`];;

let (cbdlp2u_pv:term) = `pv:num->A->bool`;;
let (cbdlp2u_a:term) = `a:(num->A->bool)#(num->A->bool)->bool`;;
let (cbdlp2u_b:term) = `b:(num->A->bool)#(num->A->bool)->bool`;;
let (cbdlp2u_c0:term) = `c0:num->A->bool`;;
let (cbdlp2u_c:term) = `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;;
let (cbdlp2u_nu1:term) =
 `nu1:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`;;
let (cbdlp2u_x:term) =
 `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;;
let (cbdlp2u_y:term) =
 `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;;
let (cbdlp2u_y':term) =
 `y':((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;;
let (cbdlp2u_u1:term) = cbdlp2u_inst `ring_1 (ov:(num->A->bool)ring)`;;
let (cbdlp2u_u2:term) =
  cbdlp2u_inst
   `ring_add (ov:(num->A->bool)ring) (ring_1 ov) (pv:num->A->bool)`;;
let (cbdlp2u_id:term) =
  cbdlp2u_inst
   `group_id (gk:(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;;
let (cbdlp2u_ta:term) =
  cbdlp2u_inst
   `ring_mul (kv:((num->A->bool)#(num->A->bool)->bool)ring)
      ((hv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
         (ring_1 (ov:(num->A->bool)ring)))
      (group_zpow (unit_group kv) (hv (pv:num->A->bool)) k1)`;;
let (cbdlp2u_tb:term) =
  cbdlp2u_inst
   `ring_mul (kv:((num->A->bool)#(num->A->bool)->bool)ring)
      ((hv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
         (ring_add (ov:(num->A->bool)ring) (ring_1 ov) (pv:num->A->bool)))
      (group_zpow (unit_group kv) (hv pv) k2)`;;
let (cbdlp2u_tc0:term) =
  cbdlp2u_inst
   `ring_mul (ov:(num->A->bool)ring) (ring_add ov (ring_1 ov) pv)
      (ring_pow ov (pv:num->A->bool) (num_of_int (k2 - k1)))`;;
let (cbdlp2u_tc:term) =
  cbdlp2u_inst
   `group_mul (gk:(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
      (group_id gk)
      (group_mul gk
         (ring_mat2 (a:(num->A->bool)#(num->A->bool)->bool)
            (ring_0 (kv:((num->A->bool)#(num->A->bool)->bool)ring))
            (ring_0 kv) b)
         (group_inv gk (group_id gk)))`;;

(* ------------------------------------------------------------------------- *)
(* Two partners y, y' of x have the same constant terms at every pair of     *)
(* exponents k1 <= k2: at c = diag(pv^k1,(1 + pv) pv^k2) both orbital        *)
(* integrals exist and are a nonzero factor times the constant term          *)
(* (GL2_ORBITAL_INTEGRAL_DIAGONAL), and they are equal                       *)
(* (ARE_MATCHING_ON_ORBITAL_INTEGRAL_EQ): above a split prime the twisted    *)
(* side exists by LS_SPLIT_TWISTED_ORBITAL_EXISTS, above an inert prime by   *)
(* CBDLP2U_UNRAMIFIED_TWISTED_OR_NOT_NORM at the place.                      *)
(* ------------------------------------------------------------------------- *)

let CBDLP2U_PARTNER_CONSTANT_TERM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) x y y' pv k1 k2.
        cbd_cyclic_extension (k,l) h sg /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        (!Q. Q IN prime_fibre (k,l) h v
             ==> ramification_index
                   (ring_of_integers k,ring_of_integers l) h Q = 1) /\
        cbd_local_partner (k,l) h sg v x y /\
        cbd_local_partner (k,l) h sg v x y' /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) v) pv /\
        k1 <= k2
        ==> gl2_hecke_constant_term
              (fraction_ring(adic_completion_ring (ring_of_integers k) v))
              (local_integral_set k v)
              (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) v) a} pv)
              complex_ring y (k1,k2) =
            gl2_hecke_constant_term
              (fraction_ring(adic_completion_ring (ring_of_integers k) v))
              (local_integral_set k v)
              (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) v) a} pv)
              complex_ring y' (k1,k2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN MP_TAC th) THEN
  REWRITE_TAC[cbd_local_partner; cbd_local_spherical;
              cbd_semilocal_spherical; cbd_cyclic_extension;
              are_matching_local] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0(ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  cbdlp2u_use (ISPECL [`k:A ring`; `v:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 3 l]) THEN
  SUBGOAL_THEN
   (cbdlp2u_inst
     `field_of_fractions
        (ov:(num->A->bool)ring,
         kv:((num->A->bool)#(num->A->bool)->bool)ring)
        (hv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    MATCH_MP_TAC DEDEKIND_IMP_INTEGRAL_DOMAIN THEN
    MATCH_MP_TAC DVR_IMP_DEDEKIND THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  cbdlp2u_use (ISPECL [cbdlp2u_ov; cbdlp2u_pv; cbdlp2u_mv]
    CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun fin ->
    ASSUME_TAC(SUBS [SYM th]
     (check (fun t -> fst(dest_const(rator(concl t))) = "FINITE") fin)))) THEN
  cbdlp2u_use (ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [haar_measure] (CONJUNCT1 th))) THEN
  cbdlp2u_use (ISPECL [`k:A ring`; `v:A->bool`]
    COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   (cbdlp2u_inst
     `local_integral_set (k:A ring) v subgroup_of
      (gk:(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
    FIRST_ASSUM(ACCEPT_TAC o last o CONJUNCTS o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM);
    ALL_TAC] THEN
  X_CHOOSE_THEN cbdlp2u_a ASSUME_TAC (ISPEC cbdlp2u_ta EXISTS_REFL) THEN
  X_CHOOSE_THEN cbdlp2u_b ASSUME_TAC (ISPEC cbdlp2u_tb EXISTS_REFL) THEN
  X_CHOOSE_THEN cbdlp2u_c0 ASSUME_TAC (ISPEC cbdlp2u_tc0 EXISTS_REFL) THEN
  cbdlp2u_use (ISPECL
   [cbdlp2u_ov; cbdlp2u_kv; cbdlp2u_hv; cbdlp2u_pv; `k1:int`; `k2:int`;
    cbdlp2u_a; cbdlp2u_b; cbdlp2u_c0] CBDLP2U_DIAGONAL_ELEMENT) THEN
  STRIP_TAC THEN
  X_CHOOSE_THEN cbdlp2u_c (LABEL_TAC "ceq")
   (ISPEC cbdlp2u_tc EXISTS_REFL) THEN
  SUBGOAL_THEN
   (cbdlp2u_inst
     `(c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      group_carrier
       (gk:(((num->A->bool)#(num->A->bool)->bool)^2^2)group) /\
      gl2_regular_semisimple
       (kv:((num->A->bool)#(num->A->bool)->bool)ring) c`)
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ceq" SUBST1_TAC THEN
    cbdlp2u_plain_simp_tac [GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID];
    ALL_TAC] THEN
  cbdlp2u_use (ISPECL [`k:A ring`; `v:A->bool`; cbdlp2u_c]
    CBDLP2U_CENTRALIZER_HAAR) THEN
  DISCH_THEN(X_CHOOSE_TAC cbdlp2u_nu1) THEN
  ASSUME_TAC(ISPEC cbdlp2u_gk GROUP_ID) THEN
  USE_THEN "ceq" (fun ceq ->
    let oi f =
      REWRITE_RULE[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE; SYM ceq]
       (ISPECL
         [cbdlp2u_ov; cbdlp2u_kv; cbdlp2u_hv; cbdlp2u_pv; cbdlp2u_tk;
          cbdlp2u_lh; cbdlp2u_nu1; cbdlp2u_id; cbdlp2u_a; cbdlp2u_b;
          cbdlp2u_u1; cbdlp2u_u2; `k1:int`; `k2:int`; cbdlp2u_c0; f]
         GL2_ORBITAL_INTEGRAL_DIAGONAL) in
    cbdlp2u_use (oi cbdlp2u_y) THEN DISCH_THEN(LABEL_TAC "oy") THEN
    cbdlp2u_use (oi cbdlp2u_y') THEN DISCH_THEN(LABEL_TAC "oz")) THEN
  cbdlp2u_use (ISPECL
   [cbdlp2u_ov; cbdlp2u_kv; cbdlp2u_pv; cbdlp2u_tk; cbdlp2u_uf;
    cbdlp2u_nu1; cbdlp2u_c; cbdlp2u_c0] CBDLP2U_ORBITAL_FACTOR_NONZERO) THEN
  DISCH_THEN(LABEL_TAC "fnz") THEN
  SUBGOAL_THEN `x IN cbd_semilocal_spherical (k:A ring,l:B ring) h v`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_semilocal_spherical] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h v = {w}` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool` o check (is_exists o concl)) THEN
    SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) h v`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ramification_index
        (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h w = 1`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASSUME_TAC(MATCH_MP CBDLP2U_CYCLIC_EXTENSION_NOT_ID
     (ASSUME `cbd_cyclic_extension (k:A ring,l:B ring) h sg`)) THEN
    cbdlp2u_use (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
      `w:B->bool`; cbdlp2u_pv]
     INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `h1:(num->B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`
     (X_CHOOSE_THEN `j1:(num->A->bool)->(num->B->bool)`
       (X_CHOOSE_THEN `s1:(num->B->bool)->(num->B->bool)`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ueq" o CONJUNCT1))))) THEN
    cbdlp2u_use (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
     INERT_PLACE_SEMILOCAL_GROUP) THEN
    STRIP_TAC THEN
    cbdlp2u_use (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
     CBDLP2U_COMPLETION_FIBRE_HOM_EMBEDDING) THEN
    DISCH_TAC THEN
    cbdlp2u_use (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      SEMILOCAL_TOPOLOGY) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL
     [cbdlp2u_plain_simp_tac [DEDEKIND_RING_OF_INTEGERS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1) THEN
    FIRST_ASSUM(ASSUME_TAC o el 4 o CONJUNCTS o
      MATCH_MP CBDM_UNRAMIFIED_FACTS) THEN
    cbdlp2u_use (ISPECL
     [cbdlp2u_kv; cbdlp2u_ef; cbdlp2u_topv; cbdlp2u_tpe; cbdlp2u_jf]
     (INST_TYPE [`:2`,`:N`] EMBEDDING_MAP_GENERAL_LINEAR_RING_MATRIX_MAP)) THEN
    DISCH_TAC THEN
    USE_THEN "ueq" (fun ueq ->
      cbdlp2u_use (REWRITE_RULE[ueq] (ISPECL
       [cbdlp2u_ov; cbdlp2u_kv; cbdlp2u_hv; cbdlp2u_ow; cbdlp2u_ef;
        `h1:(num->B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
        cbdlp2u_jf; `j1:(num->A->bool)->(num->B->bool)`; cbdlp2u_sf;
        `s1:(num->B->bool)->(num->B->bool)`; cbdlp2u_pv; cbdlp2u_nn;
        cbdlp2u_tk; cbdlp2u_te; cbdlp2u_sh; cbdlp2u_nu1; cbdlp2u_id;
        cbdlp2u_a; cbdlp2u_b; cbdlp2u_u1; cbdlp2u_u2; `k1:int`; `k2:int`;
        cbdlp2u_c0; cbdlp2u_c; cbdlp2u_x]
       CBDLP2U_UNRAMIFIED_TWISTED_OR_NOT_NORM))) THEN
    DISCH_TAC;
    cbdlp2u_use (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; cbdlp2u_x;
      cbdlp2u_c; cbdlp2u_nu1] LS_SPLIT_TWISTED_ORBITAL_EXISTS) THEN
    DISCH_TAC] THEN
  USE_THEN "oy" (fun oy -> USE_THEN "oz" (fun oz ->
    cbdlp2u_use (ISPECL
     [cbdlp2u_kv; cbdlp2u_topv; cbdlp2u_ef; cbdlp2u_tpe; cbdlp2u_jf;
      cbdlp2u_sf; cbdlp2u_nn; cbdlp2u_sh; cbdlp2u_lh; cbdlp2u_x;
      cbdlp2u_y; cbdlp2u_y'; cbdlp2u_c; cbdlp2u_nu1; rand(concl oy);
      rand(concl oz)] ARE_MATCHING_ON_ORBITAL_INTEGRAL_EQ))) THEN
  REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL] THEN
  USE_THEN "fnz" (fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* LP_PARTNER_UNIQUE: the difference of two partners is a Hecke function     *)
(* all of whose constant terms vanish, hence 0                               *)
(* (GL2_HECKE_CONSTANT_TERM_EQ_0).                                           *)
(* ========================================================================= *)

let LP_PARTNER_UNIQUE =
  let hk =
    cbdlp2u_inst
     `hecke_functions
        (general_linear_group
          (kv:((num->A->bool)#(num->A->bool)->bool)ring):
         (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
        (IMAGE (ring_matrix_map
                 (hv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool))
               (group_carrier(general_linear_group
                               (ov:(num->A->bool)ring))))
        complex_ring`
  and gy =
   `\z:((num->A->bool)#(num->A->bool)->bool)^2^2.
       ring_mul complex_ring (ring_neg complex_ring (ring_1 complex_ring))
         ((y':((num->A->bool)#(num->A->bool)->bool)^2^2->complex) z)`
  and fy =
   `\z:((num->A->bool)#(num->A->bool)->bool)^2^2.
       ring_add complex_ring
         ((y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) z)
         (ring_mul complex_ring
            (ring_neg complex_ring (ring_1 complex_ring))
            ((y':((num->A->bool)#(num->A->bool)->bool)^2^2->complex) z))`
  and ct =
    cbdlp2u_inst
     `gl2_hecke_constant_term
        (kv:((num->A->bool)#(num->A->bool)->bool)ring)
        (IMAGE (ring_matrix_map
                 (hv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool))
               (group_carrier(general_linear_group
                               (ov:(num->A->bool)ring))))
        (hv (pv:num->A->bool)) complex_ring` in
  let ctq =
    list_mk_forall([`m:int`; `r:int`],
      mk_imp(`(m:int) <= r`,
        mk_eq(list_mk_comb(ct,[cbdlp2u_y; `(m:int,r:int)`]),
              list_mk_comb(ct,[cbdlp2u_y'; `(m:int,r:int)`])))) in
  prove
   (`!(k:A ring) (l:B ring) h sg v x y y'.
       cbd_cyclic_extension (k,l) h sg /\
       prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
       (!Q. Q IN prime_fibre (k,l) h v
            ==> ramification_index
                  (ring_of_integers k,ring_of_integers l) h Q = 1) /\
       cbd_local_partner (k,l) h sg v x y /\
       cbd_local_partner (k,l) h sg v x y'
       ==> y = y'`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE
       [cbd_cyclic_extension; cbd_local_partner; cbd_local_spherical;
        LOCAL_INTEGRAL_SET_EQ_IMAGE] th)) THEN
    cbdlp2u_use (ISPECL [`k:A ring`; `v:A->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 3 l]) THEN
    FIRST_ASSUM(X_CHOOSE_TAC cbdlp2u_pv o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
    SUBGOAL_THEN
     (cbdlp2u_inst
       `field_of_fractions
          (ov:(num->A->bool)ring,
           kv:((num->A->bool)#(num->A->bool)->bool)ring)
          (hv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`)
    ASSUME_TAC THENL
     [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
      MATCH_MP_TAC DEDEKIND_IMP_INTEGRAL_DOMAIN THEN
      MATCH_MP_TAC DVR_IMP_DEDEKIND THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    cbdlp2u_use (ISPECL [cbdlp2u_ov; cbdlp2u_pv; cbdlp2u_mv]
      CBDP_DVR_IRREDUCIBLE_IDEAL_EQ_MAXIMAL) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun fin ->
      ASSUME_TAC(SUBS [SYM th]
       (check (fun t -> fst(dest_const(rator(concl t))) = "FINITE")
              fin)))) THEN
    SUBGOAL_THEN ctq (LABEL_TAC "ctq") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(REWRITE_RULE[LOCAL_INTEGRAL_SET_EQ_IMAGE] (ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
        cbdlp2u_x; cbdlp2u_y; cbdlp2u_y'; cbdlp2u_pv; `m:int`; `r:int`]
       CBDLP2U_PARTNER_CONSTANT_TERM)) THEN
      ANTS_TAC THENL [cbdlp2u_asm_tac; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_icomb(mk_icomb(`(IN):A->(A->bool)->bool`,gy),hk))
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    cbdlp2u_use (ISPECL
     [cbdlp2u_ov; cbdlp2u_kv; cbdlp2u_hv; cbdlp2u_pv; `complex_ring`]
     CBDH_CONSTANT_TERM_CLAUSES) THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "ctadd" (el 1 (CONJUNCTS th)) THEN
      LABEL_TAC "ctmul" (el 2 (CONJUNCTS th))) THEN
    MP_TAC(ISPECL
     [cbdlp2u_ov; cbdlp2u_kv; cbdlp2u_hv; cbdlp2u_pv; `complex_ring`; fy]
     GL2_HECKE_CONSTANT_TERM_EQ_0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MP_TAC(ISPECL
         [cbdlp2u_gk; rand(rator hk); `complex_ring`; cbdlp2u_y; gy]
         HECKE_FUNCTIONS_ADD) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`m:int`; `r:int`] THEN DISCH_TAC THEN
        USE_THEN "ctadd" (MP_TAC o BETA_RULE o SPECL
         [cbdlp2u_y; gy; `(m:int,r:int)`]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "ctmul" (MP_TAC o SPECL
         [`ring_neg complex_ring (ring_1 complex_ring)`; cbdlp2u_y';
          `(m:int,r:int)`]) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
          FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "ctq" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `(m:int) <= r`)]) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_RING_CLAUSES] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

the_interface := cbd_lp_unique_saved_interface;;
type_invention_error := cbd_lp_unique_saved_tie;;
