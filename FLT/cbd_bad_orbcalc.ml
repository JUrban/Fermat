(* ========================================================================= *)
(* cbd_bad_orbcalc.ml -- the matching functions at the non-split bad places  *)
(* of GL2 (Langlands-Tunnell), second file: the orbital integral calculus    *)
(* for a cyclic pair of local fields and for one local field, and the        *)
(* reduction of matching to representatives. The first file,                 *)
(* cbd_bad_descent.ml (general lemmas, test functions, the descent), is      *)
(* needed by this file.                                                      *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*                                                                           *)
(*   TWISTED_ORBITAL_INTEGRAL_UNIQUE_PAIR, ORBITAL_INTEGRAL_UNIQUE_LOCAL_    *)
(*   FIELD                 from the uniqueness theorems of work/             *)
(*                         twistedorbital.ml                                 *)
(*   ORBITAL_INTEGRAL_SECTION_EXISTS_LOCAL_FIELD, TWISTED_ORBITAL_INTEGRAL_  *)
(*   SECTION_EXISTS_PAIR   a section function that is a test function        *)
(*   TWISTED_ORBITAL_INTEGRAL_ADD_DISJOINT, ORBITAL_INTEGRAL_ADD_LOCAL_FIELD *)
(*                         additivity: one section function for |ph1| +      *)
(*                         |ph2| serves ph1, ph2 and the sum; uniqueness     *)
(*   TWISTED_ORBITAL_INTEGRAL_INVARIANT_MULTIPLIER                           *)
(*   TWISTED_ORBITAL_INTEGRAL_COSET_SUM_SCALED, ORBITAL_INTEGRAL_BOX         *)
(*                         finite sums over double cosets H y U with the     *)
(*                         factor mu(U) (the proof of FLT/twistedsum.ml      *)
(*                         for mu(U) = 1, replayed)                          *)
(*   ORBITAL_INTEGRAL_ELLIPTIC_COUNT                                         *)
(*                         the orbital integral of 1_U at an elliptic c as   *)
(*                         a number of cosets in the window |det| in         *)
(*                         {1, |t|}                                          *)
(*   ARE_MATCHING_ON_CENTRAL_SHIFT                                           *)
(*                         N(e0 d) = j(norm e0) N(d) for scalars             *)
(*   ARE_MATCHING_ON_REPRESENTATIVES_INTEGRAL, ARE_MATCHING_ON_              *)
(*   REPRESENTATIVES                                                         *)
(*                         matching from the equality at base triples        *)
(*                         (d0,c0,y0) and vanishing off their classes: a     *)
(*                         pair of integrals at (d,c,y) is transported to    *)
(*                         the base triple by sigma-conjugation and          *)
(*                         conjugation (CBDOI_MATCHING_TRANSPORT); at the    *)
(*                         regular elements of GL2(rk) that are not norms    *)
(*                         the first asks the orbital integrals of f to      *)
(*                         vanish, the second (its corollary) f itself       *)
(*                                                                           *)
(* The theorems for a pair or a local field use the theorems of              *)
(* cbd_bad_localpair.ml, cbd_bad_normclass.ml and cbd_bad_quat.ml (of the    *)
(* last only GL2_ELLIPTIC_CENTRALIZER_COMPACT). All other names begin with   *)
(* CBDOI_. The general lemmas are in the section at the top of the first     *)
(* file; the lemmas on twisted centralizers at the top of this file are      *)
(* general lemmas too.                                                       *)
(* ========================================================================= *)

let cbd_bad_orbcalc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_normclass.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_quat.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_descent.ml";;
type_invention_error := true;;

let cbd_bad_orbcalc_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Twisted centralizers.                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDOI_TWISTED_CENTRALIZER_ALT = prove
 (`!(G:A group) (s:A->A) (d:A).
     group_homomorphism (G,G) s /\ d IN group_carrier G
     ==> twisted_centralizer G s d =
         {x | x IN group_carrier G /\
              group_mul G (group_mul G (group_inv G x) d) (s x) = d}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[twisted_centralizer; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `t:A` THEN
  ASM_CASES_TAC `(t:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:A->A) t IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GROUP_TAC);;

let CBDOI_TWISTED_CENTRALIZER_ID = prove
 (`!(G:A group) (c:A).
     c IN group_carrier G
     ==> twisted_centralizer G (\x. x) c = group_centralizer G {c}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[twisted_centralizer; group_centralizer; EXTENSION;
              IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `t:A` THEN
  ASM_CASES_TAC `(t:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
  REWRITE_TAC[FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
  GROUP_TAC);;

let CBDOI_TWISTED_CENTRALIZER_SUBGROUP_CLOSED = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A).
     topological_group G top /\ hausdorff_space top /\
     group_homomorphism(G,G) s /\ continuous_map (top,top) s /\
     d IN group_carrier G
     ==> twisted_centralizer G s d subgroup_of G /\
         closed_in top (twisted_centralizer G s d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_centralizer] THEN
  MATCH_ACCEPT_TAC TWISTED_CENTRALIZER_SUBGROUP_CLOSED);;

(* The centralizer of an element is closed.                                  *)

let CBDOI_GROUP_CENTRALIZER_CLOSED = prove
 (`!(G:A group) (top:A topology) (c:A).
     topological_group G top /\ hausdorff_space top /\ c IN group_carrier G
     ==> closed_in top (group_centralizer G {c})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `\x:A. x`; `c:A`]
    CBDOI_TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  ASM_SIMP_TAC[CBDOI_TWISTED_CENTRALIZER_ID; GROUP_HOMOMORPHISM_ID;
               CONTINUOUS_MAP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation: a twisted orbital integral at x^-1 d0 s(x) is one at d0 for  *)
(* the measure of the twisted centralizer transported by t |-> x t x^-1.     *)
(* ------------------------------------------------------------------------- *)

let CBDOI_TWISTED_CENTRALIZER_CONJUGATE = prove
 (`!(G:A group) (s:A->A) (d0:A) (x:A).
     group_homomorphism(G,G) s /\
     d0 IN group_carrier G /\ x IN group_carrier G
     ==> IMAGE (group_conjugation G (group_inv G x))
               (twisted_centralizer G s d0) =
         twisted_centralizer G s
           (group_mul G (group_inv G x) (group_mul G d0 (s x))) /\
         IMAGE (group_conjugation G x)
               (twisted_centralizer G s
                 (group_mul G (group_inv G x) (group_mul G d0 (s x)))) =
         twisted_centralizer G s d0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `x:A`]
      TWISTED_CENTRALIZER_CONJUGATION_IMAGE) THEN
    ASM_REWRITE_TAC[twisted_centralizer] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!t:A. t IN u ==> f t = t) ==> IMAGE f u = u`) THEN
    X_GEN_TAC `t:A` THEN REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[o_THM; group_conjugation] THEN
    GROUP_TAC]);;

let CBDOI_TWISTED_ORBITAL_INTEGRAL_CONJUGATE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
    (nu:A measure_space) (d0:A) (x:A).
     topological_group G top /\ hausdorff_space top /\
     group_homomorphism(G,G) s /\ continuous_map (top,top) s /\
     haar_measure G top mu /\
     d0 IN group_carrier G /\ x IN group_carrier G /\
     haar_measure
       (subgroup_generated G
         (twisted_centralizer G s
           (group_mul G (group_inv G x) (group_mul G d0 (s x)))))
       (subtopology top
         (twisted_centralizer G s
           (group_mul G (group_inv G x) (group_mul G d0 (s x))))) nu
     ==> haar_measure (subgroup_generated G (twisted_centralizer G s d0))
                      (subtopology top (twisted_centralizer G s d0))
                      (pushforward_measure (group_conjugation G x)
                         (twisted_centralizer G s d0) nu) /\
         (!(psi:A->real^N) v.
             is_twisted_orbital_integral_on G top s
               (group_mul G (group_inv G x) (group_mul G d0 (s x)))
               mu nu psi v
             ==> is_twisted_orbital_integral_on G top s d0 mu
                   (pushforward_measure (group_conjugation G x)
                      (twisted_centralizer G s d0) nu) psi v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d:A = group_mul G (group_inv G x) (group_mul G d0 ((s:A->A) x))`
  THEN
  SUBGOAL_THEN `(d:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `s:A->A`; `d0:A`]
    CBDOI_TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `s:A->A`; `d:A`]
    CBDOI_TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `x:A`]
    CBDOI_TWISTED_CENTRALIZER_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "img") THEN
  SUBGOAL_THEN
   `(!t. t IN twisted_centralizer G (s:A->A) d
         ==> group_conjugation G x t IN twisted_centralizer G s d0) /\
    (!t. t IN twisted_centralizer G (s:A->A) d0
         ==> group_conjugation G (group_inv G x) t IN
             twisted_centralizer G s d)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "img" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  USE_THEN "img" STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `twisted_centralizer G (s:A->A) d0 SUBSET group_carrier G /\
    twisted_centralizer G (s:A->A) d SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) =
                twisted_centralizer G (s:A->A) d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDOI_HAAR_SUBGROUP_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (twisted_centralizer G (s:A->A) d)`;
      `subgroup_generated G (twisted_centralizer G (s:A->A) d0)`;
      `subtopology top (twisted_centralizer G (s:A->A) d)`;
      `subtopology top (twisted_centralizer G (s:A->A) d0)`;
      `group_conjugation G (x:A)`; `nu:A measure_space`]
     HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_CONJUGATION];
      MATCH_MP_TAC HOMEOMORPHIC_MAP_SUBTOPOLOGIES THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_MAP_GROUP_CONJUGATION] THEN
      ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET u ==> u INTER s = s`]];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_PUSHFORWARD THEN
    MAP_EVERY EXISTS_TAC [`twisted_centralizer G (s:A->A) d`; `x:A`] THEN
    MP_TAC(ISPECL [`group_conjugation G (x:A)`;
                   `twisted_centralizer G (s:A->A) d0`;
                   `nu:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `pushforward_measure (group_conjugation G (group_inv G x))
        (twisted_centralizer G (s:A->A) d)
        (pushforward_measure (group_conjugation G x)
           (twisted_centralizer G s d0) nu) = nu`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `pushforward_measure (\t:A. t) (twisted_centralizer G (s:A->A) d) nu`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        REWRITE_TAC[group_conjugation] THEN GROUP_TAC;
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) = `measure_carrier (nu:A measure_space)`)) THEN
        REWRITE_TAC[PUSHFORWARD_MEASURE_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_inv G x) d0) ((s:A->A) x) = d`
    SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_REWRITE_TAC[]]]);;

(* The untwisted case: orbital integrals at g^-1 c0 g.                       *)

let CBDOI_ORBITAL_INTEGRAL_CONJUGATE = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space)
    (nu:A measure_space) (c0:A) (g:A).
     topological_group G top /\ hausdorff_space top /\
     haar_measure G top mu /\
     c0 IN group_carrier G /\ g IN group_carrier G /\
     haar_measure
       (subgroup_generated G
         (group_centralizer G
           {group_mul G (group_inv G g) (group_mul G c0 g)}))
       (subtopology top
         (group_centralizer G
           {group_mul G (group_inv G g) (group_mul G c0 g)})) nu
     ==> haar_measure (subgroup_generated G (group_centralizer G {c0}))
                      (subtopology top (group_centralizer G {c0}))
                      (pushforward_measure (group_conjugation G g)
                         (group_centralizer G {c0}) nu) /\
         (!(psi:A->real^N) v.
             is_orbital_integral_on G top
               (group_mul G (group_inv G g) (group_mul G c0 g))
               mu nu psi v
             ==> is_orbital_integral_on G top c0 mu
                   (pushforward_measure (group_conjugation G g)
                      (group_centralizer G {c0}) nu) psi v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `\x:A. x`;
                 `mu:A measure_space`; `nu:A measure_space`; `c0:A`; `g:A`]
    CBDOI_TWISTED_ORBITAL_INTEGRAL_CONJUGATE) THEN
  REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  ASM_SIMP_TAC[CBDOI_TWISTED_CENTRALIZER_ID; GROUP_MUL; GROUP_INV;
               CONTINUOUS_MAP_ID; GROUP_HOMOMORPHISM_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Coupled measures under the two conjugations.                              *)
(* ------------------------------------------------------------------------- *)

let CBDOI_TWISTED_COUPLED_CONJUGATE = prove
 (`!(G:A group) (Gk:B group) (jm:B->A) (y:A) (y0:A) (x:A) (g:B)
    (nu1:B measure_space) (nu2:A measure_space) (H0:A->bool) (C0:B->bool).
     group_homomorphism (Gk,G) jm /\
     y IN group_carrier G /\ y0 IN group_carrier G /\
     x IN group_carrier G /\ g IN group_carrier Gk /\
     measure_carrier nu1 SUBSET group_carrier Gk /\
     measure_carrier nu2 SUBSET group_carrier G /\
     C0 SUBSET group_carrier Gk /\ H0 SUBSET group_carrier G /\
     (!t. t IN measure_carrier nu1 ==> group_conjugation Gk g t IN C0) /\
     (!t. t IN measure_carrier nu2 ==> group_conjugation G x t IN H0) /\
     (!t. t IN measure_carrier nu2
          ==> group_conjugation G (jm g)
                (group_mul G (group_inv G y) (group_mul G t y)) =
              group_mul G (group_inv G y0)
                (group_mul G (group_conjugation G x t) y0)) /\
     twisted_coupled G jm y nu1 nu2
     ==> twisted_coupled G jm y0
           (pushforward_measure (group_conjugation Gk g) C0 nu1)
           (pushforward_measure (group_conjugation G x) H0 nu2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_coupled] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(jm:B->A) g IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the left-hand side *)
  MP_TAC(ISPECL
   [`group_conjugation G (x:A)`;
    `\t:A. group_mul G (group_inv G y0) (group_mul G t y0)`;
    `\t:A. group_mul G (group_inv G y0)
             (group_mul G (group_conjugation G x t) y0)`;
    `H0:A->bool`; `group_carrier (G:A group)`; `nu2:A measure_space`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  (* the right-hand side *)
  MP_TAC(ISPECL
   [`group_conjugation Gk (g:B)`; `jm:B->A`;
    `\t:B. (jm:B->A) (group_conjugation Gk g t)`;
    `C0:B->bool`; `group_carrier (G:A group)`; `nu1:B measure_space`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`jm:B->A`; `group_conjugation G ((jm:B->A) g)`;
    `\t:B. (jm:B->A) (group_conjugation Gk g t)`;
    `group_carrier (G:A group)`; `group_carrier (G:A group)`;
    `nu1:B measure_space`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_CONJUGATION] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B) IN group_carrier Gk` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_conjugation] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
         "pushforward_measure" with Failure _ -> false))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Regular elements of GL2 of a field with equal trace and determinant are   *)
(* conjugate (from GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET; the cyclic   *)
(* vector as in the proof of GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_   *)
(* FIELD).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDOI_GL2_REGULAR_CONJUGATE = prove
 (`!(r:A ring) (c0:A^2^2) (c:A^2^2).
     field r /\ c0 IN group_carrier(general_linear_group r) /\
     gl2_regular_semisimple r c0 /\
     c IN group_carrier(general_linear_group r) /\
     ring_matrix_trace r c = ring_matrix_trace r c0 /\
     ring_matrix_det r c = ring_matrix_det r c0
     ==> ?g. g IN group_carrier(general_linear_group r) /\
             c = group_mul (general_linear_group r)
                   (group_inv (general_linear_group r) g)
                   (group_mul (general_linear_group r) c0 g)`,
  let h4_cyc = prove
   (`!(r:A ring) a b c e.
       field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
       c IN ring_carrier r /\ e IN ring_carrier r /\
       ring_unit r
        (ring_sub r (ring_pow r (ring_add r a e) 2)
          (ring_mul r (ring_of_num r 4)
            (ring_sub r (ring_mul r a e) (ring_mul r b c))))
       ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                 ring_unit r
                  (ring_sub r (ring_mul r p (ring_add r (ring_mul r c p)
                    (ring_mul r e q)))
                    (ring_mul r (ring_add r (ring_mul r a p) (ring_mul r b q))
                      q))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`; `e:A`]
      LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES) THEN
    ASM_SIMP_TAC[FIELD_IMP_LOCAL_RING] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_0 r:A`];
      MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_1 r:A`];
      MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_1 r:A`]] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO;
      RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_SUB_LZERO;
      RING_SUB_RZERO; RING_ADD; RING_MUL]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c0:A^2^2`]
    GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix r (g:A^2^2)` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group r)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:A^2^2)$1$1 IN ring_carrier r /\ g$1$2 IN ring_carrier r /\
      g$2$1 IN ring_carrier r /\ g$2$2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`;
                     `(g:A^2^2)$2$1`; `(g:A^2^2)$2$2`] RING_MATRIX_MAT2) THEN
      REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`;
                   `(g:A^2^2)$2$1`; `(g:A^2^2)$2$2`] h4_cyc) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `g:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th); GSYM(CONJUNCT2
        th)]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC))
        THEN
      MAP_EVERY EXISTS_TAC [`p:A`; `q:A`] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL]];
    DISCH_THEN(MP_TAC o SPEC `c:A^2^2` o MATCH_MP (SET_RULE
     `s = t ==> !x:A^2^2. x IN t ==> x IN s`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g:A^2^2` THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Sigma-conjugacy in group form.                                            *)
(* ------------------------------------------------------------------------- *)

let CBDOI_IS_SIGMA_CONJ = prove
 (`!(r:B ring) (s:B->B) (d0:B^2^2) (d:B^2^2).
     group_homomorphism (general_linear_group r,general_linear_group r)
                        (ring_matrix_map s:B^2^2->B^2^2) /\
     d0 IN group_carrier(general_linear_group r)
     ==> (is_sigma_conj r s d0 d <=>
          ?x. x IN group_carrier(general_linear_group r) /\
              d = group_mul (general_linear_group r)
                    (group_inv (general_linear_group r) x)
                    (group_mul (general_linear_group r) d0
                       (ring_matrix_map s x)))`,
  let mulc = GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
    (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP)))) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:B^2^2. x IN group_carrier(general_linear_group r)
              ==> ring_matrix_map (s:B->B) x IN
                  group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (general_linear_group r,general_linear_group r)
                         (ring_matrix_map (s:B->B):B^2^2->B^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B^2^2. x IN group_carrier(general_linear_group r)
              ==> group_mul (general_linear_group r)
                    (group_mul (general_linear_group r)
                       (group_inv (general_linear_group r) x) d0)
                    (ring_matrix_map (s:B->B) x) =
                  group_mul (general_linear_group r)
                    (group_inv (general_linear_group r) x)
                    (group_mul (general_linear_group r) d0
                       (ring_matrix_map s x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[is_sigma_conj; mulc] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The definition of are_matching_on for a pair, with its abbreviations      *)
(* expanded and the twisted centralizer folded.                              *)
(* ------------------------------------------------------------------------- *)

let CBDOI_ARE_MATCHING_ON = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex) (f:A^2^2->complex).
     are_matching_on rk (mtopology(absolute_value_metric (rk:A ring) fk)) rl
       (mtopology(absolute_value_metric (rl:B ring) fl)) j s n mul muk (ph)
       (f) <=>
     (!d c y nu1 nu2 v v'.
          d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
          gl2_regular_semisimple rl (sigma_norm_pow
            (general_linear_group rl:(B^2^2)group)
            (ring_matrix_map s:B^2^2->B^2^2) n (d)) /\
          c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
          gl2_regular_semisimple rk (c) /\
          y IN group_carrier(general_linear_group rl:(B^2^2)group) /\
          (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
            (general_linear_group rl:(B^2^2)group) (group_inv
            (general_linear_group rl:(B^2^2)group) (y)) (group_mul
            (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
            (general_linear_group rl:(B^2^2)group)
            (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y)) /\
          haar_measure (subgroup_generated
            (general_linear_group rk:(A^2^2)group) (group_centralizer
            (general_linear_group rk:(A^2^2)group) {c})) (subtopology
            (general_linear_topology rk
            (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
            (group_centralizer
            (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
          haar_measure (subgroup_generated
            (general_linear_group rl:(B^2^2)group) (twisted_centralizer
            (general_linear_group rl:(B^2^2)group)
            (ring_matrix_map s:B^2^2->B^2^2) (d))) (subtopology
            (general_linear_topology rl
            (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
            (twisted_centralizer (general_linear_group rl:(B^2^2)group)
            (ring_matrix_map s:B^2^2->B^2^2) (d))) nu2 /\
          twisted_coupled (general_linear_group rl:(B^2^2)group)
            (ring_matrix_map j:A^2^2->B^2^2) y nu1 nu2 /\
          is_twisted_orbital_integral_on (general_linear_group rl:(B^2^2)group)
            (general_linear_topology rl
            (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
            (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph) (v') /\
          is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
            (general_linear_topology rk
            (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
            (c) muk nu1 (f) (v)
          ==> v' = v) /\
     (!c nu1 v.
          c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
          gl2_regular_semisimple rk (c) /\
          ~(?d y. d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                  y IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                  (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
                    (general_linear_group rl:(B^2^2)group) (group_inv
                    (general_linear_group rl:(B^2^2)group) (y)) (group_mul
                    (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                    (general_linear_group rl:(B^2^2)group)
                    (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y))) /\
          haar_measure (subgroup_generated
            (general_linear_group rk:(A^2^2)group) (group_centralizer
            (general_linear_group rk:(A^2^2)group) {c})) (subtopology
            (general_linear_topology rk
            (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
            (group_centralizer
            (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
          is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
            (general_linear_topology rk
            (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
            (c) muk nu1 (f) (v)
          ==> v = Cx(&0))`,
  REWRITE_TAC[are_matching_on; twisted_centralizer; LET_DEF; LET_END_DEF;
              GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Transport of a matching pair of integrals to a base triple: if d is a     *)
(* sigma-conjugate of d0, jm c0 = y0^-1 N(d0) y0 and jm c = y^-1 N(d) y,     *)
(* then c is a conjugate of c0, and a twisted orbital integral at d, an      *)
(* orbital integral at c for measures coupled through y are such integrals   *)
(* at d0 and c0 for (transported) measures coupled through y0.               *)
(* ------------------------------------------------------------------------- *)

let CBDOI_MATCHING_TRANSPORT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex) (f:A^2^2->complex)
    (d0:B^2^2) (c0:A^2^2) (y0:B^2^2) (d:B^2^2) (c:A^2^2) (y:B^2^2)
    (nu1:(A^2^2)measure_space) (nu2:(B^2^2)measure_space)
    (v:complex) (v':complex).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     haar_measure (general_linear_group rl:(B^2^2)group)
       (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) mul /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
     d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
     c0 IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     gl2_regular_semisimple rk (c0) /\
     y0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
     (ring_matrix_map j:A^2^2->B^2^2) c0 = group_mul
       (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
       (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) n (d0)) (y0)) /\
     is_sigma_conj rl s d0 d /\
     d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
     gl2_regular_semisimple rl (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) n (d)) /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     y IN group_carrier(general_linear_group rl:(B^2^2)group) /\
     (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
       (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group) (y)) (group_mul
       (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y)) /\
     haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       (subtopology (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
     haar_measure (subgroup_generated (general_linear_group rl:(B^2^2)group)
       (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d))) (subtopology
       (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
       (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d))) nu2 /\
     twisted_coupled (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map j:A^2^2->B^2^2) y nu1 nu2 /\
     is_twisted_orbital_integral_on (general_linear_group rl:(B^2^2)group)
       (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
       (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph) (v') /\
     is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1
       (f) (v)
     ==> ?nu1' nu2'.
           haar_measure (subgroup_generated
             (general_linear_group rk:(A^2^2)group) (group_centralizer
             (general_linear_group rk:(A^2^2)group) {c0})) (subtopology
             (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
             (group_centralizer
             (general_linear_group rk:(A^2^2)group) {c0})) nu1' /\
           haar_measure (subgroup_generated
             (general_linear_group rl:(B^2^2)group) (twisted_centralizer
             (general_linear_group rl:(B^2^2)group)
             (ring_matrix_map s:B^2^2->B^2^2) (d0))) (subtopology
             (general_linear_topology rl
             (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
             (twisted_centralizer (general_linear_group rl:(B^2^2)group)
             (ring_matrix_map s:B^2^2->B^2^2) (d0))) nu2' /\
           twisted_coupled (general_linear_group rl:(B^2^2)group)
             (ring_matrix_map j:A^2^2->B^2^2) y0 nu1' nu2' /\
           is_twisted_orbital_integral_on
             (general_linear_group rl:(B^2^2)group) (general_linear_topology rl
             (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
             (ring_matrix_map s:B^2^2->B^2^2) (d0) mul nu2' (ph) (v') /\
           is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
             (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
             (c0) muk nu1' (f) (v)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "lcp haarl haark d0 c0 regc0 y0 e0 sc d regd c y e hk hl cpl to oi" THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_GL2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the conjugator x with d = x^-1 d0 s(x), and the norm of d *)
  MP_TAC(ISPECL [`rl:B ring`; `s:B->B`; `d0:B^2^2`; `d:B^2^2`]
    CBDOI_IS_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(ring_matrix_map s:B^2^2->B^2^2) x IN
    group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
     ((general_linear_group rl:(B^2^2)group),(general_linear_group
     rl:(B^2^2)group)) (ring_matrix_map s:B^2^2->B^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`; `d0:B^2^2`; `x:B^2^2`]
    TWISTED_NORM_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (fun th -> SUBST_ALL_TAC th THEN LABEL_TAC "nm" th) (K ALL_TAC))) THEN
  ABBREV_TAC `m0:B^2^2 = sigma_norm_pow (general_linear_group rl:(B^2^2)group)
    (ring_matrix_map s:B^2^2->B^2^2) n (d0)` THEN
  (* c has the trace and the determinant of c0 *)
  SUBGOAL_THEN
   `ring_matrix_trace rk (c:A^2^2) = ring_matrix_trace rk (c0:A^2^2) /\
    ring_matrix_det rk (c:A^2^2) = ring_matrix_det rk (c0:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism (rk,rl) (j:A->B) /\
      (!a b. a IN ring_carrier rk /\ b IN ring_carrier rk /\ j a = j b
             ==> a = b)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism (rk,rl) (j:A->B)` THEN
      REWRITE_TAC[ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix rk (c:A^2^2) /\ ring_matrix rk (c0:A^2^2)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "c" MP_TAC THEN USE_THEN "c0" MP_TAC THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THENL
     [MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c:A^2^2`]
        RING_MATRIX_TRACE_MAP) THEN
      MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c0:A^2^2`]
        RING_MATRIX_TRACE_MAP);
      MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c:A^2^2`]
        RING_MATRIX_DET_MAP) THEN
      MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c0:A^2^2`]
        RING_MATRIX_DET_MAP)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CBDOI_GL_CONJ_TRACE_DET; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  (* so c = g^-1 c0 g *)
  MP_TAC(ISPECL [`rk:A ring`; `c0:A^2^2`; `c:A^2^2`]
    CBDOI_GL2_REGULAR_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `group_homomorphism
    ((general_linear_group rk:(A^2^2)group),(general_linear_group
    rl:(B^2^2)group)) (ring_matrix_map j:A^2^2->B^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `(ring_matrix_map j:A^2^2->B^2^2) g IN
    group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the two descriptions of jm c *)
  SUBGOAL_THEN
   `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
     (general_linear_group rl:(B^2^2)group)
     ((ring_matrix_map j:A^2^2->B^2^2) g))
      (group_mul (general_linear_group rl:(B^2^2)group) (group_mul
        (general_linear_group rl:(B^2^2)group) (group_inv
        (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
        (general_linear_group rl:(B^2^2)group) (m0) (y0)))
        ((ring_matrix_map j:A^2^2->B^2^2) g)) =
    group_mul (general_linear_group rl:(B^2^2)group) (group_inv
      (general_linear_group rl:(B^2^2)group) (y)) (group_mul
      (general_linear_group rl:(B^2^2)group) (group_mul
      (general_linear_group rl:(B^2^2)group) (group_inv
      (general_linear_group rl:(B^2^2)group) (x)) (group_mul
      (general_linear_group rl:(B^2^2)group) (m0) (x))) (y))`
  (LABEL_TAC "E") THENL
   [REMOVE_THEN "e" MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  (* carriers of the measures *)
  SUBGOAL_THEN
   `measure_carrier (nu1:(A^2^2)measure_space) = group_centralizer
     (general_linear_group rk:(A^2^2)group) {group_mul
     (general_linear_group rk:(A^2^2)group) (group_inv
     (general_linear_group rk:(A^2^2)group) (g)) (group_mul
     (general_linear_group rk:(A^2^2)group) (c0) (g))} /\
    measure_carrier (nu2:(B^2^2)measure_space) = twisted_centralizer
      (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
      (group_mul (general_linear_group rl:(B^2^2)group) (group_inv
      (general_linear_group rl:(B^2^2)group) (x)) (group_mul
      (general_linear_group rl:(B^2^2)group) (d0)
      ((ring_matrix_map s:B^2^2->B^2^2) (x))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDOI_HAAR_SUBGROUP_CARRIER THENL
     [MAP_EVERY EXISTS_TAC [`(general_linear_group rk:(A^2^2)group)`;
       `(general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`];
      MAP_EVERY EXISTS_TAC [`(general_linear_group rl:(B^2^2)group)`;
        `(general_linear_topology rl
        (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`]] THEN
    ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  (* y jm(g)^-1 y0^-1 x commutes with the twisted centralizer of d *)
  SUBGOAL_THEN
   `!t. t IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (group_mul
     (general_linear_group rl:(B^2^2)group) (group_inv
     (general_linear_group rl:(B^2^2)group) (x)) (group_mul
     (general_linear_group rl:(B^2^2)group) (d0)
     ((ring_matrix_map s:B^2^2->B^2^2) (x))))
        ==> group_conjugation (general_linear_group rl:(B^2^2)group)
          ((ring_matrix_map j:A^2^2->B^2^2) g)
              (group_mul (general_linear_group rl:(B^2^2)group) (group_inv
                (general_linear_group rl:(B^2^2)group) y) (group_mul
                (general_linear_group rl:(B^2^2)group) t y)) =
            group_mul (general_linear_group rl:(B^2^2)group) (group_inv
              (general_linear_group rl:(B^2^2)group) y0)
              (group_mul (general_linear_group rl:(B^2^2)group)
                (group_conjugation
                (general_linear_group rl:(B^2^2)group) x t) y0)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `t:B^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B^2^2) IN group_carrier(general_linear_group
      rl:(B^2^2)group)` ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN
      REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `z:B^2^2 =
      group_mul (general_linear_group rl:(B^2^2)group) y
       (group_mul (general_linear_group rl:(B^2^2)group) (group_inv
         (general_linear_group rl:(B^2^2)group)
         ((ring_matrix_map j:A^2^2->B^2^2) g))
         (group_mul (general_linear_group rl:(B^2^2)group) (group_inv
           (general_linear_group rl:(B^2^2)group) y0) x))` THEN
    SUBGOAL_THEN
     `group_inv (general_linear_group rl:(B^2^2)group) y0 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
     group_inv (general_linear_group rl:(B^2^2)group)
       ((ring_matrix_map j:A^2^2->B^2^2) g) IN
       group_carrier(general_linear_group rl:(B^2^2)group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:B^2^2) IN group_carrier(general_linear_group
      rl:(B^2^2)group)` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
      (general_linear_group rl:(B^2^2)group) (x)) (group_mul
      (general_linear_group rl:(B^2^2)group) (m0)
      (x)) IN group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rl:(B^2^2)group) z t = group_mul
       (general_linear_group rl:(B^2^2)group) t (z:B^2^2)`
    MP_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
      EXISTS_TAC `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
        (general_linear_group rl:(B^2^2)group) (x)) (group_mul
        (general_linear_group rl:(B^2^2)group) (m0) (x))` THEN
      ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "regd" MP_TAC THEN REWRITE_TAC[gl2_regular_semisimple];
        EXPAND_TAC "z" THEN USE_THEN "E" MP_TAC THEN GROUP_TAC;
        MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
          `j:A->B`; `s:B->B`; `n:num`; `group_mul
          (general_linear_group rl:(B^2^2)group) (group_inv
          (general_linear_group rl:(B^2^2)group) (x)) (group_mul
          (general_linear_group rl:(B^2^2)group) (d0)
          ((ring_matrix_map s:B^2^2->B^2^2) (x)))`; `t:B^2^2`; `t:B^2^2`]
          TWISTED_CENTRALIZER_REGULAR_ABELIAN) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      EXPAND_TAC "z" THEN REWRITE_TAC[group_conjugation] THEN GROUP_TAC];
    ALL_TAC] THEN
  (* where the conjugations take the two centralizers *)
  SUBGOAL_THEN
   `twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (group_mul
     (general_linear_group rl:(B^2^2)group) (group_inv
     (general_linear_group rl:(B^2^2)group) (x)) (group_mul
     (general_linear_group rl:(B^2^2)group) (d0)
     ((ring_matrix_map s:B^2^2->B^2^2)
     (x)))) SUBSET group_carrier(general_linear_group rl:(B^2^2)group) /\
   twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2)
     (d0) SUBSET group_carrier(general_linear_group rl:(B^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (group_mul
     (general_linear_group rl:(B^2^2)group) (group_inv
     (general_linear_group rl:(B^2^2)group) (x)) (group_mul
     (general_linear_group rl:(B^2^2)group) (d0)
     ((ring_matrix_map s:B^2^2->B^2^2) (x))))
        ==> group_conjugation (general_linear_group rl:(B^2^2)group) x t IN
          twisted_centralizer (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) (d0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`; `(ring_matrix_map
     s:B^2^2->B^2^2)`; `d0:B^2^2`; `x:B^2^2`]
      CBDOI_TWISTED_CENTRALIZER_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_centralizer
     (general_linear_group rk:(A^2^2)group) {group_mul
     (general_linear_group rk:(A^2^2)group) (group_inv
     (general_linear_group rk:(A^2^2)group) (g)) (group_mul
     (general_linear_group rk:(A^2^2)group) (c0) (g))}
        ==> group_conjugation (general_linear_group rk:(A^2^2)group) g t IN
          group_centralizer (general_linear_group rk:(A^2^2)group) {c0}`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A^2^2` THEN
    ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING; GROUP_MUL; GROUP_INV;
                 GROUP_CONJUGATION] THEN
    REWRITE_TAC[group_conjugation] THEN STRIP_TAC THEN
    POP_ASSUM MP_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  (* the transported measures *)
  MP_TAC(ISPECL
   [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
     `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
    `c0:A^2^2`; `g:A^2^2`]
   (INST_TYPE [`:2`,`:N`] CBDOI_ORBITAL_INTEGRAL_CONJUGATE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group rl:(B^2^2)group)`; `(general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
     `(ring_matrix_map s:B^2^2->B^2^2)`; `mul:(B^2^2)measure_space`;
    `nu2:(B^2^2)measure_space`; `d0:B^2^2`; `x:B^2^2`]
   (INST_TYPE [`:2`,`:N`] CBDOI_TWISTED_ORBITAL_INTEGRAL_CONJUGATE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`pushforward_measure (group_conjugation
     (general_linear_group rk:(A^2^2)group) g) (group_centralizer
     (general_linear_group rk:(A^2^2)group) {c0})
       (nu1:(A^2^2)measure_space)`;
    `pushforward_measure (group_conjugation
      (general_linear_group rl:(B^2^2)group) x) (twisted_centralizer
      (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
      (d0))
       (nu2:(B^2^2)measure_space)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CBDOI_TWISTED_COUPLED_CONJUGATE THEN
    EXISTS_TAC `y:B^2^2` THEN
    ASM_REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Matching on representatives. In the first theorem the vanishing at the    *)
(* regular elements of GL2(rk) that are not conjugate to a norm is asked     *)
(* of the orbital integrals of f (its fourth antecedent is the second        *)
(* clause of are_matching_on); the second, in which f itself vanishes on     *)
(* their classes, is a corollary.                                            *)
(* ------------------------------------------------------------------------- *)

let ARE_MATCHING_ON_REPRESENTATIVES_INTEGRAL = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space) (ph:B^2^2->complex)
    (f:A^2^2->complex) (R:B^2^2->A^2^2->B^2^2->bool).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\
   haar_measure (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) mul /\
   haar_measure (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
   is_test_fn_on (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) (ph) /\
   is_test_fn_on (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (f) /\
   (!d0 c0 y0. R d0 c0 y0
               ==> d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                   c0 IN group_carrier(general_linear_group rk:(A^2^2)group) /\
                   gl2_regular_semisimple rk (c0) /\
                   y0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                   (ring_matrix_map j:A^2^2->B^2^2) c0 = group_mul
                     (general_linear_group rl:(B^2^2)group) (group_inv
                     (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
                     (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                     (general_linear_group rl:(B^2^2)group)
                     (ring_matrix_map s:B^2^2->B^2^2) n (d0)) (y0))) /\
   (!d0 c0 y0 nu1 nu2 v v'.
        R d0 c0 y0 /\
        haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c0}))
          (subtopology (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c0}))
          nu1 /\
        haar_measure (subgroup_generated (general_linear_group rl:(B^2^2)group)
          (twisted_centralizer (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) (d0))) (subtopology
          (general_linear_topology rl
          (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
          (twisted_centralizer (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) (d0))) nu2 /\
        twisted_coupled (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map j:A^2^2->B^2^2) y0 nu1 nu2 /\
        is_twisted_orbital_integral_on (general_linear_group rl:(B^2^2)group)
          (general_linear_topology rl
          (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
          (ring_matrix_map s:B^2^2->B^2^2) (d0) mul nu2 (ph) (v') /\
        is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
          (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (c0) muk nu1 (f) (v)
        ==> v' = v) /\
   (!d. d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
        gl2_regular_semisimple rl (sigma_norm_pow
          (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) n (d)) /\
        ~(?d0 c0 y0. R d0 c0 y0 /\ is_sigma_conj rl s d0 d)
        ==> (!x. x IN group_carrier(general_linear_group rl:(B^2^2)group) ==>
          ph(group_mul (general_linear_group rl:(B^2^2)group) (group_inv
          (general_linear_group rl:(B^2^2)group) (x)) (group_mul
          (general_linear_group rl:(B^2^2)group) (d)
          ((ring_matrix_map s:B^2^2->B^2^2) (x)))) = Cx(&0)) /\
            (!c g y. c IN group_carrier(general_linear_group
              rk:(A^2^2)group) /\
                     g IN group_carrier(general_linear_group
                       rk:(A^2^2)group) /\
                     y IN group_carrier(general_linear_group
                       rl:(B^2^2)group) /\
                     (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
                       (general_linear_group rl:(B^2^2)group) (group_inv
                       (general_linear_group rl:(B^2^2)group) (y)) (group_mul
                       (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                       (general_linear_group rl:(B^2^2)group)
                       (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y))
                     ==> f(group_mul (general_linear_group rk:(A^2^2)group)
                       (group_inv (general_linear_group rk:(A^2^2)group) (g))
                       (group_mul (general_linear_group rk:(A^2^2)group) (c)
                       (g))) = Cx(&0))) /\
   (!c nu1 v.
        c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
        gl2_regular_semisimple rk (c) /\
        ~(?d y. d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                y IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
                  (general_linear_group rl:(B^2^2)group) (group_inv
                  (general_linear_group rl:(B^2^2)group) (y)) (group_mul
                  (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                  (general_linear_group rl:(B^2^2)group)
                  (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y))) /\
        haar_measure (subgroup_generated
          (general_linear_group rk:(A^2^2)group) (group_centralizer
          (general_linear_group rk:(A^2^2)group) {c})) (subtopology
          (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer
          (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
        is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
          (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (c) muk nu1 (f) (v)
        ==> v = Cx(&0))
   ==> are_matching_on rk (mtopology(absolute_value_metric (rk:A ring) fk)) rl
     (mtopology(absolute_value_metric (rl:B ring) fl)) j s n mul muk (ph) (f)`,
  let zero_lemma = prove
   (`!(m:C measure_space) (h:C->complex).
       (!x. x IN measure_carrier m ==> h x = Cx(&0))
       ==> measure_integral m h = Cx(&0)`,
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MESON_TAC[MEASURE_INTEGRAL_ZERO_ON]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "lcp haarl haark testl testk r1 r2 r3 r4" THEN
  SUBGOAL_THEN
   `measure_carrier (mul:(B^2^2)measure_space) =
     group_carrier(general_linear_group rl:(B^2^2)group) /\
    measure_carrier (muk:(A^2^2)measure_space) =
      group_carrier(general_linear_group rk:(A^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`;
       `(general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
       `mul:(B^2^2)measure_space`]
        CBDOI_HAAR_MEASURE_FACTS);
      MP_TAC(ISPECL [`(general_linear_group rk:(A^2^2)group)`;
        `(general_linear_topology rk
        (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
        `muk:(A^2^2)measure_space`]
        CBDOI_HAAR_MEASURE_FACTS)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CBDOI_ARE_MATCHING_ON] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC
     `?d0 c0 y0. (R:B^2^2->A^2^2->B^2^2->bool) d0 c0 y0 /\
                 is_sigma_conj rl (s:B->B) d0 d`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `d0:B^2^2` (X_CHOOSE_THEN `c0:A^2^2`
       (X_CHOOSE_THEN `y0:B^2^2` STRIP_ASSUME_TAC))) THEN
      USE_THEN "r1" (MP_TAC o SPECL [`d0:B^2^2`; `c0:A^2^2`; `y0:B^2^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
         `s:B->B`; `n:num`; `mul:(B^2^2)measure_space`;
         `muk:(A^2^2)measure_space`;
        `ph:B^2^2->complex`; `f:A^2^2->complex`;
        `d0:B^2^2`; `c0:A^2^2`; `y0:B^2^2`; `d:B^2^2`; `c:A^2^2`; `y:B^2^2`;
        `nu1:(A^2^2)measure_space`; `nu2:(B^2^2)measure_space`;
        `v:complex`; `v':complex`] CBDOI_MATCHING_TRANSPORT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `nu1':(A^2^2)measure_space`
       (X_CHOOSE_THEN `nu2':(B^2^2)measure_space` STRIP_ASSUME_TAC)) THEN
      USE_THEN "r2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`d0:B^2^2`; `c0:A^2^2`; `y0:B^2^2`; `nu1':(A^2^2)measure_space`;
        `nu2':(B^2^2)measure_space`] THEN
      ASM_REWRITE_TAC[];
      (* no base triple: both integrals vanish *)
      REMOVE_THEN "r2" (K ALL_TAC) THEN
      USE_THEN "r3" (MP_TAC o SPEC `d:B^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPECL [`c:A^2^2`])) THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `!g. g IN group_carrier(general_linear_group rk:(A^2^2)group) ==>
         (f:A^2^2->complex)(group_mul (general_linear_group rk:(A^2^2)group)
         (group_inv (general_linear_group rk:(A^2^2)group) (g)) (group_mul
         (general_linear_group rk:(A^2^2)group) (c) (g))) = Cx(&0)`
      ASSUME_TAC THENL
       [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `y:B^2^2` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `v' = Cx(&0) /\ v = Cx(&0)`
       (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `is_twisted_orbital_integral_on
         (general_linear_group rl:(B^2^2)group) (general_linear_topology rl
         (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
         (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph:B^2^2->complex)
         (v')` THEN
        REWRITE_TAC[is_twisted_orbital_integral_on] THEN
        DISCH_THEN(X_CHOOSE_THEN `w:B^2^2->real`
          (SUBST1_TAC o CONJUNCT2));
        UNDISCH_TAC `is_orbital_integral_on
          (general_linear_group rk:(A^2^2)group) (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1
          (f:A^2^2->complex) (v)` THEN
        REWRITE_TAC[is_orbital_integral_on] THEN
        DISCH_THEN(X_CHOOSE_THEN `w:A^2^2->real`
          (SUBST1_TAC o CONJUNCT2))] THEN
      MATCH_MP_TAC zero_lemma THEN
      ASM_SIMP_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO]];
    USE_THEN "r4" ACCEPT_TAC]);;

let ARE_MATCHING_ON_REPRESENTATIVES = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space) (ph:B^2^2->complex)
    (f:A^2^2->complex) (R:B^2^2->A^2^2->B^2^2->bool).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\
   haar_measure (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) mul /\
   haar_measure (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
   is_test_fn_on (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) (ph) /\
   is_test_fn_on (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (f) /\
   (!d0 c0 y0. R d0 c0 y0
               ==> d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                   c0 IN group_carrier(general_linear_group rk:(A^2^2)group) /\
                   gl2_regular_semisimple rk (c0) /\
                   y0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                   (ring_matrix_map j:A^2^2->B^2^2) c0 = group_mul
                     (general_linear_group rl:(B^2^2)group) (group_inv
                     (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
                     (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                     (general_linear_group rl:(B^2^2)group)
                     (ring_matrix_map s:B^2^2->B^2^2) n (d0)) (y0))) /\
   (!d0 c0 y0 nu1 nu2 v v'.
        R d0 c0 y0 /\
        haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c0}))
          (subtopology (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c0}))
          nu1 /\
        haar_measure (subgroup_generated (general_linear_group rl:(B^2^2)group)
          (twisted_centralizer (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) (d0))) (subtopology
          (general_linear_topology rl
          (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
          (twisted_centralizer (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) (d0))) nu2 /\
        twisted_coupled (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map j:A^2^2->B^2^2) y0 nu1 nu2 /\
        is_twisted_orbital_integral_on (general_linear_group rl:(B^2^2)group)
          (general_linear_topology rl
          (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
          (ring_matrix_map s:B^2^2->B^2^2) (d0) mul nu2 (ph) (v') /\
        is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
          (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (c0) muk nu1 (f) (v)
        ==> v' = v) /\
   (!d. d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
        gl2_regular_semisimple rl (sigma_norm_pow
          (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) n (d)) /\
        ~(?d0 c0 y0. R d0 c0 y0 /\ is_sigma_conj rl s d0 d)
        ==> (!x. x IN group_carrier(general_linear_group rl:(B^2^2)group) ==>
          ph(group_mul (general_linear_group rl:(B^2^2)group) (group_inv
          (general_linear_group rl:(B^2^2)group) (x)) (group_mul
          (general_linear_group rl:(B^2^2)group) (d)
          ((ring_matrix_map s:B^2^2->B^2^2) (x)))) = Cx(&0)) /\
            (!c g y. c IN group_carrier(general_linear_group
              rk:(A^2^2)group) /\
                     g IN group_carrier(general_linear_group
                       rk:(A^2^2)group) /\
                     y IN group_carrier(general_linear_group
                       rl:(B^2^2)group) /\
                     (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
                       (general_linear_group rl:(B^2^2)group) (group_inv
                       (general_linear_group rl:(B^2^2)group) (y)) (group_mul
                       (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                       (general_linear_group rl:(B^2^2)group)
                       (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y))
                     ==> f(group_mul (general_linear_group rk:(A^2^2)group)
                       (group_inv (general_linear_group rk:(A^2^2)group) (g))
                       (group_mul (general_linear_group rk:(A^2^2)group) (c)
                       (g))) = Cx(&0))) /\
   (!c g. c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
          gl2_regular_semisimple rk (c) /\
          g IN group_carrier(general_linear_group rk:(A^2^2)group) /\
          ~(?d y. d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                  y IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                  (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
                    (general_linear_group rl:(B^2^2)group) (group_inv
                    (general_linear_group rl:(B^2^2)group) (y)) (group_mul
                    (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                    (general_linear_group rl:(B^2^2)group)
                    (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y)))
          ==> f(group_mul (general_linear_group rk:(A^2^2)group) (group_inv
            (general_linear_group rk:(A^2^2)group) (g)) (group_mul
            (general_linear_group rk:(A^2^2)group) (c) (g))) = Cx(&0))
   ==> are_matching_on rk (mtopology(absolute_value_metric (rk:A ring) fk)) rl
     (mtopology(absolute_value_metric (rl:B ring) fl)) j s n mul muk (ph) (f)`,
  let zero_lemma = prove
   (`!(m:C measure_space) (h:C->complex).
       (!x. x IN measure_carrier m ==> h x = Cx(&0))
       ==> measure_integral m h = Cx(&0)`,
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MESON_TAC[MEASURE_INTEGRAL_ZERO_ON]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "lcp haarl haark testl testk r1 r2 r3 r4" THEN
  MATCH_MP_TAC ARE_MATCHING_ON_REPRESENTATIVES_INTEGRAL THEN
  EXISTS_TAC `R:B^2^2->A^2^2->B^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  CBDOI_FACTS_TAC
   (ISPECL [`general_linear_group rk:(A^2^2)group`;
            `general_linear_topology rk
              (mtopology(absolute_value_metric rk fk)):(A^2^2)topology`;
            `muk:(A^2^2)measure_space`] CBDOI_HAAR_MEASURE_FACTS) [2] THEN
  MAP_EVERY X_GEN_TAC
   [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
    (general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1
    (f:A^2^2->complex) (v)` THEN
  REWRITE_TAC[is_orbital_integral_on] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^2^2->real` (SUBST1_TAC o CONJUNCT2)) THEN
  MATCH_MP_TAC zero_lemma THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL] THEN
  SUBGOAL_THEN `(f:A^2^2->complex)(group_mul
    (general_linear_group rk:(A^2^2)group) (group_inv
    (general_linear_group rk:(A^2^2)group) (x)) (group_mul
    (general_linear_group rk:(A^2^2)group) (c) (x))) = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
  USE_THEN "r4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The central shift of a matching pair (O4 for are_matching_on).            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Regular elements and twisted centralizers of central multiples.           *)
(* ------------------------------------------------------------------------- *)

let CBDOI_GL2_REGULAR_SCALAR_MUL = prove
 (`!(r:A ring) a (m:A^2^2).
     ring_unit r a /\ m IN group_carrier(general_linear_group r)
     ==> (gl2_regular_semisimple r
            (group_mul (general_linear_group r) (ring_matrix_scalar r a) m) <=>
          gl2_regular_semisimple r m)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; gl2_regular_semisimple] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_SCALAR_MUL;
               DIMINDEX_2] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`] RING_MATRIX_DET) THEN
  SPEC_TAC(`ring_matrix_det r (m:A^2^2)`,`dm:A`) THEN
  SPEC_TAC(`ring_matrix_trace r (m:A^2^2)`,`tt:A`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r (ring_mul r a tt) 2)
      (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r a 2) dm)) =
    ring_mul (r:A ring) (ring_pow r a 2)
      (ring_sub r (ring_pow r tt 2) (ring_mul r (ring_of_num r 4) dm))`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL_EQ; RING_POW; RING_SUB; RING_MUL; RING_OF_NUM;
               RING_UNIT_POW]);;

let CBDOI_TWISTED_CENTRALIZER_CENTRAL_MUL = prove
 (`!(G:A group) (s:A->A) (a:A) (d:A).
     a IN group_carrier G /\ d IN group_carrier G /\
     (!x. x IN group_carrier G ==> s x IN group_carrier G) /\
     (!x. x IN group_carrier G ==> group_mul G a x = group_mul G x a)
     ==> twisted_centralizer G s
       (group_mul G a d) = twisted_centralizer G s d`,
  REPEAT GEN_TAC THEN INTRO_TAC "a d s comm" THEN
  REWRITE_TAC[twisted_centralizer; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `t:A` THEN
  ASM_CASES_TAC `(t:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:A->A) t IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "comm" (MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G a
      (group_mul G (group_mul G t d) (group_inv G ((s:A->A) t))) =
    group_mul G a d` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN GROUP_TAC;
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The twisted norm of a scalar multiple: N(a d) = (a s(a) .. s^(m-1)(a))    *)
(* N(d).                                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDOI_SIGMA_NORM_POW_SCALAR_MUL = prove
 (`!(r:A ring) (s:A->A) (a:A) (d:A^2^2) m.
     ring_homomorphism (r,r) s /\
     group_homomorphism ((general_linear_group
       r:(A^2^2)group),(general_linear_group r:(A^2^2)group))
       (ring_matrix_map s:A^2^2->A^2^2) /\
     ring_unit r a /\ d IN group_carrier (general_linear_group r:(A^2^2)group)
     ==> sigma_norm_pow (general_linear_group r:(A^2^2)group)
       (ring_matrix_map s:A^2^2->A^2^2) m
           (group_mul (general_linear_group r:(A^2^2)group)
             (ring_matrix_scalar r a) d) =
         group_mul (general_linear_group r:(A^2^2)group)
           (ring_matrix_scalar r
              (ring_product r {i | i < m} (\i. ITER i s a)))
           (sigma_norm_pow (general_linear_group r:(A^2^2)group)
             (ring_matrix_map s:A^2^2->A^2^2) m d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier (general_linear_group r:(A^2^2)group) ==>
     (ring_matrix_map s:A^2^2->A^2^2) x IN group_carrier
     (general_linear_group r:(A^2^2)group)) /\
    (!x y. x IN group_carrier (general_linear_group r:(A^2^2)group) /\
           y IN group_carrier (general_linear_group r:(A^2^2)group)
           ==> (ring_matrix_map s:A^2^2->A^2^2) (group_mul
             (general_linear_group r:(A^2^2)group) x y) = group_mul
             (general_linear_group r:(A^2^2)group)
             ((ring_matrix_map s:A^2^2->A^2^2) x)
             ((ring_matrix_map s:A^2^2->A^2^2) y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
     ((general_linear_group r:(A^2^2)group),(general_linear_group
     r:(A^2^2)group)) (ring_matrix_map s:A^2^2->A^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ring_unit r (ITER i (s:A->A) a)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. ring_unit r b ==> ring_matrix_scalar r b IN group_carrier
     (general_linear_group r:(A^2^2)group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN group_carrier (general_linear_group r:(A^2^2)group) ==> ITER i
     (ring_matrix_map s:A^2^2->A^2^2) x IN group_carrier
     (general_linear_group r:(A^2^2)group)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ITER i (ring_matrix_map s:A^2^2->A^2^2) (group_mul
     (general_linear_group r:(A^2^2)group) (ring_matrix_scalar r a) d) =
        group_mul (general_linear_group r:(A^2^2)group) (ring_matrix_scalar r
          (ITER i s a)) (ITER i (ring_matrix_map s:A^2^2->A^2^2) d)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN ASM_SIMP_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. x IN group_carrier (general_linear_group r:(A^2^2)group)
          ==> sigma_norm_pow (general_linear_group r:(A^2^2)group)
            (ring_matrix_map s:A^2^2->A^2^2) (SUC m) x =
              group_mul (general_linear_group r:(A^2^2)group) (sigma_norm_pow
                (general_linear_group r:(A^2^2)group)
                (ring_matrix_map s:A^2^2->A^2^2) m x) (ITER m
                (ring_matrix_map s:A^2^2->A^2^2) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ADD1] THEN
    ASM_SIMP_TAC[SIGMA_NORM_POW_ADD; SIGMA_NORM_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. sigma_norm_pow (general_linear_group r:(A^2^2)group)
     (ring_matrix_map s:A^2^2->A^2^2) m d IN group_carrier
     (general_linear_group r:(A^2^2)group) /\
        ring_unit r (ring_product r {i | i < m} (\i. ITER i (s:A->A) a))`
  (LABEL_TAC "np") THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_UNIT_PRODUCT; FINITE_NUMSEG_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group r:(A^2^2)group)
     (ring_matrix_scalar r a) d IN group_carrier
     (general_linear_group r:(A^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; RING_PRODUCT_CLAUSES_NUMSEG_LT] THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2
      (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP)))] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  USE_THEN "np" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
  SUBGOAL_THEN
   `ITER m (s:A->A) a IN ring_carrier r /\
    ring_product r {i | i < m} (\i. ITER i (s:A->A) a) IN ring_carrier r /\
    ring_matrix_scalar r (ITER m (s:A->A) a) IN group_carrier
      (general_linear_group r:(A^2^2)group) /\
    ring_matrix_scalar r (ring_product r {i | i < m} (\i. ITER i (s:A->A) a))
    IN group_carrier (general_linear_group r:(A^2^2)group) /\
    ITER m (ring_matrix_map s:A^2^2->A^2^2) d IN group_carrier
      (general_linear_group r:(A^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES_NUMSEG_LT] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_product r {i | i < m} (\i. ITER i (s:A->A) a)`;
    `ITER m (s:A->A) a`]
   (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_MUL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
    (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP))))] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `pm:A^2^2 =
    ring_matrix_scalar r (ring_product r {i | i < m} (\i. ITER i (s:A->A) a))`
  THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ITER m (s:A->A) a`; `sigma_norm_pow
     (general_linear_group r:(A^2^2)group)
     (ring_matrix_map s:A^2^2->A^2^2) m d`]
   (INST_TYPE [`:2`,`:N`] CBDOI_GL_SCALAR_CENTRAL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The shift by the scalar matrix of a unit e0 of rl upstairs and by that of *)
(* its norm z downstairs: what it does to the data of are_matching_on.       *)
(* ------------------------------------------------------------------------- *)

let CBDOI_CENTRAL_SHIFT_FACTS = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space) e0 z.
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     haar_measure (general_linear_group rl:(B^2^2)group)
       (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) mul /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
     ring_unit rl e0 /\ algebra_norm (rk,rl) j e0 = z
     ==> (!d. d IN group_carrier(general_linear_group rl:(B^2^2)group) ==>
       group_mul (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group)
       (ring_matrix_scalar rl e0:B^2^2)) d IN
       group_carrier(general_linear_group rl:(B^2^2)group)) /\
         (!c. c IN group_carrier(general_linear_group rk:(A^2^2)group) ==>
           group_mul (general_linear_group rk:(A^2^2)group) (group_inv
           (general_linear_group rk:(A^2^2)group)
           (ring_matrix_scalar rk z:A^2^2)) c IN
           group_carrier(general_linear_group rk:(A^2^2)group)) /\
         (!d. d IN group_carrier(general_linear_group rl:(B^2^2)group) ==>
           twisted_centralizer (general_linear_group rl:(B^2^2)group)
           (ring_matrix_map s:B^2^2->B^2^2) (group_mul
           (general_linear_group rl:(B^2^2)group) (group_inv
           (general_linear_group rl:(B^2^2)group)
           (ring_matrix_scalar rl e0:B^2^2)) d) = twisted_centralizer
           (general_linear_group rl:(B^2^2)group)
           (ring_matrix_map s:B^2^2->B^2^2) (d)) /\
         (!c. c IN group_carrier(general_linear_group rk:(A^2^2)group)
              ==> group_centralizer
                (general_linear_group rk:(A^2^2)group) {group_mul
                (general_linear_group rk:(A^2^2)group) (group_inv
                (general_linear_group rk:(A^2^2)group)
                (ring_matrix_scalar rk z:A^2^2)) c} = group_centralizer
                (general_linear_group rk:(A^2^2)group) {c}) /\
         (!d. d IN group_carrier(general_linear_group rl:(B^2^2)group)
              ==> (gl2_regular_semisimple rl (sigma_norm_pow
                (general_linear_group rl:(B^2^2)group)
                (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
                (general_linear_group rl:(B^2^2)group) (group_inv
                (general_linear_group rl:(B^2^2)group)
                (ring_matrix_scalar rl e0:B^2^2)) d)) <=>
                   gl2_regular_semisimple rl (sigma_norm_pow
                     (general_linear_group rl:(B^2^2)group)
                     (ring_matrix_map s:B^2^2->B^2^2) n (d)))) /\
         (!c. c IN group_carrier(general_linear_group rk:(A^2^2)group)
              ==> (gl2_regular_semisimple rk (group_mul
                (general_linear_group rk:(A^2^2)group) (group_inv
                (general_linear_group rk:(A^2^2)group)
                (ring_matrix_scalar rk z:A^2^2)) c) <=> gl2_regular_semisimple
                rk (c))) /\
         (!d c y.
              d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
              c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
              y IN group_carrier(general_linear_group rl:(B^2^2)group)
              ==> ((ring_matrix_map j:A^2^2->B^2^2) (group_mul
                (general_linear_group rk:(A^2^2)group) (group_inv
                (general_linear_group rk:(A^2^2)group)
                (ring_matrix_scalar rk z:A^2^2)) c) =
                   group_mul (general_linear_group rl:(B^2^2)group) (group_inv
                     (general_linear_group rl:(B^2^2)group) (y)) (group_mul
                     (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                     (general_linear_group rl:(B^2^2)group)
                     (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
                     (general_linear_group rl:(B^2^2)group) (group_inv
                     (general_linear_group rl:(B^2^2)group)
                     (ring_matrix_scalar rl e0:B^2^2)) d)) (y)) <=>
                   (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
                     (general_linear_group rl:(B^2^2)group) (group_inv
                     (general_linear_group rl:(B^2^2)group) (y)) (group_mul
                     (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                     (general_linear_group rl:(B^2^2)group)
                     (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y)))) /\
         (!c. c IN group_carrier(general_linear_group rk:(A^2^2)group)
              ==> ((?d y. d IN group_carrier(general_linear_group
                rl:(B^2^2)group) /\
                          y IN group_carrier(general_linear_group
                            rl:(B^2^2)group) /\
                          (ring_matrix_map j:A^2^2->B^2^2) (group_mul
                            (general_linear_group rk:(A^2^2)group) (group_inv
                            (general_linear_group rk:(A^2^2)group)
                            (ring_matrix_scalar rk z:A^2^2)) c) =
                          group_mul (general_linear_group rl:(B^2^2)group)
                            (group_inv (general_linear_group rl:(B^2^2)group)
                            (y)) (group_mul
                            (general_linear_group rl:(B^2^2)group)
                            (sigma_norm_pow
                            (general_linear_group rl:(B^2^2)group)
                            (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y))) <=>
                   (?d y. d IN group_carrier(general_linear_group
                     rl:(B^2^2)group) /\
                          y IN group_carrier(general_linear_group
                            rl:(B^2^2)group) /\
                          (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
                            (general_linear_group rl:(B^2^2)group) (group_inv
                            (general_linear_group rl:(B^2^2)group) (y))
                            (group_mul (general_linear_group rl:(B^2^2)group)
                            (sigma_norm_pow
                            (general_linear_group rl:(B^2^2)group)
                            (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y))))) /\
         (!d (nu2:(B^2^2)measure_space) (ph:B^2^2->complex) (v:complex).
              d IN group_carrier(general_linear_group rl:(B^2^2)group)
              ==> (is_twisted_orbital_integral_on
                (general_linear_group rl:(B^2^2)group)
                (general_linear_topology rl
                (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
                (ring_matrix_map s:B^2^2->B^2^2) (group_mul
                (general_linear_group rl:(B^2^2)group) (group_inv
                (general_linear_group rl:(B^2^2)group)
                (ring_matrix_scalar rl e0:B^2^2)) d) mul nu2
                (\g. ph(ring_matrix_mul rl (ring_matrix_scalar rl e0:B^2^2) g))
                (v) <=>
                   is_twisted_orbital_integral_on
                     (general_linear_group rl:(B^2^2)group)
                     (general_linear_topology rl
                     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
                     (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph) (v))) /\
         (!c (nu1:(A^2^2)measure_space) (f:A^2^2->complex) (v:complex).
              c IN group_carrier(general_linear_group rk:(A^2^2)group)
              ==> (is_orbital_integral_on
                (general_linear_group rk:(A^2^2)group)
                (general_linear_topology rk
                (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                (group_mul (general_linear_group rk:(A^2^2)group) (group_inv
                (general_linear_group rk:(A^2^2)group)
                (ring_matrix_scalar rk z:A^2^2)) c) muk nu1
                (\g. f(ring_matrix_mul rk (ring_matrix_scalar rk z:A^2^2) g))
                (v) <=>
                   is_orbital_integral_on
                     (general_linear_group rk:(A^2^2)group)
                     (general_linear_topology rk
                     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                     (c) muk nu1 (f) (v)))`,
  let mull = GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
    (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP)))) in
  REPEAT GEN_TAC THEN INTRO_TAC "lcp haarl haark e0 z" THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_GL2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rk,rl) (j:A->B) /\ ring_homomorphism (rl,rl) (s:B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism]];
    ALL_TAC] THEN
  (* units *)
  SUBGOAL_THEN `ring_unit rk (z:A)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC ALGEBRA_NORM_UNIT_IMP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit rl ((j:A->B) z)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `rk:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the twisted norm of a multiple by the scalar e0 *)
  SUBGOAL_THEN
   `!d. d IN group_carrier(general_linear_group rl:(B^2^2)group)
        ==> sigma_norm_pow (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
          (general_linear_group rl:(B^2^2)group)
          (ring_matrix_scalar rl e0:B^2^2) d) = group_mul
          (general_linear_group rl:(B^2^2)group) (ring_matrix_scalar rl
          ((j:A->B) z):B^2^2) (sigma_norm_pow
          (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) n (d))`
  (LABEL_TAC "nm") THENL
   [X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `s:B->B`; `e0:B`; `d:B^2^2`; `n:num`]
      CBDOI_SIGMA_NORM_POW_SCALAR_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`; `s:B->B`; `e0:B`]
      CBDOI_GALOIS_NORM_PRODUCT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* the three scalar matrices: membership, centrality, regularity *)
  SUBGOAL_THEN `(ring_matrix_scalar rl e0:B^2^2) IN
    group_carrier(general_linear_group rl:(B^2^2)group) /\
  (ring_matrix_scalar rk z:A^2^2) IN group_carrier(general_linear_group
    rk:(A^2^2)group) /\
  (ring_matrix_scalar rl ((j:A->B) z):B^2^2) IN
    group_carrier(general_linear_group rl:(B^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(general_linear_group rl:(B^2^2)group) ==> group_mul
     (general_linear_group rl:(B^2^2)group)
     (ring_matrix_scalar rl e0:B^2^2) x = group_mul
     (general_linear_group rl:(B^2^2)group) x
     (ring_matrix_scalar rl e0:B^2^2)) /\
    (!x. x IN group_carrier(general_linear_group rk:(A^2^2)group) ==> group_mul
      (general_linear_group rk:(A^2^2)group)
      (ring_matrix_scalar rk z:A^2^2) x = group_mul
      (general_linear_group rk:(A^2^2)group) x
      (ring_matrix_scalar rk z:A^2^2)) /\
    (!x. x IN group_carrier(general_linear_group rl:(B^2^2)group) ==> group_mul
      (general_linear_group rl:(B^2^2)group) (ring_matrix_scalar rl
      ((j:A->B) z):B^2^2) x = group_mul
      (general_linear_group rl:(B^2^2)group) x (ring_matrix_scalar rl
      ((j:A->B) z):B^2^2))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2 (LABEL_TAC "ck")
    (LABEL_TAC "cz"))) THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDOI_GL_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. m IN group_carrier(general_linear_group rl:(B^2^2)group) ==>
     (gl2_regular_semisimple rl (group_mul
     (general_linear_group rl:(B^2^2)group) (ring_matrix_scalar rl
     ((j:A->B) z):B^2^2) m) <=> gl2_regular_semisimple rl (m))) /\
    (!m. m IN group_carrier(general_linear_group rk:(A^2^2)group) ==>
      (gl2_regular_semisimple rk (group_mul
      (general_linear_group rk:(A^2^2)group)
      (ring_matrix_scalar rk z:A^2^2) m) <=> gl2_regular_semisimple rk (m)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "rl") (LABEL_TAC "rk")) THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDOI_GL2_REGULAR_SCALAR_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_map j:A^2^2->B^2^2)
    (ring_matrix_scalar rk z:A^2^2) = (ring_matrix_scalar rl
    ((j:A->B) z):B^2^2)` (LABEL_TAC "jsk") THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the maps *)
  SUBGOAL_THEN `!x. x IN group_carrier(general_linear_group rl:(B^2^2)group)
    ==> (ring_matrix_map s:B^2^2->B^2^2) x IN
    group_carrier(general_linear_group rl:(B^2^2)group)` (LABEL_TAC "sm") THENL
   [UNDISCH_TAC `group_homomorphism
     ((general_linear_group rl:(B^2^2)group),(general_linear_group
     rl:(B^2^2)group)) (ring_matrix_map s:B^2^2->B^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(general_linear_group rk:(A^2^2)group) ==>
     (ring_matrix_map j:A^2^2->B^2^2) x IN group_carrier(general_linear_group
     rl:(B^2^2)group)) /\
    (!x y. x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
           y IN group_carrier(general_linear_group rk:(A^2^2)group)
           ==> (ring_matrix_map j:A^2^2->B^2^2) (group_mul
             (general_linear_group rk:(A^2^2)group) x y) = group_mul
             (general_linear_group rl:(B^2^2)group)
             ((ring_matrix_map j:A^2^2->B^2^2) x)
             ((ring_matrix_map j:A^2^2->B^2^2) y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "jc") (LABEL_TAC "jm")) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mul:(B^2^2)measure_space) SUBSET
     group_carrier(general_linear_group rl:(B^2^2)group) /\
    measure_carrier (muk:(A^2^2)measure_space) SUBSET
      group_carrier(general_linear_group rk:(A^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`;
       `(general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
       `mul:(B^2^2)measure_space`]
        CBDOI_HAAR_MEASURE_FACTS);
      MP_TAC(ISPECL [`(general_linear_group rk:(A^2^2)group)`;
        `(general_linear_topology rk
        (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
        `muk:(A^2^2)measure_space`]
        CBDOI_HAAR_MEASURE_FACTS)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[mull] THEN
  (* from here on the scalar matrices are atoms *)
  ABBREV_TAC `sl:B^2^2 = ring_matrix_scalar rl e0` THEN
  ABBREV_TAC `sk:A^2^2 = ring_matrix_scalar rk z` THEN
  ABBREV_TAC `sz:B^2^2 = ring_matrix_scalar rl ((j:A->B) z)` THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group rl:(B^2^2)group) sl IN
     group_carrier(general_linear_group rl:(B^2^2)group) /\
   group_inv (general_linear_group rk:(A^2^2)group) sk IN
     group_carrier(general_linear_group rk:(A^2^2)group)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(general_linear_group rl:(B^2^2)group)
        ==> group_mul (general_linear_group rl:(B^2^2)group) (group_inv
          (general_linear_group rl:(B^2^2)group) sl) d IN
          group_carrier(general_linear_group rl:(B^2^2)group) /\
            group_mul (general_linear_group rl:(B^2^2)group) sl (group_mul
              (general_linear_group rl:(B^2^2)group) (group_inv
              (general_linear_group rl:(B^2^2)group) sl) d) = d`
  (LABEL_TAC "dl") THENL
   [REPEAT STRIP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; GROUP_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(general_linear_group rk:(A^2^2)group)
        ==> group_mul (general_linear_group rk:(A^2^2)group) (group_inv
          (general_linear_group rk:(A^2^2)group) sk) c IN
          group_carrier(general_linear_group rk:(A^2^2)group) /\
            group_mul (general_linear_group rk:(A^2^2)group) sk (group_mul
              (general_linear_group rk:(A^2^2)group) (group_inv
              (general_linear_group rk:(A^2^2)group) sk) c) = c`
  (LABEL_TAC "dk") THENL
   [REPEAT STRIP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; GROUP_TAC]; ALL_TAC] THEN
  (* the norm and the image under jm of the divided elements *)
  SUBGOAL_THEN
   `!d. d IN group_carrier(general_linear_group rl:(B^2^2)group)
        ==> sigma_norm_pow (general_linear_group rl:(B^2^2)group)
          (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
          (general_linear_group rl:(B^2^2)group) (group_inv
          (general_linear_group rl:(B^2^2)group) sl) d) IN
          group_carrier(general_linear_group rl:(B^2^2)group) /\
            sigma_norm_pow (general_linear_group rl:(B^2^2)group)
              (ring_matrix_map s:B^2^2->B^2^2) n (d) =
            group_mul (general_linear_group rl:(B^2^2)group) sz (sigma_norm_pow
              (general_linear_group rl:(B^2^2)group)
              (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
              (general_linear_group rl:(B^2^2)group) (group_inv
              (general_linear_group rl:(B^2^2)group) sl) d))`
  (LABEL_TAC "nd") THENL
   [X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "dl" (MP_TAC o SPEC `d:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
      USE_THEN "nm" (MP_TAC o SPEC
       `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
         (general_linear_group rl:(B^2^2)group) sl) (d:B^2^2)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(general_linear_group rk:(A^2^2)group)
        ==> (ring_matrix_map j:A^2^2->B^2^2) c =
            group_mul (general_linear_group rl:(B^2^2)group) sz
              ((ring_matrix_map j:A^2^2->B^2^2) (group_mul
              (general_linear_group rk:(A^2^2)group) (group_inv
              (general_linear_group rk:(A^2^2)group) sk) c))`
  (LABEL_TAC "jd") THENL
   [X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "dk" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "jm" (MP_TAC o SPECL
     [`sk:A^2^2`; `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) sk) (c:A^2^2)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the comparison of the two descriptions of a norm *)
  SUBGOAL_THEN
   `!d c y.
        d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
        c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
        y IN group_carrier(general_linear_group rl:(B^2^2)group)
        ==> ((ring_matrix_map j:A^2^2->B^2^2) (group_mul
          (general_linear_group rk:(A^2^2)group) (group_inv
          (general_linear_group rk:(A^2^2)group) sk) c) =
             group_mul (general_linear_group rl:(B^2^2)group) (group_inv
               (general_linear_group rl:(B^2^2)group) (y)) (group_mul
               (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
               (general_linear_group rl:(B^2^2)group)
               (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
               (general_linear_group rl:(B^2^2)group) (group_inv
               (general_linear_group rl:(B^2^2)group) sl) d)) (y)) <=>
             (ring_matrix_map j:A^2^2->B^2^2) c = group_mul
               (general_linear_group rl:(B^2^2)group) (group_inv
               (general_linear_group rl:(B^2^2)group) (y)) (group_mul
               (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
               (general_linear_group rl:(B^2^2)group)
               (ring_matrix_map s:B^2^2->B^2^2) n (d)) (y)))`
  (LABEL_TAC "cmp") THENL
   [MAP_EVERY X_GEN_TAC [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`] THEN STRIP_TAC THEN
    USE_THEN "nd" (MP_TAC o SPEC `d:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "jd" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "dk" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "jc" (MP_TAC o SPEC
     `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) sk) (c:A^2^2)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ABBREV_TAC `m1:B^2^2 = sigma_norm_pow
      (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n
      (group_mul (general_linear_group rl:(B^2^2)group) (group_inv
      (general_linear_group rl:(B^2^2)group) sl) d)` THEN
    ABBREV_TAC
     `c1:B^2^2 = (ring_matrix_map j:A^2^2->B^2^2) (group_mul
       (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) sk) c)` THEN
    USE_THEN "cz" (MP_TAC o SPEC `y:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `group_mul (general_linear_group rl:(B^2^2)group) sz c1 = group_mul
       (general_linear_group rl:(B^2^2)group) sz (group_mul
       (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group) (y)) (group_mul
       (general_linear_group rl:(B^2^2)group) (m1) (y)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN GROUP_TAC; GROUP_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* 1 *)
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "dl" (MP_TAC o SPEC `d:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    (* 2 *)
    X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "dk" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    (* 3: twisted centralizers *)
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "dl" (MP_TAC o SPEC `d:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`(general_linear_group rl:(B^2^2)group)`; `(ring_matrix_map
       s:B^2^2->B^2^2)`; `sl:B^2^2`;
      `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
        (general_linear_group rl:(B^2^2)group) sl) (d:B^2^2)`]
     CBDOI_TWISTED_CENTRALIZER_CENTRAL_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    (* 4: centralizers *)
    X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "dk" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`(general_linear_group rk:(A^2^2)group)`; `sk:A^2^2`; `group_mul
       (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) sk) (c:A^2^2)`]
     CBDOI_GROUP_CENTRALIZER_CENTRAL_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    (* 5: regularity of the norm *)
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "nd" (MP_TAC o SPEC `d:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "rl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    (* 6: regularity downstairs *)
    X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "dk" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "rk" (MP_TAC o SPEC
     `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) sk) (c:A^2^2)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    (* 7 *)
    USE_THEN "cmp" ACCEPT_TAC;
    (* 8: norms downstairs *)
    X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B^2^2` (X_CHOOSE_THEN `y:B^2^2`
      STRIP_ASSUME_TAC)) THENL
     [MAP_EVERY EXISTS_TAC [`group_mul
       (general_linear_group rl:(B^2^2)group) sl (d:B^2^2)`; `y:B^2^2`] THEN
      SUBGOAL_THEN `group_mul (general_linear_group rl:(B^2^2)group) sl
        (d:B^2^2) IN group_carrier(general_linear_group rl:(B^2^2)group)`
        ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "cmp" (MP_TAC o SPECL
       [`group_mul (general_linear_group rl:(B^2^2)group) sl
         (d:B^2^2)`; `c:A^2^2`; `y:B^2^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
         (general_linear_group rl:(B^2^2)group) sl) (group_mul
         (general_linear_group rl:(B^2^2)group) sl d) = d:B^2^2`
      SUBST1_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]];
      MAP_EVERY EXISTS_TAC
       [`group_mul (general_linear_group rl:(B^2^2)group) (group_inv
         (general_linear_group rl:(B^2^2)group) sl) (d:B^2^2)`; `y:B^2^2`] THEN
      USE_THEN "dl" (MP_TAC o SPEC `d:B^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cmp" (MP_TAC o SPECL [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    (* 9: twisted orbital integrals *)
    MAP_EVERY X_GEN_TAC
     [`d:B^2^2`; `nu2:(B^2^2)measure_space`; `ph:B^2^2->complex`;
      `v:complex`] THEN
    DISCH_TAC THEN
    USE_THEN "dl" (MP_TAC o SPEC `d:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`(general_linear_group rl:(B^2^2)group)`; `(general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
       `(ring_matrix_map s:B^2^2->B^2^2)`; `sl:B^2^2`;
      `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
        (general_linear_group rl:(B^2^2)group) sl) (d:B^2^2)`;
      `mul:(B^2^2)measure_space`; `nu2:(B^2^2)measure_space`;
      `ph:B^2^2->complex`; `v:complex`]
     IS_TWISTED_ORBITAL_INTEGRAL_ON_CENTRAL_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    (* 10: orbital integrals *)
    MAP_EVERY X_GEN_TAC
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `f:A^2^2->complex`;
      `v:complex`] THEN
    DISCH_TAC THEN
    USE_THEN "dk" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
    MP_TAC(ISPECL
     [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`; `\x:A^2^2.
       x`; `sk:A^2^2`;
      `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
        (general_linear_group rk:(A^2^2)group) sk) (c:A^2^2)`;
      `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `f:A^2^2->complex`; `v:complex`]
     IS_TWISTED_ORBITAL_INTEGRAL_ON_CENTRAL_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The central shift.                                                        *)
(* ------------------------------------------------------------------------- *)

let ARE_MATCHING_ON_CENTRAL_SHIFT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space) (ph:B^2^2->complex)
    (f:A^2^2->complex) e0 z.
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\
   haar_measure (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) mul /\
   haar_measure (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
   ring_unit rl e0 /\ algebra_norm (rk,rl) j e0 = z /\
   are_matching_on rk (mtopology(absolute_value_metric (rk:A ring) fk)) rl
     (mtopology(absolute_value_metric (rl:B ring) fl)) j s n mul muk
     (\g. ph(ring_matrix_mul rl (ring_matrix_scalar rl e0) g))
     (\g. f(ring_matrix_mul rk (ring_matrix_scalar rk z) g))
   ==> are_matching_on rk (mtopology(absolute_value_metric (rk:A ring) fk)) rl
     (mtopology(absolute_value_metric (rl:B ring) fl)) j s n mul muk (ph) (f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "lcp haarl haark e0 z m" THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`; `s:B->B`;
     `n:num`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`; `e0:B`;
    `z:A`] CBDOI_CENTRAL_SHIFT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "f1 f2 f3 f4 f5 f6 f7 f8 f9 f10" THEN
  REMOVE_THEN "m" MP_TAC THEN REWRITE_TAC[CBDOI_ARE_MATCHING_ON] THEN
  INTRO_TAC "m1 m2" THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    STRIP_TAC THEN USE_THEN "m1" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group) (ring_matrix_scalar rl e0:B^2^2))
       (d:B^2^2)`; `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) (ring_matrix_scalar rk z:A^2^2))
       (c:A^2^2)`;
      `y:B^2^2`; `nu1:(A^2^2)measure_space`; `nu2:(B^2^2)measure_space`] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`] THEN
    STRIP_TAC THEN USE_THEN "m2" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) (ring_matrix_scalar rk z:A^2^2))
       (c:A^2^2)`; `nu1:(A^2^2)measure_space`] THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Uniqueness, section functions and additivity at regular elements.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Uniqueness.                                                               *)
(* ------------------------------------------------------------------------- *)

let TWISTED_ORBITAL_INTEGRAL_UNIQUE_PAIR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (nu2:(B^2^2)measure_space) (d:B^2^2)
    (ph:B^2^2->complex) (v1:complex) (v2:complex).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\
   haar_measure (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) mul /\
   d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
   gl2_regular_semisimple rl (sigma_norm_pow
     (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n
     (d)) /\
   haar_measure (subgroup_generated (general_linear_group rl:(B^2^2)group)
     (twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d))) (subtopology
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d))) nu2 /\
   is_test_fn_on (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) (ph) /\
   is_twisted_orbital_integral_on (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph) (v1) /\
   is_twisted_orbital_integral_on (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph) (v2)
   ==> v1 = v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_GL2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(general_linear_topology rl
    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
    `ph:B^2^2->complex`] IS_TEST_FN_ON_REGULAR) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`; `(ring_matrix_map
    s:B^2^2->B^2^2)`; `d:B^2^2`] CBDOI_TWISTED_CENTRALIZER_ALT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
    THEN
  MP_TAC(ISPECL
   [`(general_linear_group rl:(B^2^2)group)`; `(general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
     `(ring_matrix_map s:B^2^2->B^2^2)`; `d:B^2^2`; `mul:(B^2^2)measure_space`;
    `nu2:(B^2^2)measure_space`; `ph:B^2^2->complex`; `v1:complex`;
    `v2:complex`] IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B^2^2`; `y:B^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
      `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `x:B^2^2`; `y:B^2^2`]
      TWISTED_CENTRALIZER_REGULAR_ABELIAN) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]]);;

let ORBITAL_INTEGRAL_UNIQUE_LOCAL_FIELD = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
   (nu1:(A^2^2)measure_space) (c:A^2^2)
    (f:A^2^2->complex) (v1:complex) (v2:complex).
   local_field_absolute_value rk fk /\
   haar_measure (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
   c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
   gl2_regular_semisimple rk (c) /\
   haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
     (subtopology (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
   is_test_fn_on (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (f) /\
   is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1 (f)
     (v1) /\
   is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1 (f)
     (v2)
   ==> v1 = v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
    `f:A^2^2->complex`] IS_TEST_FN_ON_REGULAR) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`; `c:A^2^2`;
     `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `f:A^2^2->complex`; `v1:complex`;
    `v2:complex`] IS_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `c:A^2^2` THEN
    ASM_REWRITE_TAC[GSYM gl2_regular_semisimple];
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section functions that are test functions.                                *)
(* ------------------------------------------------------------------------- *)

let ORBITAL_INTEGRAL_SECTION_EXISTS_LOCAL_FIELD = prove
 (`!(rk:A ring) (fk:A->real) (nu1:(A^2^2)measure_space) (c:A^2^2)
   (f:A^2^2->complex).
   local_field_absolute_value rk fk /\
   c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
   gl2_regular_semisimple rk (c) /\
   haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
     (subtopology (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
   is_test_fn_on (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (f)
   ==> ?w. section_fn_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) c nu1 f w /\
           is_test_fn_on (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
             (\x. Cx(w x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
    `f:A^2^2->complex`] IS_TEST_FN_ON_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `mtopology(absolute_value_metric (rk:A ring) fk)`;
    `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)`;
    `c:A^2^2`; `nu1:(A^2^2)measure_space`; `f:A^2^2->complex`]
   SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_FIELD_REGULAR_SEMISIMPLE) THEN
  ASM_REWRITE_TAC[GSYM gl2_regular_semisimple; COMPLEX_VEC_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A^2^2->real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDOI_SECTION_FN_TEST_FN THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [section_fn_on]) THEN
  SIMP_TAC[]);;

let TWISTED_ORBITAL_INTEGRAL_SECTION_EXISTS_PAIR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (nu2:(B^2^2)measure_space) (d:B^2^2) (ph:B^2^2->complex).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\
   d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
   gl2_regular_semisimple rl (sigma_norm_pow
     (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n
     (d)) /\
   haar_measure (subgroup_generated (general_linear_group rl:(B^2^2)group)
     (twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d))) (subtopology
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d))) nu2 /\
   is_test_fn_on (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) (ph)
   ==> ?w. twisted_section_fn_on (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (ring_matrix_map s:B^2^2->B^2^2) d nu2 ph w /\
           is_test_fn_on (general_linear_topology rl
             (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
             (\x. Cx(w x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_GL2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[is_test_fn_on; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
   (ASSUME `is_test_fn_on (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) (ph)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "phl")
   (X_CHOOSE_THEN `kp:B^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ph0")))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `kp:B^2^2->bool`]
    TWISTED_CONJ_COMPACT_PREIMAGE_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kd:B^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pre"))) THEN
  SUBGOAL_THEN
   `twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d) subgroup_of
     (general_linear_group rl:(B^2^2)group) /\
   closed_in (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group rl:(B^2^2)group)`; `(general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
    `group_carrier(general_linear_group(local_integers rl):(B^2^2)group)`;
    `twisted_centralizer (general_linear_group rl:(B^2^2)group)
      (ring_matrix_map s:B^2^2->B^2^2)
      (d)`; `nu2:(B^2^2)measure_space`; `kd:B^2^2->bool`]
   EXISTS_IS_LOCALLY_CONSTANT_INTEGRAL_SUBGROUP_MUL_EQ_ONE) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B^2^2`; `y:B^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
      `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `x:B^2^2`; `y:B^2^2`]
      TWISTED_CENTRALIZER_REGULAR_ABELIAN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B^2^2->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wl")
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `kk:B^2^2->bool` STRIP_ASSUME_TAC)
                      (LABEL_TAC "w1")))) THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     ((general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) closure_of
     {x:B^2^2 | ~(w x = &0)})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `kk:B^2^2->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B^2^2` THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> (~p ==> q)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[twisted_section_fn_on] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
      ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      X_GEN_TAC `x:B^2^2` THEN STRIP_TAC THEN
      USE_THEN "w1" MATCH_MP_TAC THEN USE_THEN "pre" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(ring_matrix_map s:B^2^2->B^2^2) x IN
        group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC THENL
       [UNDISCH_TAC `group_homomorphism
         ((general_linear_group rl:(B^2^2)group),(general_linear_group
         rl:(B^2^2)group)) (ring_matrix_map s:B^2^2->B^2^2)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "ph0" (MP_TAC o SPEC `group_mul
        (general_linear_group rl:(B^2^2)group) (group_inv
        (general_linear_group rl:(B^2^2)group) (x)) (group_mul
        (general_linear_group rl:(B^2^2)group) (d)
        ((ring_matrix_map s:B^2^2->B^2^2) (x)))`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0]];
    MATCH_MP_TAC CBDOI_SECTION_FN_TEST_FN THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]);;

(* ------------------------------------------------------------------------- *)
(* Additivity. The integral against a continuous section weight of compact   *)
(* support is additive in the function (bounded continuous functions that    *)
(* vanish off a compact set are integrable).                                 *)
(* ------------------------------------------------------------------------- *)

let CBDOI_TWISTED_SECTION_INTEGRAL_ADD = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mu:A measure_space)
    (psi1:A->complex) (psi2:A->complex) (w:A->real) (k:A->bool)
    (bw:real) (b1:real) (b2:real).
     topological_group G top /\ continuous_map (top,top) s /\
     (!x. x IN group_carrier G ==> s x IN group_carrier G) /\
     haar_measure G top mu /\ d IN group_carrier G /\
     continuous_map (top,euclidean) psi1 /\
     (!x. x IN group_carrier G ==> norm(psi1 x) <= b1) /\
     continuous_map (top,euclidean) psi2 /\
     (!x. x IN group_carrier G ==> norm(psi2 x) <= b2) /\
     continuous_map (top,euclideanreal) w /\
     (!x. x IN group_carrier G ==> abs(w x) <= bw) /\
     compact_in top k /\
     (!x. x IN group_carrier G /\ ~(x IN k) ==> w x = &0)
     ==> measure_integral mu
           (\x. w x %
                (psi1(group_mul G (group_inv G x) (group_mul G d (s x))) +
                 psi2(group_mul G (group_inv G x) (group_mul G d (s x))))) =
         measure_integral mu
           (\x. w x %
                psi1(group_mul G (group_inv G x) (group_mul G d (s x)))) +
         measure_integral mu
           (\x. w x %
                psi2(group_mul G (group_inv G x) (group_mul G d (s x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(psi:A->complex) b.
       continuous_map (top,euclidean) psi /\
       (!x. x IN group_carrier G ==> norm(psi x) <= b)
       ==> measure_integrable mu
            (\x. (w:A->real) x %
                 psi(group_mul G (group_inv G x)
                       (group_mul G d ((s:A->A) x))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CBDOI_MEASURE_INTEGRABLE_BOUNDED_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`; `bw * b:real`] THEN
    ASM_SIMP_TAC[VECTOR_MUL_LZERO] THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_CMUL] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CX] THEN
      SUBGOAL_THEN
       `(\x. (psi:A->complex)
              (group_mul G (group_inv G x) (group_mul G d ((s:A->A) x)))) =
        psi o (\x. group_mul G (group_inv G x) (group_mul G d (s x)))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDOI_CONTINUOUS_TWISTED_ORBIT THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_LDISTRIB] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ADD]
   `measure_integrable m (f:A->complex) /\ measure_integrable m g
    ==> measure_integral m (\x. f x + g x) =
        measure_integral m f + measure_integral m g`) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [EXISTS_TAC `b1:real`; EXISTS_TAC `b2:real`] THEN
  ASM_REWRITE_TAC[]);;

let TWISTED_ORBITAL_INTEGRAL_ADD_DISJOINT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
   (mul:(B^2^2)measure_space) (nu2:(B^2^2)measure_space) (d:B^2^2)
    (ph1:B^2^2->complex) (ph2:B^2^2->complex) (v:complex).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\
   haar_measure (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) mul /\
   d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
   gl2_regular_semisimple rl (sigma_norm_pow
     (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n
     (d)) /\
   haar_measure (subgroup_generated (general_linear_group rl:(B^2^2)group)
     (twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d))) (subtopology
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d))) nu2 /\
   is_test_fn_on (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) (ph1) /\
   is_test_fn_on (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) (ph2) /\
   (!g. g IN group_carrier(general_linear_group rl:(B^2^2)group) ==> ph1 g =
     Cx(&0) \/ ph2 g = Cx(&0)) /\
   is_twisted_orbital_integral_on (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (\g. ph1 g + ph2 g) (v)
   ==> ?v1 v2. is_twisted_orbital_integral_on
     (general_linear_group rl:(B^2^2)group) (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph1) (v1) /\
               is_twisted_orbital_integral_on
                 (general_linear_group rl:(B^2^2)group)
                 (general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
                 (ring_matrix_map s:B^2^2->B^2^2) (d) mul nu2 (ph2) (v2) /\
               v = v1 + v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_GL2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* a section function that serves ph1, ph2 and their sum *)
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`; `s:B->B`;
     `n:num`; `nu2:(B^2^2)measure_space`; `d:B^2^2`;
    `\g:B^2^2. Cx(norm((ph1:B^2^2->complex) g)) +
               Cx(norm((ph2:B^2^2->complex) g))`]
   TWISTED_ORBITAL_INTEGRAL_SECTION_EXISTS_PAIR) THEN
  ASM_SIMP_TAC[IS_TEST_FN_ON_ADD; CBDOI_IS_TEST_FN_ON_NORM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:B^2^2->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `twisted_section_fn_on (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl
     (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
     (ring_matrix_map s:B^2^2->B^2^2) d nu2 (ph1:B^2^2->complex) w0 /\
    twisted_section_fn_on (general_linear_group rl:(B^2^2)group)
      (general_linear_topology rl
      (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
      (ring_matrix_map s:B^2^2->B^2^2) d nu2 (ph2:B^2^2->complex) w0 /\
    twisted_section_fn_on (general_linear_group rl:(B^2^2)group)
      (general_linear_topology rl
      (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
      (ring_matrix_map s:B^2^2->B^2^2) d nu2
      (\g. (ph1:B^2^2->complex) g + ph2 g) w0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:2`,`:M`] CBDOI_TWISTED_SECTION_FN_MONO) THEN
    EXISTS_TAC
     `\g:B^2^2. Cx(norm((ph1:B^2^2->complex) g)) +
                Cx(norm((ph2:B^2^2->complex) g))` THEN
    ASM_REWRITE_TAC[CBDOI_NORM_SUM_EQ_0] THEN
    SIMP_TAC[DE_MORGAN_THM; VECTOR_ADD_LID] THEN
    MESON_TAC[VECTOR_ADD_LID; VECTOR_ADD_RID];
    ALL_TAC] THEN
  (* continuity and bounds *)
  MP_TAC(ISPECL [`(general_linear_topology rl
    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
    `ph1:B^2^2->complex`] IS_TEST_FN_ON_REGULAR) THEN
  MP_TAC(ISPECL [`(general_linear_topology rl
    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
    `ph2:B^2^2->complex`] IS_TEST_FN_ON_REGULAR) THEN
  MP_TAC(ISPECL [`(general_linear_topology rl
    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`; `\x:B^2^2.
    Cx((w0:B^2^2->real) x)`]
    IS_TEST_FN_ON_REGULAR) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b2:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b1:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  MP_TAC(ASSUME `is_test_fn_on (general_linear_topology rl
    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
    (\x:B^2^2. Cx((w0:B^2^2->real) x))`) THEN
  REWRITE_TAC[is_test_fn_on; CX_INJ; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wl")
   (X_CHOOSE_THEN `k0:B^2^2->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `continuous_map ((general_linear_topology rl
    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology),euclideanreal)
    (w0:B^2^2->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier(general_linear_group rl:(B^2^2)group)
    ==> (ring_matrix_map s:B^2^2->B^2^2) x IN
    group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
     ((general_linear_group rl:(B^2^2)group),(general_linear_group
     rl:(B^2^2)group)) (ring_matrix_map s:B^2^2->B^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`measure_integral mul
      (\x. (w0:B^2^2->real) x % (ph1:B^2^2->complex)(group_mul
        (general_linear_group rl:(B^2^2)group) (group_inv
        (general_linear_group rl:(B^2^2)group) (x)) (group_mul
        (general_linear_group rl:(B^2^2)group) (d)
        ((ring_matrix_map s:B^2^2->B^2^2) (x)))))`;
    `measure_integral mul
      (\x. (w0:B^2^2->real) x % (ph2:B^2^2->complex)(group_mul
        (general_linear_group rl:(B^2^2)group) (group_inv
        (general_linear_group rl:(B^2^2)group) (x)) (group_mul
        (general_linear_group rl:(B^2^2)group) (d)
        ((ring_matrix_map s:B^2^2->B^2^2) (x)))))`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[is_twisted_orbital_integral_on] THEN
    EXISTS_TAC `w0:B^2^2->real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[is_twisted_orbital_integral_on] THEN
    EXISTS_TAC `w0:B^2^2->real` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`(general_linear_group rl:(B^2^2)group)`; `(general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
       `(ring_matrix_map s:B^2^2->B^2^2)`; `d:B^2^2`;
       `mul:(B^2^2)measure_space`;
      `ph1:B^2^2->complex`; `ph2:B^2^2->complex`; `w0:B^2^2->real`;
      `k0:B^2^2->bool`; `bw:real`; `b1:real`; `b2:real`]
     CBDOI_TWISTED_SECTION_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TWISTED_ORBITAL_INTEGRAL_UNIQUE_PAIR THEN
    MAP_EVERY EXISTS_TAC
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`; `s:B->B`;
       `n:num`; `mul:(B^2^2)measure_space`; `nu2:(B^2^2)measure_space`;
      `d:B^2^2`; `\g. (ph1:B^2^2->complex) g + ph2 g`] THEN
    ASM_SIMP_TAC[IS_TEST_FN_ON_ADD] THEN
    REWRITE_TAC[is_twisted_orbital_integral_on] THEN
    EXISTS_TAC `w0:B^2^2->real` THEN ASM_REWRITE_TAC[]]);;

let ORBITAL_INTEGRAL_ADD_LOCAL_FIELD = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
   (nu1:(A^2^2)measure_space) (c:A^2^2)
    (f1:A^2^2->complex) (f2:A^2^2->complex) (v:complex).
   local_field_absolute_value rk fk /\
   haar_measure (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
   c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
   gl2_regular_semisimple rk (c) /\
   haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
     (subtopology (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
   is_test_fn_on (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (f1) /\
   is_test_fn_on (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (f2) /\
   is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1
     (\g. f1 g + f2 g) (v)
   ==> ?v1 v2. is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1 (f1)
     (v1) /\
               is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
                 (general_linear_topology rk
                 (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                 (c) muk nu1 (f2) (v2) /\
               v = v1 + v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `\g:A^2^2. Cx(norm((f1:A^2^2->complex) g)) +
               Cx(norm((f2:A^2^2->complex) g))`]
   ORBITAL_INTEGRAL_SECTION_EXISTS_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[IS_TEST_FN_ON_ADD; CBDOI_IS_TEST_FN_ON_NORM] THEN
  REWRITE_TAC[SECTION_FN_ON_TWISTED] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:A^2^2->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `twisted_section_fn_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (\x. x) c nu1
     (f1:A^2^2->complex) w0 /\
    twisted_section_fn_on (general_linear_group rk:(A^2^2)group)
      (general_linear_topology rk
      (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (\x. x) c nu1
      (f2:A^2^2->complex) w0 /\
    twisted_section_fn_on (general_linear_group rk:(A^2^2)group)
      (general_linear_topology rk
      (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (\x. x) c nu1
      (\g. (f1:A^2^2->complex) g + f2 g) w0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:2`,`:M`] CBDOI_TWISTED_SECTION_FN_MONO) THEN
    EXISTS_TAC
     `\g:A^2^2. Cx(norm((f1:A^2^2->complex) g)) +
                Cx(norm((f2:A^2^2->complex) g))` THEN
    ASM_REWRITE_TAC[CBDOI_NORM_SUM_EQ_0] THEN
    SIMP_TAC[DE_MORGAN_THM; VECTOR_ADD_LID] THEN
    MESON_TAC[VECTOR_ADD_LID; VECTOR_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
    `f1:A^2^2->complex`] IS_TEST_FN_ON_REGULAR) THEN
  MP_TAC(ISPECL [`(general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
    `f2:A^2^2->complex`] IS_TEST_FN_ON_REGULAR) THEN
  MP_TAC(ISPECL [`(general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`; `\x:A^2^2.
    Cx((w0:A^2^2->real) x)`]
    IS_TEST_FN_ON_REGULAR) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b2:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b1:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  MP_TAC(ASSUME `is_test_fn_on (general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
    (\x:A^2^2. Cx((w0:A^2^2->real) x))`) THEN
  REWRITE_TAC[is_test_fn_on; CX_INJ; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wl")
   (X_CHOOSE_THEN `k0:A^2^2->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `continuous_map ((general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology),euclideanreal)
    (w0:A^2^2->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  MAP_EVERY EXISTS_TAC
   [`measure_integral muk
      (\x. (w0:A^2^2->real) x % (f1:A^2^2->complex)(group_mul
        (general_linear_group rk:(A^2^2)group) (group_inv
        (general_linear_group rk:(A^2^2)group) (x)) (group_mul
        (general_linear_group rk:(A^2^2)group) (c) (x))))`;
    `measure_integral muk
      (\x. (w0:A^2^2->real) x % (f2:A^2^2->complex)(group_mul
        (general_linear_group rk:(A^2^2)group) (group_inv
        (general_linear_group rk:(A^2^2)group) (x)) (group_mul
        (general_linear_group rk:(A^2^2)group) (c) (x))))`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[is_twisted_orbital_integral_on] THEN
    EXISTS_TAC `w0:A^2^2->real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[is_twisted_orbital_integral_on] THEN
    EXISTS_TAC `w0:A^2^2->real` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`; `\x:A^2^2.
       x`; `c:A^2^2`; `muk:(A^2^2)measure_space`;
      `f1:A^2^2->complex`; `f2:A^2^2->complex`; `w0:A^2^2->real`;
      `k0:A^2^2->bool`; `bw:real`; `b1:real`; `b2:real`]
     CBDOI_TWISTED_SECTION_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ORBITAL_INTEGRAL_UNIQUE_LOCAL_FIELD THEN
    MAP_EVERY EXISTS_TAC
     [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `c:A^2^2`;
      `\g. (f1:A^2^2->complex) g + f2 g`] THEN
    ASM_SIMP_TAC[IS_TEST_FN_ON_ADD] THEN
    REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED;
                is_twisted_orbital_integral_on] THEN
    EXISTS_TAC `w0:A^2^2->real` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Finite sums over double cosets (O6) and the box (O8).                     *)
(* ========================================================================= *)

(* The coset sum for a compact open subgroup U of any measure, for a         *)
(* function psi whose values along the twisted orbit of d are invariant      *)
(* under right translation by U (the proof of IS_TWISTED_ORBITAL_INTEGRAL_   *)
(* ON_COSET_SUM of FLT/twistedsum.ml with the factor mu(U) kept).            *)

let CBDOI_TWISTED_ORBITAL_INTEGRAL_COSET_SUM = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
    (nu:A measure_space) (H:A->bool) (U:A->bool) (S:A->bool) (d:A)
    (psi:A->real^N).
     topological_group G top /\ hausdorff_space top /\
     haar_measure G top mu /\
     H subgroup_of G /\ closed_in top H /\
     (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu /\
     U subgroup_of G /\ open_in top U /\ compact_in top U /\
     (!x v. x IN group_carrier G /\ v IN U
            ==> psi(group_mul G (group_inv G (group_mul G x v))
                      (group_mul G d (s(group_mul G x v)))) =
                psi(group_mul G (group_inv G x) (group_mul G d (s x)))) /\
     FINITE S /\ S SUBSET group_carrier G /\
     (!x y t v. x IN S /\ y IN S /\ t IN H /\ v IN U /\
                y = group_mul G (group_mul G t x) v ==> y = x) /\
     (!x. x IN group_carrier G /\
          ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
          ==> ?y t v. y IN S /\ t IN H /\ v IN U /\
                      x = group_mul G (group_mul G t y) v)
     ==> is_twisted_orbital_integral_on G top s d mu nu psi
           (vsum S (\y. (measure_value mu U /
                         measure_value nu
                          {t | t IN H /\
                               group_mul G (group_inv G y) (group_mul G t y)
                               IN U}) %
                        psi(group_mul G (group_inv G y)
                              (group_mul G d (s y)))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "tg hd haar hsub hcl hcomm hnu usub uop ucp inv fin ssub sep cov" THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  X_CHOOSE_TAC `w:A->real`
   (SMT[] `?w:A->real. w = (\x. sum S (\y. if x IN left_coset G y U
                        then inv(measure_value nu
                               {t | t IN H /\
                                    group_mul G t y IN left_coset G y U})
                        else &0))`) THEN
  EXISTS_TAC `w:A->real` THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `U:A->bool`; `S:A->bool`; `w:A->real`]
    COSET_SECTION_WEIGHT_BOREL_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]
  THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A` (X_CHOOSE_THEN `t0:A`
      (X_CHOOSE_THEN `v0:A` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                   `H:A->bool`; `U:A->bool`; `S:A->bool`; `w:A->real`;
                   `y0:A`; `t0:A`; `v0:A`]
      COSET_SECTION_WEIGHT_FIBRE_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                 `U:A->bool`; `S:A->bool`;
                 `\y:A. measure_value nu
                          {t | t IN H /\
                               group_mul G t y IN left_coset G y U}`;
                 `w:A->real`;
                 `\x:A. psi(group_mul G (group_inv G x)
                              (group_mul G d ((s:A->A) x))):real^N`]
    COSET_SECTION_WEIGHT_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `U:A->bool`; `y:A`]
    SUBGROUP_LEFT_COSET_SECTION_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(S:A->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
  MATCH_ACCEPT_TAC REAL_MUL_SYM);;

let TWISTED_ORBITAL_INTEGRAL_COSET_SUM_SCALED = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
   (nu:A measure_space)
    (H:A->bool) (U:A->bool) (S:A->bool) (d:A) (psi:A->real^N).
   topological_group G top /\ hausdorff_space top /\ haar_measure G top mu /\
   H subgroup_of G /\ closed_in top H /\
   (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
   haar_measure (subgroup_generated G H) (subtopology top H) nu /\
   U subgroup_of G /\ open_in top U /\ compact_in top U /\
   d IN group_carrier G /\
   group_homomorphism(G,G) s /\ IMAGE s U SUBSET U /\
   (!g u1 u2. g IN group_carrier G /\ u1 IN U /\ u2 IN U
              ==> psi(group_mul G (group_mul G u1 g) u2) = psi g) /\
   FINITE S /\ S SUBSET group_carrier G /\
   (!x y t v. x IN S /\ y IN S /\ t IN H /\ v IN U /\
              y = group_mul G (group_mul G t x) v ==> y = x) /\
   (!x. x IN group_carrier G /\
        ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
        ==> ?y t v. y IN S /\ t IN H /\ v IN U /\
                    x = group_mul G (group_mul G t y) v)
   ==> is_twisted_orbital_integral_on G top s d mu nu psi
         (vsum S (\y. (measure_value mu U /
                       measure_value nu
                        {t | t IN H /\
                             group_mul G (group_inv G y)
                               (group_mul G t y) IN U}) %
                      psi(group_mul G (group_inv G y) (group_mul G d
                        (s y)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDOI_TWISTED_ORBITAL_INTEGRAL_COSET_SUM THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BI_INVARIANT_TWISTED_CONJUGATE_COSET THEN
  EXISTS_TAC `U:A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The box (O8).                                                             *)
(* ------------------------------------------------------------------------- *)

let ORBITAL_INTEGRAL_BOX = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
   (nu1:(A^2^2)measure_space) (c:A^2^2)
    (U:A^2^2->bool) (f:A^2^2->complex) (v:complex).
   local_field_absolute_value rk fk /\
   haar_measure (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
   c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
   gl2_regular_semisimple rk (c) /\
   haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
     (subtopology (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
   U subgroup_of (general_linear_group rk:(A^2^2)group) /\
   open_in (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) U /\
   compact_in (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) U /\
   is_test_fn_on (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (f) /\
   (!u. u IN U ==> f(group_mul (general_linear_group rk:(A^2^2)group)
     (group_inv (general_linear_group rk:(A^2^2)group) (u)) (group_mul
     (general_linear_group rk:(A^2^2)group) (c) (u))) = f c) /\
   (!x. x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
        ~(?t u. t IN group_centralizer
          (general_linear_group rk:(A^2^2)group) {c} /\
                u IN U /\
                x = group_mul (general_linear_group rk:(A^2^2)group) t u)
        ==> f(group_mul (general_linear_group rk:(A^2^2)group) (group_inv
          (general_linear_group rk:(A^2^2)group) (x)) (group_mul
          (general_linear_group rk:(A^2^2)group) (c) (x))) = Cx(&0)) /\
   is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1 (f)
     (v)
   ==> v = Cx(measure_value muk U /
              measure_value nu1 (group_centralizer
                (general_linear_group rk:(A^2^2)group) {c} INTER U)) * f c`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "lfa haar c reg hk usub uop ucp test finv fzero oi" THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A^2^2. x IN U ==> x IN group_carrier(general_linear_group
     rk:(A^2^2)group)) /\
   group_id (general_linear_group rk:(A^2^2)group) IN U /\
    (!x:A^2^2. x IN U ==> group_inv
      (general_linear_group rk:(A^2^2)group) x IN U) /\
    (!x y:A^2^2. x IN U /\
                 y IN U ==> group_mul
                   (general_linear_group rk:(A^2^2)group) x y IN U)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "usub" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* invariance of the values along the orbit under U *)
  SUBGOAL_THEN
   `!x v:A^2^2. x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
   v IN U
                ==> (f:A^2^2->complex)(group_mul
                  (general_linear_group rk:(A^2^2)group) (group_inv
                  (general_linear_group rk:(A^2^2)group) (group_mul
                  (general_linear_group rk:(A^2^2)group) x v)) (group_mul
                  (general_linear_group rk:(A^2^2)group) (c) (group_mul
                  (general_linear_group rk:(A^2^2)group) x v))) =
                    f(group_mul (general_linear_group rk:(A^2^2)group)
                      (group_inv (general_linear_group rk:(A^2^2)group) (x))
                      (group_mul (general_linear_group rk:(A^2^2)group) (c)
                      (x)))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A^2^2`; `v:A^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:A^2^2) IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC
     `?t u:A^2^2. t IN group_centralizer
       (general_linear_group rk:(A^2^2)group) {c} /\
     u IN U /\
     x = group_mul (general_linear_group rk:(A^2^2)group) t u`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `t:A^2^2` (X_CHOOSE_THEN `u:A^2^2`
        STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `(t:A^2^2) IN group_centralizer
        (general_linear_group rk:(A^2^2)group) {c}` THEN
      ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_carrier(general_linear_group
        rk:(A^2^2)group)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(f:A^2^2->complex) c` THEN CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `(f:A^2^2->complex)(group_mul (general_linear_group rk:(A^2^2)group)
           (group_inv (general_linear_group rk:(A^2^2)group) (group_mul
           (general_linear_group rk:(A^2^2)group) u v)) (group_mul
           (general_linear_group rk:(A^2^2)group) (c) (group_mul
           (general_linear_group rk:(A^2^2)group) u v)))` THEN
        CONJ_TAC THENL
         [AP_TERM_TAC THEN
          UNDISCH_TAC `group_mul
            (general_linear_group rk:(A^2^2)group) t c = group_mul
            (general_linear_group rk:(A^2^2)group) c (t:A^2^2)` THEN
          GROUP_TAC;
          USE_THEN "finv" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS `(f:A^2^2->complex)(group_mul
          (general_linear_group rk:(A^2^2)group) (group_inv
          (general_linear_group rk:(A^2^2)group) (u)) (group_mul
          (general_linear_group rk:(A^2^2)group) (c) (u)))` THEN
        CONJ_TAC THENL
         [AP_TERM_TAC THEN
          UNDISCH_TAC `group_mul
            (general_linear_group rk:(A^2^2)group) t c = group_mul
            (general_linear_group rk:(A^2^2)group) c (t:A^2^2)` THEN
          GROUP_TAC;
          USE_THEN "finv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      TRANS_TAC EQ_TRANS `Cx(&0)` THEN CONJ_TAC THENL
       [ALL_TAC; CONV_TAC SYM_CONV] THEN
      USE_THEN "fzero" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:A^2^2` (X_CHOOSE_THEN `u:A^2^2`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`t:A^2^2`; `group_mul (general_linear_group rk:(A^2^2)group) u
         (group_inv (general_linear_group rk:(A^2^2)group) v):A^2^2`] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(t:A^2^2) IN group_carrier(general_linear_group
        rk:(A^2^2)group) /\
      (u:A^2^2) IN group_carrier(general_linear_group rk:(A^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(t:A^2^2) IN group_centralizer
          (general_linear_group rk:(A^2^2)group) {c}` THEN
        REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `group_mul (general_linear_group rk:(A^2^2)group) x v:A^2^2 = group_mul
         (general_linear_group rk:(A^2^2)group) t u` THEN
      GROUP_TAC];
    ALL_TAC] THEN
  (* one double coset *)
  MP_TAC(ISPECL
   [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`; `\x:A^2^2. x`;
     `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `group_centralizer
      (general_linear_group rk:(A^2^2)group) {c}`; `U:A^2^2->bool`;
    `{group_id (general_linear_group rk:(A^2^2)group)}`; `c:A^2^2`;
      `f:A^2^2->complex`]
   CBDOI_TWISTED_ORBITAL_INTEGRAL_COSET_SUM) THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER; FINITE_SING; SING_SUBSET;
                  GROUP_ID; IN_SING; VSUM_SING] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDOI_GROUP_CENTRALIZER_CLOSED THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
      EXISTS_TAC `c:A^2^2` THEN
      ASM_REWRITE_TAC[GSYM gl2_regular_semisimple];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
      REFL_TAC;
      X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
      ASM_CASES_TAC
       `?t u:A^2^2. t IN group_centralizer
         (general_linear_group rk:(A^2^2)group) {c} /\
       u IN U /\
       x = group_mul (general_linear_group rk:(A^2^2)group) t u`
      THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `t:A^2^2` (X_CHOOSE_THEN `u:A^2^2`
          STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC
         [`group_id (general_linear_group rk:(A^2^2)group):A^2^2`; `t:A^2^2`;
           `u:A^2^2`] THEN
        SUBGOAL_THEN `(t:A^2^2) IN group_carrier(general_linear_group
          rk:(A^2^2)group)` ASSUME_TAC THENL
         [UNDISCH_TAC `(t:A^2^2) IN group_centralizer
           (general_linear_group rk:(A^2^2)group) {c}` THEN
          REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
          ASM_SIMP_TAC[GROUP_MUL_RID]];
        USE_THEN "fzero" (MP_TAC o SPEC `x:A^2^2`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID] THEN
  SUBGOAL_THEN
   `{t:A^2^2 | t IN group_centralizer
     (general_linear_group rk:(A^2^2)group) {c} /\
               group_mul (general_linear_group rk:(A^2^2)group) (group_id
                 (general_linear_group rk:(A^2^2)group))
                 (group_mul (general_linear_group rk:(A^2^2)group) t (group_id
                   (general_linear_group rk:(A^2^2)group))) IN U} =
    group_centralizer (general_linear_group rk:(A^2^2)group) {c} INTER U`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `t:A^2^2` THEN
    ASM_CASES_TAC `(t:A^2^2) IN group_centralizer
      (general_linear_group rk:(A^2^2)group) {c}` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:A^2^2) IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [UNDISCH_TAC `(t:A^2^2) IN group_centralizer
       (general_linear_group rk:(A^2^2)group) {c}` THEN
      REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IS_ORBITAL_INTEGRAL_ON_TWISTED; COMPLEX_CMUL] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC ORBITAL_INTEGRAL_UNIQUE_LOCAL_FIELD THEN
  MAP_EVERY EXISTS_TAC
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`; `f:A^2^2->complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The orbital integral of the indicator of a compact open subgroup at an    *)
(* elliptic element as a count of cosets (O9).                               *)
(* ========================================================================= *)

(* The indicator of a compact open and closed set, times a constant, is a    *)
(* test function.                                                            *)

let CBDOI_IS_TEST_FN_ON_INDICATOR = prove
 (`!(top:A topology) (u:A->bool) (a:complex).
     open_in top u /\ closed_in top u /\ compact_in top u
     ==> is_test_fn_on top (\x. if x IN u then a else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_test_fn_on] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(g:A) IN u` THENL
     [EXISTS_TAC `u:A->bool` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `topspace top DIFF u:A->bool` THEN
      ASM_SIMP_TAC[OPEN_IN_DIFF; OPEN_IN_TOPSPACE; IN_DIFF]];
    EXISTS_TAC `u:A->bool` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The absolute value of the determinant on GL2 of a local field.            *)
(* ------------------------------------------------------------------------- *)

let CBDOI_GL2_ABS_DET = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> (!x y:A^2^2.
              x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
              y IN group_carrier(general_linear_group rk:(A^2^2)group)
              ==> fk(ring_matrix_det rk (group_mul
                (general_linear_group rk:(A^2^2)group) x y)) =
                  fk(ring_matrix_det rk x) * fk(ring_matrix_det rk y)) /\
         (!x:A^2^2. x IN group_carrier(general_linear_group rk:(A^2^2)group)
           ==> &0 < fk(ring_matrix_det rk x)) /\
         (!a. ring_unit rk a
              ==> (ring_matrix_scalar rk a:A^2^2) IN
                group_carrier(general_linear_group rk:(A^2^2)group) /\
                  fk(ring_matrix_det rk (ring_matrix_scalar rk a:A^2^2)) =
                  fk a pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN ASM_REWRITE_TAC[RING_MATRIX_DET];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `rk:A ring` THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
    UNDISCH_TAC `ring_unit rk (ring_matrix_det rk (x:A^2^2))` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* The elements x of the centralizer of an elliptic c with |det x| |b| in    *)
(* the window {1, |t|}: a compact set of the same measure for every unit b   *)
(* (shift by scalar matrices, whose determinants are squares; the window     *)
(* has one element of each parity).                                          *)
(* ------------------------------------------------------------------------- *)

let CBDOI_ELLIPTIC_WINDOW = prove
 (`!(rk:A ring) (fk:A->real) (nu1:(A^2^2)measure_space) (c:A^2^2)
    (U:A^2^2->bool) t.
     local_field_absolute_value rk fk /\
     ring_char rk = 0 /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     ~(?x. x IN ring_carrier rk /\ ring_pow rk x 2 = ring_sub rk (ring_pow rk
       (ring_matrix_trace rk (c)) 2) (ring_mul rk (ring_of_num rk 4)
       (ring_matrix_det rk (c)))) /\
     haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       (subtopology (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
     local_uniformizer rk t /\
     U subgroup_of (general_linear_group rk:(A^2^2)group) /\
     open_in (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) U /\
     (!u. u IN U ==> fk(ring_matrix_det rk u) = &1)
     ==> !b. ring_unit rk b
             ==> compact_in (general_linear_topology rk
               (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                   {x | x IN group_centralizer
                     (general_linear_group rk:(A^2^2)group) {c} /\
                        (fk(ring_matrix_det rk x) * fk b = &1 \/
                         fk(ring_matrix_det rk x) * fk b = fk t)} /\
                 {x | x IN group_centralizer
                   (general_linear_group rk:(A^2^2)group) {c} /\
                      (fk(ring_matrix_det rk x) * fk b = &1 \/
                       fk(ring_matrix_det rk x) * fk b = fk t)}
                 IN measure_finite nu1 /\
                 measure_value nu1
                   {x | x IN group_centralizer
                     (general_linear_group rk:(A^2^2)group) {c} /\
                        (fk(ring_matrix_det rk x) * fk b = &1 \/
                         fk(ring_matrix_det rk x) * fk b = fk t)} =
                 measure_value nu1 {x | x IN group_centralizer
                   (general_linear_group rk:(A^2^2)group) {c} /\
                                    (fk(ring_matrix_det rk
                                      (x)) = &1 \/ fk(ring_matrix_det rk
                                      (x)) = fk t)}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "lfa ch c nsq hk unif usub uop udet" THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "val") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDOI_GL2_ABS_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dm")
   (CONJUNCTS_THEN2 (LABEL_TAC "dp") (LABEL_TAC "ds"))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `c:A^2^2`; `t:A`]
    GL2_ELLIPTIC_CENTRALIZER_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "t0c" o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_unit rk (t:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOCAL_UNIFORMIZER_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the centralizer *)
  SUBGOAL_THEN
   `group_centralizer (general_linear_group rk:(A^2^2)group) {c} subgroup_of
     (general_linear_group rk:(A^2^2)group) /\
   closed_in (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c}) /\
    (!a. ring_unit rk a ==> (ring_matrix_scalar rk a:A^2^2) IN
      group_centralizer (general_linear_group rk:(A^2^2)group) {c})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDOI_GROUP_CENTRALIZER_CLOSED THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING] THEN
      MATCH_MP_TAC CBDOI_GL_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CBDOI_FACTS_TAC
   (ISPECL [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology
     rk (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
     `group_centralizer (general_linear_group rk:(A^2^2)group) {c}`;
     `nu1:(A^2^2)measure_space`]
     CBDOI_HAAR_SUBGROUP_FACTS) [1; 3; 6] THEN
  ABBREV_TAC `tc:A^2^2->bool = group_centralizer
    (general_linear_group rk:(A^2^2)group) {c}` THEN
  ABBREV_TAC `q = (fk:A->real) t` THEN
  SUBGOAL_THEN
   `(!x:A^2^2. x IN tc ==> x IN group_carrier(general_linear_group
     rk:(A^2^2)group)) /\
    (!x:A^2^2. x IN tc ==> group_inv
      (general_linear_group rk:(A^2^2)group) x IN tc) /\
    (!x y:A^2^2. x IN tc /\
                 y IN tc ==> group_mul
                   (general_linear_group rk:(A^2^2)group) x y IN tc)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(tc:A^2^2->bool) subgroup_of
     (general_linear_group rk:(A^2^2)group)` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the level sets of the absolute value of the determinant *)
  ABBREV_TAC
   `lv = \r:real. {x:A^2^2 | x IN tc /\
                            (fk:A->real)(ring_matrix_det rk x) = r}` THEN
  SUBGOAL_THEN
   `!r (x:A^2^2).
        x IN lv r <=> x IN tc /\ (fk:A->real)(ring_matrix_det rk x) = r`
  (LABEL_TAC "inL") THENL
   [EXPAND_TAC "lv" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. closed_in (general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
    ((lv:real->A^2^2->bool) r)`
  (LABEL_TAC "lcl") THENL
   [X_GEN_TAC `r:real` THEN
    SUBGOAL_THEN
     `(lv:real->A^2^2->bool) r =
      tc INTER {x | x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
                (fk:A->real)(ring_matrix_det rk x) = r}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A^2^2` THEN
      ASM_CASES_TAC `(x:A^2^2) IN tc` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTER THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
       `U:A^2^2->bool`;
      `{x:A^2^2 | x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
        (fk:A->real)(ring_matrix_det rk x) = r}`]
     CBDOI_RIGHT_INVARIANT_CLOPEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:A^2^2`; `u:A^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_carrier(general_linear_group
        rk:(A^2^2)group)` ASSUME_TAC THENL
       [UNDISCH_TAC `(U:A^2^2->bool) subgroup_of
         (general_linear_group rk:(A^2^2)group)` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; REAL_MUL_RID];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the shift by a scalar matrix *)
  SUBGOAL_THEN
   `!a r. ring_unit rk a
          ==> (lv:real->A^2^2->bool) ((fk:A->real) a pow 2 * r) =
              left_coset (general_linear_group rk:(A^2^2)group)
                (ring_matrix_scalar rk a) (lv r)`
  (LABEL_TAC "shift") THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `r:real`] THEN DISCH_TAC THEN
    USE_THEN "ds" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(ring_matrix_scalar rk a:A^2^2) IN tc` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `sa:A^2^2 = ring_matrix_scalar rk a` THEN
    SUBGOAL_THEN `&0 < (fk:A->real) a pow 2` ASSUME_TAC THENL
     [USE_THEN "dp" (MP_TAC o SPEC `sa:A^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A^2^2` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(x:A^2^2) IN group_carrier(general_linear_group
        rk:(A^2^2)group)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
         (general_linear_group rk:(A^2^2)group) sa) (x:A^2^2) IN tc /\
        group_mul (general_linear_group rk:(A^2^2)group) (group_inv
          (general_linear_group rk:(A^2^2)group) sa)
          (x:A^2^2) IN group_carrier(general_linear_group rk:(A^2^2)group)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rk:(A^2^2)group) sa (group_mul
         (general_linear_group rk:(A^2^2)group) (group_inv
         (general_linear_group rk:(A^2^2)group) sa) x) = x:A^2^2`
      ASSUME_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      EXISTS_TAC `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
        (general_linear_group rk:(A^2^2)group) sa) (x:A^2^2)` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "dm" (MP_TAC o SPECL
       [`sa:A^2^2`; `group_mul (general_linear_group rk:(A^2^2)group)
         (group_inv (general_linear_group rk:(A^2^2)group) sa)
         (x:A^2^2)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_EQ_MUL_LCANCEL] THEN
      REWRITE_TAC[MATCH_MP REAL_LT_IMP_NZ
        (ASSUME `&0 < (fk:A->real) a pow 2`)] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a r. ring_unit rk a /\
   compact_in (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     ((lv:real->A^2^2->bool) r) /\
          lv r IN measure_finite nu1
          ==> compact_in (general_linear_topology rk
            (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
            (lv((fk:A->real) a pow 2 * r)) /\
              lv(fk a pow 2 * r) IN measure_finite nu1 /\
              measure_value nu1 (lv(fk a pow 2 * r)) =
              measure_value nu1 (lv r)`
  (LABEL_TAC "shm") THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `r:real`] THEN STRIP_TAC THEN
    USE_THEN "shift" (MP_TAC o SPECL [`a:A`; `r:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ds" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `(ring_matrix_scalar rk a:A^2^2) IN tc` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDOI_COMPACT_IN_LEFT_COSET THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (general_linear_group rk:(A^2^2)group)
       (tc:A^2^2->bool)`;
      `nu1:(A^2^2)measure_space`; `ring_matrix_scalar rk a:A^2^2`;
      `(lv:real->A^2^2->bool) r`]
     LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 LEFT_COSET_SUBGROUP_GENERATED] THEN
    ANTS_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* the two pieces of the window {1, q} *)
  SUBGOAL_THEN
   `(lv:real->A^2^2->bool) (&1) UNION lv q =
    {x | x IN tc /\ ((fk:A->real)(ring_matrix_det rk x) = &1 \/
                     fk(ring_matrix_det rk x) = q)}`
  (LABEL_TAC "t0") THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e = &1 \/ e = q
        ==> compact_in (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          ((lv:real->A^2^2->bool) e) /\
            lv e IN measure_finite nu1`
  (LABEL_TAC "pc") THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
      EXISTS_TAC `(lv:real->A^2^2->bool) (&1) UNION lv q` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN SIMP_TAC[];
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r1 r2. ~(r1 = r2) ==> DISJOINT ((lv:real->A^2^2->bool) r1) (lv r2)`
  (LABEL_TAC "dj") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:int. ?a. ring_unit rk a /\ (fk:A->real) a = q zpow k`
  (LABEL_TAC "za") THENL
   [X_GEN_TAC `k:int` THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `k:int`]
      ABSOLUTE_VALUE_ZPOW_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ring_unit rk (t:A)` THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ASM_SIMP_TAC[FIELD_UNIT] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&1 = q)` ASSUME_TAC THENL
   [UNDISCH_TAC `q < &1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* a unit b *)
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier rk /\ ~(b = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (b:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  USE_THEN "val" (MP_TAC o SPEC `b:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC `m = local_valuation rk (b:A)` THEN
  SUBGOAL_THEN `&0 < q zpow m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:real`; `m:int`] CBDOI_ZPOW_WINDOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:int` (X_CHOOSE_THEN `k2:int`
   (X_CHOOSE_THEN `e1:real` (X_CHOOSE_THEN `e2:real`
     (CONJUNCTS_THEN2 (LABEL_TAC "ee")
       (CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2"))))))) THEN
  USE_THEN "za" (X_CHOOSE_THEN `a1:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> REMOVE_THEN "i1" (LABEL_TAC "i1" o REWRITE_RULE[GSYM th]))) o
    SPEC `k1:int`) THEN
  USE_THEN "za" (X_CHOOSE_THEN `a2:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> REMOVE_THEN "i2" (LABEL_TAC "i2" o REWRITE_RULE[GSYM th]))) o
    SPEC `k2:int`) THEN
  SUBGOAL_THEN
   `~((fk:A->real) a1 pow 2 * e1 = (fk:A->real) a2 pow 2 * e2)`
  ASSUME_TAC THENL
   [USE_THEN "i1" (SUBST1_TAC o SYM) THEN
    USE_THEN "i2" (SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `~(&1 = q)` THEN UNDISCH_TAC `&0 < q zpow m` THEN
    SPEC_TAC(`q zpow m`,`r:real`) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  (* the window of b as a union of two level sets *)
  SUBGOAL_THEN
   `{x:A^2^2 | x IN tc /\
               ((fk:A->real)(ring_matrix_det rk x) * q zpow m = &1 \/
                fk(ring_matrix_det rk x) * q zpow m = q)} =
    lv((fk:A->real) a1 pow 2 * e1) UNION lv((fk:A->real) a2 pow 2 * e2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
    USE_THEN "inL" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "i1" (SUBST1_TAC o SYM) THEN
    USE_THEN "i2" (SUBST1_TAC o SYM) THEN
    X_GEN_TAC `x:A^2^2` THEN UNDISCH_TAC `&0 < q zpow m` THEN
    SPEC_TAC(`q zpow m`,`r:real`) THEN GEN_TAC THEN
    ASM_CASES_TAC `(x:A^2^2) IN tc` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> (a \/ b <=> c \/ d)`) THEN
    CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REMOVE_THEN "t0" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(e1 = &1 \/ e1 = q) /\ (e2 = &1 \/ e2 = q)`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [USE_THEN "ee" MP_TAC THEN CONV_TAC TAUT; ALL_TAC] THEN
  USE_THEN "pc" (MP_TAC o SPEC `e1:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "pc" (MP_TAC o SPEC `e2:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "shm" (MP_TAC o SPECL [`a1:A`; `e1:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "shm" (MP_TAC o SPECL [`a2:A`; `e2:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_FINITE_UNION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pc" (MP_TAC o SPEC `&1`) THEN
  ANTS_TAC THENL [REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "pc" (MP_TAC o SPEC `q:real`) THEN
  ANTS_TAC THENL [REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`nu1:(A^2^2)measure_space`; `(lv:real->A^2^2->bool) (&1)`;
    `(lv:real->A^2^2->bool) q`] MEASURE_VALUE_DISJOINT_UNION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "dj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`nu1:(A^2^2)measure_space`;
    `(lv:real->A^2^2->bool) ((fk:A->real) a1 pow 2 * e1)`;
    `(lv:real->A^2^2->bool) ((fk:A->real) a2 pow 2 * e2)`]
   MEASURE_VALUE_DISJOINT_UNION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "dj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ee" (DISJ_CASES_THEN (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count (O9).                                                           *)
(* ------------------------------------------------------------------------- *)

let ORBITAL_INTEGRAL_ELLIPTIC_COUNT = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
   (nu1:(A^2^2)measure_space) (c:A^2^2)
    (U:A^2^2->bool) t (v:complex).
   local_field_absolute_value rk fk /\
   ring_char rk = 0 /\
   haar_measure (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
   c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
   ~(?x. x IN ring_carrier rk /\ ring_pow rk x 2 = ring_sub rk (ring_pow rk
     (ring_matrix_trace rk (c)) 2) (ring_mul rk (ring_of_num rk 4)
     (ring_matrix_det rk (c)))) /\
   haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
     (subtopology (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     (group_centralizer (general_linear_group rk:(A^2^2)group) {c})) nu1 /\
   local_uniformizer rk t /\
   U subgroup_of (general_linear_group rk:(A^2^2)group) /\
   open_in (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) U /\
   compact_in (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) U /\
   (!u. u IN U ==> fk(ring_matrix_det rk u) = &1) /\
   is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1
     (\x. if x IN U then Cx(&1) else Cx(&0)) (v)
   ==> FINITE {left_coset (general_linear_group rk:(A^2^2)group) x U | x | x IN
     group_carrier(general_linear_group rk:(A^2^2)group) /\
               (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk
                 (x)) = fk t) /\
               group_mul (general_linear_group rk:(A^2^2)group) (group_inv
                 (general_linear_group rk:(A^2^2)group) (x)) (group_mul
                 (general_linear_group rk:(A^2^2)group) (c) (x)) IN U} /\
       v = Cx(measure_value muk U *
              &(CARD {left_coset
                (general_linear_group rk:(A^2^2)group) x U | x | x IN
                group_carrier(general_linear_group rk:(A^2^2)group) /\
                      (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk
                        (x)) = fk t) /\
                      group_mul (general_linear_group rk:(A^2^2)group)
                        (group_inv (general_linear_group rk:(A^2^2)group) (x))
                        (group_mul (general_linear_group rk:(A^2^2)group) (c)
                        (x)) IN U}) /
              measure_value nu1 {x | x IN group_centralizer
                (general_linear_group rk:(A^2^2)group) {c} /\
                                 (fk(ring_matrix_det rk
                                   (x)) = &1 \/ fk(ring_matrix_det rk
                                   (x)) = fk t)})`,
  let eq_real = prove
   (`!(m:C measure_space) (f:C->real) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_real_integral m f = measure_real_integral m g`,
    MESON_TAC[MEASURE_REAL_INTEGRAL_EQ_ON])
  and eq_vec = prove
   (`!(m:C measure_space) (f:C->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    MESON_TAC[MEASURE_INTEGRAL_EQ_ON]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "lfa ch haar c nsq hk unif usub uop ucp udet oi" THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDOI_GL2_ABS_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dm")
   (CONJUNCTS_THEN2 (LABEL_TAC "dp") (LABEL_TAC "ds"))) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `U:A^2^2->bool`; `t:A`] CBDOI_ELLIPTIC_WINDOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "win")] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `c:A^2^2`; `t:A`]
    GL2_ELLIPTIC_CENTRALIZER_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t0c")
   (CONJUNCTS_THEN2 (LABEL_TAC "t0o") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`(general_linear_group rk:(A^2^2)group)`;
    `(general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
    `muk:(A^2^2)measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* c is regular *)
  SUBGOAL_THEN `gl2_regular_semisimple rk (c:A^2^2)` ASSUME_TAC THENL
   [REWRITE_TAC[gl2_regular_semisimple] THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
    CONJ_TAC THENL
     [SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
               RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
      DISCH_TAC THEN USE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
      EXISTS_TAC `ring_0 rk:A` THEN
      ASM_REWRITE_TAC[RING_0; RING_POW_ZERO; ARITH_EQ]];
    ALL_TAC] THEN
  (* the subgroup U and the centralizer *)
  SUBGOAL_THEN
   `(!x:A^2^2. x IN U ==> x IN group_carrier(general_linear_group
     rk:(A^2^2)group)) /\
   group_id (general_linear_group rk:(A^2^2)group) IN U /\
    (!x:A^2^2. x IN U ==> group_inv
      (general_linear_group rk:(A^2^2)group) x IN U) /\
    (!x y:A^2^2. x IN U /\
                 y IN U ==> group_mul
                   (general_linear_group rk:(A^2^2)group) x y IN U)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "usub" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `closed_in (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
     (U:A^2^2->bool) /\
    is_test_fn_on (general_linear_topology rk
      (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
      (\x:A^2^2. if x IN U then Cx(&1) else Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC CBDOI_IS_TEST_FN_ON_INDICATOR THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_centralizer (general_linear_group rk:(A^2^2)group) {c} subgroup_of
     (general_linear_group rk:(A^2^2)group) /\
    (!x:A^2^2. x IN group_centralizer
      (general_linear_group rk:(A^2^2)group) {c} ==> x IN
      group_carrier(general_linear_group rk:(A^2^2)group)) /\
    (!x:A^2^2. x IN group_centralizer
      (general_linear_group rk:(A^2^2)group) {c}
               ==> group_mul (general_linear_group rk:(A^2^2)group) x c =
                 group_mul (general_linear_group rk:(A^2^2)group) c x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
    ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING];
    ALL_TAC] THEN
  CBDOI_FACTS_TAC
   (ISPECL [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology
     rk (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
     `group_centralizer (general_linear_group rk:(A^2^2)group) {c}`;
     `nu1:(A^2^2)measure_space`]
     CBDOI_HAAR_SUBGROUP_FACTS) [1; 6] THEN
  SUBGOAL_THEN
   `{x:A^2^2 | x IN group_centralizer
     (general_linear_group rk:(A^2^2)group) {c} /\
     (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk
       (x)) = fk t)} IN measure_finite nu1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the determinant of an element of the group is a unit *)
  SUBGOAL_THEN
   `!x:A^2^2. x IN group_carrier(general_linear_group rk:(A^2^2)group) ==>
     ring_unit rk (ring_matrix_det rk x)`
  (LABEL_TAC "du") THENL
   [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  (* the set M of the x in the window whose conjugate of c lies in U *)
  ABBREV_TAC
   `M = {x:A^2^2 | x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
         (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk
           (x)) = fk t) /\
         group_mul (general_linear_group rk:(A^2^2)group) (group_inv
           (general_linear_group rk:(A^2^2)group) (x)) (group_mul
           (general_linear_group rk:(A^2^2)group) (c) (x)) IN U}` THEN
  SUBGOAL_THEN
   `{left_coset (general_linear_group rk:(A^2^2)group) x U | x | x IN
     group_carrier(general_linear_group rk:(A^2^2)group) /\
     (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk (x)) = fk t) /\
     group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) (x)) (group_mul
       (general_linear_group rk:(A^2^2)group) (c) (x)) IN U} =
    {left_coset (general_linear_group rk:(A^2^2)group) x U | x | x IN M}`
  SUBST1_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A^2^2. x IN M ==> x IN group_carrier(general_linear_group
    rk:(A^2^2)group)` (LABEL_TAC "mc") THENL
   [EXPAND_TAC "M" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x u:A^2^2. x IN M /\
   u IN U ==> group_mul (general_linear_group rk:(A^2^2)group) x u IN M`
  (LABEL_TAC "mu") THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `u:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
     ASSUME_TAC) THEN
    SUBGOAL_THEN `(u:A^2^2) IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(fk:A->real)(ring_matrix_det rk (group_mul
       (general_linear_group rk:(A^2^2)group) x u:A^2^2)) =
      fk(ring_matrix_det rk x)`
    SUBST1_TAC THENL
     [USE_THEN "dm" (MP_TAC o SPECL [`x:A^2^2`; `u:A^2^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) (group_mul
       (general_linear_group rk:(A^2^2)group) x u)) (group_mul
       (general_linear_group rk:(A^2^2)group) (c) (group_mul
       (general_linear_group rk:(A^2^2)group) x u)) =
      group_mul (general_linear_group rk:(A^2^2)group) (group_inv
        (general_linear_group rk:(A^2^2)group) u)
        (group_mul (general_linear_group rk:(A^2^2)group) (group_mul
          (general_linear_group rk:(A^2^2)group) (group_inv
          (general_linear_group rk:(A^2^2)group) (x)) (group_mul
          (general_linear_group rk:(A^2^2)group) (c) (x))) u)`
    SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* for x with x^-1 c x in U, the t in the centralizer with t x in M *)
  SUBGOAL_THEN
   `!x t':A^2^2.
        x IN group_carrier(general_linear_group rk:(A^2^2)group) /\
        group_mul (general_linear_group rk:(A^2^2)group) (group_inv
          (general_linear_group rk:(A^2^2)group) (x)) (group_mul
          (general_linear_group rk:(A^2^2)group) (c) (x)) IN U /\
        t' IN group_centralizer (general_linear_group rk:(A^2^2)group) {c}
        ==> (group_mul (general_linear_group rk:(A^2^2)group) t' x IN M <=>
             fk(ring_matrix_det rk t') * fk(ring_matrix_det rk x) = &1 \/
             fk(ring_matrix_det rk t') * fk(ring_matrix_det rk x) = fk t)`
  (LABEL_TAC "tm") THENL
   [MAP_EVERY X_GEN_TAC [`x:A^2^2`; `t':A^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t':A^2^2) IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "dm" (MP_TAC o SPECL [`t':A^2^2`; `x:A^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) (group_mul
       (general_linear_group rk:(A^2^2)group) t' x)) (group_mul
       (general_linear_group rk:(A^2^2)group) (c) (group_mul
       (general_linear_group rk:(A^2^2)group) t' x)) = group_mul
       (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) (x)) (group_mul
       (general_linear_group rk:(A^2^2)group) (c) (x))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `group_mul (general_linear_group rk:(A^2^2)group) t' c =
       group_mul (general_linear_group rk:(A^2^2)group) c (t':A^2^2)`
      MP_TAC THENL [ASM_SIMP_TAC[]; GROUP_TAC];
      ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  (* M is closed *)
  SUBGOAL_THEN `closed_in (general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
    (M:A^2^2->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_group rk:(A^2^2)group)`;
     `(general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
     `U:A^2^2->bool`; `M:A^2^2->bool`]
      CBDOI_RIGHT_INVARIANT_CLOPEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* M is compact *)
  SUBGOAL_THEN `compact_in (general_linear_topology rk
    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
    (M:A^2^2->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rk:A ring`; `mtopology(absolute_value_metric
     (rk:A ring) fk)`; `c:A^2^2`; `U:A^2^2->bool`]
      GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_FIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM gl2_regular_semisimple]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:A^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dd"))) THEN
    SUBGOAL_THEN `!y:A^2^2. y IN D ==> y IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
       `D:A^2^2->bool`] COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[SUBSET; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    (* finitely many cosets y U cover D *)
    MP_TAC(SPEC `IMAGE (\y:A^2^2. left_coset
      (general_linear_group rk:(A^2^2)group) y U) D`
      (CONJUNCT2(GEN_REWRITE_RULE I [compact_in]
        (ASSUME `compact_in (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (D:A^2^2->bool)`)))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      CONJ_TAC THEN X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THENL
       [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
        EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:(A^2^2->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov")))) THEN
    MP_TAC(ISPECL
     [`\y:A^2^2. left_coset (general_linear_group rk:(A^2^2)group) y U`;
       `D:A^2^2->bool`;
      `V:(A^2^2->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D0:A^2^2->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `!y:A^2^2. y IN D0 ==> y IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [UNDISCH_TAC `(D0:A^2^2->bool) SUBSET D` THEN REWRITE_TAC[SUBSET] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `UNIONS (IMAGE
        (\y:A^2^2. group_setmul (general_linear_group rk:(A^2^2)group)
           {x | x IN group_centralizer
             (general_linear_group rk:(A^2^2)group) {c} /\
                (fk(ring_matrix_det rk x) * fk(ring_matrix_det rk y) = &1 \/
                 fk(ring_matrix_det rk x) * fk(ring_matrix_det rk y) = fk t)}
           (left_coset (general_linear_group rk:(A^2^2)group) y U)) D0)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "win" (MP_TAC o SPEC `ring_matrix_det rk (y:A^2^2)`) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
        MATCH_MP_TAC CBDOI_COMPACT_IN_LEFT_COSET THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:A^2^2) IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk (x)) = fk t) /\
     group_mul (general_linear_group rk:(A^2^2)group) (group_inv
       (general_linear_group rk:(A^2^2)group) (x)) (group_mul
       (general_linear_group rk:(A^2^2)group) (c) (x)) IN U`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "wx") ASSUME_TAC)) THENL
     [UNDISCH_TAC `(x:A^2^2) IN M` THEN EXPAND_TAC "M" THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "dd" (MP_TAC o SPEC `x:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t':A^2^2` (X_CHOOSE_THEN `y:A^2^2`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "cov" (MP_TAC o SPEC `y:A^2^2` o REWRITE_RULE
     [SUBSET; IN_UNIONS; EXISTS_IN_IMAGE]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(y:A^2^2) IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     y0 IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     t' IN group_carrier(general_linear_group rk:(A^2^2)group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(y:A^2^2) IN left_coset
      (general_linear_group rk:(A^2^2)group) y0 U` THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(u:A^2^2) IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `y0:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM; LEFT_COSET_AS_IMAGE] THEN
    MAP_EVERY EXISTS_TAC [`t':A^2^2`; `group_mul
      (general_linear_group rk:(A^2^2)group) y0 (u:A^2^2)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]] THEN
    REMOVE_THEN "wx" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL; REAL_MUL_RID];
    ALL_TAC] THEN
  (* the cosets in M and the measure of M *)
  MP_TAC(ISPECL
   [`(general_linear_group rk:(A^2^2)group)`; `(general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
     `muk:(A^2^2)measure_space`; `U:A^2^2->bool`;
    `M:A^2^2->bool`] CBDOI_HAAR_MEASURE_COSET_UNION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "mm" o SYM))) THEN
  ASM_REWRITE_TAC[] THEN
  (* the measure of the window of the centralizer is positive *)
  ABBREV_TAC
   `n0 = measure_value nu1 {x:A^2^2 | x IN group_centralizer
     (general_linear_group rk:(A^2^2)group) {c} /\
                            (fk(ring_matrix_det rk
                              (x)) = &1 \/ fk(ring_matrix_det rk
                              (x)) = fk t)}` THEN
  SUBGOAL_THEN `&0 < n0` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (general_linear_group rk:(A^2^2)group)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c})`;
       `subtopology (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c})`;
      `nu1:(A^2^2)measure_space`;
      `{x:A^2^2 | x IN group_centralizer
        (general_linear_group rk:(A^2^2)group) {c} /\
        (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk
          (x)) = fk t)}`] HAAR_MEASURE_OPEN_POS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `group_id (general_linear_group rk:(A^2^2)group):A^2^2` THEN
      SUBGOAL_THEN
       `group_id (general_linear_group rk:(A^2^2)group):A^2^2 =
         ring_matrix_scalar rk (ring_1 rk)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_SCALAR_1]; ALL_TAC] THEN
      USE_THEN "ds" (MP_TAC o SPEC `ring_1 rk:A`) THEN
      ANTS_TAC THENL [REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING; ABSOLUTE_VALUE_1;
                   FIELD_NONTRIVIAL; REAL_POW_ONE] THEN
      MATCH_MP_TAC CBDOI_GL_SCALAR_CENTRAL THEN
      ASM_REWRITE_TAC[RING_UNIT_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_null] THEN
    MP_TAC(ISPECL
     [`nu1:(A^2^2)measure_space`;
      `{x:A^2^2 | x IN group_centralizer
        (general_linear_group rk:(A^2^2)group) {c} /\
        (fk(ring_matrix_det rk (x)) = &1 \/ fk(ring_matrix_det rk
          (x)) = fk t)}`] MEASURE_VALUE_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the section function *)
  ABBREV_TAC `w = \x:A^2^2. if x IN M then inv n0 else &0` THEN
  SUBGOAL_THEN
   `is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
     (general_linear_topology rk
     (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) (c) muk nu1
     (\x:A^2^2. if x IN U then Cx(&1) else Cx(&0))
     (Cx(measure_value muk M / n0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[is_orbital_integral_on; section_fn_on] THEN
    EXISTS_TAC `w:A^2^2->real` THEN
    REPEAT CONJ_TAC THENL
     [(* nonnegative *)
      GEN_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL; REAL_LE_INV_EQ;
                                       REAL_LT_IMP_LE];
      (* Borel *)
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONTINUOUS_MAP_OPEN_SUBGROUP_INVARIANT THEN
      MAP_EVERY EXISTS_TAC [`(general_linear_group rk:(A^2^2)group)`;
        `U:A^2^2->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:A^2^2`; `u:A^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_carrier(general_linear_group
        rk:(A^2^2)group)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_mul (general_linear_group rk:(A^2^2)group) x u IN M
        <=> (x:A^2^2) IN M`
       (fun th -> REWRITE_TAC[th]) THEN
      EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `x:A^2^2 = group_mul (general_linear_group rk:(A^2^2)group) (group_mul
           (general_linear_group rk:(A^2^2)group) x u) (group_inv
           (general_linear_group rk:(A^2^2)group) u)`
        SUBST1_TAC THENL
         [GROUP_TAC; USE_THEN "mu" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        USE_THEN "mu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      (* compact support *)
      MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `M:A^2^2->bool` THEN
      ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
      MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      (* the section property *)
      X_GEN_TAC `x:A^2^2` THEN
      ASM_CASES_TAC `group_mul (general_linear_group rk:(A^2^2)group)
        (group_inv (general_linear_group rk:(A^2^2)group) (x)) (group_mul
        (general_linear_group rk:(A^2^2)group) (c) (x)) IN U` THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      USE_THEN "win" (MP_TAC o SPEC `ring_matrix_det rk (x:A^2^2)`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`nu1:(A^2^2)measure_space`;
        `{x':A^2^2 | x' IN group_centralizer
          (general_linear_group rk:(A^2^2)group) {c} /\
                     (fk(ring_matrix_det rk x') *
                      fk(ring_matrix_det rk (x:A^2^2)) = &1 \/
                      fk(ring_matrix_det rk x') *
                      fk(ring_matrix_det rk (x:A^2^2)) = fk t)}`;
        `inv n0:real`] MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC eq_real THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t':A^2^2` THEN DISCH_TAC THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "tm" (MP_TAC o SPECL [`x:A^2^2`; `t':A^2^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      (* the value *)
      MP_TAC(ISPECL
       [`muk:(A^2^2)measure_space`; `M:A^2^2->bool`; `Cx(inv n0)`]
       MEASURE_INTEGRAL_INDICATOR_CONST) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[COMPLEX_CMUL; GSYM CX_MUL; GSYM real_div;
                  COMPLEX_VEC_0] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC eq_vec THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `(x:A^2^2) IN M` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      SUBGOAL_THEN `group_mul (general_linear_group rk:(A^2^2)group) (group_inv
        (general_linear_group rk:(A^2^2)group) (x)) (group_mul
        (general_linear_group rk:(A^2^2)group) (c) (x)) IN U`
        (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `(x:A^2^2) IN M` THEN EXPAND_TAC "M" THEN
        SIMP_TAC[IN_ELIM_THM];
        REWRITE_TAC[COMPLEX_MUL_RID]]];
    ALL_TAC] THEN
  (* uniqueness *)
  SUBGOAL_THEN `v = Cx(measure_value muk (M:A^2^2->bool) / n0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ORBITAL_INTEGRAL_UNIQUE_LOCAL_FIELD THEN
    MAP_EVERY EXISTS_TAC
     [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `c:A^2^2`;
      `\x:A^2^2. if x IN U then Cx(&1) else Cx(&0)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN USE_THEN "mm" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[real_div; REAL_MUL_AC]);;

(* ========================================================================= *)
(* The invariant multiplier (O5).                                            *)
(* ========================================================================= *)

let TWISTED_ORBITAL_INTEGRAL_INVARIANT_MULTIPLIER = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mu:A measure_space)
   (nu:A measure_space)
    (kappa:A->complex) (psi:A->complex) (v:complex).
   d IN group_carrier G /\ measure_carrier mu SUBSET group_carrier G /\
   (!x. x IN group_carrier G
        ==> kappa(group_mul G (group_inv G x) (group_mul G d
          (s x))) = kappa d) /\
   is_twisted_orbital_integral_on G top s d mu nu (\x. kappa x * psi x) v
   ==> (kappa d = Cx(&0) ==> v = Cx(&0)) /\
       (~(kappa d = Cx(&0))
        ==> is_twisted_orbital_integral_on G top s d mu nu psi (v / kappa d))`,
  let eq_vec = prove
   (`!(m:C measure_space) (f:C->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    MESON_TAC[MEASURE_INTEGRAL_EQ_ON]) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on;
              COMPLEX_VEC_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kap")
     (X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `measure_integral mu
     (\x. (w:A->real) x %
          ((kappa:A->complex)
             (group_mul G (group_inv G x) (group_mul G d ((s:A->A) x))) *
           (psi:A->complex)
             (group_mul G (group_inv G x) (group_mul G d (s x))))) =
    kappa d *
    measure_integral mu
     (\x. w x % psi(group_mul G (group_inv G x) (group_mul G d (s x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_MP_TAC eq_vec THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `measure_carrier (mu:A measure_space) SUBSET
                   group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "kap" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
    EXISTS_TAC `w:A->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "kap" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE];
      UNDISCH_TAC `~((kappa:A->complex) d = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD]]);;

the_interface := cbd_bad_orbcalc_saved_interface;;
type_invention_error := cbd_bad_orbcalc_saved_tie;;
