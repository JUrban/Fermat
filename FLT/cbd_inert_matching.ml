(* ========================================================================= *)
(* cbd_inert_matching.ml -- matching at an inert unramified place for GL2:   *)
(* the fundamental lemma for the spherical Hecke algebra (Langlands-Tunnell; *)
(* the assembly).                                                            *)
(*                                                                           *)
(* Setting at the place: number fields k in l through h, l/k Galois of prime *)
(* degree n, sg a nontrivial element of the Galois group, v a nonzero prime  *)
(* of k with exactly one prime w of l above it, unramified. K_v is the       *)
(* fraction field of the completion O_v, E the fibre ring completion_fibre   *)
(* (k,l) h v (a field here), UF = local_integral_set k v and UE =            *)
(* semilocal_integral_set (k,l) h v the integral points of GL2.              *)
(*                                                                           *)
(* INERT_HECKE_BASE_CHANGE_MATCHING: for a uniformizer pp of O_v and every   *)
(*   sequence pw with pw 0 = 2, pw 1 = T, pw(i+2) = T * pw(i+1) - q R * pw i *)
(*   in the Hecke algebra of (GL2(K_v),UF) (T, R the indicators of the       *)
(*   double cosets of diag(pp,1) and of the scalar pp, q the residue         *)
(*   cardinality) there is a map b from the Hecke functions of (GL2(E),UE)   *)
(*   to those of (GL2(K_v),UF) that is additive, complex linear and          *)
(*   multiplicative for the convolution, maps the unit to the unit (as an    *)
(*   indicator of the identity and as an indicator function), the two        *)
(*   generators to pw n and to the indicator of the scalar pp^n, satisfies   *)
(*   CT(b f)(n a,n c) = CT(f)(a,c) and CT(b f) = 0 off (nZ)^2 for the        *)
(*   constant terms (gl2_hecke_constant_term), and such that f and b f are   *)
(*   matching (are_matching_local, unitfactor.ml) for every Hecke function f.*)
(* INERT_UNIT_MATCHING: the indicator functions of UE and UF are matching.   *)
(*                                                                           *)
(* The proof assembles the main theorems of cbd_inert_place.ml (the place as *)
(* an instance of unramified_cyclic_dvr_extension), cbd_inert_orbits.ml      *)
(* (orbital integrals as sums over the vertices of the tree; the two         *)
(* centralizers and the coupled measures), cbd_inert_hecke.ml (fixed point   *)
(* formula, the homomorphism b), cbd_inert_elliptic.ml (elliptic elements:   *)
(* fixed set or inverted edge, the number of fixed vertices of d and of its  *)
(* norm) and cbd_inert_hyperbolic.ml (hyperbolic elements); every use of     *)
(* them is an instance by ISPECL.                                            *)
(*                                                                           *)
(* 1. The abstract fundamental lemma CBDM_UNRAMIFIED_ARE_MATCHING_ON, in the *)
(*    setting unramified_cyclic_dvr_extension of two complete discrete       *)
(*    valuation rings with their fields K in K': Hecke functions psi (above) *)
(*    and psi0 (below) whose constant terms are related as those of f and    *)
(*    b f are matching in the sense of are_matching_on (archadelic.ml).      *)
(*    Clause 1: the conjugator y is removed by passing from d to d1 = y^-1 d *)
(*    s(y) (TWISTED_CENTRALIZER_COUPLED_CONJUGATE_HAAR, twistedsum.ml; the   *)
(*    norm of d1 is the image of c); at d1 and c a common value of the two   *)
(*    orbital integrals is exhibited (CBDM_UNRAMIFIED_COMMON_VALUE): for an  *)
(*    elliptic c (discriminant not a square) both are the fixed point sum of *)
(*    the constant term divided by the covolume (CBDM_ELLIPTIC_LOWER,        *)
(*    _UPPER, _MATCH), for a hyperbolic c = x diag(a,b) x^-1                 *)
(*    (CBDM_GL2_SPLIT_FORM) both are an index times a coefficient of the     *)
(*    constant term divided by a volume (CBDM_HYPERBOLIC_MATCH); uniqueness  *)
(*    of (twisted) orbital integrals (twistedorbital.ml) on both sides.      *)
(*    Clause 2: at a c that is not a norm the constant term coefficients     *)
(*    that occur vanish (CBDM_UNRAMIFIED_VANISH); the one input that is not  *)
(*    abstract is a hypothesis: an elliptic c whose determinant has          *)
(*    valuation divisible by n is a norm.                                    *)
(* 2. At the place (CBDM_INERT_ARE_MATCHING_LOCAL): the setting and the      *)
(*    topological facts above from cbd_inert_place.ml, below from            *)
(*    localhaar.ml and orbscalar.ml; the hypothesis on elliptic norms from   *)
(*    basechangeinert.ml (CBDM_INERT_ELLIPTIC_NORM).                         *)
(* 3. The main theorem: b from cbd_inert_hecke.ml at the place; the unit: a  *)
(*    sequence pw exists by recursion and a uniformizer exists.              *)
(*                                                                           *)
(* The first sections hold general lemmas.                                   *)
(* ========================================================================= *)

let cbd_inert_matching_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/basechangeinert.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_place.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_orbits.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_hecke.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_elliptic.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_hyperbolic.ml";;
type_invention_error := true;;

let cbd_inert_matching_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tools.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* A goal that is a conjunction (disjunction) of assumptions, up to alpha    *)
(* conversion, without any rewriting (ASM_REWRITE_TAC would rewrite with     *)
(* the equations among the assumptions first).                               *)

let cbdm_asm_tac : tactic =
  fun (asl,w) ->
    let ths = map snd asl in
    let rec cp tm =
      try find (fun th -> aconv (concl th) tm) ths
      with Failure _ ->
        if is_conj tm then CONJ (cp (lhand tm)) (cp (rand tm))
        else if is_disj tm then
          (try DISJ1 (cp (lhand tm)) (rand tm)
           with Failure _ -> DISJ2 (lhand tm) (cp (rand tm)))
        else failwith "cbdm_asm_tac" in
    ACCEPT_TAC (cp w) (asl,w);;

(* Use an implication whose antecedent consists of assumptions.              *)

let cbdm_use (th:thm) : tactic =
  MP_TAC th THEN ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC];;

(* An equational theorem with a given left-hand side.                        *)

let cbdm_lhs_is (tm:term) (th:thm) =
  is_eq(concl th) && aconv (lhand(concl th)) tm;;

(* From P a ==> Q a ==> ?z. P z /\ Q z.                                      *)

let cbdm_common_value_tac : tactic =
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    EXISTS_TAC (rand(concl th1)) THEN CONJ_TAC THENL
     [ACCEPT_TAC th1; ACCEPT_TAC th2]));;

(* The first component of the body of an abstraction `\vars. (t,T)`: a term  *)
(* written with the types of its variables given once, in the binder.        *)

let cbdm_tm (tm:term) = fst(dest_pair(snd(strip_abs tm)));;

(* The relation between two constant terms among the assumptions: a          *)
(* universally quantified equation in two integer variables.                 *)

let cbdm_is_ctrel (th:thm) =
  let vs,bod = strip_forall(concl th) in
  length vs = 2 && is_eq bod && forall (fun v -> type_of v = `:int`) vs;;

(* Membership in the carrier of a group for products, inverses and images    *)
(* under maps whose closure is among the assumptions.                        *)

let rec cbdm_mem_tac : tactic =
  fun g ->
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN cbdm_mem_tac) ORELSE
    (MATCH_MP_TAC GROUP_INV THEN cbdm_mem_tac) ORELSE
    (FIRST_ASSUM MATCH_MP_TAC THEN cbdm_mem_tac)) g;;

(* SIMP_TAC with the given theorems, the assumptions with the given labels   *)
(* and the unquantified assumptions (the commutativity hypotheses among the  *)
(* assumptions are conditional permutative rewrites: they are kept out).     *)

let cbdm_asm_simp_tac (ls:string list) (ths:thm list) : tactic =
  fun (asl,w) ->
    let named = map (fun l -> assoc l asl) ls in
    let plain = filter (not o is_forall o concl) (map snd asl) in
    SIMP_TAC (ths @ named @ plain) (asl,w);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Sequences given by a recursion of order two. (Library/iter.ml)            *)
(* ------------------------------------------------------------------------- *)

let CBDM_TWO_STEP_RECURSION = prove
 (`!(a:A) (b:A) (f:A->A->A).
        ?s:num->A. s 0 = a /\ s 1 = b /\
                   !i. s (i + 2) = f (s (i + 1)) (s i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
   `(pr 0 = (a:A,b:A)) /\
    (!i. pr (SUC i) = (SND(pr i),(f:A->A->A) (SND(pr i)) (FST(pr i))))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `pr:num->A#A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. FST((pr:num->A#A) i)` THEN
  REWRITE_TAC[ARITH_RULE `i + 2 = SUC(SUC i)`; ARITH_RULE `i + 1 = SUC i`] THEN
  REWRITE_TAC[ONE] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Matrices over a ring. (Library/matrix_groups.ml)                          *)
(* ------------------------------------------------------------------------- *)

(* A ring homomorphism maps regular semisimple elements of GL2 (unit         *)
(* discriminant) to regular semisimple elements.                             *)

let CBDM_REGULAR_SEMISIMPLE_MAP = prove
 (`!(K:A ring) (K':C ring) (j:A->C) (c:A^2^2).
        ring_homomorphism(K,K') j /\
        c IN group_carrier(general_linear_group K) /\
        gl2_regular_semisimple K c
        ==> gl2_regular_semisimple K' (ring_matrix_map j c)`,
  REWRITE_TAC[gl2_regular_semisimple; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `c:A^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `c:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`K:A ring`; `K':C ring`; `j:A->C`;
    `ring_sub K (ring_pow K (ring_matrix_trace K (c:A^2^2)) 2)
       (ring_mul K (ring_of_num K 4) (ring_matrix_det K c))`]
   RING_UNIT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
             MATCH_MP RING_HOMOMORPHISM_MUL th;
             MATCH_MP RING_HOMOMORPHISM_POW th;
             MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
             RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
             RING_MATRIX_TRACE_IN_CARRIER]));;

(* An element that is not a square is not zero.                              *)

let CBDM_NOT_SQUARE_IMP_NONZERO = prove
 (`!(K:A ring) x.
        ~(?a. a IN ring_carrier K /\ x = ring_mul K a a)
        ==> ~(x = ring_0 K)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `ring_0 K:A` THEN
  SIMP_TAC[RING_0; RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Groups with an endomorphism: the two forms of the twisted centralizer of  *)
(* d, {x | x^-1 d s(x) = d} (uniqueness of twisted orbital integrals,        *)
(* twistedorbital.ml) and {t | t d s(t)^-1 = d} (are_matching_on), agree.    *)
(* (FLT/twistedorbital.ml)                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDM_ETA_GROUP_MUL = prove
 (`!(G:A group) g. (\z. group_mul G g z) = group_mul G g`,
  REWRITE_TAC[ETA_AX]);;

let CBDM_TWISTED_FIX_FORMS = prove
 (`!(G:A group) (s:A->A) (d:A) (x:A).
        group_homomorphism(G,G) s /\
        d IN group_carrier G /\ x IN group_carrier G
        ==> (group_mul G (group_mul G (group_inv G x) d) (s x) = d <=>
             group_mul G (group_mul G x d) (group_inv G (s x)) = d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`(s:A->A) x`,`y:A`) THEN GEN_TAC THEN DISCH_TAC THEN
  GROUP_TAC);;

let CBDM_TWISTED_CENTRALIZER_FORMS = prove
 (`!(G:A group) (s:A->A) (d:A).
        group_homomorphism(G,G) s /\ d IN group_carrier G
        ==> {x | x IN group_carrier G /\
                 group_mul G (group_mul G (group_inv G x) d) (s x) = d} =
            {t | t IN group_carrier G /\
                 group_mul G (group_mul G t d) (group_inv G (s t)) = d}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDM_TWISTED_FIX_FORMS THEN
  ASM_REWRITE_TAC[]);;

(* Uniqueness of twisted orbital integrals (IS_TWISTED_ORBITAL_INTEGRAL_ON_  *)
(* UNIQUE) with the twisted centralizer in the form of are_matching_on.      *)

let CBDM_TWISTED_ORBITAL_INTEGRAL_UNIQUE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mu:A measure_space)
    (nu:A measure_space) (psi:A->complex) (v1:complex) (v2:complex).
        topological_group G top /\ hausdorff_space top /\
        locally_compact_space top /\ second_countable top /\
        group_homomorphism(G,G) s /\ continuous_map (top,top) s /\
        d IN group_carrier G /\
        (!x y. x IN {t | t IN group_carrier G /\
                         group_mul G (group_mul G t d) (group_inv G (s t)) =
                         d} /\
               y IN {t | t IN group_carrier G /\
                         group_mul G (group_mul G t d) (group_inv G (s t)) =
                         d}
               ==> group_mul G x y = group_mul G y x) /\
        haar_measure G top mu /\
        haar_measure
         (subgroup_generated G
           {t | t IN group_carrier G /\
                group_mul G (group_mul G t d) (group_inv G (s t)) = d})
         (subtopology top
           {t | t IN group_carrier G /\
                group_mul G (group_mul G t d) (group_inv G (s t)) = d})
         nu /\
        borel_measurable_map (top,euclidean) psi /\
        (?C. !x. x IN group_carrier G ==> norm(psi x) <= C) /\
        is_twisted_orbital_integral_on G top s d mu nu psi v1 /\
        is_twisted_orbital_integral_on G top s d mu nu psi v2
        ==> v1 = v2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `s:A->A`; `d:A`; `mu:A measure_space`;
    `nu:A measure_space`; `psi:A->complex`]
   IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x1:A`; `x2:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `x1:A`]
        CBDM_TWISTED_FIX_FORMS);
      MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `x2:A`]
        CBDM_TWISTED_FIX_FORMS)] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`]
      CBDM_TWISTED_CENTRALIZER_FORMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `C:real` THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The norm of a twisted conjugate, for a conjugator fixed by the n-th       *)
(* iterate: N(y^-1 d s(y)) = y^-1 N(d) y. (FLT/lattice_twisted_count.ml      *)
(* after SIGMA_NORM_POW_SIGMA_CONJ)                                          *)

let CBDM_SIGMA_NORM_POW_SIGMA_CONJ_ITER = prove
 (`!(G:A group) (s:A->A) (n:num) (y:A) (d:A).
        group_homomorphism(G,G) s /\
        y IN group_carrier G /\ d IN group_carrier G /\ ITER n s y = y
        ==> sigma_norm_pow G s n
              (group_mul G (group_mul G (group_inv G y) d) (s y)) =
            group_mul G (group_inv G y)
              (group_mul G (sigma_norm_pow G s n d) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->A) y IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
  ASM_SIMP_TAC[SIGMA_NORM_POW_SIGMA_CONJ]);;

(* is_norm_of (semilocalcomp.ml) in the form of the conjugator clause of     *)
(* are_matching_on (archadelic.ml). (FLT/semilocalcomp.ml)                   *)

let CBDM_IS_NORM_OF = prove
 (`!(K:A ring) (K':C ring) (j:A->C) (s:C->C) (n:num) (c:A^2^2) (d:C^2^2).
        group_homomorphism
          (general_linear_group K':(C^2^2)group,general_linear_group K')
          (ring_matrix_map s) /\
        d IN group_carrier(general_linear_group K')
        ==> (is_norm_of (K,K') j s n c d <=>
             ?y. y IN group_carrier(general_linear_group K') /\
                 ring_matrix_map j c =
                 group_mul (general_linear_group K')
                   (group_inv (general_linear_group K') y)
                   (group_mul (general_linear_group K')
                      (sigma_norm_pow (general_linear_group K')
                         (ring_matrix_map s) n d) y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_norm_of; is_norm_conjugator] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n
      (d:C^2^2) IN group_carrier(general_linear_group K')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(y:C^2^2) IN group_carrier(general_linear_group K')` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  MATCH_ACCEPT_TAC EQ_SYM_EQ);;

(* ------------------------------------------------------------------------- *)
(* The carrier of a Haar measure on a subgroup with the subspace topology.   *)
(* (FLT/measurespace.ml)                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDM_HAAR_SUBGROUP_CARRIER = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (nu:A measure_space).
        topological_group G top /\ H SUBSET group_carrier G /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu
        ==> measure_carrier nu = H`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  REWRITE_TAC[left_invariant_measure; topological_group;
              TOPSPACE_SUBTOPOLOGY] THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(CONJUNCT1(CONJUNCT1(funpow 4 CONJUNCT2 th))) THEN
    SUBST1_TAC(SYM(CONJUNCT1(CONJUNCT1 th)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  ASM SET_TAC[]);;

let CBDM_HAAR_CENTRALIZER_CARRIER = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (c:A)
    (nu:A measure_space).
        haar_measure G top mu /\
        haar_measure (subgroup_generated G (group_centralizer G {c}))
                     (subtopology top (group_centralizer G {c})) nu
        ==> measure_carrier nu = group_centralizer G {c}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDM_HAAR_SUBGROUP_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top mu` THEN
    SIMP_TAC[haar_measure];
    REWRITE_TAC[group_centralizer] THEN SET_TAC[]]);;

let CBDM_HAAR_TWISTED_CENTRALIZER_CARRIER = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (s:A->A) (d:A)
    (nu:A measure_space).
        haar_measure G top mu /\
        haar_measure
         (subgroup_generated G
           {t | t IN group_carrier G /\
                group_mul G (group_mul G t d) (group_inv G (s t)) = d})
         (subtopology top
           {t | t IN group_carrier G /\
                group_mul G (group_mul G t d) (group_inv G (s t)) = d})
         nu
        ==> measure_carrier nu =
            {t | t IN group_carrier G /\
                 group_mul G (group_mul G t d) (group_inv G (s t)) = d}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDM_HAAR_SUBGROUP_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top mu` THEN
    SIMP_TAC[haar_measure];
    SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke functions. (FLT/localgl2.ml)                                        *)
(* ------------------------------------------------------------------------- *)

(* The unit of the Hecke algebra of (G,U) is the indicator function of U.    *)

let CBDM_HECKE_INDICATOR_ID = prove
 (`!(G:A group) (U:A->bool).
        U subgroup_of G
        ==> hecke_indicator G U complex_ring (group_id G) =
            (\x. if x IN U then Cx(&1) else Cx(&0)) /\
            hecke_indicator G U complex_ring (group_id G) IN
            hecke_functions G U complex_ring`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[hecke_indicator; COMPLEX_RING_CLAUSES] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RIGHT_COSET_ID (MATCH_MP SUBGROUP_OF_IMP_SUBSET th);
                  MATCH_MP GROUP_SETMUL_SUBGROUP th]);
    MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RIGHT_COSET_ID
                   (MATCH_MP SUBGROUP_OF_IMP_SUBSET th)]) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{U:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `U:A->bool`; `x:A`]
      LEFT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]]);;

(* A Hecke function for a compact open subgroup of a Hausdorff topological   *)
(* group is Borel measurable and bounded (the hypotheses of the uniqueness   *)
(* theorems for orbital integrals); from the statement                       *)
(* HECKE_FUNCTIONS_LOCALLY_CONSTANT_COMPACT_SUPPORT                          *)
(* (FLT/cbd_inert_place.ml).                                                 *)

let CBDM_HECKE_FUNCTION_BOREL_BOUNDED = prove
 (`!(G:A group) (top:A topology) (U:A->bool) (f:A->complex).
        topological_group G top /\ hausdorff_space top /\
        U subgroup_of G /\ open_in top U /\ compact_in top U /\
        f IN hecke_functions G U complex_ring
        ==> borel_measurable_map (top,euclidean) f /\
            (?C. !x. x IN group_carrier G ==> norm(f x) <= C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `U:A->bool`; `f:A->complex`]
    HECKE_FUNCTIONS_LOCALLY_CONSTANT_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`top:A topology`; `f:A->complex`; `c:A->bool`]
    LOCALLY_CONSTANT_COMPACT_SUPPORT_TEST_FN) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The fixed point sum at an odd valuation does not depend on the number of  *)
(* fixed vertices. (FLT/cbd_inert_hecke.ml)                                  *)

let CBDM_FIXED_POINT_SUM_ODD = prove
 (`!(r0:X ring) (k:int).
        ~((&2:int) divides k)
        ==> !N (P:int#int->X).
              gl2_fixed_point_sum r0 k N P = gl2_fixed_point_sum r0 k 0 P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[gl2_fixed_point_sum]);;

(* ------------------------------------------------------------------------- *)
(* Discrete valuation rings. (ANT/valuation_ring.ml; the splitting lemma:    *)
(* FLT/orbitalcover.ml after RING_MAT2_SPLIT_DIAGONALIZE)                    *)
(* ------------------------------------------------------------------------- *)

(* Of two nonzero elements of the field of fractions one divides the other   *)
(* over the ring.                                                            *)

let CBDM_DVR_QUOTIENT_CASES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) x y.
        DVR R /\ field_of_fractions (R,K) h /\
        x IN ring_carrier K /\ y IN ring_carrier K /\
        ~(x = ring_0 K) /\ ~(y = ring_0 K)
        ==> (?c. c IN ring_carrier R /\ y = ring_mul K x (h c)) \/
            (?c. c IN ring_carrier R /\ x = ring_mul K y (h c))`,
  let lemma1 = prove
   (`!(K:A ring) x y ix.
        x IN ring_carrier K /\ y IN ring_carrier K /\ ix IN ring_carrier K /\
        ring_mul K x ix = ring_1 K
        ==> y = ring_mul K x (ring_mul K y ix)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!(K:A ring) x y ix z iz.
        x IN ring_carrier K /\ y IN ring_carrier K /\ ix IN ring_carrier K /\
        z IN ring_carrier K /\ iz IN ring_carrier K /\
        ring_mul K x ix = ring_1 K /\ ring_mul K y ix = z /\
        ring_mul K z iz = ring_1 K
        ==> x = ring_mul K y iz`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_inv K (x:A) IN ring_carrier K /\
    ring_mul K x (ring_inv K x) = ring_1 K /\
    ~(ring_inv K x = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K y (ring_inv K x):A IN ring_carrier K /\
    ~(ring_mul K y (ring_inv K x):A = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv K (ring_mul K y (ring_inv K x):A) IN ring_carrier K /\
    ring_mul K (ring_mul K y (ring_inv K x))
               (ring_inv K (ring_mul K y (ring_inv K x))) = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] DVR_FRACTIONS_IMAGE) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[valuation_subring] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mul K y (ring_inv K x):A` o
    CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `c:B`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC lemma2 THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv K (x:A)`; `ring_mul K y (ring_inv K x):A`] THEN
    ASM_REWRITE_TAC[]]);;

(* A regular element of GL2 of the field of fractions whose discriminant is  *)
(* a square is conjugate to a diagonal matrix diag(a,b), a <> b, with        *)
(* b = a * (an element of the ring): the hyperbolic elements, with the       *)
(* eigenvalues in the order of their valuations.                             *)

let CBDM_GL2_SPLIT_FORM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (c:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ~(ring_of_num K 2 = ring_0 K) /\
        c IN group_carrier(general_linear_group K) /\
        ~(ring_sub K (ring_pow K (ring_matrix_trace K c) 2) (ring_mul K
          (ring_of_num K 4) (ring_matrix_det K c)) = ring_0 K) /\
        (?w. w IN ring_carrier K /\ ring_sub K (ring_pow K (ring_matrix_trace K
          c) 2) (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) = ring_mul
          K w w)
        ==> ?x a b u1 u2 k1 k2 c0.
              x IN group_carrier(general_linear_group K) /\
              ring_unit R u1 /\ a = ring_mul K (h u1) (group_zpow (unit_group
                K) (h p) k1) /\ ring_unit R u2 /\ b = ring_mul K (h u2)
                (group_zpow (unit_group K) (h p) k2) /\ c0 IN ring_carrier R /\
                b = ring_mul K a (h c0) /\ ~(a = b) /\
              ring_mat2 a (ring_0 K) (ring_0 K) b IN
                group_carrier(general_linear_group K) /\
              c = group_mul (general_linear_group K) x (group_mul
                (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0 K) b)
                (group_inv (general_linear_group K) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_matrix K (c:A^2^2) /\ ring_unit K (ring_matrix_det K c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group K)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `e1:A = (c:A^2^2)$1$1` THEN
  ABBREV_TAC `e2:A = (c:A^2^2)$1$2` THEN
  ABBREV_TAC `e3:A = (c:A^2^2)$2$1` THEN
  ABBREV_TAC `e4:A = (c:A^2^2)$2$2` THEN
  SUBGOAL_THEN `c:A^2^2 = ring_mat2 e1 e2 e3 e4` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1"; "e2"; "e3"; "e4"] THEN
    MATCH_ACCEPT_TAC RING_MAT2_EXPAND;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier K /\ e2 IN ring_carrier K /\
    e3 IN ring_carrier K /\ e4 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix K (ring_mat2 e1 e2 e3 e4:A^2^2)` THEN
    REWRITE_TAC[RING_MATRIX_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace K (ring_mat2 e1 e2 e3 e4:A^2^2) = ring_add K e1 e4 /\
    ring_matrix_det K (ring_mat2 e1 e2 e3 e4:A^2^2) =
    ring_sub K (ring_mul K e1 e4) (ring_mul K e2 e3)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(w:A = ring_0 K)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MUL_LZERO; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:A ring`; `ring_add K e1 e4:A`;
    `ring_sub K (ring_mul K e1 e4) (ring_mul K e2 e3):A`; `w:A`]
   RING_QUADRATIC_DISTINCT_ROOTS_OF_SQUARE_DISC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_POW_2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:A` (X_CHOOSE_THEN `l2:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(l1:A = ring_0 K) /\ ~(l2:A = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `l1:A`; `l2:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (cbdm_lhs_is `ring_mul K (l1:A) l2`)) THEN
    MP_TAC(ISPECL
     [`K:A ring`; `ring_sub K (ring_mul K e1 e4) (ring_mul K e2 e3):A`]
     FIELD_UNIT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_unit K (ring_sub K (ring_mul K e1 e4) (ring_mul K e2 e3):A)` THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `l1:A`; `l2:A`]
    CBDM_DVR_QUOTIENT_CASES) THEN
  ANTS_TAC THENL [cbdm_asm_tac; DISCH_TAC] THEN
  SUBGOAL_THEN
   `?a b c0. a IN ring_carrier K /\ b IN ring_carrier K /\ ~(a = b) /\
             ~(a = ring_0 K) /\ ~(b = ring_0 K) /\
             ring_add K a b = ring_add K e1 e4 /\
             ring_mul K a b =
             ring_sub K (ring_mul K e1 e4) (ring_mul K e2 e3) /\
             c0 IN ring_carrier R /\ ring_mul K a ((h:B->A) c0) = b`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN (X_CHOOSE_THEN `c0:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THENL
     [MAP_EVERY EXISTS_TAC [`l1:A`; `l2:A`; `c0:B`] THEN cbdm_asm_tac;
      MAP_EVERY EXISTS_TAC [`l2:A`; `l1:A`; `c0:B`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SMT_TAC[RING_ADD_SYM; RING_MUL_SYM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `a:A`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `k1:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `b:A`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `k2:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  SUBGOAL_THEN
   `ring_mat2 (a:A) (ring_0 K) (ring_0 K) b IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL; RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:A ring`; `e1:A`; `e2:A`; `e3:A`; `e4:A`; `a:A`; `b:A`]
   RING_MAT2_SPLIT_DIAGONALIZE) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "diag"))) THEN
  MAP_EVERY EXISTS_TAC
   [`x:A^2^2`; `a:A`; `b:A`; `u1:B`; `u2:B`; `k1:int`; `k2:int`; `c0:B`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC) THEN
  REMOVE_THEN "diag" SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]);;

(* ========================================================================= *)
(* The abstract setting: an unramified cyclic extension of complete discrete *)
(* valuation rings (unramified_cyclic_dvr_extension, cbd_inert_defs.ml).     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Facts of the setting.                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDM_UNRAMIFIED_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n
        ==> field K /\ field K' /\
            ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h' /\
            ring_homomorphism(K,K') j /\ ring_homomorphism(K',K') s /\
            p IN ring_carrier R /\ s'(j' p) = j' p /\
            (!y. y IN ring_carrier K' ==> ITER n s y = y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unramified_cyclic_dvr_extension] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
    THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(K',K') (s:C->C)` ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R':D ring,K':C ring),h') (s,s')` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IRREDUCIBLE_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`; `n:num`]
   LATTICE_INTEGRAL_AUT_ITER_I) THEN
  ASM_REWRITE_TAC[]);;

let CBDM_UNRAMIFIED_GROUP_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n
        ==> group_homomorphism
              (general_linear_group K':(C^2^2)group,general_linear_group K')
              (ring_matrix_map s) /\
            group_homomorphism
              (general_linear_group K:(A^2^2)group,general_linear_group K')
              (ring_matrix_map j) /\
            (!g:C^2^2. g IN group_carrier(general_linear_group K') ==>
              ring_matrix_map s g IN group_carrier(general_linear_group K')) /\
            (!g:A^2^2. g IN group_carrier(general_linear_group K) ==>
              ring_matrix_map j g IN group_carrier(general_linear_group K')) /\
            (!g:C^2^2. g IN group_carrier(general_linear_group K') ==> ITER n
              (ring_matrix_map s) g = g) /\
            (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
              R)):A^2^2->bool) subgroup_of general_linear_group K /\
            (IMAGE (ring_matrix_map h') (group_carrier(general_linear_group
              R')):C^2^2->bool) subgroup_of general_linear_group K'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CBDM_UNRAMIFIED_FACTS) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               RING_MATRIX_MAP_GL_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`K':C ring`; `K':C ring`; `s:C->C`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    X_GEN_TAC `g:C^2^2` THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]
      THEN
    STRIP_TAC THEN REWRITE_TAC[CBDO_ITER_RING_MATRIX_MAP] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN EXISTS_TAC `K':C ring` THEN
    ASM_SIMP_TAC[]]);;

(* The facts as assumptions: the ring facts, the group facts (labelled) and  *)
(* the clauses of the definition.                                            *)

let cbdm_setting_tac : tactic =
  FIRST_ASSUM(fun th ->
    let fth = MATCH_MP CBDM_UNRAMIFIED_FACTS th
    and gth = MATCH_MP CBDM_UNRAMIFIED_GROUP_FACTS th in
    STRIP_ASSUME_TAC fth THEN
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["homs"; "homj"; "cls"; "clj"; "iter"; "subu"; "subu1"]
          (CONJUNCTS gth)) THEN
    STRIP_ASSUME_TAC
     (GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension] th));;

(* The two constant terms and the discriminant, as terms.                    *)

let (cbdm_ct0:term) = cbdm_tm
 `\(R:B ring) (K:A ring) (h:B->A) (p:B) (psi0:A^2^2->complex).
     ((gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
       (group_carrier(general_linear_group R))) (h p) complex_ring psi0),T)`;;

let (cbdm_ct1:term) = cbdm_tm
 `\(R':D ring) (K':C ring) (h':D->C) (j':B->D) (p:B) (psi:C^2^2->complex).
     ((gl2_hecke_constant_term K' (IMAGE (ring_matrix_map h')
       (group_carrier(general_linear_group R'))) (h' (j' p)) complex_ring
       psi),T)`;;

let (cbdm_disc:term) = cbdm_tm `\(K:A ring) (c:A^2^2). ((ring_sub K (ring_pow K
  (ring_matrix_trace K c) 2) (ring_mul K (ring_of_num K 4) (ring_matrix_det K
  c))),T)`;;

let (cbdm_ch:term) = cbdm_tm `\(K:A ring) (x:A^2^2) (a:A) (b:A). ((group_mul
  (general_linear_group K) x (group_mul (general_linear_group K) (ring_mat2 a
  (ring_0 K) (ring_0 K) b) (group_inv (general_linear_group K) x))),T)`;;

let (cbdm_sq:term) = cbdm_tm
 `\(K:A ring) (c:A^2^2).
     ((?w:A. w IN ring_carrier K /\ ring_sub K (ring_pow K (ring_matrix_trace K
       c) 2) (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) = ring_mul K
       w w),T)`;;

let (cbdm_u0:term) = cbdm_tm `\(R:B ring) (h:B->A). ((IMAGE (ring_matrix_map h)
  (group_carrier(general_linear_group R)):A^2^2->bool),T)`;;

let (cbdm_u1:term) = cbdm_tm `\(R':D ring) (h':D->C). ((IMAGE (ring_matrix_map
  h') (group_carrier(general_linear_group R')):C^2^2->bool),T)`;;

let (cbdm_commc:term) = cbdm_tm `\(K:A ring) (c:A^2^2). ((!x y. x IN
  group_centralizer (general_linear_group K) {c} /\ y IN group_centralizer
  (general_linear_group K) {c} ==> group_mul (general_linear_group K) x y =
  group_mul (general_linear_group K) y x),T)`;;

let (cbdm_commd:term) = cbdm_tm `\(K':C ring) (s:C->C) (d:C^2^2). ((!x y. x IN
  {t | t IN group_carrier (general_linear_group K') /\ group_mul
  (general_linear_group K') (group_mul (general_linear_group K') t d)
  (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d} /\ y IN {t
  | t IN group_carrier (general_linear_group K') /\ group_mul
  (general_linear_group K') (group_mul (general_linear_group K') t d)
  (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d} ==>
  group_mul (general_linear_group K') x y = group_mul (general_linear_group K')
  y x),T)`;;

let (cbdm_normd:term) = cbdm_tm
 `\(K':C ring) (s:C->C) (n:num) (d:C^2^2). ((sigma_norm_pow
   (general_linear_group K') (ring_matrix_map s) n d),T)`;;

let (cbdm_nnc:term) = cbdm_tm
 `\(K:A ring) (K':C ring) (j:A->C) (s:C->C) (n:num) (c:A^2^2). (~(?d:C^2^2. d
   IN group_carrier(general_linear_group K') /\ is_norm_of (K,K') j s n c
   d),T)`;;

(* ------------------------------------------------------------------------- *)
(* Elliptic elements (the discriminant is not a square): the orbital         *)
(* integral of a Hecke function is the fixed point sum of its constant term  *)
(* divided by the covolume of the centralizer, on both sides.                *)
(* ------------------------------------------------------------------------- *)

(* The plain side. N is the number of fixed vertices when the valuation kc   *)
(* of the determinant is even; for odd kc it does not matter.                *)

let CBDM_ELLIPTIC_LOWER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (top0:(A^2^2)topology)
    (mu0:(A^2^2)measure_space) (nu1:(A^2^2)measure_space) (c:A^2^2)
    (u:B) (kc:int) (psi0:A^2^2->complex).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        adically_complete R (ideal_generated R {p}) /\
        haar_measure (general_linear_group K) top0 mu0 /\ open_in top0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
          compact_in top0 (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) /\ measure_value mu0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) = &1 /\
        c IN group_carrier(general_linear_group K) /\ ~(?a. a IN ring_carrier K
          /\ ring_sub K (ring_pow K (ring_matrix_trace K c) 2) (ring_mul K
          (ring_of_num K 4) (ring_matrix_det K c)) = ring_mul K a a) /\
          ring_unit R u /\ ring_matrix_det K c = ring_mul K (h u) (group_zpow
          (unit_group K) (h p) kc) /\
        (!x y. x IN group_centralizer (general_linear_group K) {c} /\ y IN
          group_centralizer (general_linear_group K) {c} ==> group_mul
          (general_linear_group K) x y = group_mul (general_linear_group K) y
          x) /\
        haar_measure (subgroup_generated (general_linear_group K)
          (group_centralizer (general_linear_group K) {c})) (subtopology top0
          (group_centralizer (general_linear_group K) {c})) nu1 /\
        psi0 IN hecke_functions (general_linear_group K) (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R)))
          complex_ring
        ==> FINITE {left_coset (general_linear_group K) t (group_setmul
          (general_linear_group K) (IMAGE (\m. (ring_matrix_scalar K
          (group_zpow (unit_group K) (h p) m):A^2^2)) (:int))
          (group_centralizer (general_linear_group K) {c} INTER IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R)))) | t | t
          IN group_centralizer (general_linear_group K) {c}} /\
            ?N. ((&2:int) divides kc ==> N = unit_orbital_count (R:B ring,K:A
              ring) h (c:A^2^2)) /\
                is_orbital_integral_on (general_linear_group K) top0 c mu0 nu1
                  psi0
                 (Cx(inv(&(CARD {left_coset (general_linear_group K) t
                   (group_setmul (general_linear_group K) (IMAGE (\m.
                   (ring_matrix_scalar K (group_zpow (unit_group K) (h p)
                   m):A^2^2)) (:int)) (group_centralizer (general_linear_group
                   K) {c} INTER IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group R)))) | t | t IN
                   group_centralizer (general_linear_group K) {c}}) *
                   measure_value nu1 (group_centralizer (general_linear_group
                   K) {c} INTER IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group R))))) *
                  gl2_fixed_point_sum complex_ring kc N
                    (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) (h p) complex_ring
                    psi0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`; `u:B`; `kc:int`]
   GL2_ELLIPTIC_FIXED_OR_SWAP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fx") (LABEL_TAC "sw")) THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `complex_ring`; `c:A^2^2`;
    `u:B`; `kc:int`; `psi0:A^2^2->complex`]
   GL2_FIXED_POINT_FORMULA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ffx") (LABEL_TAC "fsw")) THEN
  ASM_CASES_TAC `(&2:int) divides kc` THENL
   [REMOVE_THEN "fx" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    REMOVE_THEN "ffx" (fun th ->
      cbdm_use th THEN DISCH_THEN(LABEL_TAC "vs")) THEN
    cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `top0:(A^2^2)topology`;
      `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`; `c:A^2^2`;
      `u:B`; `kc:int`; `psi0:A^2^2->complex`]
     GL2_ORBITAL_INTEGRAL_VERTEX_SUM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REMOVE_THEN "vs" SUBST1_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `unit_orbital_count (R:B ring,K:A ring) h (c:A^2^2)` THEN
    CONJ_TAC THENL [REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    REMOVE_THEN "sw" (fun th ->
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    REMOVE_THEN "fsw" (fun th ->
      cbdm_use th THEN DISCH_THEN(LABEL_TAC "vs")) THEN
    cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `top0:(A^2^2)topology`;
      `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`; `c:A^2^2`;
      `u:B`; `kc:int`; `psi0:A^2^2->complex`]
     GL2_ORBITAL_INTEGRAL_VERTEX_SUM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REMOVE_THEN "vs" SUBST1_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `0` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC]]);;

(* The twisted side: the same for an element d of the upper group whose norm *)
(* is the image of c; for an even valuation k of det d the number of twisted *)
(* fixed vertices is the number of fixed vertices of c (the unit).           *)

let CBDM_ELLIPTIC_UPPER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
    (top1:(C^2^2)topology) (mu1:(C^2^2)measure_space)
    (nu2:(C^2^2)measure_space) (c:A^2^2) (d:C^2^2) (u':D) (k:int)
    (psi:C^2^2->complex).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n /\
        haar_measure (general_linear_group K') top1 mu1 /\ open_in top1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) /\
          compact_in top1 (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) /\ measure_value mu1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) = &1
          /\ continuous_map (top1,top1) (ring_matrix_map s) /\
        c IN group_carrier(general_linear_group K) /\ ~(?a. a IN ring_carrier K
          /\ ring_sub K (ring_pow K (ring_matrix_trace K c) 2) (ring_mul K
          (ring_of_num K 4) (ring_matrix_det K c)) = ring_mul K a a) /\
        d IN group_carrier(general_linear_group K') /\ ring_unit R' u' /\
          ring_matrix_det K' d = ring_mul K' (h' u') (group_zpow (unit_group
          K') (h' (j' p)) k) /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
          ring_matrix_map j c /\
        (!x y. x IN {t | t IN group_carrier (general_linear_group K') /\
          group_mul (general_linear_group K') (group_mul (general_linear_group
          K') t d) (group_inv (general_linear_group K') ((ring_matrix_map s)
          t)) = d} /\ y IN {t | t IN group_carrier (general_linear_group K') /\
          group_mul (general_linear_group K') (group_mul (general_linear_group
          K') t d) (group_inv (general_linear_group K') ((ring_matrix_map s)
          t)) = d} ==> group_mul (general_linear_group K') x y = group_mul
          (general_linear_group K') y x) /\
        haar_measure (subgroup_generated (general_linear_group K') ({t | t IN
          group_carrier (general_linear_group K') /\ group_mul
          (general_linear_group K') (group_mul (general_linear_group K') t d)
          (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d}))
          (subtopology top1 ({t | t IN group_carrier (general_linear_group K')
          /\ group_mul (general_linear_group K') (group_mul
          (general_linear_group K') t d) (group_inv (general_linear_group K')
          ((ring_matrix_map s) t)) = d})) nu2 /\
        psi IN hecke_functions (general_linear_group K') (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R')))
          complex_ring
        ==> FINITE {left_coset (general_linear_group K') t (group_setmul
          (general_linear_group K') (IMAGE (\m. (ring_matrix_scalar K'
          (group_zpow (unit_group K') (h' (j' p)) m):C^2^2)) (:int)) ({t | t IN
          group_carrier (general_linear_group K') /\ group_mul
          (general_linear_group K') (group_mul (general_linear_group K') t d)
          (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d}
          INTER IMAGE (ring_matrix_map h') (group_carrier(general_linear_group
          R')))) | t | t IN {t | t IN group_carrier (general_linear_group K')
          /\ group_mul (general_linear_group K') (group_mul
          (general_linear_group K') t d) (group_inv (general_linear_group K')
          ((ring_matrix_map s) t)) = d}} /\
            ?N. ((&2:int) divides k ==> N = unit_orbital_count (R:B ring,K:A
              ring) h (c:A^2^2)) /\
                is_twisted_orbital_integral_on (general_linear_group K') top1
                 (ring_matrix_map s) d mu1 nu2 psi
                 (Cx(inv(&(CARD {left_coset (general_linear_group K') t
                   (group_setmul (general_linear_group K') (IMAGE (\m.
                   (ring_matrix_scalar K' (group_zpow (unit_group K') (h' (j'
                   p)) m):C^2^2)) (:int)) ({t | t IN group_carrier
                   (general_linear_group K') /\ group_mul (general_linear_group
                   K') (group_mul (general_linear_group K') t d) (group_inv
                   (general_linear_group K') ((ring_matrix_map s) t)) = d}
                   INTER IMAGE (ring_matrix_map h')
                   (group_carrier(general_linear_group R')))) | t | t IN {t | t
                   IN group_carrier (general_linear_group K') /\ group_mul
                   (general_linear_group K') (group_mul (general_linear_group
                   K') t d) (group_inv (general_linear_group K')
                   ((ring_matrix_map s) t)) = d}}) * measure_value nu2 ({t | t
                   IN group_carrier (general_linear_group K') /\ group_mul
                   (general_linear_group K') (group_mul (general_linear_group
                   K') t d) (group_inv (general_linear_group K')
                   ((ring_matrix_map s) t)) = d} INTER IMAGE (ring_matrix_map
                   h') (group_carrier(general_linear_group R'))))) *
                  gl2_fixed_point_sum complex_ring k N (gl2_hecke_constant_term
                    K' (IMAGE (ring_matrix_map h')
                    (group_carrier(general_linear_group R'))) (h' (j' p))
                    complex_ring psi))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN cbdm_setting_tac THEN
  cbdm_use (ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`; `s':D->D`;
    `complex_ring`; `d:C^2^2`; `u':D`; `k:int`; `psi:C^2^2->complex`]
   GL2_TWISTED_FIXED_POINT_FORMULA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ffx") (LABEL_TAC "fsw")) THEN
  ASM_CASES_TAC `(&2:int) divides k` THENL
   [cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
       `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
       `d:C^2^2`; `u':D`; `k:int`]
     UNRAMIFIED_TWISTED_FIXED_COUNT) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cnt"))) THEN
    REMOVE_THEN "ffx" (fun th ->
      cbdm_use th THEN DISCH_THEN(LABEL_TAC "vs")) THEN
    cbdm_use (ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`;
      `s':D->D`; `top1:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
      `nu2:(C^2^2)measure_space`; `d:C^2^2`; `u':D`; `k:int`;
      `psi:C^2^2->complex`]
     GL2_TWISTED_ORBITAL_INTEGRAL_VERTEX_SUM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REMOVE_THEN "vs" SUBST1_TAC THEN REMOVE_THEN "cnt" SUBST1_TAC THEN
    DISCH_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `unit_orbital_count (R:B ring,K:A ring) h (c:A^2^2)` THEN
    CONJ_TAC THENL [REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
       `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
       `d:C^2^2`; `u':D`; `k:int`]
     UNRAMIFIED_TWISTED_SWAP) THEN
    DISCH_TAC THEN
    REMOVE_THEN "fsw" (fun th ->
      cbdm_use th THEN DISCH_THEN(LABEL_TAC "vs")) THEN
    cbdm_use (ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`;
      `s':D->D`; `top1:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
      `nu2:(C^2^2)measure_space`; `d:C^2^2`; `u':D`; `k:int`;
      `psi:C^2^2->complex`]
     GL2_TWISTED_ORBITAL_INTEGRAL_VERTEX_SUM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REMOVE_THEN "vs" SUBST1_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `0` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC]]);;

(* Clause 1 at an elliptic element with conjugator 1: a common value of      *)
(* the twisted orbital integral of psi at d and the orbital integral of      *)
(* psi0 at c, when the constant term of psi0 is that of psi with the         *)
(* exponents multiplied by n.                                                *)

let CBDM_ELLIPTIC_MATCH = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
    (top0:(A^2^2)topology) (mu0:(A^2^2)measure_space)
    (top1:(C^2^2)topology) (mu1:(C^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (nu2:(C^2^2)measure_space)
    (c:A^2^2) (d:C^2^2) (psi:C^2^2->complex) (psi0:A^2^2->complex).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n /\ 0 < n /\
        haar_measure (general_linear_group K) top0 mu0 /\ open_in top0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
          compact_in top0 (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) /\ measure_value mu0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) = &1 /\
        haar_measure (general_linear_group K') top1 mu1 /\ open_in top1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) /\
          compact_in top1 (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) /\ measure_value mu1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) = &1
          /\ continuous_map (top1,top1) (ring_matrix_map s) /\
        c IN group_carrier(general_linear_group K) /\ ~(?a. a IN ring_carrier K
          /\ ring_sub K (ring_pow K (ring_matrix_trace K c) 2) (ring_mul K
          (ring_of_num K 4) (ring_matrix_det K c)) = ring_mul K a a) /\
        d IN group_carrier(general_linear_group K') /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
          ring_matrix_map j c /\
        (!x y. x IN group_centralizer (general_linear_group K) {c} /\ y IN
          group_centralizer (general_linear_group K) {c} ==> group_mul
          (general_linear_group K) x y = group_mul (general_linear_group K) y
          x) /\
        (!x y. x IN {t | t IN group_carrier (general_linear_group K') /\
          group_mul (general_linear_group K') (group_mul (general_linear_group
          K') t d) (group_inv (general_linear_group K') ((ring_matrix_map s)
          t)) = d} /\ y IN {t | t IN group_carrier (general_linear_group K') /\
          group_mul (general_linear_group K') (group_mul (general_linear_group
          K') t d) (group_inv (general_linear_group K') ((ring_matrix_map s)
          t)) = d} ==> group_mul (general_linear_group K') x y = group_mul
          (general_linear_group K') y x) /\
        haar_measure (subgroup_generated (general_linear_group K)
          (group_centralizer (general_linear_group K) {c})) (subtopology top0
          (group_centralizer (general_linear_group K) {c})) nu1 /\
        haar_measure (subgroup_generated (general_linear_group K') ({t | t IN
          group_carrier (general_linear_group K') /\ group_mul
          (general_linear_group K') (group_mul (general_linear_group K') t d)
          (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d}))
          (subtopology top1 ({t | t IN group_carrier (general_linear_group K')
          /\ group_mul (general_linear_group K') (group_mul
          (general_linear_group K') t d) (group_inv (general_linear_group K')
          ((ring_matrix_map s) t)) = d})) nu2 /\
        twisted_coupled (general_linear_group K') (ring_matrix_map j) (group_id
          (general_linear_group K')) nu1 nu2 /\
        psi IN hecke_functions (general_linear_group K') (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R')))
          complex_ring /\ psi0 IN hecke_functions (general_linear_group K)
          (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R)))
          complex_ring /\
        (!a b. gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0 (&n
          * a,&n * b) = gl2_hecke_constant_term K' (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) (h' (j' p)) complex_ring
          psi (a,b)) /\
        (!a b. ~((&n:int) divides a /\ (&n:int) divides b) ==>
          gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0
          (a,b) = Cx(&0))
        ==> ?z. is_twisted_orbital_integral_on (general_linear_group K') top1
                  (ring_matrix_map s) d mu1 nu2 psi z /\
                is_orbital_integral_on (general_linear_group K) top0 c mu0 nu1
                  psi0 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN cbdm_setting_tac THEN
  cbdm_use (ISPECL [`K:A ring`; cbdm_disc] CBDM_NOT_SQUARE_IMP_NONZERO) THEN
  DISCH_TAC THEN
  cbdm_use (ISPECL
   [`general_linear_group K:(A^2^2)group`; `top0:(A^2^2)topology`;
    `mu0:(A^2^2)measure_space`; `c:A^2^2`; `nu1:(A^2^2)measure_space`]
   CBDM_HAAR_CENTRALIZER_CARRIER) THEN
  DISCH_TAC THEN
  cbdm_use (ISPECL
   [`general_linear_group K':(C^2^2)group`; `top1:(C^2^2)topology`;
    `mu1:(C^2^2)measure_space`; `ring_matrix_map (s:C->C):C^2^2->C^2^2`;
    `d:C^2^2`; `nu2:(C^2^2)measure_space`]
   CBDM_HAAR_TWISTED_CENTRALIZER_CARRIER) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_DET_VALUATION)) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vd:A^2^2->int`
   (MP_TAC o SPECL [`c:A^2^2`; `(vd:A^2^2->int) c`] o CONJUNCT2)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `kc:int = (vd:A^2^2->int) c` THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_DET_VALUATION)) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vd':C^2^2->int`
   (MP_TAC o SPECL [`d:C^2^2`; `(vd':C^2^2->int) d`] o CONJUNCT2)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':D` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `k:int = (vd':C^2^2->int) d` THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
     `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
     `d:C^2^2`; `u:B`; `kc:int`; `u':D`; `k:int`]
   UNRAMIFIED_NORM_DET_VALUATION) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `top0:(A^2^2)topology`;
    `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `u:B`; `&n * k:int`; `psi0:A^2^2->complex`]
   CBDM_ELLIPTIC_LOWER) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `N0:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "n0") (LABEL_TAC "oi")))) THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
     `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
     `top1:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
    `nu2:(C^2^2)measure_space`; `c:A^2^2`; `d:C^2^2`; `u':D`; `k:int`;
    `psi:C^2^2->complex`]
   CBDM_ELLIPTIC_UPPER) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `N1:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "toi")))) THEN
  cbdm_use (ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
    `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
    `c:A^2^2`; `d:C^2^2`]
   UNRAMIFIED_TWISTED_CENTRALIZER) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "idx" o CONJUNCT2) THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
     `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
     `d:C^2^2`; `nu1:(A^2^2)measure_space`;
    `nu2:(C^2^2)measure_space`; `c:A^2^2`]
   UNRAMIFIED_TWISTED_COUPLED_MEASURE) THEN
  DISCH_THEN(LABEL_TAC "mv" o CONJUNCT2) THEN
  cbdm_use (REWRITE_RULE[COMPLEX_RING_CLAUSES] (ISPECL
   [`complex_ring`; `n:num`; `k:int`; `N0:num`; cbdm_ct1; cbdm_ct0]
   GL2_FIXED_POINT_SUM_DILATE)) THEN
  DISCH_THEN(LABEL_TAC "dil") THEN
  ASM_CASES_TAC `(&2:int) divides k` THENL
   [SUBGOAL_THEN `(&2:int) divides &n * k` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_LMUL THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "n0" (fun th ->
      FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP th)) THEN
    REMOVE_THEN "n1" (fun th ->
      FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP th));
    FIRST_ASSUM(LABEL_TAC "odd" o
      MATCH_MP (ISPEC `complex_ring` CBDM_FIXED_POINT_SUM_ODD))] THEN
  REMOVE_THEN "oi" MP_TAC THEN REMOVE_THEN "dil" SUBST1_TAC THEN
  REMOVE_THEN "toi" MP_TAC THEN
  REMOVE_THEN "idx" SUBST1_TAC THEN REMOVE_THEN "mv" SUBST1_TAC THEN
  TRY(USE_THEN "odd" (fun th -> ONCE_REWRITE_TAC[th])) THEN
  cbdm_common_value_tac);;

(* ------------------------------------------------------------------------- *)
(* Hyperbolic elements x diag(a,b) x^-1: both orbital integrals are (an      *)
(* index) * (a coefficient of the constant term) / (a volume), by the        *)
(* statements of cbd_inert_hyperbolic.ml; the volumes agree by the coupling  *)
(* of the measures.                                                          *)
(* ------------------------------------------------------------------------- *)

let CBDM_HYPERBOLIC_MATCH = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
    (top0:(A^2^2)topology) (mu0:(A^2^2)measure_space)
    (top1:(C^2^2)topology) (mu1:(C^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (nu2:(C^2^2)measure_space)
    (x:A^2^2) (a:A) (b:A) (u1:B) (u2:B) (k1:int) (k2:int) (c0:B)
    (d:C^2^2) (psi:C^2^2->complex) (psi0:A^2^2->complex).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n /\
        haar_measure (general_linear_group K) top0 mu0 /\ open_in top0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
          compact_in top0 (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) /\ measure_value mu0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) = &1 /\
        haar_measure (general_linear_group K') top1 mu1 /\ open_in top1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) /\
          compact_in top1 (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) /\ measure_value mu1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) = &1
          /\ continuous_map (top1,top1) (ring_matrix_map s) /\
        x IN group_carrier(general_linear_group K) /\
        ring_unit R u1 /\ a = ring_mul K (h u1) (group_zpow (unit_group K) (h
          p) k1) /\ ring_unit R u2 /\ b = ring_mul K (h u2) (group_zpow
          (unit_group K) (h p) k2) /\ c0 IN ring_carrier R /\ b = ring_mul K a
          (h c0) /\ ~(a = b) /\
        (group_mul (general_linear_group K) x (group_mul (general_linear_group
          K) (ring_mat2 a (ring_0 K) (ring_0 K) b) (group_inv
          (general_linear_group K) x))) IN group_carrier(general_linear_group
          K) /\
        ~(ring_sub K (ring_pow K (ring_matrix_trace K (group_mul
          (general_linear_group K) x (group_mul (general_linear_group K)
          (ring_mat2 a (ring_0 K) (ring_0 K) b) (group_inv
          (general_linear_group K) x)))) 2) (ring_mul K (ring_of_num K 4)
          (ring_matrix_det K (group_mul (general_linear_group K) x (group_mul
          (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0 K) b)
          (group_inv (general_linear_group K) x))))) = ring_0 K) /\
        d IN group_carrier(general_linear_group K') /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
          ring_matrix_map j (group_mul (general_linear_group K) x (group_mul
          (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0 K) b)
          (group_inv (general_linear_group K) x))) /\
        haar_measure (subgroup_generated (general_linear_group K)
          (group_centralizer (general_linear_group K) {(group_mul
          (general_linear_group K) x (group_mul (general_linear_group K)
          (ring_mat2 a (ring_0 K) (ring_0 K) b) (group_inv
          (general_linear_group K) x)))})) (subtopology top0 (group_centralizer
          (general_linear_group K) {(group_mul (general_linear_group K) x
          (group_mul (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0
          K) b) (group_inv (general_linear_group K) x)))})) nu1 /\
        haar_measure (subgroup_generated (general_linear_group K') ({t | t IN
          group_carrier (general_linear_group K') /\ group_mul
          (general_linear_group K') (group_mul (general_linear_group K') t d)
          (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d}))
          (subtopology top1 ({t | t IN group_carrier (general_linear_group K')
          /\ group_mul (general_linear_group K') (group_mul
          (general_linear_group K') t d) (group_inv (general_linear_group K')
          ((ring_matrix_map s) t)) = d})) nu2 /\
        twisted_coupled (general_linear_group K') (ring_matrix_map j) (group_id
          (general_linear_group K')) nu1 nu2 /\
        psi IN hecke_functions (general_linear_group K') (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R')))
          complex_ring /\ psi0 IN hecke_functions (general_linear_group K)
          (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R)))
          complex_ring /\
        (!a b. gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0 (&n
          * a,&n * b) = gl2_hecke_constant_term K' (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) (h' (j' p)) complex_ring
          psi (a,b))
        ==> ?z. is_twisted_orbital_integral_on (general_linear_group K') top1
                  (ring_matrix_map s) d mu1 nu2 psi z /\
                is_orbital_integral_on (general_linear_group K) top0
                  (group_mul (general_linear_group K) x (group_mul
                    (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0 K)
                    b) (group_inv (general_linear_group K) x))) mu0 nu1 psi0
                    z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN cbdm_setting_tac THEN
  cbdm_use (ISPECL
   [`general_linear_group K:(A^2^2)group`; `top0:(A^2^2)topology`;
    `mu0:(A^2^2)measure_space`; cbdm_ch; `nu1:(A^2^2)measure_space`]
   CBDM_HAAR_CENTRALIZER_CARRIER) THEN
  DISCH_TAC THEN
  cbdm_use (ISPECL
   [`general_linear_group K':(C^2^2)group`; `top1:(C^2^2)topology`;
    `mu1:(C^2^2)measure_space`; `ring_matrix_map (s:C->C):C^2^2->C^2^2`;
    `d:C^2^2`; `nu2:(C^2^2)measure_space`]
   CBDM_HAAR_TWISTED_CENTRALIZER_CARRIER) THEN
  DISCH_TAC THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
     `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
     `top1:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
    `nu2:(C^2^2)measure_space`; `x:A^2^2`; `a:A`; `b:A`; `u1:B`; `u2:B`;
    `k1:int`; `k2:int`; `c0:B`; `d:C^2^2`; `psi:C^2^2->complex`]
   UNRAMIFIED_TWISTED_ORBITAL_INTEGRAL_DIAGONAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:int` (X_CHOOSE_THEN `m2:int`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "toi"))))) THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `top0:(A^2^2)topology`;
    `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`; `x:A^2^2`;
    `a:A`; `b:A`; `u1:B`; `u2:B`; `&n * m1:int`; `&n * m2:int`; `c0:B`;
    `psi0:A^2^2->complex`]
   GL2_ORBITAL_INTEGRAL_DIAGONAL) THEN
  DISCH_THEN(LABEL_TAC "oi") THEN
  cbdm_use (ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
     `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; cbdm_ch;
     `d:C^2^2`; `nu1:(A^2^2)measure_space`;
    `nu2:(C^2^2)measure_space`; `x:A^2^2`]
   UNRAMIFIED_TWISTED_COUPLED_MEASURE) THEN
  DISCH_THEN(LABEL_TAC "mv" o CONJUNCT1) THEN
  REMOVE_THEN "oi" MP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SPECL [`m1:int`; `m2:int`] o
    check cbdm_is_ctrel) THEN
  REMOVE_THEN "toi" MP_TAC THEN REMOVE_THEN "mv" SUBST1_TAC THEN
  cbdm_common_value_tac);;

(* ------------------------------------------------------------------------- *)
(* Clause 1 of the matching predicate with conjugator 1, for all regular     *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CBDM_UNRAMIFIED_COMMON_VALUE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
    (top0:(A^2^2)topology) (mu0:(A^2^2)measure_space)
    (top1:(C^2^2)topology) (mu1:(C^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (nu2:(C^2^2)measure_space)
    (c:A^2^2) (d:C^2^2) (psi:C^2^2->complex) (psi0:A^2^2->complex).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n /\ 0 < n /\
        ~(ring_of_num K 2 = ring_0 K) /\
        haar_measure (general_linear_group K) top0 mu0 /\ open_in top0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
          compact_in top0 (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) /\ measure_value mu0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) = &1 /\
        haar_measure (general_linear_group K') top1 mu1 /\ open_in top1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) /\
          compact_in top1 (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) /\ measure_value mu1 (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) = &1
          /\ continuous_map (top1,top1) (ring_matrix_map s) /\
        c IN group_carrier(general_linear_group K) /\
        ~(ring_sub K (ring_pow K (ring_matrix_trace K c) 2) (ring_mul K
          (ring_of_num K 4) (ring_matrix_det K c)) = ring_0 K) /\
        d IN group_carrier(general_linear_group K') /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
          ring_matrix_map j c /\
        (!x y. x IN group_centralizer (general_linear_group K) {c} /\ y IN
          group_centralizer (general_linear_group K) {c} ==> group_mul
          (general_linear_group K) x y = group_mul (general_linear_group K) y
          x) /\
        (!x y. x IN {t | t IN group_carrier (general_linear_group K') /\
          group_mul (general_linear_group K') (group_mul (general_linear_group
          K') t d) (group_inv (general_linear_group K') ((ring_matrix_map s)
          t)) = d} /\ y IN {t | t IN group_carrier (general_linear_group K') /\
          group_mul (general_linear_group K') (group_mul (general_linear_group
          K') t d) (group_inv (general_linear_group K') ((ring_matrix_map s)
          t)) = d} ==> group_mul (general_linear_group K') x y = group_mul
          (general_linear_group K') y x) /\
        haar_measure (subgroup_generated (general_linear_group K)
          (group_centralizer (general_linear_group K) {c})) (subtopology top0
          (group_centralizer (general_linear_group K) {c})) nu1 /\
        haar_measure (subgroup_generated (general_linear_group K') ({t | t IN
          group_carrier (general_linear_group K') /\ group_mul
          (general_linear_group K') (group_mul (general_linear_group K') t d)
          (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d}))
          (subtopology top1 ({t | t IN group_carrier (general_linear_group K')
          /\ group_mul (general_linear_group K') (group_mul
          (general_linear_group K') t d) (group_inv (general_linear_group K')
          ((ring_matrix_map s) t)) = d})) nu2 /\
        twisted_coupled (general_linear_group K') (ring_matrix_map j) (group_id
          (general_linear_group K')) nu1 nu2 /\
        psi IN hecke_functions (general_linear_group K') (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R')))
          complex_ring /\ psi0 IN hecke_functions (general_linear_group K)
          (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R)))
          complex_ring /\
        (!a b. gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0 (&n
          * a,&n * b) = gl2_hecke_constant_term K' (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) (h' (j' p)) complex_ring
          psi (a,b)) /\
        (!a b. ~((&n:int) divides a /\ (&n:int) divides b) ==>
          gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0
          (a,b) = Cx(&0))
        ==> ?z. is_twisted_orbital_integral_on (general_linear_group K') top1
                  (ring_matrix_map s) d mu1 nu2 psi z /\
                is_orbital_integral_on (general_linear_group K) top0 c mu0 nu1
                  psi0 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC cbdm_sq THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
    cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`]
     CBDM_GL2_SPLIT_FORM) THEN
    DISCH_THEN(itlist X_CHOOSE_THEN
     [`x:A^2^2`; `a:A`; `b:A`; `u1:B`; `u2:B`; `k1:int`; `k2:int`; `c0:B`]
     STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (cbdm_lhs_is `c:A^2^2`)) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
       `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
       `top0:(A^2^2)topology`; `mu0:(A^2^2)measure_space`;
      `top1:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `nu2:(C^2^2)measure_space`;
      `x:A^2^2`; `a:A`; `b:A`; `u1:B`; `u2:B`; `k1:int`; `k2:int`; `c0:B`;
      `d:C^2^2`; `psi:C^2^2->complex`; `psi0:A^2^2->complex`]
     CBDM_HYPERBOLIC_MATCH) THEN
    ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
       `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
       `top0:(A^2^2)topology`; `mu0:(A^2^2)measure_space`;
      `top1:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `nu2:(C^2^2)measure_space`;
      `c:A^2^2`; `d:C^2^2`; `psi:C^2^2->complex`; `psi0:A^2^2->complex`]
     CBDM_ELLIPTIC_MATCH) THEN
    ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Clause 2: the orbital integral of psi0 at a regular element that is not a *)
(* norm is 0, when the constant term of psi0 vanishes off (nZ)^2 and         *)
(* elliptic elements with n | val(det) are norms.                            *)
(* ------------------------------------------------------------------------- *)

let CBDM_UNRAMIFIED_VANISH = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
    (top0:(A^2^2)topology) (mu0:(A^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (c:A^2^2) (psi0:A^2^2->complex).
        (!(c:A^2^2) u kc. c IN group_carrier(general_linear_group K) /\ ~(?a. a
          IN ring_carrier K /\ ring_sub K (ring_pow K (ring_matrix_trace K c)
          2) (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) = ring_mul K
          a a) /\ ring_unit R u /\ ring_matrix_det K c = ring_mul K (h u)
          (group_zpow (unit_group K) (h p) kc) /\ (&n:int) divides kc ==>
          ?d:C^2^2. d IN group_carrier(general_linear_group K') /\ is_norm_of
          (K,K') j s n c d) /\
        ~(?d:C^2^2. d IN group_carrier(general_linear_group K') /\ is_norm_of
          (K,K') j s n c d) /\
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n /\
        ~(ring_of_num K 2 = ring_0 K) /\
        haar_measure (general_linear_group K) top0 mu0 /\ open_in top0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
          compact_in top0 (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) /\ measure_value mu0 (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) = &1 /\
        c IN group_carrier(general_linear_group K) /\
        ~(ring_sub K (ring_pow K (ring_matrix_trace K c) 2) (ring_mul K
          (ring_of_num K 4) (ring_matrix_det K c)) = ring_0 K) /\
        (!x y. x IN group_centralizer (general_linear_group K) {c} /\ y IN
          group_centralizer (general_linear_group K) {c} ==> group_mul
          (general_linear_group K) x y = group_mul (general_linear_group K) y
          x) /\
        haar_measure (subgroup_generated (general_linear_group K)
          (group_centralizer (general_linear_group K) {c})) (subtopology top0
          (group_centralizer (general_linear_group K) {c})) nu1 /\
        psi0 IN hecke_functions (general_linear_group K) (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R)))
          complex_ring /\
        (!a b. ~((&n:int) divides a /\ (&n:int) divides b) ==>
          gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0
          (a,b) = Cx(&0))
        ==> is_orbital_integral_on (general_linear_group K) top0 c mu0 nu1 psi0
          (Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "en")
   (CONJUNCTS_THEN2 (LABEL_TAC "nn") STRIP_ASSUME_TAC)) THEN
  cbdm_setting_tac THEN
  ASM_CASES_TAC cbdm_sq THENL
   [cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`]
     CBDM_GL2_SPLIT_FORM) THEN
    DISCH_THEN(itlist X_CHOOSE_THEN
     [`x:A^2^2`; `a:A`; `b:A`; `u1:B`; `u2:B`; `k1:int`; `k2:int`; `c0:B`]
     STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (cbdm_lhs_is `c:A^2^2`)) THEN
    SUBGOAL_THEN `~((&n:int) divides k1 /\ (&n:int) divides k2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `m1:int` SUBST_ALL_TAC)
       (X_CHOOSE_THEN `m2:int` SUBST_ALL_TAC)) THEN
      cbdm_use (ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
         `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `a:A`;
         `b:A`; `u1:B`; `u2:B`; `m1:int`; `m2:int`]
       UNRAMIFIED_DIAGONAL_NORM) THEN
      DISCH_THEN(X_CHOOSE_THEN `a':C` (X_CHOOSE_THEN `b':C`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `ring_mat2 (a':C) (ring_0 K') (ring_0 K') b' IN
        group_carrier(general_linear_group K')`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
        cbdm_asm_simp_tac []
         [RING_UNIT_IN_CARRIER; RING_0; RING_MUL_LZERO; RING_SUB_RZERO;
          RING_MUL; RING_UNIT_MUL];
        ALL_TAC] THEN
      REMOVE_THEN "nn" MP_TAC THEN REWRITE_TAC[] THEN
      EXISTS_TAC `ring_mat2 (a':C) (ring_0 K') (ring_0 K') b':C^2^2` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`K:A ring`; `K':C ring`; `j:A->C`; `s:C->C`; `n:num`; cbdm_ch;
        `ring_mat2 (a':C) (ring_0 K') (ring_0 K') b':C^2^2`]
       CBDM_IS_NORM_OF) THEN
      ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN SUBST1_TAC] THEN
      EXISTS_TAC
       `group_inv (general_linear_group K')
          (ring_matrix_map (j:A->C) (x:A^2^2)):C^2^2` THEN
      USE_THEN "homj" (fun th ->
        cbdm_asm_simp_tac ["clj"]
         [MATCH_MP GROUP_HOMOMORPHISM_MUL th;
          MATCH_MP GROUP_HOMOMORPHISM_INV th;
          GROUP_MUL; GROUP_INV; GROUP_INV_INV]);
      ALL_TAC] THEN
    cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `top0:(A^2^2)topology`;
      `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`; `x:A^2^2`;
      `a:A`; `b:A`; `u1:B`; `u2:B`; `k1:int`; `k2:int`; `c0:B`;
      `psi0:A^2^2->complex`]
     GL2_ORBITAL_INTEGRAL_DIAGONAL) THEN
    SUBGOAL_THEN
     (mk_eq(mk_comb(cbdm_ct0,`(k1:int,k2:int)`),`Cx(&0)`))
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[COMPLEX_MUL_RZERO]];
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
     (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_DET_VALUATION)) THEN
    ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `vd:A^2^2->int`
     (MP_TAC o SPECL [`c:A^2^2`; `(vd:A^2^2->int) c`] o CONJUNCT2)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `kc:int = (vd:A^2^2->int) c` THEN
    SUBGOAL_THEN `~((&n:int) divides kc)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      REMOVE_THEN "en" (MP_TAC o SPECL [`c:A^2^2`; `u:B`; `kc:int`]) THEN
      ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
      USE_THEN "nn" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    cbdm_use (ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `top0:(A^2^2)topology`;
      `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`; `c:A^2^2`;
      `u:B`; `kc:int`; `psi0:A^2^2->complex`]
     CBDM_ELLIPTIC_LOWER) THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o CONJUNCT2) o CONJUNCT2) THEN
    cbdm_use (REWRITE_RULE[COMPLEX_RING_CLAUSES] (ISPECL
     [`complex_ring`; `n:num`; `kc:int`; `N:num`; cbdm_ct0]
     GL2_FIXED_POINT_SUM_VANISH)) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental lemma in the abstract setting: psi and psi0 are matching  *)
(* (are_matching_on, archadelic.ml) when both are Hecke functions and the    *)
(* constant term of psi0 is that of psi with the exponents multiplied by n.  *)
(* Reduction to conjugator 1 (TWISTED_CENTRALIZER_COUPLED_CONJUGATE_HAAR and *)
(* the norm of a twisted conjugate), the common value at d1 = y^-1 d s(y),   *)
(* uniqueness on both sides (clause 1); the vanishing and uniqueness (clause *)
(* 2). The hypothesis on elliptic norms is the one fact that the tree proves *)
(* at a place of a number field only (basechangeinert.ml).                   *)
(* ------------------------------------------------------------------------- *)

let CBDM_UNRAMIFIED_ARE_MATCHING_ON = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
    (topk:A topology) (topl:C topology)
    (mu0:(A^2^2)measure_space) (mu1:(C^2^2)measure_space)
    (psi:C^2^2->complex) (psi0:A^2^2->complex).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p
          n /\ 0 < n /\
        ~(ring_of_num K 2 = ring_0 K) /\
        haar_measure (general_linear_group K) (general_linear_topology K topk)
          mu0 /\
        second_countable (general_linear_topology K topk:(A^2^2)topology) /\
        open_in (general_linear_topology K topk:(A^2^2)topology) (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
        compact_in (general_linear_topology K topk:(A^2^2)topology) (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
        measure_value mu0 (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) = &1 /\
        haar_measure (general_linear_group K') (general_linear_topology K'
          topl) mu1 /\
        second_countable (general_linear_topology K' topl:(C^2^2)topology) /\
        open_in (general_linear_topology K' topl:(C^2^2)topology) (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) /\
        compact_in (general_linear_topology K' topl:(C^2^2)topology) (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R'))) /\
        measure_value mu1 (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) = &1 /\
        continuous_map
          (general_linear_topology K' topl:(C^2^2)topology,
           general_linear_topology K' topl:(C^2^2)topology)
          (ring_matrix_map s) /\
        psi IN hecke_functions (general_linear_group K') (IMAGE
          (ring_matrix_map h') (group_carrier(general_linear_group R')))
          complex_ring /\ psi0 IN hecke_functions (general_linear_group K)
          (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R)))
          complex_ring /\
        (!a b. gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0 (&n
          * a,&n * b) = gl2_hecke_constant_term K' (IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))) (h' (j' p)) complex_ring
          psi (a,b)) /\
        (!a b. ~((&n:int) divides a /\ (&n:int) divides b) ==>
          gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (h p) complex_ring psi0
          (a,b) = Cx(&0)) /\
        (!(c:A^2^2) u kc. c IN group_carrier(general_linear_group K) /\ ~(?a. a
          IN ring_carrier K /\ ring_sub K (ring_pow K (ring_matrix_trace K c)
          2) (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) = ring_mul K
          a a) /\ ring_unit R u /\ ring_matrix_det K c = ring_mul K (h u)
          (group_zpow (unit_group K) (h p) kc) /\ (&n:int) divides kc ==>
          ?d:C^2^2. d IN group_carrier(general_linear_group K') /\ is_norm_of
          (K,K') j s n c d)
        ==> are_matching_on K topk K' topl j s n mu1 mu0 psi psi0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[are_matching_on; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `tk:(A^2^2)topology = general_linear_topology K topk` THEN
  ABBREV_TAC `tl:(C^2^2)topology = general_linear_topology K' topl` THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "en" (last(CONJUNCTS th))) THEN
  cbdm_setting_tac THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group K:(A^2^2)group) tk /\
    locally_compact_space tk /\ hausdorff_space tk /\
    topological_group (general_linear_group K':(C^2^2)group) tl /\
    locally_compact_space tl /\ hausdorff_space tl /\
    measure_carrier (mu1:(C^2^2)measure_space) =
    group_carrier(general_linear_group K') /\
    (!a. a IN group_carrier(general_linear_group K')
         ==> pushforward_measure (group_mul (general_linear_group K') a)
               (group_carrier(general_linear_group K')) mu1 = mu1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (general_linear_group K:(A^2^2)group) tk mu0` THEN
    UNDISCH_TAC
     `haar_measure (general_linear_group K':(C^2^2)group) tl mu1` THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  cbdm_use (ISPECL
   [`general_linear_group K':(C^2^2)group`; `tl:(C^2^2)topology`; cbdm_u1;
    `psi:C^2^2->complex`]
   CBDM_HECKE_FUNCTION_BOREL_BOUNDED) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  cbdm_use (ISPECL
   [`general_linear_group K:(A^2^2)group`; `tk:(A^2^2)topology`; cbdm_u0;
    `psi0:A^2^2->complex`]
   CBDM_HECKE_FUNCTION_BOREL_BOUNDED) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d:C^2^2`; `c:A^2^2`; `y:C^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(C^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o
      check (cbdm_lhs_is `ring_matrix_map (j:A->C) (c:A^2^2)`)) THEN
    SUBGOAL_THEN `(group_mul (general_linear_group K') (group_mul
      (general_linear_group K') (group_inv (general_linear_group K') y) d)
      (ring_matrix_map s y):C^2^2) IN group_carrier(general_linear_group K')`
      ASSUME_TAC THENL
     [cbdm_mem_tac; ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n
        (group_mul (general_linear_group K') (group_mul (general_linear_group
          K') (group_inv (general_linear_group K') y) d) (ring_matrix_map s y))
          =
      ring_matrix_map (j:A->C) (c:A^2^2)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group K':(C^2^2)group`;
        `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `n:num`; `y:C^2^2`;
        `d:C^2^2`]
       CBDM_SIGMA_NORM_POW_SIGMA_CONJ_ITER) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "iter" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[CBDM_ETA_GROUP_MUL] (ISPECL
     [`general_linear_group K':(C^2^2)group`; `tl:(C^2^2)topology`;
      `ring_matrix_map (s:C->C):C^2^2->C^2^2`;
      `ring_matrix_map (j:A->C):A^2^2->C^2^2`;
      `mu1:(C^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `nu2:(C^2^2)measure_space`; `d:C^2^2`; `y:C^2^2`]
     (INST_TYPE [`:2`,`:N`] TWISTED_CENTRALIZER_COUPLED_CONJUGATE_HAAR))) THEN
    ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `nu3:(C^2^2)measure_space`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "back")))) THEN
    ABBREV_TAC `d1:C^2^2 = group_mul (general_linear_group K') (group_mul
      (general_linear_group K') (group_inv (general_linear_group K') y) d)
      (ring_matrix_map s y)` THEN
    SUBGOAL_THEN (mk_neg(mk_eq(cbdm_disc,`ring_0 (K:A ring)`)))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`K:A ring`; cbdm_disc] FIELD_UNIT) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC (mk_comb(`ring_unit (K:A ring)`,cbdm_disc)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN cbdm_commc ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
      EXISTS_TAC `c:A^2^2` THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (vsubst [`d1:C^2^2`,`d:C^2^2`] cbdm_commd)
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`K':C ring`; `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `n:num`;
        `d1:C^2^2`]
       TWISTED_CENTRALIZER_GL2_ABELIAN) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(SUBST1_TAC o
        check (cbdm_lhs_is (vsubst [`d1:C^2^2`,`d:C^2^2`] cbdm_normd))) THEN
      MATCH_MP_TAC CBDM_REGULAR_SEMISIMPLE_MAP THEN
      EXISTS_TAC `K:A ring` THEN REWRITE_TAC[gl2_regular_semisimple] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
       `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
       `tk:(A^2^2)topology`; `mu0:(A^2^2)measure_space`;
      `tl:(C^2^2)topology`; `mu1:(C^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `nu3:(C^2^2)measure_space`;
      `c:A^2^2`; `d1:C^2^2`; `psi:C^2^2->complex`; `psi0:A^2^2->complex`]
     CBDM_UNRAMIFIED_COMMON_VALUE) THEN
    ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "back"
     (MP_TAC o SPECL [`psi:C^2^2->complex`; `z:complex`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN cbdm_commd ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`K':C ring`; `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `n:num`;
        `d:C^2^2`]
       TWISTED_CENTRALIZER_GL2_ABELIAN) THEN
      REWRITE_TAC[gl2_regular_semisimple] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group K':(C^2^2)group`; `tl:(C^2^2)topology`;
      `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `d:C^2^2`;
      `mu1:(C^2^2)measure_space`; `nu2:(C^2^2)measure_space`;
      `psi:C^2^2->complex`; `v':complex`; `z:complex`]
     CBDM_TWISTED_ORBITAL_INTEGRAL_UNIQUE) THEN
    ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group K:(A^2^2)group`; `tk:(A^2^2)topology`;
      `c:A^2^2`; `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `psi0:A^2^2->complex`; `v:complex`; `z:complex`]
     IS_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
    ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN SUBST1_TAC] THEN REFL_TAC;
    MAP_EVERY X_GEN_TAC
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`] THEN
    REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_neg(mk_eq(cbdm_disc,`ring_0 (K:A ring)`)))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`K:A ring`; cbdm_disc] FIELD_UNIT) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC (mk_comb(`ring_unit (K:A ring)`,cbdm_disc)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN cbdm_commc ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
      EXISTS_TAC `c:A^2^2` THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN cbdm_nnc ASSUME_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `d:C^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      MP_TAC(ISPECL
       [`K:A ring`; `K':C ring`; `j:A->C`; `s:C->C`; `n:num`; `c:A^2^2`;
        `d:C^2^2`]
       CBDM_IS_NORM_OF) THEN
      ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:C^2^2` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && is_exists(rand(concl th)))) THEN
      REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`d:C^2^2`; `y:C^2^2`] THEN cbdm_asm_tac;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
       `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
       `tk:(A^2^2)topology`; `mu0:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `c:A^2^2`; `psi0:A^2^2->complex`]
     CBDM_UNRAMIFIED_VANISH) THEN
    ANTS_TAC THENL [cbdm_asm_tac; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group K:(A^2^2)group`; `tk:(A^2^2)topology`;
      `c:A^2^2`; `mu0:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `psi0:A^2^2->complex`; `v:complex`; `Cx(&0)`]
     IS_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
    ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN ACCEPT_TAC]]);;

(* ========================================================================= *)
(* The inert unramified place of number fields.                              *)
(* ========================================================================= *)

(* The terms of the place, with their types.                                 *)

let (cbdm_ov:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((adic_completion_ring (ring_of_integers k) v),T)`;;
let (cbdm_kv:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((fraction_ring(adic_completion_ring (ring_of_integers k) v)),T)`;;
let (cbdm_hv:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((ring_fractionate (adic_completion_ring (ring_of_integers k) v) {a |
  ring_regular (adic_completion_ring (ring_of_integers k) v) a}),T)`;;
let (cbdm_ow:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((adic_completion_ring (ring_of_integers l) w),T)`;;
let (cbdm_ef:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((completion_fibre (k,l) h v),T)`;;
let (cbdm_jf:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((completion_fibre_hom (k,l) h v),T)`;;
let (cbdm_sf:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((sigma_tensor (k,l) h v sg),T)`;;
let (cbdm_nn:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((extension_degree(k,l) h),T)`;;
let (cbdm_ordv:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((dedekind_valuation ((adic_completion_ring (ring_of_integers k)
  v),(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
  (ring_fractionate (adic_completion_ring (ring_of_integers k) v) {a |
  ring_regular (adic_completion_ring (ring_of_integers k) v) a})
  (ideal_generated ((adic_completion_ring (ring_of_integers k) v)) (IMAGE
  (adic_completion_ring_map (ring_of_integers k) v) v))),T)`;;
let (cbdm_topk:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((adic_completion_field_topology (ring_of_integers k) v),T)`;;
let (cbdm_topl:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((product_topology (prime_fibre (k,l) h v) (\P.
  adic_completion_field_topology (ring_of_integers l) P)),T)`;;
let (cbdm_ge:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((general_linear_group (completion_fibre (k,l) h
  v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group),T)`;;
let (cbdm_gf:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((general_linear_group (fraction_ring(adic_completion_ring (ring_of_integers
  k) v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group),T)`;;
let (cbdm_ue:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((semilocal_integral_set (k,l) h v),T)`;;
let (cbdm_uf:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((local_integral_set k v),T)`;;
let (cbdm_inde:term) = cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
  (v:A->bool) (w:B->bool) (pp:num->A->bool)
  (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
  (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
  ((\x. if x IN (semilocal_integral_set (k,l) h v) then Cx(&1) else
  Cx(&0)),T)`;;
let (cbdm_h1:term) =
  `(h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))`;;
let (cbdm_j1:term) = `(j':(num->A->bool)->(num->B->bool))`;;
let (cbdm_s1:term) = `(s':(num->B->bool)->(num->B->bool))`;;
let (cbdm_f:term) =
  `f:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;;
let (cbdm_pw:term) =
  `pw:num->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;;
let (cbdm_b:term) =
 `b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex) ->
     (((num->A->bool)#(num->A->bool)->bool)^2^2->complex)`;;

(* ------------------------------------------------------------------------- *)
(* Facts of the tree at the place: characteristic 0, second countability,    *)
(* and the norm theorem of basechangeinert.ml for elliptic elements, with    *)
(* the valuation written through a uniformizer.                              *)
(* ------------------------------------------------------------------------- *)

let CBDM_INERT_CHAR = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)})
        ==> ~(ring_of_num (fraction_ring(adic_completion_ring (ring_of_integers
          k) v)) 2 = ring_0 (fraction_ring(adic_completion_ring
          (ring_of_integers k) v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `~(v = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (k:A ring)) v`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  REWRITE_TAC[RING_CHAR_EQ_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; ARITH_EQ]));;

let CBDM_INERT_SECOND_COUNTABLE = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)})
        ==> second_countable (general_linear_topology
          (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          (adic_completion_field_topology (ring_of_integers k)
          v):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [cbdm_asm_tac; SIMP_TAC[topological_ring]];
    MATCH_MP_TAC SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS]]);;

let CBDM_INERT_ELLIPTIC_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool) pp
   (c:((num->A->bool)#(num->A->bool)->bool)^2^2) u kc.
        ideal_generated ((adic_completion_ring (ring_of_integers k) v)) {pp} =
          ideal_generated ((adic_completion_ring (ring_of_integers k) v))
          (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v) /\
        ring_matrix_det (fraction_ring(adic_completion_ring (ring_of_integers
          k) v)) c = ring_mul (fraction_ring(adic_completion_ring
          (ring_of_integers k) v)) ((ring_fractionate (adic_completion_ring
          (ring_of_integers k) v) {a | ring_regular (adic_completion_ring
          (ring_of_integers k) v) a}) u) (group_zpow (unit_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          ((ring_fractionate (adic_completion_ring (ring_of_integers k) v) {a |
          ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pp)
          kc) /\
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\ sg IN
          group_carrier(galois_group(k,l) h) /\ ~(sg =
          group_id(galois_group(k,l) h)) /\ prime_ideal (ring_of_integers k) v
          /\ ~(v = {ring_0(ring_of_integers k)}) /\ prime_fibre (k,l) h v = {w}
          /\ ramification_index (ring_of_integers k,ring_of_integers l) h w = 1
          /\
        DVR (adic_completion_ring (ring_of_integers k) v) /\ field_of_fractions
          ((adic_completion_ring (ring_of_integers k)
          v),(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (ring_fractionate (adic_completion_ring (ring_of_integers k) v) {a |
          ring_regular (adic_completion_ring (ring_of_integers k) v) a}) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) v) pp /\
        c IN group_carrier(general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) v))) /\
        ~(?a. a IN ring_carrier (fraction_ring(adic_completion_ring
          (ring_of_integers k) v)) /\ ring_sub
          (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k)
          v)) (ring_matrix_trace (fraction_ring(adic_completion_ring
          (ring_of_integers k) v)) c) 2) (ring_mul
          (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          (ring_of_num (fraction_ring(adic_completion_ring (ring_of_integers k)
          v)) 4) (ring_matrix_det (fraction_ring(adic_completion_ring
          (ring_of_integers k) v)) c)) = ring_mul
          (fraction_ring(adic_completion_ring (ring_of_integers k) v)) a a) /\
        ring_unit (adic_completion_ring (ring_of_integers k) v) u /\
          (&(extension_degree(k,l) h):int) divides kc
        ==> ?d. d IN group_carrier(general_linear_group (completion_fibre (k,l)
          h v)) /\
                is_norm_of ((fraction_ring(adic_completion_ring
                  (ring_of_integers k) v)),(completion_fibre (k,l) h v))
                  (completion_fibre_hom (k,l) h v) (sigma_tensor (k,l) h v sg)
                  (extension_degree(k,l) h) c d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ideq")
   (CONJUNCTS_THEN2 (LABEL_TAC "deteq") STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [cbdm_ov; cbdm_kv; cbdm_hv; `pp:num->A->bool`; `u:num->A->bool`;
    `kc:int`]
   DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REMOVE_THEN "deteq" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "ideq" SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`; cbdm_ov;
    cbdm_kv; cbdm_ordv; `sg:B->B`;
      `c:((num->A->bool)#(num->A->bool)->bool)^2^2`]
   EXISTS_ISNORMOF_OF_NOT_ISSQUARE_DISCR_OF_RAMIFICATIONIDX_EQ_ONE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2]);;

(* ------------------------------------------------------------------------- *)
(* Matching at the place for a pair of Hecke functions whose constant terms  *)
(* are related as those of f and b f.                                        *)
(* ------------------------------------------------------------------------- *)

let CBDM_INERT_ARE_MATCHING_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
   (pp:num->A->bool)
   (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool))
    (f:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)
      (f0:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
        IMAGE (ring_matrix_map h') (group_carrier(general_linear_group
          (adic_completion_ring (ring_of_integers l) w))) =
          (semilocal_integral_set (k,l) h v) /\
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\ sg IN
          group_carrier(galois_group(k,l) h) /\ ~(sg =
          group_id(galois_group(k,l) h)) /\ prime_ideal (ring_of_integers k) v
          /\ ~(v = {ring_0(ring_of_integers k)}) /\ prime_fibre (k,l) h v = {w}
          /\ ramification_index (ring_of_integers k,ring_of_integers l) h w = 1
          /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) v) pp /\
        unramified_cyclic_dvr_extension (((adic_completion_ring
          (ring_of_integers k) v),(fraction_ring(adic_completion_ring
          (ring_of_integers k) v))),(ring_fractionate (adic_completion_ring
          (ring_of_integers k) v) {a | ring_regular (adic_completion_ring
          (ring_of_integers k) v) a})) (((adic_completion_ring
          (ring_of_integers l) w),(completion_fibre (k,l) h v)),h')
          ((completion_fibre_hom (k,l) h v),j') ((sigma_tensor (k,l) h v
          sg),s') pp ((extension_degree(k,l) h)) /\
        ideal_generated ((adic_completion_ring (ring_of_integers k) v)) {pp} =
          ideal_generated ((adic_completion_ring (ring_of_integers k) v))
          (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v) /\
        f IN hecke_functions (general_linear_group (completion_fibre (k,l) h
          v)) ((semilocal_integral_set (k,l) h v)) complex_ring /\ f0 IN
          hecke_functions (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          ((local_integral_set k v)) complex_ring /\
        (!a c. gl2_hecke_constant_term (fraction_ring(adic_completion_ring
          (ring_of_integers k) v)) ((local_integral_set k v))
          ((ring_fractionate (adic_completion_ring (ring_of_integers k) v) {a |
          ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pp)
          complex_ring f0 (&(extension_degree(k,l) h) *
          a,&(extension_degree(k,l) h) * c) = gl2_hecke_constant_term
          (completion_fibre (k,l) h v) ((semilocal_integral_set (k,l) h v)) (h'
          (j' pp)) complex_ring f (a,c)) /\
        (!a c. ~((&(extension_degree(k,l) h):int) divides a /\
          (&(extension_degree(k,l) h):int) divides c) ==>
          gl2_hecke_constant_term (fraction_ring(adic_completion_ring
          (ring_of_integers k) v)) ((local_integral_set k v))
          ((ring_fractionate (adic_completion_ring (ring_of_integers k) v) {a |
          ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pp)
          complex_ring f0 (a,c) = Cx(&0))
        ==> are_matching_local (k,l) h v sg f f0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ueq") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[are_matching_local] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  SUBGOAL_THEN `0 < extension_degree (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  cbdm_use (ISPECL [`k:A ring`; `v:A->bool`] CBDM_INERT_CHAR) THEN
  DISCH_TAC THEN
  cbdm_use (ISPECL [`k:A ring`; `v:A->bool`] CBDM_INERT_SECOND_COUNTABLE) THEN
  DISCH_TAC THEN
  cbdm_use (ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN STRIP_TAC THEN
  cbdm_use (ISPECL [`k:A ring`; `v:A->bool`]
    COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  STRIP_TAC THEN
  cbdm_use (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    INERT_PLACE_SEMILOCAL_GROUP) THEN
  STRIP_TAC THEN
  USE_THEN "ueq" (fun ueq ->
    MP_TAC(REWRITE_RULE[ueq; GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] (ISPECL
     [cbdm_ov; cbdm_kv; cbdm_hv; cbdm_ow; cbdm_ef; cbdm_h1; cbdm_jf;
      cbdm_j1; cbdm_sf; cbdm_s1; `pp:num->A->bool`; cbdm_nn; cbdm_topk;
      cbdm_topl; `local_haar (k:A ring) v`;
      `semilocal_haar (k:A ring,l:B ring) h v`; cbdm_f;
        `f0:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
     CBDM_UNRAMIFIED_ARE_MATCHING_ON))) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC [`c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `u:num->A->bool`; `kc:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`;
     `pp:num->A->bool`; `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
     `u:num->A->bool`; `kc:int`]
   CBDM_INERT_ELLIPTIC_NORM) THEN
  ANTS_TAC THENL [cbdm_asm_tac; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* The main theorems.                                                        *)
(* ========================================================================= *)

(* The setting at the place and its group facts from cbd_inert_place.ml;     *)
(* three bridging facts between the forms of cbd_inert_hecke.ml and of the   *)
(* statement (the uniformizer of the fibre ring is the image of pp; the      *)
(* images of the two diagonal matrices; the unit of a Hecke algebra as an    *)
(* indicator function); the map b of cbd_inert_hecke.ml; the matching clause *)
(* by CBDM_INERT_ARE_MATCHING_LOCAL.                                         *)

let INERT_HECKE_BASE_CHANGE_MATCHING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool) pp
  (pw:num->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
   number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\ sg IN
     group_carrier(galois_group(k,l) h) /\ ~(sg = group_id(galois_group(k,l)
     h)) /\ prime_ideal (ring_of_integers k) v /\ ~(v =
     {ring_0(ring_of_integers k)}) /\ prime_fibre (k,l) h v = {w} /\
     ramification_index (ring_of_integers k,ring_of_integers l) h w = 1 /\
   ring_irreducible ((adic_completion_ring (ring_of_integers k) v)) pp /\
   pw 0 = (\x. Cx(&2) * hecke_indicator (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     ((local_integral_set k v)) complex_ring (group_id (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) v)))) x) /\
   pw 1 = hecke_indicator (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     ((local_integral_set k v)) complex_ring (ring_mat2 ((ring_fractionate
     (adic_completion_ring (ring_of_integers k) v) {a | ring_regular
     (adic_completion_ring (ring_of_integers k) v) a}) pp) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers k) v))) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers k) v))) (ring_1
     ((fraction_ring(adic_completion_ring (ring_of_integers k) v))))) /\
   (!i. pw (i + 2) =
        (\x. hecke_convolution (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          ((local_integral_set k v)) complex_ring (hecke_indicator
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers k) v))) ((local_integral_set k v)) complex_ring
          (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers
          k) v) {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
          a}) pp) (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
          k) v))) (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
          k) v))) (ring_1 ((fraction_ring(adic_completion_ring
          (ring_of_integers k) v)))))) (pw (i + 1)) x -
             Cx(&(CARD(ring_carrier(quotient_ring (adic_completion_ring
               (ring_of_integers k) v) (ideal_generated (adic_completion_ring
               (ring_of_integers k) v) {pp}))))) * hecke_convolution
               (general_linear_group (fraction_ring(adic_completion_ring
               (ring_of_integers k) v))) ((local_integral_set k v))
               complex_ring (hecke_indicator (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
               ((local_integral_set k v)) complex_ring (ring_mat2
               ((ring_fractionate (adic_completion_ring (ring_of_integers k) v)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
               a}) pp) (ring_0 (fraction_ring(adic_completion_ring
               (ring_of_integers k) v))) (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
               ((ring_fractionate (adic_completion_ring (ring_of_integers k) v)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
               a}) pp))) (pw i) x))
   ==> ?b. (!f. f IN hecke_functions (general_linear_group (completion_fibre
     (k,l) h v)) ((semilocal_integral_set (k,l) h v)) complex_ring ==> b f IN
     hecke_functions (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers k) v))) ((local_integral_set k v)) complex_ring) /\
           (!f1 f2. f1 IN hecke_functions (general_linear_group
             (completion_fibre (k,l) h v)) ((semilocal_integral_set (k,l) h v))
             complex_ring /\ f2 IN hecke_functions (general_linear_group
             (completion_fibre (k,l) h v)) ((semilocal_integral_set (k,l) h v))
             complex_ring
                    ==> b (\x. f1 x + f2 x) = (\x. b f1 x + b f2 x) /\
                        b (hecke_convolution (general_linear_group
                          (completion_fibre (k,l) h v))
                          ((semilocal_integral_set (k,l) h v)) complex_ring f1
                          f2) = hecke_convolution (general_linear_group
                          (fraction_ring(adic_completion_ring (ring_of_integers
                          k) v))) ((local_integral_set k v)) complex_ring (b
                          f1) (b f2)) /\
           (!a f. f IN hecke_functions (general_linear_group (completion_fibre
             (k,l) h v)) ((semilocal_integral_set (k,l) h v)) complex_ring ==>
             b (\x. a * f x) = (\x. a * b f x)) /\
           b (hecke_indicator (general_linear_group (completion_fibre (k,l) h
             v)) ((semilocal_integral_set (k,l) h v)) complex_ring (group_id
             (general_linear_group (completion_fibre (k,l) h v)))) =
             hecke_indicator (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             ((local_integral_set k v)) complex_ring (group_id
             (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers k) v)))) /\
           b (\x. if x IN (semilocal_integral_set (k,l) h v) then Cx(&1) else
             Cx(&0)) =
           (\x. if x IN (local_integral_set k v) then Cx(&1) else Cx(&0)) /\
           b (hecke_indicator (general_linear_group (completion_fibre (k,l) h
             v)) ((semilocal_integral_set (k,l) h v)) complex_ring
             ((ring_matrix_map ((completion_fibre_hom (k,l) h v)) (ring_mat2
             ((ring_fractionate (adic_completion_ring (ring_of_integers k) v)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
             a}) pp) (ring_0 (fraction_ring(adic_completion_ring
             (ring_of_integers k) v))) (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             (ring_1 ((fraction_ring(adic_completion_ring (ring_of_integers k)
             v)))))))) = pw ((extension_degree(k,l) h)) /\
           b (hecke_indicator (general_linear_group (completion_fibre (k,l) h
             v)) ((semilocal_integral_set (k,l) h v)) complex_ring
             ((ring_matrix_map ((completion_fibre_hom (k,l) h v)) (ring_mat2
             ((ring_fractionate (adic_completion_ring (ring_of_integers k) v)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
             a}) pp) (ring_0 (fraction_ring(adic_completion_ring
             (ring_of_integers k) v))) (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             ((ring_fractionate (adic_completion_ring (ring_of_integers k) v)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
             a}) pp))))) = hecke_indicator (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             ((local_integral_set k v)) complex_ring (ring_mat2 (ring_pow
             ((fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             ((ring_fractionate (adic_completion_ring (ring_of_integers k) v)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
             a}) pp) ((extension_degree(k,l) h))) (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
             v))) (ring_pow ((fraction_ring(adic_completion_ring
             (ring_of_integers k) v))) ((ring_fractionate (adic_completion_ring
             (ring_of_integers k) v) {a | ring_regular (adic_completion_ring
             (ring_of_integers k) v) a}) pp) ((extension_degree(k,l) h)))) /\
           (!f a c. f IN hecke_functions (general_linear_group
             (completion_fibre (k,l) h v)) ((semilocal_integral_set (k,l) h v))
             complex_ring
                    ==> gl2_hecke_constant_term
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                      v)) ((local_integral_set k v)) ((ring_fractionate
                      (adic_completion_ring (ring_of_integers k) v) {a |
                      ring_regular (adic_completion_ring (ring_of_integers k)
                      v) a}) pp) complex_ring (b f) (&((extension_degree(k,l)
                      h)) * a,&((extension_degree(k,l) h)) * c) =
                      gl2_hecke_constant_term (completion_fibre (k,l) h v)
                      ((semilocal_integral_set (k,l) h v))
                      ((completion_fibre_hom (k,l) h v) ((ring_fractionate
                      (adic_completion_ring (ring_of_integers k) v) {a |
                      ring_regular (adic_completion_ring (ring_of_integers k)
                      v) a}) pp)) complex_ring f (a,c)) /\
           (!f a c. f IN hecke_functions (general_linear_group
             (completion_fibre (k,l) h v)) ((semilocal_integral_set (k,l) h v))
             complex_ring /\
                    ~((&((extension_degree(k,l) h)):int) divides a /\
                      (&((extension_degree(k,l) h)):int) divides c)
                    ==> gl2_hecke_constant_term
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                      v)) ((local_integral_set k v)) ((ring_fractionate
                      (adic_completion_ring (ring_of_integers k) v) {a |
                      ring_regular (adic_completion_ring (ring_of_integers k)
                      v) a}) pp) complex_ring (b f) (a,c) = Cx(&0)) /\
           (!f. f IN hecke_functions (general_linear_group (completion_fibre
             (k,l) h v)) ((semilocal_integral_set (k,l) h v)) complex_ring ==>
             are_matching_local (k,l) h v sg f (b f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  cbdm_use (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `w:B->bool`; `pp:num->A->bool`]
    INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION) THEN
  DISCH_THEN(X_CHOOSE_THEN cbdm_h1 (X_CHOOSE_THEN cbdm_j1
   (X_CHOOSE_THEN cbdm_s1
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ueq") ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
    THEN
  SUBGOAL_THEN `0 < extension_degree (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  cbdm_use (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    INERT_PLACE_SEMILOCAL_GROUP) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (w:B->bool) (pp:num->A->bool)
    (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
    ((pp IN ring_carrier (adic_completion_ring (ring_of_integers k) v)),T)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IRREDUCIBLE_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (w:B->bool) (pp:num->A->bool)
    (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
    (((completion_fibre_hom (k,l) h v) ((ring_fractionate (adic_completion_ring
    (ring_of_integers k) v) {a | ring_regular (adic_completion_ring
    (ring_of_integers k) v) a}) pp) = h' (j' pp)),T)`)
  (LABEL_TAC "b1") THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   (cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
     (pp:num->A->bool)
     (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
     (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
     (((completion_fibre_hom (k,l) h v) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers k) v))) = ring_0
     (completion_fibre (k,l) h v) /\
                     (completion_fibre_hom (k,l) h v) (ring_1
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                       v))) = ring_1 (completion_fibre (k,l) h v)),T)`)
  (CONJUNCTS_THEN2 (LABEL_TAC "j0") (LABEL_TAC "j1")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0; MATCH_MP_TAC RING_HOMOMORPHISM_1] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (w:B->bool) (pp:num->A->bool)
    (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
    (((local_integral_set k v) subgroup_of (general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers k)
    v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)),T)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
    MATCH_ACCEPT_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
     (SPEC_ALL RING_MONOMORPHISM_FRACTIONATE));
    ALL_TAC] THEN
  cbdm_use (ISPECL [cbdm_ge; cbdm_ue] CBDM_HECKE_INDICATOR_ID) THEN
  DISCH_THEN(LABEL_TAC "b3e" o SYM o CONJUNCT1) THEN
  cbdm_use (ISPECL [cbdm_gf; cbdm_uf] CBDM_HECKE_INDICATOR_ID) THEN
  DISCH_THEN(LABEL_TAC "b3f" o SYM o CONJUNCT1) THEN
  USE_THEN "ueq" (fun ueq ->
    MP_TAC(REWRITE_RULE[ueq; GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] (ISPECL
     [cbdm_ov; cbdm_kv; cbdm_hv; `pp:num->A->bool`; cbdm_ow; cbdm_ef;
      cbdm_h1; mk_comb(cbdm_j1,`pp:num->A->bool`); cbdm_nn; cbdm_pw]
     GL2_HECKE_BASE_CHANGE))) THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN cbdm_b STRIP_ASSUME_TAC) THEN
  EXISTS_TAC cbdm_b THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  (fun (asl,w) ->
     REWRITE_TAC(map (fun l -> assoc l asl) ["b1"; "j0"; "j1"; "b3e"; "b3f"])
       (asl,w)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC cbdm_f THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`;
     `pp:num->A->bool`; cbdm_h1; cbdm_j1; cbdm_s1; cbdm_f;
     mk_comb(cbdm_b,cbdm_f)]
   CBDM_INERT_ARE_MATCHING_LOCAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* The unit: a uniformizer pp of O_v exists, a sequence pw exists by         *)
(* recursion, and the indicator function of UE is the unit of the Hecke      *)
(* algebra, which b maps to the indicator function of UF.                    *)

let INERT_UNIT_MATCHING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool).
   number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\ sg IN
     group_carrier(galois_group(k,l) h) /\ ~(sg = group_id(galois_group(k,l)
     h)) /\ prime_ideal (ring_of_integers k) v /\ ~(v =
     {ring_0(ring_of_integers k)}) /\ prime_fibre (k,l) h v = {w} /\
     ramification_index (ring_of_integers k,ring_of_integers l) h w = 1
   ==> are_matching_local (k,l) h v sg
         (\x. if x IN (semilocal_integral_set (k,l) h v) then Cx(&1) else
           Cx(&0))
         (\x. if x IN (local_integral_set k v) then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `~(v = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `pp:num->A->bool` o
    MATCH_MP DVR_EXISTS_IRREDUCIBLE o CONJUNCT1) THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
     (pp:num->A->bool)
     (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
     (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
     ((\x. Cx(&2) * hecke_indicator (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     ((local_integral_set k v)) complex_ring (group_id (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) v)))) x),T)`;
    cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
      (pp:num->A->bool)
      (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
      (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
      (hecke_indicator (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
      ((local_integral_set k v)) complex_ring (ring_mat2 ((ring_fractionate
      (adic_completion_ring (ring_of_integers k) v) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pp) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers k) v))) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers k) v))) (ring_1
      ((fraction_ring(adic_completion_ring (ring_of_integers k) v))))),T)`;
    cbdm_tm `\(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
      (pp:num->A->bool)
      (h':(num->B->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))
      (j':(num->A->bool)->(num->B->bool)) (s':(num->B->bool)->(num->B->bool)).
      ((\(g1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
        (g0:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
          (\x. hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
            ((local_integral_set k v)) complex_ring (hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers k) v))) ((local_integral_set k v)) complex_ring
            (ring_mat2 ((ring_fractionate (adic_completion_ring
            (ring_of_integers k) v) {a | ring_regular (adic_completion_ring
            (ring_of_integers k) v) a}) pp) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
            (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
            v))) (ring_1 ((fraction_ring(adic_completion_ring (ring_of_integers
            k) v)))))) g1 x -
               Cx(&(CARD(ring_carrier(quotient_ring (adic_completion_ring
                 (ring_of_integers k) v) (ideal_generated (adic_completion_ring
                 (ring_of_integers k) v) {pp}))))) * hecke_convolution
                 (general_linear_group (fraction_ring(adic_completion_ring
                 (ring_of_integers k) v))) ((local_integral_set k v))
                 complex_ring (hecke_indicator (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
                 ((local_integral_set k v)) complex_ring (ring_mat2
                 ((ring_fractionate (adic_completion_ring (ring_of_integers k)
                 v) {a | ring_regular (adic_completion_ring (ring_of_integers
                 k) v) a}) pp) (ring_0 (fraction_ring(adic_completion_ring
                 (ring_of_integers k) v))) (ring_0
                 (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
                 ((ring_fractionate (adic_completion_ring (ring_of_integers k)
                 v) {a | ring_regular (adic_completion_ring (ring_of_integers
                 k) v) a}) pp))) g0 x)),T)`]
   CBDM_TWO_STEP_RECURSION)) THEN
  DISCH_THEN(X_CHOOSE_THEN cbdm_pw STRIP_ASSUME_TAC) THEN
  cbdm_use (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    INERT_PLACE_SEMILOCAL_GROUP) THEN
  STRIP_TAC THEN
  cbdm_use (ISPECL [cbdm_ge; cbdm_ue] CBDM_HECKE_INDICATOR_ID) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(SUBS [CONJUNCT1 th] (CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `w:B->bool`; `pp:num->A->bool`; cbdm_pw] INERT_HECKE_BASE_CHANGE_MATCHING)
    THEN
  ANTS_TAC THENL [cbdm_asm_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN cbdm_b (fun th ->
    MP_TAC(el 4 (CONJUNCTS th)) THEN
    MP_TAC(SPEC cbdm_inde (last(CONJUNCTS th))))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := cbd_inert_matching_saved_interface;;
type_invention_error := cbd_inert_matching_saved_tie;;
