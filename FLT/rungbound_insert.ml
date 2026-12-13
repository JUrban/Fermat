(* ========================================================================= *)
(* The cotangent bound for adding an unramified prime, for rings that carry  *)
(* a representation.                                                         *)
(*                                                                           *)
(* The setting. l is a local principal ideal domain, not a field, with       *)
(* maximal ideal m; rr is a noetherian l-algebra with a homomorphism rho of  *)
(* a group G to GL_2(rr); th : rr -> t is a surjection of l-algebras and     *)
(* x0 : t -> l a point of t. isub is a subgroup of G (an inertia group at a  *)
(* prime q other than the residue characteristic p), sg an element of G (a   *)
(* Frobenius element at q), so that sg s sg^-1 s^-q is a p^i-th power in     *)
(* isub for every s in isub and every i, and gm n generates isub modulo      *)
(* p^(n+1)-th powers. On isub the determinant of rho is 1 and x0 o th o rho  *)
(* is trivial; a and q are the trace and the determinant of x0 o th o rho    *)
(* at sg.                                                                    *)
(*                                                                           *)
(* The one hypothesis that ties the two rings together: every ring           *)
(* homomorphism ps of rr to the dual numbers over l / m^(n+1) that lifts     *)
(* x0 o th, has second component 0 on l and makes rho trivial on all         *)
(* conjugates of isub, kills the kernel of th. (For rings of deformations:   *)
(* a deformation to the dual numbers that is unramified at q comes from the  *)
(* ring without q.)                                                          *)
(*                                                                           *)
(* The result (LENGTH_COTANGENT_LE_ADD_INSERT_REP): if the cotangent module  *)
(* of t at x0 has finite length, then so has that of rr at x0 o th, and      *)
(*                                                                           *)
(*   length Phi_rr <= length Phi_t + length l / ((q - 1)(a^2 - (q + 1)^2)).  *)
(*                                                                           *)
(* The proof. A functional ph on the cotangent module of rr with values in   *)
(* l / j0 is a point ps = (x0 o th mod j0, ph o delta) of rr in the dual     *)
(* numbers over l / j0, delta y the class of y - h(x0(th y))                 *)
(* (COTANGENT_POINT_DUAL_NUMBERS of FLT/levelbounds.ml), and the matrix      *)
(* of ph o delta at rho s is the tangent vector of ps o rho at s. If it      *)
(* vanishes on isub, it vanishes on the conjugates of isub, ps o rho is      *)
(* trivial there, ps kills the kernel of th, and so ph vanishes on the       *)
(* kernel of Phi_rr -> Phi_t (COTANGENT_FUNCTION_VANISHES_INERTIA_REP). The  *)
(* functionals with values in l / m^(n+1), modulo those that vanish on this  *)
(* kernel, are bounded by the module count                                   *)
(* MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE of FLT/levelbounds.ml          *)
(* (LEVEL_QUOTIENT_LENGTH_LE_INSERT_REP), and the levels are put together by *)
(* LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS of FLT/numcrit.ml.                    *)
(* ========================================================================= *)

let rungbound_insert_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/levelbounds.ml";;
type_invention_error := true;;

let rungbound_insert_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A homomorphism that is trivial on a set is trivial on the conjugates of   *)
(* its elements; the same for a matrix representation followed by a ring     *)
(* homomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_CONJUGATE_TRIVIAL = prove
 (`!(G:A group) (G':B group) (f:A->B) s.
        group_homomorphism (G,G') f /\ s SUBSET group_carrier G /\
        (!y. y IN s ==> f y = group_id G')
        ==> !x y. x IN group_carrier G /\ y IN s
                  ==> f(group_mul G (group_mul G x y) (group_inv G x)) =
                      group_id G'`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RID; GROUP_MUL_RINV]);;

let RING_MATRIX_MAP_CONJUGATE_TRIVIAL = prove
 (`!(G:H group) (rr:R ring) (l:L ring) (f:R->L) (rho:H->R^N^N) isub.
        ring_homomorphism(rr,l) f /\
        group_homomorphism (G,general_linear_group rr) rho /\
        isub subgroup_of G /\
        (!s. s IN isub ==> ring_matrix_map f (rho s) = ring_matrix_1 l)
        ==> !gg s. gg IN group_carrier G /\ s IN isub
                   ==> ring_matrix_map f
                         (rho(group_mul G (group_mul G gg s)
                                          (group_inv G gg))) =
                       ring_matrix_1 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:H group`; `general_linear_group (l:L ring):(L^N^N)group`;
    `ring_matrix_map (f:R->L) o (rho:H->R^N^N)`; `isub:H->bool`]
   GROUP_HOMOMORPHISM_CONJUGATE_TRIVIAL) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group (rr:R ring):(R^N^N)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* A matrix m goes to 1 under a map y |-> (c(f y),d y) into the dual numbers *)
(* if it goes to 1 under f and to 0 under d.                                 *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_DUAL_NUMBERS_EQ_1 = prove
 (`!(l:L ring) (q:K ring) (c:L->K) (f:R->L) (d:R->K) (m:R^N^N).
        ring_homomorphism(l,q) c /\
        ring_matrix_map f m = ring_matrix_1 l /\
        ring_matrix_map d m = ring_matrix_scalar q (ring_0 q)
        ==> ring_matrix_map (\y. c(f y),d y) m =
            ring_matrix_1 (dual_numbers_ring q)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT;
           RING_MATRIX_SCALAR_COMPONENT; DUAL_NUMBERS_RING; COND_ID] THEN
  REWRITE_TAC[ring_homomorphism] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A functional on the cotangent module whose matrices at rho vanish on      *)
(* isub vanishes on the kernel of the map of cotangent modules, at an ideal  *)
(* j0 of l: its point in the dual numbers over l / j0 is trivial on the      *)
(* conjugates of isub and so kills the kernel of th.                         *)
(* ------------------------------------------------------------------------- *)

let COTANGENT_FUNCTION_VANISHES_INERTIA_REP =
  let dl =
   `\y:R. (ph:(R->bool)->(L->bool))
           (right_coset
              (subgroup_generated (ring_additive_group rr)
                 (ring_kernel(rr,l) ((x0:T->L) o (th:R->T))))
              (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2)
              (ring_sub rr y ((h:L->R)((x0 o th) y))))` in
  let inst_d = vsubst [dl,`d:R->L->bool`] in
  prove
 (`!(G:H group) (l:L ring) (rr:R ring) (h:L->R) (t:T ring) (th:R->T)
   (x0:T->L) (rho:H->R^2^2) isub j0 ph.
        ring_homomorphism(l,rr) h /\ ring_homomorphism(rr,t) th /\
        IMAGE th (ring_carrier rr) = ring_carrier t /\
        ring_homomorphism(t,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(th(h c)) = c) /\
        group_homomorphism (G,general_linear_group rr) rho /\
        isub subgroup_of G /\
        (!s. s IN isub
             ==> ring_matrix_map (x0 o th) (rho s) = ring_matrix_1 l) /\
        (!s. s IN isub ==> ring_matrix_det rr (rho s) = ring_1 rr) /\
        ring_ideal l j0 /\
        (!ps. ring_homomorphism
                (rr,dual_numbers_ring (quotient_ring l j0)) ps /\
              (!y. y IN ring_carrier rr
                   ==> FST(ps y) = ring_coset l j0 (x0(th y))) /\
              (!c. c IN ring_carrier l
                   ==> SND(ps(h c)) = ring_0(quotient_ring l j0)) /\
              (!gg s. gg IN group_carrier G /\ s IN isub
                      ==> ring_matrix_map ps
                            (rho(group_mul G (group_mul G gg s)
                                             (group_inv G gg))) =
                          ring_matrix_1
                            (dual_numbers_ring (quotient_ring l j0)))
              ==> !y. y IN ring_carrier rr /\ th y = ring_0 t
                      ==> ps y =
                          ring_0(dual_numbers_ring (quotient_ring l j0))) /\
        ph IN group_carrier(FST(hom_module l
               (cotangent_module l (rr,h) (x0 o th),
                quotient_module (ring_module l) j0))) /\
        (!s. s IN isub
             ==> (lambda i u.
                   ph(right_coset
                        (subgroup_generated (ring_additive_group rr)
                           (ring_kernel(rr,l) (x0 o th)))
                        (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2)
                      (ring_sub rr ((rho s)$i$u)
                         (h((x0 o th) ((rho s)$i$u)))))):(L->bool)^2^2 =
                 ring_matrix_scalar (quotient_ring l j0)
                   (ring_0(quotient_ring l j0)))
        ==> !a. a IN ring_kernel(rr,l) (x0 o th) /\
                th a IN ideal_pow t (ring_kernel(t,l) x0) 2
                ==> ph(right_coset
                         (subgroup_generated (ring_additive_group rr)
                            (ring_kernel(rr,l) (x0 o th)))
                         (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2) a) =
                    ring_0(quotient_ring l j0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     (zip ["hh"; "hth"; "onto"; "hx0"; "sec"; "hrho"; "hsub"; "triv";
           "det1"; "hj0"; "star"; "hph"; "van"] (CONJUNCTS th0))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(rr:R ring,l:L ring) ((x0:T->L) o (th:R->T)) /\
    (!c. c IN ring_carrier l ==> ((x0:T->L) o (th:R->T)) ((h:L->R) c) = c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:T ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism l
      (cotangent_module l (rr:R ring,h:L->R) ((x0:T->L) o (th:R->T)),
       quotient_module (ring_module l) (j0:L->bool)) ph`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:L ring`;
      `cotangent_module l (rr:R ring,h:L->R) ((x0:T->L) o (th:R->T))`;
      `quotient_module (ring_module (l:L ring)) (j0:L->bool)`]
     HOM_MODULE_GEN) THEN
    ASM_SIMP_TAC[MODULE_COTANGENT_MODULE; MODULE_QUOTIENT_RING_MODULE] THEN
    DISCH_THEN(fun th1 -> USE_THEN "hph" (MP_TAC o
      REWRITE_RULE[CONJUNCT1(CONJUNCT2 th1); IN_ELIM_THM])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg:H. gg IN group_carrier G ==> ring_matrix (rr:R ring) (rho gg:R^2^2)`
  ASSUME_TAC THENL
   [USE_THEN "hrho" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:H group`; `rr:R ring`; `l:L ring`; `(x0:T->L) o (th:R->T)`;
    `rho:H->R^2^2`; `isub:H->bool`] RING_MATRIX_MAP_CONJUGATE_TRIVIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cj1")] THEN
  SUBGOAL_THEN
   `!gg:H. gg IN group_carrier G
           ==> ring_matrix (quotient_ring (l:L ring) j0)
                 (ring_matrix_map (ring_coset l j0)
                    (ring_matrix_map ((x0:T->L) o (th:R->T))
                       (rho gg:R^2^2)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `l:L ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `rr:R ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (inst_d
   `!s. s IN isub
        ==> ring_matrix_map (d:R->L->bool) ((rho:H->R^2^2) s) =
            ring_matrix_scalar (quotient_ring (l:L ring) j0)
              (ring_0(quotient_ring l j0))`)
  (LABEL_TAC "van1") THENL
   [REWRITE_TAC[ring_matrix_map] THEN USE_THEN "van" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:H group`; `l:L ring`; `rr:R ring`; `h:L->R`; `(x0:T->L) o (th:R->T)`;
    `j0:L->bool`; `ph:(R->bool)->(L->bool)`; `rho:H->R^2^2`; `isub:H->bool`;
    inst_d `\gg:H. ring_matrix_map (d:R->L->bool) ((rho:H->R^2^2) gg)`]
   COTANGENT_REPRESENTATION_INERTIA_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_matrix_map];
    DISCH_THEN(LABEL_TAC "cl3" o BETA_RULE o el 3 o CONJUNCTS)] THEN

  SUBGOAL_THEN (inst_d
   `!gg s. gg IN group_carrier G /\ s IN isub
           ==> ring_matrix_map (d:R->L->bool)
                 ((rho:H->R^2^2)
                    (group_mul G (group_mul G gg s) (group_inv G gg))) =
               ring_matrix_scalar (quotient_ring (l:L ring) j0)
                 (ring_0(quotient_ring l j0))`)
  (LABEL_TAC "cj2") THENL
   [MAP_EVERY X_GEN_TAC [`gg:H`; `s:H`] THEN STRIP_TAC THEN
    USE_THEN "cl3" (MP_TAC o SPECL [`gg:H`; `s:H`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "van1" (fun th1 ->
      REWRITE_TAC[MATCH_MP th1 (ASSUME `(s:H) IN isub`)]) THEN
    MP_TAC(ISPECL
     [`quotient_ring (l:L ring) j0`;
      `ring_matrix_map (ring_coset (l:L ring) j0)
         (ring_matrix_map ((x0:T->L) o (th:R->T)) ((rho:H->R^2^2) gg))`]
     RING_MATRIX_MUL_SCALAR_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`quotient_ring (l:L ring) j0`;
      `ring_matrix_map (ring_coset (l:L ring) j0)
         (ring_matrix_map ((x0:T->L) o (th:R->T))
            ((rho:H->R^2^2) (group_inv G gg)))`]
     RING_MATRIX_MUL_SCALAR_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  REMOVE_THEN "cl3" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `rr:R ring`; `h:L->R`; `(x0:T->L) o (th:R->T)`; `j0:L->bool`;
    `ph:(R->bool)->(L->bool)`] COTANGENT_POINT_DUAL_NUMBERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pt")] THEN
  USE_THEN "pt" (fun pth ->
    USE_THEN "star" (MP_TAC o SPEC (rand(concl pth)))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pt" ACCEPT_TAC;
      REWRITE_TAC[FST; o_THM];
      REWRITE_TAC[SND] THEN
      MP_TAC(ISPECL
       [`l:L ring`; `rr:R ring`; `h:L->R`; `(x0:T->L) o (th:R->T)`;
        `j0:L->bool`; `ph:(R->bool)->(L->bool)`]
       COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS)];
      MAP_EVERY X_GEN_TAC [`gg:H`; `s:H`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`l:L ring`; `quotient_ring (l:L ring) j0`; `ring_coset (l:L ring) j0`;
        `(x0:T->L) o (th:R->T)`; dl;
        `(rho:H->R^2^2) (group_mul G (group_mul G gg s) (group_inv G gg))`]
       RING_MATRIX_MAP_DUAL_NUMBERS_EQ_1)) THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
        USE_THEN "cj1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "cj2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(LABEL_TAC "kill")] THEN
  MATCH_MP_TAC COTANGENT_FUNCTION_VANISHES_KERNEL THEN EXISTS_TAC dl THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:R` THEN STRIP_TAC THEN
    REMOVE_THEN "kill" (MP_TAC o SPEC `a:R`) THEN
    ASM_REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ] THEN SIMP_TAC[];
    X_GEN_TAC `a:R` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ring_kernel; IN_ELIM_THM]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `rr:R ring`; `h:L->R`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The bound at one level: the functionals on the cotangent module of rr     *)
(* with values in l / m^(n+1), modulo those that vanish on the kernel of the *)
(* map to the cotangent module of t, have length at most that of             *)
(* l / ((q - 1)(a^2 - (q + 1)^2)). Here the tame relations are needed at the *)
(* level n only, with one generator gm.                                      *)
(* ------------------------------------------------------------------------- *)

let LEVEL_QUOTIENT_LENGTH_LE_INSERT_REP =
  let lam =
   `\(ph:(R->bool)->(L->bool)) (gg:H).
        (lambda i u. ph
           (right_coset
              (subgroup_generated (ring_additive_group rr)
                 (ring_kernel(rr,l) ((x0:T->L) o (th:R->T))))
              (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2)
              (ring_sub rr (((rho:H->R^2^2) gg)$i$u)
                 ((h:L->R)((x0 o th) ((rho gg)$i$u)))))):(L->bool)^2^2`
  and hm =
   `hom_module (l:L ring)
      (cotangent_module l (rr:R ring,h:L->R) ((x0:T->L) o (th:R->T)),
       quotient_module (ring_module l) (ideal_pow l m (SUC n)))` in
  prove
 (`!(G:H group) (l:L ring) m (rr:R ring) (h:L->R) (t:T ring) (th:R->T)
    (x0:T->L) (rho:H->R^2^2) isub sg gm p q a n.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        ring_homomorphism(l,rr) h /\ ring_homomorphism(rr,t) th /\
        IMAGE th (ring_carrier rr) = ring_carrier t /\
        ring_homomorphism(t,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(th(h c)) = c) /\
        group_homomorphism (G,general_linear_group rr) rho /\
        isub subgroup_of G /\
        (!s. s IN isub ==> ring_matrix_det rr (rho s) = ring_1 rr) /\
        (!s. s IN isub
             ==> ring_matrix_map (x0 o th) (rho s) = ring_matrix_1 l) /\
        sg IN group_carrier G /\ gm IN isub /\
        prime p /\ prime q /\ ~(p = q) /\ ring_of_num l p IN m /\
        (!s. s IN isub
             ==> ?w. w IN isub /\
                     group_pow G w (p EXP (SUC n)) =
                     group_mul G
                       (group_mul G (group_mul G sg s) (group_inv G sg))
                       (group_inv G (group_pow G s q))) /\
        (!s. s IN isub
             ==> ?j x w. x IN isub /\ w IN isub /\
                         s = group_mul G
                               (group_mul G (group_pow G gm j)
                                  (group_pow G x (p EXP (SUC n))))
                               (group_pow G w (p EXP (SUC n)))) /\
        ring_matrix_trace l (ring_matrix_map (x0 o th) (rho sg)) = a /\
        ring_matrix_det l (ring_matrix_map (x0 o th) (rho sg)) =
        ring_of_num l q /\
        ~(ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
            (ring_sub l (ring_pow l a 2)
               (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2)) =
          ring_0 l) /\
        (!ps. ring_homomorphism
                (rr,dual_numbers_ring
                      (quotient_ring l (ideal_pow l m (SUC n)))) ps /\
              (!y. y IN ring_carrier rr
                   ==> FST(ps y) =
                       ring_coset l (ideal_pow l m (SUC n)) (x0(th y))) /\
              (!c. c IN ring_carrier l
                   ==> SND(ps(h c)) =
                       ring_0(quotient_ring l (ideal_pow l m (SUC n)))) /\
              (!gg s. gg IN group_carrier G /\ s IN isub
                      ==> ring_matrix_map ps
                            (rho(group_mul G (group_mul G gg s)
                                             (group_inv G gg))) =
                          ring_matrix_1
                            (dual_numbers_ring
                               (quotient_ring l (ideal_pow l m (SUC n)))))
              ==> !y. y IN ring_carrier rr /\ th y = ring_0 t
                      ==> ps y =
                          ring_0(dual_numbers_ring
                                   (quotient_ring l (ideal_pow l m (SUC n)))))
        ==> finite_length_module l
              (quotient_module
                (hom_module l
                  (cotangent_module l (rr,h) (x0 o th),
                   quotient_module (ring_module l) (ideal_pow l m (SUC n))))
                {f | f IN group_carrier
                           (FST(hom_module l
                             (cotangent_module l (rr,h) (x0 o th),
                              quotient_module (ring_module l)
                                (ideal_pow l m (SUC n))))) /\
                     !z. z IN
                         {right_coset
                           (subgroup_generated (ring_additive_group rr)
                              (ring_kernel(rr,l) (x0 o th)))
                           (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2)
                           y |y|
                          y IN ring_kernel(rr,l) (x0 o th) /\
                          th y IN ideal_pow t (ring_kernel(t,l) x0) 2}
                         ==> f z =
                             group_id(FST(quotient_module (ring_module l)
                                            (ideal_pow l m (SUC n))))}) /\
            module_length l
              (quotient_module
                (hom_module l
                  (cotangent_module l (rr,h) (x0 o th),
                   quotient_module (ring_module l) (ideal_pow l m (SUC n))))
                {f | f IN group_carrier
                           (FST(hom_module l
                             (cotangent_module l (rr,h) (x0 o th),
                              quotient_module (ring_module l)
                                (ideal_pow l m (SUC n))))) /\
                     !z. z IN
                         {right_coset
                           (subgroup_generated (ring_additive_group rr)
                              (ring_kernel(rr,l) (x0 o th)))
                           (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2)
                           y |y|
                          y IN ring_kernel(rr,l) (x0 o th) /\
                          th y IN ideal_pow t (ring_kernel(t,l) x0) 2}
                         ==> f z =
                             group_id(FST(quotient_module (ring_module l)
                                            (ideal_pow l m (SUC n))))}) <=
            module_length l
              (quotient_module (ring_module l)
                 (ideal_generated l
                    {ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
                       (ring_sub l (ring_pow l a 2)
                          (ring_pow l (ring_add l (ring_of_num l q)
                                         (ring_1 l)) 2))}))`,

  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     (zip ["pid"; "loc"; "nf"; "max"; "hh"; "hth"; "onto"; "hx0"; "sec";
           "hrho"; "hsub"; "det1"; "triv"; "hsg"; "hgm"; "pp"; "pq"; "pneq";
           "pm"; "tame1"; "tame2"; "tr"; "dt"; "cst"; "star"]
          (CONJUNCTS th0))) THEN
  SUBGOAL_THEN `ring_ideal l (ideal_pow (l:L ring) m (SUC n))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (ring_of_num l q:L)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_OF_NUM_COPRIME_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC [`m:L->bool`; `p:num`] THEN
    ASM_SIMP_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(rr:R ring,l:L ring) ((x0:T->L) o (th:R->T)) /\
    (!c. c IN ring_carrier l ==> ((x0:T->L) o (th:R->T)) ((h:L->R) c) = c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:T ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg:H. gg IN group_carrier G ==> ring_matrix (rr:R ring) (rho gg:R^2^2)`
  ASSUME_TAC THENL
   [USE_THEN "hrho" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_inv G sg IN group_carrier (G:H group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix l
      (ring_matrix_map ((x0:T->L) o (th:R->T)) ((rho:H->R^2^2) sg)) /\
    ring_matrix l
      (ring_matrix_map ((x0:T->L) o (th:R->T))
         ((rho:H->R^2^2) (group_inv G sg))) /\
    ring_matrix_mul l
      (ring_matrix_map ((x0:T->L) o (th:R->T)) ((rho:H->R^2^2) sg))
      (ring_matrix_map (x0 o th) (rho (group_inv G sg))) = ring_matrix_1 l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `rr:R ring` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `rr:R ring` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`rr:R ring`; `l:L ring`; `(x0:T->L) o (th:R->T)`;
      `(rho:H->R^2^2) sg`; `(rho:H->R^2^2) (group_inv G sg)`]
     RING_MATRIX_MAP_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (rr:R ring) ((rho:H->R^2^2) sg)
        (rho (group_inv G sg)) = ring_matrix_1 rr`
    SUBST1_TAC THENL
     [USE_THEN "hrho" (fun th1 ->
        MP_TAC(SPECL [`sg:H`; `group_inv G sg:H`]
                 (MATCH_MP GROUP_HOMOMORPHISM_MUL th1)) THEN
        MP_TAC(CONJUNCT1(CONJUNCT2
                 (GEN_REWRITE_RULE I [group_homomorphism] th1)))) THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN MESON_TAC[];
      MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN

  MP_TAC(ISPECL
   [`G:H group`; `l:L ring`; `rr:R ring`; `h:L->R`; `(x0:T->L) o (th:R->T)`;
    `ideal_pow (l:L ring) m (SUC n)`; `rho:H->R^2^2`; `isub:H->bool`; `sg:H`;
    lam] COTANGENT_HOM_REPRESENTATION_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`l:L ring`; `m:L->bool`; `G:H group`; `isub:H->bool`; `sg:H`; `gm:H`;
    `p:num`; `q:num`; `SUC n`;
    `ring_matrix_map ((x0:T->L) o (th:R->T)) ((rho:H->R^2^2) sg)`;
    `ring_matrix_map ((x0:T->L) o (th:R->T))
       ((rho:H->R^2^2) (group_inv G sg))`;
    `a:L`; mk_icomb(`FST:A#B->A`,hm); mk_icomb(`SND:A#B->B`,hm); lam]
   MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOM_MODULE_VANISHING THEN
    ASM_SIMP_TAC[MODULE_COTANGENT_MODULE; MODULE_QUOTIENT_RING_MODULE] THEN
    MP_TAC(ISPECL
     [`l:L ring`; `rr:R ring`; `h:L->R`; `(x0:T->L) o (th:R->T)`]
     COTANGENT_MODULE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    X_GEN_TAC `x:(R->bool)->(L->bool)` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_pow (l:L ring) m (SUC n)`]
      QUOTIENT_RING_MODULE_OPERATIONS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th1))]) THEN
    GEN_REWRITE_TAC I [IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MP_TAC(ISPECL
     [`G:H group`; `l:L ring`; `rr:R ring`; `h:L->R`; `t:T ring`; `th:R->T`;
      `x0:T->L`; `rho:H->R^2^2`; `isub:H->bool`;
      `ideal_pow (l:L ring) m (SUC n)`; `x:(R->bool)->(L->bool)`]
     COTANGENT_FUNCTION_VANISHES_INERTIA_REP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The bound: the level bounds for all n, put together.                      *)
(* ------------------------------------------------------------------------- *)

let LENGTH_COTANGENT_LE_ADD_INSERT_REP = prove
 (`!(G:H group) (l:L ring) m (rr:R ring) (h:L->R) (t:T ring) (ht:L->T)
   (th:R->T) (x0:T->L) (rho:H->R^2^2) isub sg (gm:num->H) p q a.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        noetherian_ring rr /\ ring_homomorphism(l,rr) h /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(rr,t) th /\
        IMAGE th (ring_carrier rr) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> th(h c) = ht c) /\
        ring_homomorphism(t,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(ht c) = c) /\
        group_homomorphism (G,general_linear_group rr) rho /\
        isub subgroup_of G /\
        (!s. s IN isub ==> ring_matrix_det rr (rho s) = ring_1 rr) /\
        (!s. s IN isub ==> ring_matrix_map (x0 o th) (rho s) = ring_matrix_1 l)
          /\
        sg IN group_carrier G /\ (!n. gm n IN isub) /\
        prime p /\ prime q /\ ~(p = q) /\ ring_of_num l p IN m /\
        (!i s. s IN isub
               ==> ?w. w IN isub /\
                       group_pow G w (p EXP i) =
                       group_mul G
                         (group_mul G (group_mul G sg s) (group_inv G sg))
                         (group_inv G (group_pow G s q))) /\
        (!n s. s IN isub
               ==> ?j x w. x IN isub /\ w IN isub /\
                           s = group_mul G
                                 (group_mul G (group_pow G (gm n) j)
                                    (group_pow G x (p EXP (SUC n))))
                                 (group_pow G w (p EXP (SUC n)))) /\
        ring_matrix_trace l (ring_matrix_map (x0 o th) (rho sg)) = a /\
        ring_matrix_det l (ring_matrix_map (x0 o th) (rho sg)) = ring_of_num l
          q /\
        ~((ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
             (ring_sub l (ring_pow l a 2)
                (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2))) =
          ring_0 l) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!c. c IN ring_carrier l ==> SND(ps(h c)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            (!gg s. gg IN group_carrier G /\ s IN isub
                    ==> ring_matrix_map ps
                          (rho(group_mul G (group_mul G gg s) (group_inv G
                            gg))) =
                        ring_matrix_1 (dual_numbers_ring (quotient_ring l
                          (ideal_pow l m (SUC n)))))
            ==> !y. y IN ring_carrier rr /\ th y = ring_0 t
                    ==> ps y = ring_0 (dual_numbers_ring (quotient_ring l
                      (ideal_pow l m (SUC n))))) /\
        finite_length_module l (cotangent_module l (t,ht) x0)
        ==> finite_length_module l (cotangent_module l (rr,h) (x0 o th)) /\
            module_length l (cotangent_module l (rr,h) (x0 o th)) <=
            module_length l (cotangent_module l (t,ht) x0) +
            module_length l
              (quotient_module (ring_module l) (ideal_generated l {(ring_mul l
                (ring_sub l (ring_of_num l q) (ring_1 l))
               (ring_sub l (ring_pow l a 2)
                  (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l))
                    2)))}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     (zip ["pid"; "loc"; "nf"; "max"; "noe"; "hh"; "hht"; "hth"; "onto";
           "tri"; "hx0"; "sect"; "hrho"; "hsub"; "det1"; "triv"; "hsg";
           "hgm"; "pp"; "pq"; "pneq"; "pm"; "tame1"; "tame2"; "tr"; "dt";
           "cst"; "star"; "fin"] (CONJUNCTS th0))) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l ==> (x0:T->L)((th:R->T)((h:L->R) c)) = c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS THEN
  EXISTS_TAC `m:L->bool` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`G:H group`; `l:L ring`; `m:L->bool`; `rr:R ring`; `h:L->R`; `t:T ring`;
    `th:R->T`; `x0:T->L`; `rho:H->R^2^2`; `isub:H->bool`; `sg:H`;
    `(gm:num->H) n`; `p:num`; `q:num`; `a:L`; `n:num`]
   LEVEL_QUOTIENT_LENGTH_LE_INSERT_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "hgm" (ACCEPT_TAC o SPEC `n:num`);
      USE_THEN "tame1" (ACCEPT_TAC o SPEC `SUC n`);
      USE_THEN "tame2" (ACCEPT_TAC o SPEC `n:num`);
      USE_THEN "star" (ACCEPT_TAC o SPEC `n:num`)];
    DISCH_THEN ACCEPT_TAC]);;

the_interface := rungbound_insert_saved_interface;;
type_invention_error := rungbound_insert_saved_tie;;
