(* ========================================================================= *)
(* cbd_inert_hyperbolic.ml -- hyperbolic elements in the proof of the        *)
(* fundamental lemma for the spherical Hecke algebra of GL2 at an inert      *)
(* unramified place (Langlands-Tunnell).                                     *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*  UNRAMIFIED_TWISTED_INDEX: in the setting (IN) of cbd_inert_defs.ml, for  *)
(*    c in R' whose norm (the product of the s'^i c, i < n) is the image of  *)
(*    c0 <> 1 in R: the map L = s' - c is injective on R' and the index of   *)
(*    L(R') in R' is the cardinal of R/(1 - c0)R.                            *)
(*  UNRAMIFIED_DIAGONAL_NORM: diag(a,b) with valuations divisible by n is    *)
(*    the twisted norm of a diagonal matrix over K'.                         *)
(*  GL2_ORBITAL_INTEGRAL_DIAGONAL: for a spherical Hecke function psi and    *)
(*    c = x diag(a,b) x^-1 with b/a = h c0 integral, a <> b, the orbital     *)
(*    integral of psi at c is #(R/(1 - c0)R) times the constant term of psi  *)
(*    at (val a, val b), divided by the measure of the stabilizer of x U in  *)
(*    the centralizer.                                                       *)
(*  UNRAMIFIED_TWISTED_ORBITAL_INTEGRAL_DIAGONAL: the twisted companion: if  *)
(*    the twisted norm of d is the image of such a c then val a = n m1,      *)
(*    val b = n m2 and the twisted orbital integral at d is the same index   *)
(*    times the constant term of psi at (m1,m2) over the measure of the      *)
(*    stabilizer of (j x) U' in the twisted centralizer.                     *)
(*                                                                           *)
(* Route.                                                                    *)
(*  Index. With t the inverse of s' and Lam z = t(c z), the sum M of the     *)
(*  powers Lam^k, k < n, satisfies M - Lam M = 1 - N(c), so Q = M o t is a   *)
(*  right quasi-inverse: L(Q z) = (1 - N c) z (CBDY_TWISTED_DIFFERENCE_      *)
(*  SECTION). L is injective since s' z = c z gives z = N(c) z. By the       *)
(*  independence of the iterates of the residue automorphism (lattice_       *)
(*  twisted_count.ml) Q takes a unit value w = Q z0; then s' w = c w modulo  *)
(*  1 - c0, every v with L v in (1 - c0)R' is j'(r) w modulo (1 - c0)R'      *)
(*  (elements fixed modulo p^m come from R: CBDY_UNRAMIFIED_FIXED_MOD), and  *)
(*  r |-> j'(r) z0 induces an isomorphism of R/(1 - c0)R onto R'/L(R').      *)
(*  Norms. Every unit of R is the norm of a unit of R' by successive         *)
(*  approximation (residue norm onto, an element of trace 1, N(1 + p^i x) =  *)
(*  1 + p^i Tr x modulo p^(i+1)) and the completeness of R'.                 *)
(*  Orbital integrals. One theorem for a twisted datum (CBDY_GL2_TWISTED_    *)
(*  ORBITAL_INTEGRAL_DIAGONAL): at d = x diag(a,b) f(x)^-1 the twisted       *)
(*  centralizer is x {diag(t1,t2), t fixed by f} x^-1; the theorem           *)
(*  TWISTED_ORBITAL_INTEGRAL_ORBIT_SUM of cbd_inert_orbits.ml is applied     *)
(*  with the lattice Z = x {diag(p^i,p^j)} x^-1 and the points x n(z);       *)
(*  (x n(z))^-1 d f(x n(z)) = diag(a,b) n(L z) with L = f - b/a, and L is    *)
(*  bijective on K with L(R) of index iota in R, which gives iota times the  *)
(*  constant term. The plain statement is the case f = identity; the         *)
(*  twisted one follows with the index lemma and "an element with diagonal   *)
(*  norm is diagonal" (UNRAMIFIED_NORM_DIAGONAL).                            *)
(* ========================================================================= *)

let cbd_inert_hyperbolic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "FLT/lattice_unit_orbital.ml";;
type_invention_error := false;;
needs "FLT/twistedorbital.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_orbits.ml";;
type_invention_error := true;;

let cbd_inert_hyperbolic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Instantiate the labelled assumption and apply the tactic (a rewriting     *)
(* with the assumptions) to the instance while the assumption itself is      *)
(* withdrawn: otherwise it rewrites its own instance to T.                   *)
(* ------------------------------------------------------------------------- *)

let CBDY_INST_THEN lab tms (tac:tactic) =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN tac THEN LABEL_TAC lab th);;

(* ------------------------------------------------------------------------- *)
(* ASM_SIMP_TAC without the conditional rewrites "P ==> v = t" whose left    *)
(* side is a universally quantified variable (injectivity statements among   *)
(* the assumptions): the simplifier tries such a rewrite at every subterm of *)
(* the type of v, which is very slow and can loop.                           *)
(* ------------------------------------------------------------------------- *)

let CBDY_SIMP_TAC thl =
  let rec parts bvs th =
    let tm = concl th in
    if is_forall tm then
      let v = variant (thm_frees th) (bndvar(rand tm)) in
      map (GEN v) (parts (v::bvs) (SPEC v th))
    else if is_imp tm then
      map (DISCH (lhand tm)) (parts bvs (UNDISCH th))
    else if is_conj tm then
      parts bvs (CONJUNCT1 th) @ parts bvs (CONJUNCT2 th)
    else if is_eq tm && mem (lhand tm) bvs then []
    else [th] in
  ASSUM_LIST(fun asl ->
    SIMP_TAC(itlist (fun th l -> parts [] th @ l) asl thl));;

(* ------------------------------------------------------------------------- *)
(* EXPAND_TAC that only uses a genuine abbreviation "t = v" (v not free in   *)
(* t): assumptions such as "f v = v" also end in the variable v.             *)
(* ------------------------------------------------------------------------- *)

let CBDY_EXPAND_TAC s =
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if is_var r && fst(dest_var r) = s && not(free_in r l)
    then SUBST1_TAC(SYM th) else failwith "CBDY_EXPAND_TAC") THEN
  BETA_TAC;;

(* ------------------------------------------------------------------------- *)
(* Remove the abbreviation "t = v" of the variable called s, replacing v by  *)
(* t everywhere (after EXPAND_TAC the rewriting tactics that use the         *)
(* assumptions fold t back to v).                                            *)
(* ------------------------------------------------------------------------- *)

let CBDY_UNABBREV_TAC s =
  FIRST_X_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if is_var r && fst(dest_var r) = s && not(free_in r l)
    then SUBST_ALL_TAC(SYM th) else failwith "CBDY_UNABBREV_TAC") THEN
  BETA_TAC;;

(* ------------------------------------------------------------------------- *)
(* Prove an equation in a ring from the given equations by RING_RULE; the    *)
(* carrier conditions are taken from the assumptions.                        *)
(* ------------------------------------------------------------------------- *)

let CBDY_RING_TAC ths =
  MAP_EVERY MP_TAC ths THEN
  W(fun (asl,w) ->
      let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE
      (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
       REPEAT CONJ_TAC THEN RING_CARRIER_TAC));;

(* The same with the assumptions that are equations containing one of the   *)
(* given terms.                                                              *)

let CBDY_RING_ASM_TAC vs =
  ASSUM_LIST(fun asl ->
    CBDY_RING_TAC(filter (fun th ->
      is_eq(concl th) && exists (fun v -> free_in v (concl th)) vs) asl));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

let CBDY_RING_SUM_TELESCOPE_LT = prove
 (`!(r:A ring) (g:num->A) n.
        (!i. g i IN ring_carrier r)
        ==> ring_sum r {i | i < n} (\i. ring_sub r (g i) (g(SUC i))) =
            ring_sub r (g 0) (g n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG_LT; RING_SUB; RING_SUB_REFL] THEN
  MATCH_MP_TAC(RING_RULE
   `!a b c:A. ring_add r (ring_sub r a b) (ring_sub r b c) =
              ring_sub r a c`) THEN
  ASM_REWRITE_TAC[]);;

let CBDY_RING_PRODUCT_LT_ROTATE = prove
 (`!(r:A ring) (v:num->A) (n:num).
        (!i. v i IN ring_carrier r) /\ v n = v 0
        ==> ring_product r {i | i < n} (\i. v(SUC i)) =
            ring_product r {i | i < n} v`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[CONJUNCT1 NUMSEG_CLAUSES_LT; CONJUNCT1 RING_PRODUCT_CLAUSES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ring_product r {i | i < SUC m} (v:num->A) =
        ring_mul r (v 0) (ring_product r {i | i < m} (\i. v(SUC i)))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[NUMSEG_CLAUSES_LT; CONJUNCT1 RING_PRODUCT_CLAUSES] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY];
      ALL_TAC] THEN
    REWRITE_TAC[SPEC `SUC m` (CONJUNCT2 NUMSEG_CLAUSES_LT)] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 LT_REFL] THEN
    REWRITE_TAC[SPEC `m:num` (CONJUNCT2 NUMSEG_CLAUSES_LT)] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 LT_REFL] THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(ISPEC `r:A ring` RING_MUL_AC))) THEN
    ASM_REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2 NUMSEG_CLAUSES_LT] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]);;

let CBDY_RING_PRODUCT_ONE_PLUS = prove
 (`!(r:A ring) (a:A) (x:K->A) (s:K->bool).
        FINITE s /\ a IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> ?c. c IN ring_carrier r /\
                ring_product r s
                  (\i. ring_add r (ring_1 r) (ring_mul r a (x i))) =
                ring_add r
                  (ring_add r (ring_1 r) (ring_mul r a (ring_sum r s x)))
                  (ring_mul r (ring_mul r a a) c)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; RING_0;
                 RING_MUL_RZERO; RING_ADD_RZERO; RING_1; RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_add r (ring_add r c (ring_mul r ((x:K->A) k) (ring_sum r s x)))
               (ring_mul r a (ring_mul r (x k) c))` THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; RING_ADD; RING_MUL;
               RING_1; RING_SUM] THEN
  MATCH_MP_TAC(RING_RULE
   `!a y z c:A.
        ring_mul r (ring_add r (ring_1 r) (ring_mul r a y))
          (ring_add r (ring_add r (ring_1 r) (ring_mul r a z))
                      (ring_mul r (ring_mul r a a) c)) =
        ring_add r
          (ring_add r (ring_1 r) (ring_mul r a (ring_add r y z)))
          (ring_mul r (ring_mul r a a)
             (ring_add r (ring_add r c (ring_mul r y z))
                         (ring_mul r a (ring_mul r y c))))`) THEN
  ASM_SIMP_TAC[RING_SUM]);;

(* The quotient of a group by the preimage of a normal subgroup under a      *)
(* homomorphism that is onto modulo that subgroup.                           *)
let CBDY_QUOTIENT_GROUP_ISOMORPHIC_PREIMAGE = prove
 (`!(G:A group) (G':B group) (f:A->B) n'.
        group_homomorphism(G,G') f /\ n' normal_subgroup_of G' /\
        (!y. y IN group_carrier G'
             ==> ?x. x IN group_carrier G /\ group_div G' y (f x) IN n')
        ==> quotient_group G {x | x IN group_carrier G /\ f x IN n'}
            isomorphic_group quotient_group G' n'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (f:A->B) x IN group_carrier G'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,G') (f:A->B)` THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_epimorphism(G,quotient_group G' n')
      (right_coset G' n' o (f:A->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_epimorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `G':B group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; o_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(f:A->B) x` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; o_THM] THEN
      SUBGOAL_THEN
       `?x:A. x IN group_carrier G /\ group_div G' y ((f:A->B) x) IN n'`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[group_kernel; o_THM; QUOTIENT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

(* A transversal of a normal subgroup of finite index.                       *)
let CBDY_QUOTIENT_GROUP_TRANSVERSAL = prove
 (`!(G:A group) n.
        n normal_subgroup_of G /\ FINITE(group_carrier(quotient_group G n))
        ==> ?t. FINITE t /\
                CARD t = CARD(group_carrier(quotient_group G n)) /\
                t SUBSET group_carrier G /\
                (!x. x IN group_carrier G
                     ==> ?y. y IN t /\ group_div G x y IN n) /\
                (!x y. x IN t /\ y IN t /\ group_div G x y IN n ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  UNDISCH_TAC `FINITE(group_carrier(quotient_group G (n:A->bool)))` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN DISCH_TAC THEN
  ABBREV_TAC
   `rep = \c. @x:A. x IN group_carrier G /\ right_coset G n x = c` THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> rep(right_coset G n x) IN group_carrier G /\
              right_coset G n (rep(right_coset G n x)) = right_coset G n x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (rep:(A->bool)->A)
          {right_coset G n x | x | (x:A) IN group_carrier G}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_IN_IMAGE; EXISTS_IN_GSPEC] THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RIGHT_COSET_EQ];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[RIGHT_COSET_EQ]]);;

let CBDY_RING_HOMOMORPHISM_ITER_INDEPENDENT = prove
 (`!(L:C ring) (f:C->C) (n:num) (u:num->C).
        field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
        (!i j. i < n /\ j < n /\
               (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
               ==> i = j) /\
        (!i. u i IN ring_carrier L) /\ ~(u 0 = ring_0 L)
        ==> ?x. x IN ring_carrier L /\
                ~(ring_sum L {i | i < n}
                    (\i. ring_mul L (u i) (ITER i f x)) = ring_0 L)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`; `ring_1 L:C`; `ring_0 L:C`;
                 `u:num->C`; `(\i. ring_0 L):num->C`]
    RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO;
               RING_SUM] THEN
  ASM_REWRITE_TAC[]);;

let CBDY_RING_DIVIDES_MUL_UNIT = prove
 (`!(r:A ring) a u x.
        a IN ring_carrier r /\ ring_unit r u
        ==> (ring_divides r (ring_mul r a u) x <=> ring_divides r a x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN EQ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] RING_DIVIDES_TRANS) THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_unit r (u:A)` THEN
  REWRITE_TAC[ring_unit; ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  EXISTS_TAC `ring_mul r v y:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(SPECL [`a:A`; `u:A`; `v:A`; `y:A`] (RING_RULE
   `!a u v y:A.
        ring_mul r u v = ring_1 r
        ==> ring_mul r a y = ring_mul r (ring_mul r a u) (ring_mul r v y)`))
  THEN ASM_REWRITE_TAC[]);;

let CBDY_RING_ITER_HOM = prove
 (`!(r:A ring) (s:A->A).
        ring_homomorphism(r,r) s
        ==> (!k. ring_homomorphism(r,r) (ITER k s)) /\
            (!k x. x IN ring_carrier r ==> ITER k s x IN ring_carrier r) /\
            (!k x y. x IN ring_carrier r /\ y IN ring_carrier r
                     ==> ITER k s (ring_mul r x y) =
                         ring_mul r (ITER k s x) (ITER k s y)) /\
            (!k x y. x IN ring_carrier r /\ y IN ring_carrier r
                     ==> ITER k s (ring_add r x y) =
                         ring_add r (ITER k s x) (ITER k s y)) /\
            (!k x y. x IN ring_carrier r /\ y IN ring_carrier r
                     ==> ITER k s (ring_sub r x y) =
                         ring_sub r (ITER k s x) (ITER k s y)) /\
            (!k. ITER k s (ring_1 r) = ring_1 r) /\
            (!k. ITER k s (ring_0 r) = ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL;
                RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB;
                RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]);;

let CBDY_RING_DIVIDES_PRODUCT_SUB = prove
 (`!(r:A ring) d (a:K->A) (b:K->A) s.
        FINITE s /\ d IN ring_carrier r /\
        (!i. i IN s
             ==> a i IN ring_carrier r /\ b i IN ring_carrier r /\
                 ring_divides r d (ring_sub r (a i) (b i)))
        ==> ring_divides r d
              (ring_sub r (ring_product r s a) (ring_product r s b))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `(d:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUB_REFL; RING_1;
                 RING_DIVIDES_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r ((a:K->A) k) (ring_product r s a))
               (ring_mul r (b k) (ring_product r s b)) =
    ring_add r
      (ring_mul r (a k)
         (ring_sub r (ring_product r s a) (ring_product r s b)))
      (ring_mul r (ring_sub r (a k) (b k)) (ring_product r s b))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!x y u v:A.
        ring_sub r (ring_mul r x u) (ring_mul r y v) =
        ring_add r (ring_mul r x (ring_sub r u v))
                   (ring_mul r (ring_sub r x y) v)`) THEN
    ASM_REWRITE_TAC[RING_PRODUCT];
    MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[RING_PRODUCT]]]);;

(* The norm along the iterates of s is multiplicative.                       *)
let CBDY_RING_NORM_MUL = prove
 (`!(r:A ring) (s:A->A) n x y.
        ring_homomorphism(r,r) s /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_product r {i | i < n} (\i. ITER i s (ring_mul r x y)) =
            ring_mul r (ring_product r {i | i < n} (\i. ITER i s x))
                       (ring_product r {i | i < n} (\i. ITER i s y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_RING_ITER_HOM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\i. ITER i (s:A->A) x`; `\i. ITER i (s:A->A) y`;
    `{i:num | i < n}`] RING_PRODUCT_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[]);;

(* The norm is fixed by s when s has order dividing n.                       *)
let CBDY_RING_NORM_FIXED = prove
 (`!(r:A ring) (s:A->A) n y.
        ring_homomorphism(r,r) s /\
        (!x. x IN ring_carrier r ==> ITER n s x = x) /\
        y IN ring_carrier r
        ==> s(ring_product r {i | i < n} (\i. ITER i s y)) =
            ring_product r {i | i < n} (\i. ITER i s y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_RING_ITER_HOM) THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT th) o lhand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `\i. ITER i (s:A->A) y`; `n:num`]
    CBDY_RING_PRODUCT_LT_ROTATE) THEN
  ASM_SIMP_TAC[ITER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[o_THM; ITER]);;

(* The norm of 1 + a x for a fixed by s is 1 + a trace(x) modulo a^2.        *)
let CBDY_RING_NORM_ONE_PLUS = prove
 (`!(r:A ring) (s:A->A) n a x.
        ring_homomorphism(r,r) s /\
        a IN ring_carrier r /\ s a = a /\ x IN ring_carrier r
        ==> ?c. c IN ring_carrier r /\
                ring_product r {i | i < n}
                  (\i. ITER i s (ring_add r (ring_1 r) (ring_mul r a x))) =
                ring_add r
                  (ring_add r (ring_1 r)
                     (ring_mul r a (ring_sum r {i | i < n} (\i. ITER i s x))))
                  (ring_mul r (ring_mul r a a) c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_RING_ITER_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `\i. ITER i (s:A->A) x`;
                 `{i:num | i < n}`] CBDY_RING_PRODUCT_ONE_PLUS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL; ITER_FIXPOINT]);;

(* The trace is linear over the elements fixed by s.                         *)
let CBDY_RING_TRACE_LMUL = prove
 (`!(r:A ring) (s:A->A) n g x.
        ring_homomorphism(r,r) s /\
        g IN ring_carrier r /\ s g = g /\ x IN ring_carrier r
        ==> ring_sum r {i | i < n} (\i. ITER i s (ring_mul r g x)) =
            ring_mul r g (ring_sum r {i | i < n} (\i. ITER i s x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_RING_ITER_HOM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\i. ITER i (s:A->A) x`; `g:A`; `{i:num | i < n}`]
   RING_SUM_LMUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[ITER_FIXPOINT]);;

(* Norms of elements congruent modulo a fixed element are congruent.         *)
let CBDY_RING_NORM_CONGRUENT = prove
 (`!(r:A ring) (s:A->A) n d x y.
        ring_homomorphism(r,r) s /\
        d IN ring_carrier r /\ s d = d /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_divides r d (ring_sub r x y)
        ==> ring_divides r d
              (ring_sub r (ring_product r {i | i < n} (\i. ITER i s x))
                          (ring_product r {i | i < n} (\i. ITER i s y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_RING_ITER_HOM) THEN
  MATCH_MP_TAC CBDY_RING_DIVIDES_PRODUCT_SUB THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_divides r (ITER i (s:A->A) d) (ITER i s (ring_sub r x y))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ITER_FIXPOINT]]);;

(* An element whose norm is a unit is a unit.                                *)
let CBDY_RING_NORM_UNIT_IMP_UNIT = prove
 (`!(r:A ring) (s:A->A) n y.
        0 < n /\ y IN ring_carrier r /\
        ring_unit r (ring_product r {i | i < n} (\i. ITER i s y))
        ==> ring_unit r y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_DIVISOR THEN
  EXISTS_TAC `ring_product r {i | i < n} (\i. ITER i (s:A->A) y)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `\i. ITER i (s:A->A) y`; `{0}`;
                 `{i:num | i < n}`] RING_DIVIDES_PRODUCT_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; SING_SUBSET; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_PRODUCT_SING; ITER]);;

(* ========================================================================= *)
(* The setting (IN): the index theorem.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The setting (IN): basic consequences.                                     *)
(* ------------------------------------------------------------------------- *)

let CBDY_ITER_INVERSE = prove
 (`!(s:A->A) (t:A->A) c.
        (!x. x IN c ==> s x IN c) /\ (!x. x IN c ==> t(s x) = x)
        ==> !k x. x IN c ==> ITER k t (ITER k s x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k x:A. x IN c ==> ITER k s x IN c` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[ITER]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT2 ITER] THEN
  GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 ITER_ALT] THEN
  ASM_SIMP_TAC[]);;

let CBDY_UNRAMIFIED_BASICS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n
        ==> integral_domain R /\ integral_domain R' /\
            ring_homomorphism(R,R') j' /\
            (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\ j' x = j' y
                   ==> x = y) /\
            ring_homomorphism(R',R') s' /\
            (?t. ring_homomorphism(R',R') t /\
                 (!x. x IN ring_carrier R' ==> t(s' x) = x) /\
                 (!x. x IN ring_carrier R' ==> s'(t x) = x) /\
                 (!x. x IN ring_carrier R' ==> ITER n t x = x) /\
                 (!r. r IN ring_carrier R ==> t(j' r) = j' r)) /\
            p IN ring_carrier R /\ j' p IN ring_carrier R' /\
            ~(j' p = ring_0 R') /\ s'(j' p) = j' p /\ 0 < n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unramified_cyclic_dvr_extension] THEN
  REWRITE_TAC[lattice_integral_hom; lattice_integral_aut; ring_automorphism;
              ring_isomorphism; ring_isomorphisms] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_monomorphism] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:B) IN ring_carrier R /\ (j':B->D) p IN ring_carrier R' /\
    ~(j' p = ring_0 R')`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier R /\ y IN ring_carrier R /\ (j':B->D) x = j' y
          ==> x = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(MP_TAC o SPEC `ring_1 K:A`) THEN REWRITE_TAC[RING_1] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; field];
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:B->A) x = h y` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                   `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `g':D->D` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier R' ==> (s':D->D) x IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s':D->D`; `g':D->D`; `ring_carrier(R':D ring)`]
    CBDY_ITER_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* A twisted geometric series: for an automorphism s of finite order n with  *)
(* inverse t and Lam z = t(c z), the sum M of the powers of Lam satisfies    *)
(* M - Lam M = 1 - N(c); so s - c has the right quasi-inverse M o t.         *)
(* ------------------------------------------------------------------------- *)

let CBDY_TWISTED_TELESCOPE = prove
 (`!(r:A ring) (t:A->A) (c:A) (g:num->A) n.
        ring_homomorphism(r,r) t /\ c IN ring_carrier r /\
        (!k. g k IN ring_carrier r) /\
        (!k. t(ring_mul r c (g k)) = g(SUC k))
        ==> ring_sub r (ring_sum r {k | k < n} g)
                       (t(ring_mul r c (ring_sum r {k | k < n} g))) =
            ring_sub r (g 0) (g n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:A->A)(ring_mul r c (ring_sum r {k | k < n} g)) =
    ring_sum r {k | k < n} (\k. g(SUC k))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o
      rand o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[CBDY_RING_SUM_TELESCOPE_LT]);;

let CBDY_TWISTED_GEOMETRIC_SUM = prove
 (`!(r:A ring) (s:A->A) (t:A->A) (c:A) (n:num) (z:A).
        ring_homomorphism(r,r) s /\ ring_homomorphism(r,r) t /\
        (!x. x IN ring_carrier r ==> t(s x) = x) /\
        (!x. x IN ring_carrier r ==> ITER n t x = x) /\
        c IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_sub r
              (ring_sum r {k | k < n}
                (\k. ITER k t (ring_mul r z
                       (ring_product r {i | i < k} (\i. ITER i s c)))))
              (t(ring_mul r c
                  (ring_sum r {k | k < n}
                    (\k. ITER k t (ring_mul r z
                           (ring_product r {i | i < k}
                              (\i. ITER i s c))))))) =
            ring_sub r z
              (ring_mul r z (ring_product r {i | i < n} (\i. ITER i s c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k x:A. x IN ring_carrier r
            ==> ITER k s x IN ring_carrier r /\ ITER k t x IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_ITER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->A`; `t:A->A`; `ring_carrier(r:A ring)`]
    CBDY_ITER_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `t:A->A`; `c:A`;
    `\k. ITER k (t:A->A) (ring_mul r z
           (ring_product r {i | i < k} (\i. ITER i (s:A->A) c)))`;
    `n:num`] CBDY_TWISTED_TELESCOPE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT] THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[CONJUNCT2 ITER] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES_NUMSEG_LT] THEN
    MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `ITER k (t:A->A)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ITER] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_PRODUCT] THEN
    MATCH_MP_TAC(RING_RULE
     `!a b d:A. ring_mul r d (ring_mul r a b) =
                ring_mul r a (ring_mul r b d)`) THEN
    ASM_SIMP_TAC[RING_PRODUCT];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ITER; RING_PRODUCT_CLAUSES_NUMSEG_LT] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL; RING_PRODUCT]]);;

let CBDY_TWISTED_DIFFERENCE_SECTION = prove
 (`!(r:A ring) (s:A->A) (t:A->A) (c:A) (n:num) (z:A).
        ring_homomorphism(r,r) s /\ ring_homomorphism(r,r) t /\
        (!x. x IN ring_carrier r ==> t(s x) = x) /\
        (!x. x IN ring_carrier r ==> s(t x) = x) /\
        (!x. x IN ring_carrier r ==> ITER n t x = x) /\
        c IN ring_carrier r /\ z IN ring_carrier r /\
        s(ring_product r {i | i < n} (\i. ITER i s c)) =
        ring_product r {i | i < n} (\i. ITER i s c)
        ==> ring_sub r
              (s(ring_sum r {k | k < n}
                  (\k. ITER k t (ring_mul r (t z)
                         (ring_product r {i | i < k} (\i. ITER i s c))))))
              (ring_mul r c
                (ring_sum r {k | k < n}
                  (\k. ITER k t (ring_mul r (t z)
                         (ring_product r {i | i < k} (\i. ITER i s c)))))) =
            ring_mul r
              (ring_sub r (ring_1 r)
                 (ring_product r {i | i < n} (\i. ITER i s c))) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A->A) z IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->A`; `t:A->A`; `c:A`; `n:num`;
                 `(t:A->A) z`] CBDY_TWISTED_GEOMETRIC_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v:A = ring_sum r {k | k < n}
            (\k. ITER k t (ring_mul r (t z)
                   (ring_product r {i | i < k} (\i. ITER i (s:A->A) c))))` THEN
  ABBREV_TAC `N:A = ring_product r {i | i < n} (\i. ITER i (s:A->A) c)` THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier r /\ (N:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["v"; "N"] THEN REWRITE_TAC[RING_SUM; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A)(ring_mul r c v) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `s:A->A`) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!z N:A. ring_sub r z (ring_mul r z N) =
            ring_mul r (ring_sub r (ring_1 r) N) z`) THEN
  ASM_REWRITE_TAC[]);;

let CBDY_TWISTED_EIGEN_ITER = prove
 (`!(r:A ring) (s:A->A) (c:A) (z:A).
        ring_homomorphism(r,r) s /\ c IN ring_carrier r /\
        z IN ring_carrier r /\ s z = ring_mul r c z
        ==> !k. ITER k s z =
                ring_mul r (ring_product r {i | i < k} (\i. ITER i s c)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k x:A. x IN ring_carrier r ==> ITER k s x IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_ITER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ITER; RING_PRODUCT_CLAUSES_NUMSEG_LT; RING_MUL_LID];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 ITER_ALT] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `ITER k (s:A->A)`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ITER] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES_NUMSEG_LT] THEN
  MATCH_MP_TAC(RING_RULE
   `!a b z:A. ring_mul r a (ring_mul r b z) =
              ring_mul r (ring_mul r b a) z`) THEN
  ASM_SIMP_TAC[RING_PRODUCT]);;

(* A sum of coefficients times the iterates of a ring homomorphism t of a    *)
(* discrete valuation ring R whose induced map on the residue field has      *)
(* exact order n takes a unit value if the coefficient of t^0 is 1.          *)
let CBDY_RESIDUE_SEMILINEAR_UNIT = prove
 (`!(R:D ring) (q:D) (t:D->D) (g:(D->bool)->(D->bool)) (a:num->D) n.
        DVR R /\ ring_irreducible R q /\ ring_homomorphism(R,R) t /\ 0 < n /\
        ring_homomorphism(quotient_ring R (ideal_generated R {q}),
                          quotient_ring R (ideal_generated R {q})) g /\
        (!r. r IN ring_carrier R
             ==> g(ring_coset R (ideal_generated R {q}) r) =
                 ring_coset R (ideal_generated R {q}) (t r)) /\
        (!i k. i < n /\ k < n /\
               (!x. x IN ring_carrier(quotient_ring R (ideal_generated R {q}))
                    ==> ITER i g x = ITER k g x)
               ==> i = k) /\
        (!k. a k IN ring_carrier R) /\ a 0 = ring_1 R
        ==> ?y. y IN ring_carrier R /\
                ring_unit R
                  (ring_sum R {k | k < n}
                     (\k. ring_mul R (a k) (ITER k t y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:D ring`; `q:D`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[DVR; DVR_RESIDUE_NONZERO_IMP_UNIT]; ALL_TAC] THEN
  ABBREV_TAC `kq = quotient_ring R (ideal_generated R {q:D})` THEN
  ABBREV_TAC `cs = ring_coset R (ideal_generated R {q:D})` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!k x:D. x IN ring_carrier R ==> ITER k t x IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ITER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x:D. x IN ring_carrier R
            ==> (cs:D->D->bool)(ITER k t x) = ITER k g (cs x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ITER]; ALL_TAC] THEN
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN REWRITE_TAC[ITER] THEN
    FIRST_X_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(x:D) IN ring_carrier R`))]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kq:(D->bool) ring`; `g:(D->bool)->(D->bool)`; `n:num`;
                 `\k:num. (cs:D->D->bool) (a k)`]
    CBDY_RING_HOMOMORPHISM_ITER_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; field]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:D->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?y:D. y IN ring_carrier R /\ (cs:D->D->bool) y = x`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `q:D` THEN
  ASM_REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL [`R:D ring`; `kq:(D->bool) ring`; `cs:D->D->bool`;
                 `{k:num | k < n}`; `a:num->D`; `\k. ITER k (t:D->D) y`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN
  TRY(DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]));;

(* In the setting (IN): a right quasi-inverse Q of L = s' - c with           *)
(* L o Q = 1 - N(c), which takes a unit value.                               *)
let CBDY_UNRAMIFIED_TWISTED_SECTION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) c c0.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        c IN ring_carrier R' /\ c0 IN ring_carrier R /\
        ring_product R' {i | i < n} (\i. ITER i s' c) = j' c0
        ==> ?Q. (!z. z IN ring_carrier R'
                     ==> Q z IN ring_carrier R' /\
                         ring_sub R' (s'(Q z)) (ring_mul R' c (Q z)) =
                         ring_mul R' (ring_sub R' (ring_1 R') (j' c0)) z) /\
                (?z. z IN ring_carrier R' /\ ring_unit R' (Q z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  SUBGOAL_THEN
   `!k x:D. x IN ring_carrier R'
            ==> ITER k s' x IN ring_carrier R' /\
                ITER k t x IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ITER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z:D. ring_sum R' {k | k < n}
            (\k. ITER k (t:D->D) (ring_mul R' (t z)
                   (ring_product R' {i | i < k}
                      (\i. ITER i (s':D->D) c))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:D` THEN DISCH_TAC THEN REWRITE_TAC[RING_SUM] THEN
    MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `t:D->D`; `c:D`; `n:num`; `z:D`]
      CBDY_TWISTED_DIFFERENCE_SECTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `t:D->D`; `p:B`; `n:num`]
    LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:D` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s':D->D) x = x` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `e:(B->bool)->(D->bool)`
     (X_CHOOSE_THEN `g:(D->bool)->(D->bool)` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`R':D ring`; `(j':B->D) p`; `t:D->D`; `g:(D->bool)->(D->bool)`;
    `\k. ITER k (t:D->D)
          (ring_product R' {i | i < k} (\i. ITER i (s':D->D) c))`;
    `n:num`] CBDY_RESIDUE_SEMILINEAR_UNIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT] THEN
    REWRITE_TAC[ITER; RING_PRODUCT_CLAUSES_NUMSEG_LT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(s':D->D) y` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum R' {k | k < n}
      (\k. ITER k (t:D->D) (ring_mul R' y
             (ring_product R' {i | i < k} (\i. ITER i (s':D->D) c)))) =
    ring_sum R' {k | k < n}
      (\k. ring_mul R'
             (ITER k t (ring_product R' {i | i < k} (\i. ITER i s' c)))
             (ITER k t y))`
  SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R':D ring`; `R':D ring`; `ITER k (t:D->D)`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ITER] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_PRODUCT]) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_PRODUCT]);;

(* Pure ring lemmas (RING_RULE).                                             *)
let CBDY_RING_LEMMA_1 = RING_RULE
 `!(r:A ring) sx b q sy x y.
        sx IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r /\
        sy IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_sub r sx b = ring_mul r q sy /\
        ring_sub r x b = ring_mul r q y
        ==> ring_sub r sx x = ring_mul r q (ring_sub r sy y)`;;

let CBDY_RING_LEMMA_2 = RING_RULE
 `!(r:A ring) x b q y d.
        x IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r /\
        y IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r x b = ring_mul r q y
        ==> ring_sub r x (ring_add r b (ring_mul r q d)) =
            ring_mul r q (ring_sub r y d)`;;

(* If s fixes b and q and x = b + q y then s x - x = q (s y - y).            *)
let CBDY_RING_HOMOMORPHISM_FIXED_STEP = prove
 (`!(r:A ring) (s:A->A) x b q y.
        ring_homomorphism(r,r) s /\
        x IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r /\
        y IN ring_carrier r /\ s b = b /\ s q = q /\
        ring_sub r x b = ring_mul r q y
        ==> ring_sub r (s x) x = ring_mul r q (ring_sub r (s y) y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `(s:A->A) x IN ring_carrier r /\ s y IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `s:A->A` th)) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`)] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC CBDY_RING_LEMMA_1 THEN EXISTS_TAC `b:A` THEN
  ASM_REWRITE_TAC[]);;

(* In the setting (IN): elements of R' fixed by s' modulo a power of the     *)
(* uniformizer are congruent to elements of R.                               *)
let CBDY_UNRAMIFIED_FIXED_MOD_POW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n
        ==> !m x. x IN ring_carrier R' /\
                  ring_divides R' (ring_pow R' (j' p) m)
                                  (ring_sub R' (s' x) x)
                  ==> ?r. r IN ring_carrier R /\
                          ring_divides R' (ring_pow R' (j' p) m)
                                          (ring_sub R' x (j' r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->(D->bool)`
   (X_CHOOSE_THEN `f:(D->bool)->(D->bool)`
     (LABEL_TAC "desc" o last o CONJUNCTS))) THEN
  ABBREV_TAC `q = (j':B->D) p` THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier R ==> (j':B->D) r IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier R' ==> (s':D->D) x IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `x:D` THEN STRIP_TAC THEN EXISTS_TAC `ring_0 R:B` THEN
    ASM_SIMP_TAC[RING_0; ring_pow; RING_DIVIDES_1; RING_SUB];
    ALL_TAC] THEN
  X_GEN_TAC `x:D` THEN REWRITE_TAC[ring_pow] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_divides R' (q:D) (ring_sub R' (s' x) x)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_mul R' (q:D) (ring_pow R' q m)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_POW];
    ALL_TAC] THEN
  CBDY_INST_THEN "desc" [`x:D`] (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x1:D` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `x:D`; `(j':B->D) t0`; `q:D`;
                 `x1:D`] CBDY_RING_HOMOMORPHISM_FIXED_STEP) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `ring_divides R' (ring_mul R' q (ring_pow R' q m))
                    (ring_sub R' ((s':D->D) x) x)` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW; RING_SUB] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x1:D` o check (free_in `m:num` o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add R t0 (ring_mul R p r1):B` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL;
               MATCH_MP RING_HOMOMORPHISM_ADD
                (ASSUME `ring_homomorphism(R,R') (j':B->D)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(R,R') (j':B->D)`)] THEN
  MP_TAC(ISPECL [`R':D ring`; `x:D`; `(j':B->D) t0`; `q:D`; `x1:D`;
                 `(j':B->D) r1`] CBDY_RING_LEMMA_2) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL2 THEN ASM_REWRITE_TAC[]);;

(* The same modulo the image of any nonzero element of R.                    *)
let CBDY_UNRAMIFIED_FIXED_MOD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) e0 x.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        e0 IN ring_carrier R /\ ~(e0 = ring_0 R) /\
        x IN ring_carrier R' /\
        ring_divides R' (j' e0) (ring_sub R' (s' x) x)
        ==> ?r. r IN ring_carrier R /\
                ring_divides R' (j' e0) (ring_sub R' x (j' r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `e0:B`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `unramified_cyclic_dvr_extension ((R:B ring,K:A ring),(h:B->A))
        ((R':D ring,K':C ring),(h':D->C)) (j:A->C,j':B->D) (s:C->C,s':D->D)
        p n` THEN
    SIMP_TAC[unramified_cyclic_dvr_extension];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `u:B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `(j':B->D) (ring_mul R (ring_pow R p m) u) =
    ring_mul R' (ring_pow R' (j' p) m) (j' u)`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`);
                 RING_POW; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit R' ((j':B->D) u) /\ ring_pow R' (j' p) m IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_divides R' (ring_mul R' (ring_pow R' ((j':B->D) p) m) (j' u))
                    (ring_sub R' ((s':D->D) x) x)` THEN
  ASM_SIMP_TAC[CBDY_RING_DIVIDES_MUL_UNIT] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `x:D`] o
    MATCH_MP CBDY_UNRAMIFIED_FIXED_MOD_POW) THEN
  ASM_REWRITE_TAC[]);;

(* The map z |-> s z - c z is additive, and linear over the elements fixed   *)
(* by s.                                                                     *)
let CBDY_TWISTED_DIFFERENCE_LINEAR = prove
 (`!(r:A ring) (s:A->A) c.
        ring_homomorphism(r,r) s /\ c IN ring_carrier r
        ==> (!y. y IN ring_carrier r
                 ==> ring_sub r (s y) (ring_mul r c y) IN ring_carrier r) /\
            ring_sub r (s(ring_0 r)) (ring_mul r c (ring_0 r)) = ring_0 r /\
            (!y. y IN ring_carrier r
                 ==> ring_sub r (s(ring_neg r y)) (ring_mul r c (ring_neg r y))
                   =
                     ring_neg r (ring_sub r (s y) (ring_mul r c y))) /\
            (!y1 y2. y1 IN ring_carrier r /\ y2 IN ring_carrier r
                     ==> ring_sub r (s(ring_add r y1 y2))
                                    (ring_mul r c (ring_add r y1 y2)) =
                         ring_add r (ring_sub r (s y1) (ring_mul r c y1))
                                    (ring_sub r (s y2) (ring_mul r c y2))) /\
            (!y1 y2. y1 IN ring_carrier r /\ y2 IN ring_carrier r
                     ==> ring_sub r (s(ring_sub r y1 y2))
                                    (ring_mul r c (ring_sub r y1 y2)) =
                         ring_sub r (ring_sub r (s y1) (ring_mul r c y1))
                                    (ring_sub r (s y2) (ring_mul r c y2))) /\
            (!a y. a IN ring_carrier r /\ y IN ring_carrier r /\ s a = a
                   ==> ring_sub r (s(ring_mul r a y))
                                  (ring_mul r c (ring_mul r a y)) =
                       ring_mul r a (ring_sub r (s y) (ring_mul r c y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:A. y IN ring_carrier r ==> s y IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_NEG
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_0
                (ASSUME `ring_homomorphism(r,r) (s:A->A)`);
               RING_SUB; RING_MUL; RING_0; RING_MUL_RZERO; RING_SUB_REFL] THENL
   [MATCH_MP_TAC(RING_RULE
     `!a c y:A. ring_sub r (ring_neg r a) (ring_mul r c (ring_neg r y)) =
                ring_neg r (ring_sub r a (ring_mul r c y))`) THEN
    CBDY_SIMP_TAC[];
    MATCH_MP_TAC(RING_RULE
     `!a b c y z:A.
        ring_sub r (ring_add r a b) (ring_mul r c (ring_add r y z)) =
        ring_add r (ring_sub r a (ring_mul r c y))
                   (ring_sub r b (ring_mul r c z))`) THEN
    CBDY_SIMP_TAC[];
    MATCH_MP_TAC(RING_RULE
     `!a b c y z:A.
        ring_sub r (ring_sub r a b) (ring_mul r c (ring_sub r y z)) =
        ring_sub r (ring_sub r a (ring_mul r c y))
                   (ring_sub r b (ring_mul r c z))`) THEN
    CBDY_SIMP_TAC[];
    MATCH_MP_TAC(RING_RULE
     `!a b c y:A.
        ring_sub r (ring_mul r a b) (ring_mul r c (ring_mul r a y)) =
        ring_mul r a (ring_sub r b (ring_mul r c y))`) THEN
    CBDY_SIMP_TAC[]]);;

let CBDY_RING_LEMMA_3 = RING_RULE
 `!(r:A ring) a z.
        a IN ring_carrier r /\ z IN ring_carrier r /\ ring_mul r a z = z
        ==> ring_mul r (ring_sub r (ring_1 r) a) z = ring_0 r`;;

let CBDY_RING_LEMMA_4 = RING_RULE
 `!(r:A ring) e y a z l.
        e IN ring_carrier r /\ y IN ring_carrier r /\ a IN ring_carrier r /\
        z IN ring_carrier r /\ l IN ring_carrier r /\
        ring_mul r e y =
        ring_add r (ring_mul r a (ring_mul r e z)) (ring_mul r e l)
        ==> ring_mul r e (ring_sub r y (ring_mul r a z)) = ring_mul r e l`;;

let CBDY_RING_LEMMA_5 = RING_RULE
 `!(r:A ring) a w e y wi.
        a IN ring_carrier r /\ w IN ring_carrier r /\ e IN ring_carrier r /\
        y IN ring_carrier r /\ wi IN ring_carrier r /\
        ring_mul r a w = ring_mul r e y /\ ring_mul r w wi = ring_1 r
        ==> a = ring_mul r e (ring_mul r y wi)`;;

let CBDY_RING_LEMMA_6 = RING_RULE
 `!(r:A ring) e y yp w z0 wi swi.
        e IN ring_carrier r /\ y IN ring_carrier r /\ yp IN ring_carrier r /\
        w IN ring_carrier r /\ z0 IN ring_carrier r /\
        wi IN ring_carrier r /\ swi IN ring_carrier r
        ==> ring_mul r (ring_sub r (ring_mul r (ring_mul r e yp) w)
                                   (ring_mul r y (ring_mul r e z0)))
                       (ring_mul r wi swi) =
            ring_mul r e
              (ring_mul r (ring_sub r (ring_mul r yp w) (ring_mul r y z0))
                          (ring_mul r wi swi))`;;

let CBDY_RING_LEMMA_7 = RING_RULE
 `!(r:A ring) sv swi v wi sw w c lv lw.
        sv IN ring_carrier r /\ swi IN ring_carrier r /\ v IN ring_carrier r /\
        wi IN ring_carrier r /\ sw IN ring_carrier r /\ w IN ring_carrier r /\
        c IN ring_carrier r /\ lv IN ring_carrier r /\ lw IN ring_carrier r /\
        ring_mul r w wi = ring_1 r /\ ring_mul r sw swi = ring_1 r /\
        lv = ring_sub r sv (ring_mul r c v) /\
        lw = ring_sub r sw (ring_mul r c w)
        ==> ring_sub r (ring_mul r sv swi) (ring_mul r v wi) =
            ring_mul r (ring_sub r (ring_mul r lv w) (ring_mul r v lw))
                       (ring_mul r wi swi)`;;

let CBDY_RING_LEMMA_8 = RING_RULE
 `!(r:A ring) v wi a e x2 w.
        v IN ring_carrier r /\ wi IN ring_carrier r /\ a IN ring_carrier r /\
        e IN ring_carrier r /\ x2 IN ring_carrier r /\ w IN ring_carrier r /\
        ring_sub r (ring_mul r v wi) a = ring_mul r e x2 /\
        ring_mul r w wi = ring_1 r
        ==> v = ring_add r (ring_mul r a w) (ring_mul r e (ring_mul r x2 w))`;;

let CBDY_RING_LEMMA_9 = RING_RULE
 `!(r:A ring) a e z0 y.
        a IN ring_carrier r /\ e IN ring_carrier r /\ z0 IN ring_carrier r /\
        y IN ring_carrier r
        ==> ring_mul r a (ring_mul r e z0) = ring_mul r e (ring_mul r a z0)`;;

let CBDY_RING_LEMMA_10 = RING_RULE
 `!(r:A ring) e a z0.
        e IN ring_carrier r /\ a IN ring_carrier r /\ z0 IN ring_carrier r
        ==> ring_mul r (ring_mul r e a) z0 = ring_mul r e (ring_mul r a z0)`;;

(* In the setting (IN), for c in R' whose norm is the image of c0 <> 1:      *)
(* L = s' - c is injective on R', its image contains (1 - c0) R', and        *)
(* R / (1 - c0) R is isomorphic to R' / L(R') as a group.                    *)
let CBDY_UNRAMIFIED_TWISTED_INDEX_ISOMORPHISM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) c c0.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        c IN ring_carrier R' /\ c0 IN ring_carrier R /\ ~(c0 = ring_1 R) /\
        ring_product R' {i | i < n} (\i. ITER i s' c) = j' c0
        ==> (!z. z IN ring_carrier R' /\ s' z = ring_mul R' c z
                 ==> z = ring_0 R') /\
            (!x. x IN ring_carrier R'
                 ==> ?v. v IN ring_carrier R' /\
                         ring_sub R' (s' v) (ring_mul R' c v) =
                         ring_mul R' (j'(ring_sub R (ring_1 R) c0)) x) /\
            quotient_group (ring_additive_group R)
              (ideal_generated R {ring_sub R (ring_1 R) c0})
            isomorphic_group
            quotient_group (ring_additive_group R')
              (IMAGE (\z. ring_sub R' (s' z) (ring_mul R' c z))
                     (ring_carrier R'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier R ==> (j':B->D) r IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier R' ==> (s':D->D) x IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier R /\ y IN ring_carrier R /\ (j':B->D) x = j' y
          ==> x = y`
  (LABEL_TAC "jinj") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `e0 = ring_sub R (ring_1 R) (c0:B)` THEN
  SUBGOAL_THEN `(e0:B) IN ring_carrier R /\ ~(e0 = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN CBDY_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub R' (ring_1 R') ((j':B->D) c0) = j' e0`
  ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN
    CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`);
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`); RING_1];
    ALL_TAC] THEN
  ABBREV_TAC `ee = (j':B->D) e0` THEN
  SUBGOAL_THEN
   `(ee:D) IN ring_carrier R' /\ ~(ee = ring_0 R') /\ (s':D->D) ee = ee`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ee" THEN CBDY_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
    ALL_TAC] THEN
  ABBREV_TAC `L = \z:D. ring_sub R' ((s':D->D) z) (ring_mul R' c z)` THEN
  SUBGOAL_THEN
   `!z:D. ring_sub R' ((s':D->D) z) (ring_mul R' c z) = L z`
  ASSUME_TAC THENL [EXPAND_TAC "L" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `c:D`]
    CBDY_TWISTED_DIFFERENCE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:D`; `c0:B`]
   CBDY_UNRAMIFIED_TWISTED_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:D->D` (CONJUNCTS_THEN2 (LABEL_TAC "Q")
   (X_CHOOSE_THEN `z0:D` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `w = (Q:D->D) z0` THEN
  SUBGOAL_THEN `(w:D) IN ring_carrier R' /\ (L:D->D) w = ring_mul R' ee z0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  (* L is injective *)
  SUBGOAL_THEN
   `!z:D. z IN ring_carrier R' /\ (L:D->D) z = ring_0 R' ==> z = ring_0 R'`
  (LABEL_TAC "linj0") THENL
   [X_GEN_TAC `z:D` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s':D->D) z = ring_mul R' c z` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R':D ring`; `(s':D->D) z`; `ring_mul R' c (z:D)`]
        RING_SUB_EQ_0) THEN
      CBDY_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `c:D`; `z:D`]
      CBDY_TWISTED_EIGEN_ITER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    CBDY_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) c0`; `z:D`] CBDY_RING_LEMMA_3) THEN
    CBDY_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:D. y1 IN ring_carrier R' /\ y2 IN ring_carrier R' /\
              (L:D->D) y1 = L y2 ==> y1 = y2`
  (LABEL_TAC "linj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `y1:D`; `y2:D`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "linj0" MATCH_MP_TAC THEN
    CBDY_SIMP_TAC[RING_SUB; RING_SUB_REFL];
    ALL_TAC] THEN
  (* descent: v with L v in ee R' is j'(r) w modulo ee R' *)
  SUBGOAL_THEN `ring_unit R' ((s':D->D) w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `wi = ring_inv R' (w:D)` THEN
  SUBGOAL_THEN
   `(wi:D) IN ring_carrier R' /\ ring_mul R' w wi = ring_1 R' /\
    (s':D->D) wi IN ring_carrier R' /\
    ring_mul R' (s' w) (s' wi) = ring_1 R'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "wi" THEN
    CBDY_SIMP_TAC[RING_INV; RING_MUL_RINV;
                 MATCH_MP RING_HOMOMORPHISM_INV
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v y':D. v IN ring_carrier R' /\ y' IN ring_carrier R' /\
             (L:D->D) v = ring_mul R' ee y'
             ==> ?r y''. r IN ring_carrier R /\ y'' IN ring_carrier R' /\
                         v = ring_add R' (ring_mul R' ((j':B->D) r) w)
                                         (ring_mul R' ee y'')`
  (LABEL_TAC "desc") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_divides R' (ee:D)
        (ring_sub R' ((s':D->D)(ring_mul R' v wi)) (ring_mul R' v wi))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_divides] THEN
      CBDY_SIMP_TAC[RING_SUB; RING_MUL] THEN
      EXISTS_TAC
       `ring_mul R' (ring_sub R' (ring_mul R' y' w) (ring_mul R' v z0))
                    (ring_mul R' wi ((s':D->D) wi))` THEN
      CBDY_SIMP_TAC[RING_SUB; RING_MUL;
                   MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(R',R') (s':D->D)`)] THEN
      MP_TAC(ISPECL
       [`R':D ring`; `(s':D->D) v`; `(s':D->D) wi`; `v:D`; `wi:D`;
        `(s':D->D) w`; `w:D`; `c:D`; `ring_mul R' ee (y':D)`;
        `ring_mul R' ee (z0:D)`] CBDY_RING_LEMMA_7) THEN
      CBDY_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_6 THEN CBDY_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `e0:B`;
      `ring_mul R' v (wi:D)`] CBDY_UNRAMIFIED_FIXED_MOD) THEN
    CBDY_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x2:D` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`r:B`; `ring_mul R' x2 (w:D)`] THEN
    CBDY_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_8 THEN EXISTS_TAC `wi:D` THEN
    CBDY_SIMP_TAC[];
    ALL_TAC] THEN
  (* the image of L is a (normal) subgroup *)
  SUBGOAL_THEN
   `IMAGE (L:D->D) (ring_carrier R') normal_subgroup_of
    ring_additive_group R'`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [CBDY_SIMP_TAC[];
      EXISTS_TAC `ring_0 R':D` THEN ASM_REWRITE_TAC[RING_0];
      X_GEN_TAC `y:D` THEN DISCH_TAC THEN EXISTS_TAC `ring_neg R' y:D` THEN
      CBDY_SIMP_TAC[RING_NEG];
      X_GEN_TAC `y1:D` THEN DISCH_TAC THEN X_GEN_TAC `y2:D` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_add R' y1 y2:D` THEN CBDY_SIMP_TAC[RING_ADD]];
    ALL_TAC] THEN
  (* the three conclusions *)
  CONJ_TAC THENL
   [X_GEN_TAC `z:D` THEN STRIP_TAC THEN
    USE_THEN "linj0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    CBDY_SIMP_TAC[RING_SUB_REFL; RING_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:D` THEN DISCH_TAC THEN EXISTS_TAC `(Q:D->D) x` THEN
    CBDY_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (R:B ring)`; `ring_additive_group (R':D ring)`;
    `\r:B. ring_mul R' ((j':B->D) r) z0`;
    `IMAGE (L:D->D) (ring_carrier R')`]
   CBDY_QUOTIENT_GROUP_ISOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      CBDY_SIMP_TAC[RING_MUL; RING_ADD_RDISTRIB;
                   MATCH_MP RING_HOMOMORPHISM_ADD
                    (ASSUME `ring_homomorphism(R,R') (j':B->D)`)];
      ALL_TAC] THEN
    X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    CBDY_INST_THEN "desc" [`(Q:D->D) y`; `y:D`] (CBDY_SIMP_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:B` (X_CHOOSE_THEN `y'':D`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `r:B` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `y'':D` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`R':D ring`; `ee:D`] THEN
    CBDY_SIMP_TAC[RING_SUB; RING_MUL] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_4 THEN CBDY_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul R' ee (y:D) = (L:D->D)(Q y) /\
      ring_mul R' ((j':B->D) r) (ring_mul R' ee z0) =
      L(ring_mul R' (j' r) w) /\
      ring_mul R' ee ((L:D->D) y'') = L(ring_mul R' ee y'')`
    (fun th -> REWRITE_TAC[th]) THENL
     [CBDY_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
      check (fun _ -> is_eq(concl th) && lhand(concl th) = `(Q:D->D) y`)
        ALL_TAC) THEN
    CBDY_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CBDY_SIMP_TAC[IDEAL_GENERATED_SING; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `r:B` THEN REWRITE_TAC[ring_divides] THEN
  ASM_CASES_TAC `(r:B) IN ring_carrier R` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_mul R' ((j':B->D) r) w = ring_mul R' ee y`
    ASSUME_TAC THENL
     [USE_THEN "linj" MATCH_MP_TAC THEN
      CBDY_SIMP_TAC[RING_MUL] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `(L:D->D) y`)) THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_9 THEN EXISTS_TAC `y:D` THEN
      CBDY_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(j':B->D) r = ring_mul R' ee (ring_mul R' y wi)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CBDY_RING_LEMMA_5 THEN EXISTS_TAC `w:D` THEN
      CBDY_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s':D->D)(ring_mul R' y wi) = ring_mul R' y wi`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`R':D ring`; `ee:D`] THEN
      CBDY_SIMP_TAC[RING_MUL] THEN
      FIRST_ASSUM(fun th ->
        GEN_REWRITE_TAC RAND_CONV [SYM th] THEN
        check (fun _ -> is_eq(concl th) && lhand(concl th) = `(j':B->D) r`)
          ALL_TAC) THEN
      SUBGOAL_THEN
       `ring_mul R' ee ((s':D->D)(ring_mul R' y wi)) =
        s'(ring_mul R' ee (ring_mul R' y wi))`
      SUBST1_TAC THENL
       [CBDY_SIMP_TAC[RING_MUL;
                     MATCH_MP RING_HOMOMORPHISM_MUL
                      (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th] THEN
        check (fun _ -> is_eq(concl th) && lhand(concl th) = `(j':B->D) r`)
          ALL_TAC) THEN
      CBDY_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul R' (y:D) wi IN IMAGE (j':B->D) (ring_carrier R)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN CBDY_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `r3:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r3:B` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN
    CBDY_SIMP_TAC[RING_MUL;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`)];
    DISCH_THEN(X_CHOOSE_THEN `r1:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(Q:D->D)(ring_mul R' ((j':B->D) r1) z0)` THEN
    CBDY_SIMP_TAC[RING_MUL;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`)] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_10 THEN CBDY_SIMP_TAC[]]);;

(* The statement.                                                            *)
let UNRAMIFIED_TWISTED_INDEX = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) c c0.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        c IN ring_carrier R' /\ c0 IN ring_carrier R /\ ~(c0 = ring_1 R) /\
        ring_product R' {i | i < n} (\i. ITER i s' c) = j' c0
        ==> (!z. z IN ring_carrier R' /\ s' z = ring_mul R' c z
                 ==> z = ring_0 R') /\
            FINITE(group_carrier(quotient_group (ring_additive_group R')
                     (IMAGE (\z. ring_sub R' (s' z) (ring_mul R' c z))
                            (ring_carrier R')))) /\
            CARD(group_carrier(quotient_group (ring_additive_group R')
                     (IMAGE (\z. ring_sub R' (s' z) (ring_mul R' c z))
                            (ring_carrier R')))) =
            CARD(ring_carrier(quotient_ring R
                     (ideal_generated R {ring_sub R (ring_1 R) c0})))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDY_UNRAMIFIED_TWISTED_INDEX_ISOMORPHISM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  SUBGOAL_THEN
   `ring_ideal R (ideal_generated R {ring_sub R (ring_1 R) (c0:B)})`
  ASSUME_TAC THENL [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  CBDY_SIMP_TAC[GROUP_CARRIER_QUOTIENT_RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring R
      (ideal_generated R {ring_sub R (ring_1 R) (c0:B)})))`
  ASSUME_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CARD_FINITE_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      (try fst(dest_const(fst(strip_comb(concl th)))) = "=_c"
       with Failure _ -> false))) THEN
    CBDY_SIMP_TAC[CARD_EQ_CARD]] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `ring_sub R (ring_1 R) (c0:B)`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  CBDY_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ideal_generated R {ring_sub R (ring_1 R) (c0:B)} =
    ideal_pow R (ideal_generated R {p}) m`
  SUBST1_TAC THENL
   [CBDY_SIMP_TAC[IDEAL_POW_PRINCIPAL; IDEAL_GENERATED_SING; RING_POW;
                 RING_MUL; RING_UNIT_IN_CARRIER;
                 CBDY_RING_DIVIDES_MUL_UNIT];
    MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SMT_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_NOETHERIAN]]);;

(* ========================================================================= *)
(* Norms of units and of diagonal matrices.                                  *)
(* ========================================================================= *)

(* The residue fields in the setting (IN).                                   *)
let CBDY_UNRAMIFIED_RESIDUE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n
        ==> ?f.
              field(quotient_ring R' (ideal_generated R' {j' p})) /\
              ring_homomorphism
               (R',quotient_ring R' (ideal_generated R' {j' p}))
               (ring_coset R' (ideal_generated R' {j' p})) /\
              (!x. x IN ring_carrier R' /\
                   ring_coset R' (ideal_generated R' {j' p}) x =
                   ring_0(quotient_ring R' (ideal_generated R' {j' p}))
                   ==> ring_divides R' (j' p) x) /\
              (!y. y IN ring_carrier
                         (quotient_ring R' (ideal_generated R' {j' p}))
                   ==> ?x. x IN ring_carrier R' /\
                           ring_coset R' (ideal_generated R' {j' p}) x = y) /\
              ring_homomorphism
               (quotient_ring R' (ideal_generated R' {j' p}),
                quotient_ring R' (ideal_generated R' {j' p})) f /\
              (!k x. x IN ring_carrier R'
                     ==> ring_coset R' (ideal_generated R' {j' p})
                           (ITER k s' x) =
                         ITER k f
                          (ring_coset R' (ideal_generated R' {j' p}) x)) /\
              (!x. x IN ring_carrier
                         (quotient_ring R' (ideal_generated R' {j' p}))
                   ==> ITER n f x = x) /\
              (!i k. i < n /\ k < n /\
                     (!x. x IN ring_carrier
                            (quotient_ring R' (ideal_generated R' {j' p}))
                          ==> ITER i f x = ITER k f x)
                     ==> i = k) /\
              (!u. ring_unit R u
                   ==> ?l. l IN ring_carrier
                             (quotient_ring R' (ideal_generated R' {j' p})) /\
                           ring_product
                            (quotient_ring R' (ideal_generated R' {j' p}))
                            {i | i < n} (\i. ITER i f l) =
                           ring_coset R' (ideal_generated R' {j' p}) (j' u))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_RESIDUE_FIELD)
    THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[DVR; DVR_RESIDUE_NONZERO_IMP_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[DVR; DVR_RESIDUE_NONZERO_IMP_UNIT]; ALL_TAC] THEN
  ABBREV_TAC `kq = quotient_ring R (ideal_generated R {p:B})` THEN
  ABBREV_TAC `cs = ring_coset R (ideal_generated R {p:B})` THEN
  ABBREV_TAC `kq' = quotient_ring R' (ideal_generated R' {(j':B->D) p})` THEN
  ABBREV_TAC `cs' = ring_coset R' (ideal_generated R' {(j':B->D) p})` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->(D->bool)`
   (X_CHOOSE_THEN `f:(D->bool)->(D->bool)` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `f:(D->bool)->(D->bool)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ITER]; ALL_TAC] THEN
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN REWRITE_TAC[ITER] THEN
    FIRST_X_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(x:D) IN ring_carrier R'`))]) THEN
    SUBGOAL_THEN `ITER k (s':D->D) x IN ring_carrier R'` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_ITER; RING_HOMOMORPHISM_IN_CARRIER];
      CBDY_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `u:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(cs:B->B->bool) u IN ring_carrier kq /\ ~(cs u = ring_0 kq)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit R (p:B)` MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_DIVISOR THEN EXISTS_TAC `u:B` THEN
      CBDY_SIMP_TAC[];
      ASM_SMT_TAC[ring_irreducible]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(cs:B->B->bool) u` o check (fun th ->
    is_forall(concl th) && free_in `e:(B->bool)->(D->bool)` (concl th) &&
    free_in `{i:num | i < n}` (concl th))) THEN
  CBDY_SIMP_TAC[] THEN MESON_TAC[]);;

(* An element of trace 1 modulo p.                                           *)
let CBDY_UNRAMIFIED_TRACE_ONE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n
        ==> ?x. x IN ring_carrier R' /\
                ring_divides R' (j' p)
                  (ring_sub R'
                     (ring_sum R' {i | i < n} (\i. ITER i s' x))
                     (ring_1 R'))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CBDY_UNRAMIFIED_RESIDUE) THEN
  ABBREV_TAC `kq' = quotient_ring R' (ideal_generated R' {(j':B->D) p})` THEN
  ABBREV_TAC `cs' = ring_coset R' (ideal_generated R' {(j':B->D) p})` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(D->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`kq':(D->bool)ring`; `f:(D->bool)->(D->bool)`; `n:num`]
    LFS_TRACE_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:D->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?x:D. x IN ring_carrier R' /\ (cs':D->D->bool) x = y`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `x:D` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    (try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th))))))) =
         "ring_divides" with Failure _ -> false))) THEN
  SUBGOAL_THEN
   `!k x:D. x IN ring_carrier R' ==> ITER k s' x IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_ITER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUB; RING_SUM; RING_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_SUM; RING_1]; ALL_TAC] THEN
  CBDY_SIMP_TAC[RING_SUM; RING_1;
               MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(R',kq') (cs':D->D->bool)`);
               MATCH_MP RING_HOMOMORPHISM_1
                (ASSUME `ring_homomorphism(R',kq') (cs':D->D->bool)`)] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o lhand o snd)) THEN
  CBDY_SIMP_TAC[FINITE_NUMSEG_LT; o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  CBDY_SIMP_TAC[RING_SUB_REFL; RING_1]);;

(* The residue norm is onto: every unit of R is a norm modulo p.             *)
let CBDY_UNRAMIFIED_RESIDUE_NORM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) u.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit R u
        ==> ?y. y IN ring_carrier R' /\
                ring_divides R' (j' p)
                  (ring_sub R'
                     (ring_product R' {i | i < n} (\i. ITER i s' y))
                     (j' u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CBDY_UNRAMIFIED_RESIDUE) THEN
  ABBREV_TAC `kq' = quotient_ring R' (ideal_generated R' {(j':B->D) p})` THEN
  ABBREV_TAC `cs' = ring_coset R' (ideal_generated R' {(j':B->D) p})` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(D->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:B` o check (fun th ->
    is_forall(concl th) &&
    free_in `ring_unit (R:B ring)` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:D->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?y:D. y IN ring_carrier R' /\ (cs':D->D->bool) y = l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `(j':B->D) u IN ring_carrier R'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x:D. x IN ring_carrier R' ==> ITER k s' x IN ring_carrier R'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ITER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    (try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th))))))) =
         "ring_divides" with Failure _ -> false))) THEN
  CBDY_SIMP_TAC[RING_SUB; RING_PRODUCT;
               MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(R',kq') (cs':D->D->bool)`)] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT th) o lhand o lhand o snd)) THEN
  CBDY_SIMP_TAC[FINITE_NUMSEG_LT; o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let CBDY_RING_LEMMA_11 = RING_RULE
 `!(r:A ring) ny jv w d ni tr t1 q qi rr.
        ny IN ring_carrier r /\ jv IN ring_carrier r /\ w IN ring_carrier r /\
        d IN ring_carrier r /\ ni IN ring_carrier r /\ tr IN ring_carrier r /\
        t1 IN ring_carrier r /\ q IN ring_carrier r /\ qi IN ring_carrier r /\
        rr IN ring_carrier r /\
        ring_sub r ny jv = ring_mul r w d /\
        ring_mul r ny ni = ring_1 r /\
        ring_sub r tr (ring_1 r) = ring_mul r q t1 /\
        w = ring_mul r q qi
        ==> ring_sub r
              (ring_mul r ny
                (ring_add r
                  (ring_add r (ring_1 r)
                     (ring_mul r w
                        (ring_mul r (ring_neg r (ring_mul r d ni)) tr)))
                  (ring_mul r (ring_mul r w w) rr)))
              jv =
            ring_mul r (ring_mul r q w)
              (ring_sub r (ring_mul r qi (ring_mul r ny rr))
                          (ring_mul r d t1))`;;

let CBDY_RING_LEMMA_12 = RING_RULE
 `!(r:A ring) y w x.
        y IN ring_carrier r /\ w IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_sub r
              (ring_mul r y (ring_add r (ring_1 r) (ring_mul r w x))) y =
            ring_mul r w (ring_mul r y x)`;;

let CBDY_RING_LEMMA_13 = RING_RULE
 `!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r a c = ring_add r (ring_sub r a b) (ring_sub r b c)`;;

let CBDY_RING_LEMMA_14 = RING_RULE
 `!(r:A ring) ny jv q qi d r1.
        ny IN ring_carrier r /\ jv IN ring_carrier r /\ q IN ring_carrier r /\
        qi IN ring_carrier r /\ d IN ring_carrier r /\ r1 IN ring_carrier r /\
        ring_sub r ny jv = ring_mul r (ring_mul r q qi) d /\
        ny = ring_mul r q r1
        ==> jv = ring_mul r q (ring_sub r r1 (ring_mul r qi d))`;;

(* The approximation step: a norm modulo p^(i+1) can be improved to a norm   *)
(* modulo p^(i+2) without changing it modulo p^(i+1).                        *)
let CBDY_UNRAMIFIED_NORM_STEP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) u i y.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit R u /\ y IN ring_carrier R' /\
        ring_divides R' (ring_pow R' (j' p) (SUC i))
          (ring_sub R' (ring_product R' {k | k < n} (\k. ITER k s' y)) (j' u))
        ==> ?y'. y' IN ring_carrier R' /\
                 ring_divides R' (ring_pow R' (j' p) (SUC(SUC i)))
                   (ring_sub R'
                      (ring_product R' {k | k < n} (\k. ITER k s' y'))
                      (j' u)) /\
                 ring_divides R' (ring_pow R' (j' p) (SUC i))
                   (ring_sub R' y' y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDY_UNRAMIFIED_TRACE_ONE) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  ABBREV_TAC `q = (j':B->D) p` THEN
  ABBREV_TAC `jv = (j':B->D) u` THEN
  ABBREV_TAC `ny = ring_product R' {k | k < n} (\k. ITER k (s':D->D) y)` THEN
  ABBREV_TAC `qi = ring_pow R' (q:D) i` THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:D` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ABBREV_TAC `tr = ring_sum R' {k | k < n} (\k. ITER k (s':D->D) ta)` THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `t1:D` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC
   `ring_divides R' (ring_pow R' (q:D) (SUC i)) (ring_sub R' ny jv)` THEN
  ASM_REWRITE_TAC[ring_pow] THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `d:D` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(jv:D) IN ring_carrier R' /\ ring_unit R' jv /\ (s':D->D) jv = jv /\
    (ny:D) IN ring_carrier R' /\ (qi:D) IN ring_carrier R' /\
    (tr:D) IN ring_carrier R' /\ (s':D->D) qi = qi /\
    ~(qi = ring_0 R')`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["jv"; "ny"; "tr"; "qi"] THEN
    CBDY_SIMP_TAC[RING_PRODUCT; RING_SUM; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0;
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`)] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s':D->D) ny = ny` ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "ny" THEN MATCH_MP_TAC CBDY_RING_NORM_FIXED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_mul R' (q:D) qi` THEN
  SUBGOAL_THEN
   `(w:D) IN ring_carrier R' /\ ~(w = ring_0 R') /\ (s':D->D) w = w`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "w" THEN
    CBDY_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s':D->D) d = d` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`R':D ring`; `w:D`] THEN
    CBDY_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN
    SUBGOAL_THEN
     `ring_mul R' w ((s':D->D) d) = s'(ring_mul R' w d)`
    SUBST1_TAC THENL
     [CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [SYM th] THEN
      check (fun _ -> is_eq(concl th) &&
                      lhand(concl th) = `ring_sub R' (ny:D) jv`) ALL_TAC) THEN
    CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit R' (ny:D)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `q:D`; `ny:D`] DVR_NONUNIT_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:D` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit R' (q:D)` MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_DIVISOR THEN EXISTS_TAC `jv:D` THEN
      ASM_REWRITE_TAC[ring_divides] THEN
      EXISTS_TAC `ring_sub R' r1 (ring_mul R' qi (d:D))` THEN
      CBDY_SIMP_TAC[RING_SUB; RING_MUL] THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_14 THEN EXISTS_TAC `ny:D` THEN
      CBDY_SIMP_TAC[] THEN
      UNDISCH_TAC `ring_sub R' (ny:D) jv = ring_mul R' w d` THEN
      CBDY_EXPAND_TAC "w" THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[ring_irreducible]];
    ALL_TAC] THEN
  ABBREV_TAC `ni = ring_inv R' (ny:D)` THEN
  SUBGOAL_THEN
   `(ni:D) IN ring_carrier R' /\ ring_mul R' ny ni = ring_1 R' /\
    (s':D->D) ni = ni`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "ni" THEN
    CBDY_SIMP_TAC[RING_INV; RING_MUL_RINV;
                 MATCH_MP RING_HOMOMORPHISM_INV
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
    ALL_TAC] THEN
  ABBREV_TAC `gg = ring_neg R' (ring_mul R' (d:D) ni)` THEN
  SUBGOAL_THEN `(gg:D) IN ring_carrier R' /\ (s':D->D) gg = gg`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "gg" THEN
    CBDY_SIMP_TAC[RING_NEG; RING_MUL;
                 MATCH_MP RING_HOMOMORPHISM_NEG
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `n:num`; `w:D`;
                 `ring_mul R' gg (ta:D)`] CBDY_RING_NORM_ONE_PLUS) THEN
  CBDY_SIMP_TAC[RING_MUL; CBDY_RING_TRACE_LMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mul R' gg (ta:D) IN ring_carrier R' /\
    ring_add R' (ring_1 R') (ring_mul R' w (ring_mul R' gg (ta:D))) IN
    ring_carrier R'`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul R' y
     (ring_add R' (ring_1 R') (ring_mul R' w (ring_mul R' gg (ta:D))))` THEN
  CBDY_SIMP_TAC[RING_MUL; CBDY_RING_NORM_MUL] THEN
  ASM_REWRITE_TAC[ring_pow; ring_divides] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
   [EXISTS_TAC
     `ring_sub R' (ring_mul R' qi (ring_mul R' ny (rr:D)))
                  (ring_mul R' d (t1:D))` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    CBDY_EXPAND_TAC "gg" THEN MATCH_MP_TAC CBDY_RING_LEMMA_11 THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_mul R' y (ring_mul R' gg (ta:D))` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_12 THEN ASM_REWRITE_TAC[]]);;

(* Every unit of R is the norm of a unit of R' (successive approximation     *)
(* and completeness of R').                                                  *)
let UNRAMIFIED_UNIT_NORM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) u.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit R u
        ==> ?y. ring_unit R' y /\
                ring_product R' {i | i < n} (\i. ITER i s' y) = j' u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  MP_TAC(ISPECL
   [`\i y. y IN ring_carrier R' /\
           ring_divides R' (ring_pow R' ((j':B->D) p) (SUC i))
             (ring_sub R'
                (ring_product R' {k | k < n} (\k. ITER k (s':D->D) y))
                (j' u))`;
    `\(i:num) (y:D) (y':D).
           ring_divides R' (ring_pow R' ((j':B->D) p) (SUC i))
                           (ring_sub R' y' y)`]
   DEPENDENT_CHOICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
        `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
        `u:B`] CBDY_UNRAMIFIED_RESIDUE_NORM) THEN
      CBDY_SIMP_TAC[ring_pow; RING_MUL_RID];
      MAP_EVERY X_GEN_TAC [`i:num`; `y:D`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
        `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
        `u:B`; `i:num`; `y:D`] CBDY_UNRAMIFIED_NORM_STEP) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `yy:num->D` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `q = (j':B->D) p` THEN
  ABBREV_TAC `jv = (j':B->D) u` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `(jv:D) IN ring_carrier R' /\ ring_unit R' jv`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "jv" THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (s':D->D)(ring_pow R' q k) = ring_pow R' q k /\
        ring_pow R' q k IN ring_carrier R'`
  ASSUME_TAC THENL
   [CBDY_SIMP_TAC[RING_POW;
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(R',R') (s':D->D)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x:D. ring_divides R' (ring_pow R' q (SUC k)) x
            ==> ring_divides R' (ring_pow R' q k) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] RING_DIVIDES_TRANS) THEN
    REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_DIVIDES_LMUL THEN
    CBDY_SIMP_TAC[RING_DIVIDES_REFL];
    ALL_TAC] THEN
  UNDISCH_TAC
   `unramified_cyclic_dvr_extension ((R:B ring,K:A ring),(h:B->A))
      ((R':D ring,K':C ring),(h':D->C)) (j:A->C,j':B->D) (s:C->C,s':D->D)
      p n` THEN
  GEN_REWRITE_TAC LAND_CONV [unramified_cyclic_dvr_extension] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R':D ring`; `ideal_generated R' {q:D}`]
    ADICALLY_COMPLETE) THEN
  CBDY_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL;
               IN_IDEAL_GENERATED_SING_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (MP_TAC o SPEC `yy:num->D`))
    THEN
  CBDY_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_product R' {i | i < n} (\i. ITER i (s':D->D) a) = jv`
  ASSUME_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `a:D` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDY_RING_NORM_UNIT_IMP_UNIT THEN
    MAP_EVERY EXISTS_TAC [`s':D->D`; `n:num`] THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`R':D ring`; `ring_product R' {i | i < n} (\i. ITER i (s':D->D) a)`;
    `jv:D`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "sep" MATCH_MP_TAC THEN
  CBDY_SIMP_TAC[RING_SUB; RING_PRODUCT] THEN X_GEN_TAC `k:num` THEN
  MP_TAC(ISPECL
   [`R':D ring`; `ring_product R' {i | i < n} (\i. ITER i (s':D->D) a)`;
    `ring_product R' {i | i < n} (\i. ITER i (s':D->D) (yy (k:num)))`;
    `jv:D`] CBDY_RING_LEMMA_13) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDY_RING_NORM_CONGRUENT THEN CBDY_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CBDY_ITER_RING_MATRIX_MAP_MAT2 = prove
 (`!(f:A->A) k a b c d.
        ITER k (ring_matrix_map f) (ring_mat2 a b c d) =
        ring_mat2 (ITER k f a) (ITER k f b) (ITER k f c) (ITER k f d)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER; RING_MATRIX_MAP_MAT2]);;

(* The twisted norm of a diagonal matrix.                                    *)
let CBDY_SIGMA_NORM_POW_DIAGONAL = prove
 (`!(K:A ring) (s:A->A) x y.
        ring_homomorphism(K,K) s /\ ring_unit K x /\ ring_unit K y
        ==> !k. sigma_norm_pow (general_linear_group K) (ring_matrix_map s) k
                  (ring_mat2 x (ring_0 K) (ring_0 K) y) =
                ring_mat2 (ring_product K {i | i < k} (\i. ITER i s x))
                          (ring_0 K) (ring_0 K)
                          (ring_product K {i | i < k} (\i. ITER i s y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_RING_ITER_HOM) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group K:(A^2^2)group,general_linear_group K)
     (ring_matrix_map (s:A->A)) /\
    ring_mat2 x (ring_0 K) (ring_0 K) (y:A) IN
    group_carrier(general_linear_group K)`
  STRIP_ASSUME_TAC THENL
   [CBDY_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
                 IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
    check (fun th -> concl th = `ring_unit K (x:A)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
    check (fun th -> concl th = `ring_unit K (y:A)`)) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                RING_PRODUCT_CLAUSES_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[sigma_norm_pow] THEN
  MP_TAC(ISPECL
   [`general_linear_group K:(A^2^2)group`; `ring_matrix_map
     (s:A->A):A^2^2->A^2^2`;
    `k:num`; `ring_mat2 x (ring_0 K) (ring_0 K) (y:A)`]
   SIGMA_NORM_POW_COMMUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[CBDY_ITER_RING_MATRIX_MAP_MAT2; GENERAL_LINEAR_GROUP] THEN
  CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_PRODUCT;
               RING_PRODUCT_CLAUSES_NUMSEG_LT; RING_MAT2_EQ;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL]);;

(* The field level of the setting (IN).                                      *)
let CBDY_UNRAMIFIED_FIELD_BASICS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n
        ==> field K /\ field K' /\
            ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h' /\
            ring_homomorphism(K,K') j /\ ring_homomorphism(K',K') s /\
            (!r. r IN ring_carrier R ==> j(h r) = h'(j' r)) /\
            (!r. r IN ring_carrier R' ==> s(h' r) = h'(s' r)) /\
            (!x. x IN ring_carrier K ==> s(j x) = j x) /\
            (!y. y IN ring_carrier K' ==> ITER n s y = y) /\
            (!x y. x IN ring_carrier K /\ y IN ring_carrier K /\ j x = j y
                   ==> x = y) /\
            (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\ h x = h y
                   ==> x = y) /\
            (!x y. x IN ring_carrier R' /\ y IN ring_carrier R' /\
                   h' x = h' y ==> x = y) /\
            ring_unit K (h p) /\ ring_unit K' (h'(j' p)) /\
            s(h'(j' p)) = h'(j' p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`]
   LATTICE_INTEGRAL_AUT_FIX_FRACTIONS) THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`; `n:num`]
   LATTICE_INTEGRAL_AUT_ITER_I) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_monomorphism] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [lattice_integral_hom; lattice_integral_aut; ring_automorphism]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
    is_conj(concl th)))) THEN
  SUBGOAL_THEN `ring_homomorphism(K',K') (s:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier K /\ y IN ring_carrier K /\ (j:A->C) x = j y
          ==> x = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(MP_TAC o SPEC `ring_1 K:A`) THEN REWRITE_TAC[RING_1] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; field];
      SMT_TAC[ring_monomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K) /\
    (h':D->C)(j' p) IN ring_carrier K' /\ ~(h'(j' p) = ring_0 K')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0;
                  RING_0; ring_irreducible];
    ALL_TAC] THEN
  CBDY_SIMP_TAC[FIELD_UNIT] THEN ASM_REWRITE_TAC[]);;

(* The norm of h'(y) (h'(j' p))^m for a unit y of R'.                        *)
let CBDY_UNRAMIFIED_NORM_UNIT_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) y m.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit R' y
        ==> ring_unit K'
              (ring_mul K' (h' y)
                 (group_zpow (unit_group K') (h'(j' p)) m)) /\
            ring_product K' {i | i < n}
              (\i. ITER i s
                    (ring_mul K' (h' y)
                       (group_zpow (unit_group K') (h'(j' p)) m))) =
            ring_mul K'
              (h'(ring_product R' {i | i < n} (\i. ITER i s' y)))
              (group_zpow (unit_group K') (h'(j' p)) (&n * m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  ABBREV_TAC `qv = (h':D->C)((j':B->D) p)` THEN
  ABBREV_TAC `zq = group_zpow (unit_group K') (qv:C) m` THEN
  SUBGOAL_THEN `ring_unit K' (zq:C) /\ (s:C->C) zq = zq`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "zq" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group (K':C ring)`; `qv:C`; `m:int`]
        GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      MP_TAC(ISPECL [`K':C ring`; `K':C ring`; `s:C->C`]
        GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`qv:C`; `m:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. x IN ring_carrier R'
          ==> ITER k s' x IN ring_carrier R' /\
              ITER k (s:C->C) (h' x) = (h':D->C) (ITER k s' x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN CBDY_SIMP_TAC[ITER] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:D) IN ring_carrier R' /\ (zq:C) IN ring_carrier K' /\
    (h':D->C) y IN ring_carrier K' /\ ring_unit K' (h' y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL [CBDY_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  CBDY_SIMP_TAC[CBDY_RING_NORM_MUL] THEN BINOP_TAC THENL
   [FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_PRODUCT th) o rand o snd)) THEN
    CBDY_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN CBDY_SIMP_TAC[o_THM];
    SUBGOAL_THEN
     `ring_product K' {i | i < n} (\i. ITER i (s:C->C) zq) =
      ring_product K' {i | i < n} (\i. zq)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN CBDY_SIMP_TAC[ITER_FIXPOINT];
      ALL_TAC] THEN
    CBDY_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    CBDY_EXPAND_TAC "zq" THEN
    REWRITE_TAC[GSYM UNIT_GROUP_POW; GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
    MP_TAC(ISPECL [`unit_group (K':C ring)`; `qv:C`; `m:int`; `&n:int`]
      GROUP_ZPOW_MUL) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC INT_MUL_SYM]);;

(* The statement.                                                            *)
let UNRAMIFIED_DIAGONAL_NORM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) a b u1 u2 m1 m2.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit R u1 /\
        a = ring_mul K (h u1) (group_zpow (unit_group K) (h p) (&n * m1)) /\
        ring_unit R u2 /\
        b = ring_mul K (h u2) (group_zpow (unit_group K) (h p) (&n * m2))
        ==> ?a' b'. ring_unit K' a' /\ ring_unit K' b' /\
                    sigma_norm_pow (general_linear_group K')
                      (ring_matrix_map s) n
                      (ring_mat2 a' (ring_0 K') (ring_0 K') b') =
                    ring_matrix_map j (ring_mat2 a (ring_0 K) (ring_0 K) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `u1:B`]
   UNRAMIFIED_UNIT_NORM) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `u2:B`]
   UNRAMIFIED_UNIT_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:D` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:D` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul K' ((h':D->C) y1)
       (group_zpow (unit_group K') (h'((j':B->D) p)) m1)`;
    `ring_mul K' ((h':D->C) y2)
       (group_zpow (unit_group K') (h'((j':B->D) p)) m2)`] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `y1:D`;
    `m1:int`] CBDY_UNRAMIFIED_NORM_UNIT_ZPOW) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `y2:D`;
    `m2:int`] CBDY_UNRAMIFIED_NORM_UNIT_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  CBDY_SIMP_TAC[CBDY_SIGMA_NORM_POW_DIAGONAL] THEN
  SUBGOAL_THEN
   `!m. group_zpow (unit_group K) ((h:B->A) p) m IN ring_carrier K /\
        (j:A->C)(group_zpow (unit_group K) (h p) m) =
        group_zpow (unit_group K') (h'((j':B->D) p)) m`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `m:int`]
        GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER];
      MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
        GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `m:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
      CBDY_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u1:B) IN ring_carrier R /\ (u2:B) IN ring_carrier R /\
    (h:B->A) u1 IN ring_carrier K /\ h u2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CBDY_SIMP_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ;
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(K,K') (j:A->C)`);
               MATCH_MP RING_HOMOMORPHISM_0
                (ASSUME `ring_homomorphism(K,K') (j:A->C)`)]);;

let CBDY_DOMAIN_LEMMA_1 = prove
 (`!(r:A ring) x a b.
        integral_domain r /\ x IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ ring_mul r x b = ring_mul r a x /\ ~(a = b)
        ==> x = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_sub r b a:A`; `x:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  CBDY_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  MATCH_MP_TAC(TAUT `p ==> (p <=> q) ==> q`) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `a:A`; `b:A`] (RING_RULE
   `!(r:A ring) x a b.
        x IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r x b = ring_mul r a x
        ==> ring_mul r (ring_sub r b a) x = ring_0 r`)) THEN
  ASM_REWRITE_TAC[]);;

(* An element whose norm is the image of a diagonal matrix with distinct     *)
(* entries is diagonal.                                                      *)
let UNRAMIFIED_NORM_DIAGONAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) a b (d:C^2^2).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit K a /\ ring_unit K b /\ ~(a = b) /\
        d IN group_carrier(general_linear_group K') /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
        ring_matrix_map j (ring_mat2 a (ring_0 K) (ring_0 K) b)
        ==> ?a' b'. ring_unit K' a' /\ ring_unit K' b' /\
                    d = ring_mat2 a' (ring_0 K') (ring_0 K') b' /\
                    ring_product K' {i | i < n} (\i. ITER i s a') = j a /\
                    ring_product K' {i | i < n} (\i. ITER i s b') = j b`,
  REPLICATE_TAC 14 GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`d11:C`; `d12:C`; `d21:C`; `d22:C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  SUBGOAL_THEN
   `(d11:C) IN ring_carrier K' /\ d12 IN ring_carrier K' /\
    d21 IN ring_carrier K' /\ d22 IN ring_carrier K'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (d11:C) d12 d21 d22 IN
      group_carrier(general_linear_group K')` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier K /\ b IN ring_carrier K /\
    (j:A->C) a IN ring_carrier K' /\ j b IN ring_carrier K' /\
    ~(j a = j b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group K':(C^2^2)group,general_linear_group K')
     (ring_matrix_map (s:C->C))`
  ASSUME_TAC THENL
   [CBDY_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group K':(C^2^2)group`; `ring_matrix_map
     (s:C->C):C^2^2->C^2^2`;
    `n:num`; `ring_mat2 (d11:C) d12 d21 d22`] SIGMA_NORM_POW_COMMUTE) THEN
  ASM_REWRITE_TAC[CBDY_ITER_RING_MATRIX_MAP_MAT2; RING_MATRIX_MAP_MAT2] THEN
  CBDY_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MUL_MAT2; RING_MAT2_EQ;
               RING_0; RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL;
               MATCH_MP RING_HOMOMORPHISM_0
                (ASSUME `ring_homomorphism(K,K') (j:A->C)`)] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d12 = ring_0 K' /\ d21 = ring_0 (K':C ring)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDY_DOMAIN_LEMMA_1 THENL
     [MAP_EVERY EXISTS_TAC [`(j:A->C) a`; `(j:A->C) b`];
      MAP_EVERY EXISTS_TAC [`(j:A->C) b`; `(j:A->C) a`]] THEN
    CBDY_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`d11:C`; `d22:C`] THEN
  UNDISCH_TAC
   `ring_mat2 (d11:C) (ring_0 K') (ring_0 K') d22 IN
    group_carrier(general_linear_group K')` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `sigma_norm_pow (general_linear_group K') (ring_matrix_map (s:C->C)) n
      (ring_mat2 (d11:C) (ring_0 K') (ring_0 K') d22) =
    ring_matrix_map (j:A->C) (ring_mat2 a (ring_0 K) (ring_0 K) b)` THEN
  CBDY_SIMP_TAC[CBDY_SIGMA_NORM_POW_DIAGONAL; RING_MATRIX_MAP_MAT2;
               RING_MAT2_EQ] THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* Matrices: diagonal and unipotent elements, twisted centralizers.          *)
(* ========================================================================= *)

let CBDY_GL2_DIAG_INV = prove
 (`!(K:A ring) x y.
        ring_unit K x /\ ring_unit K y
        ==> group_inv (general_linear_group K)
              (ring_mat2 x (ring_0 K) (ring_0 K) y) =
            ring_mat2 (ring_inv K x) (ring_0 K) (ring_0 K) (ring_inv K y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
  CBDY_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_INV; RING_0] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_INV; RING_UNIT_IN_CARRIER;
               RING_MAT2_EQ; RING_MUL_RINV; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_1]);;

let CBDY_GL2_DIAG_ZPOW = prove
 (`!(K:A ring) x y.
        ring_unit K x /\ ring_unit K y
        ==> !m. group_zpow (general_linear_group K)
                  (ring_mat2 x (ring_0 K) (ring_0 K) y) m =
                ring_mat2 (group_zpow (unit_group K) x m)
                          (ring_0 K) (ring_0 K)
                          (group_zpow (unit_group K) y m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_INT_CASES; GROUP_ZPOW_POW; UNIT_GROUP_POW; UNIT_GROUP]
    THEN
  CBDY_SIMP_TAC[RING_MAT2_DIAGONAL_POW; RING_UNIT_IN_CARRIER;
               CBDY_GL2_DIAG_INV; RING_UNIT_POW]);;

(* The diagonal matrices of the constant term in the form of localgl2.ml.   *)
let CBDY_GL2_DIAG_ZPOW_MUL = prove
 (`!(K:A ring) x m r.
        ring_unit K x
        ==> group_mul (general_linear_group K)
              (group_zpow (general_linear_group K)
                 (ring_mat2 x (ring_0 K) (ring_0 K) (ring_1 K)) m)
              (group_zpow (general_linear_group K)
                 (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) x) r) =
            ring_mat2 (group_zpow (unit_group K) x m) (ring_0 K) (ring_0 K)
                      (group_zpow (unit_group K) x r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. ring_unit K (group_zpow (unit_group K) (x:A) k) /\
        group_zpow (unit_group K) (x:A) k IN ring_carrier K /\
        group_zpow (unit_group K) (ring_1 K:A) k = ring_1 K`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `x:A`; `k:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 UNIT_GROUP)); GROUP_ZPOW_ID];
    ALL_TAC] THEN
  CBDY_SIMP_TAC[CBDY_GL2_DIAG_ZPOW; RING_UNIT_1; GENERAL_LINEAR_GROUP] THEN
  CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ;
               RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_ADD_LZERO; RING_ADD_RZERO]);;

(* Upper triangular elements of the image of GL2(R).                         *)
let CBDY_GL2_INTEGRAL_UPPER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) al be ga.
        ring_monomorphism(R,K) h
        ==> (ring_mat2 al be (ring_0 K) ga IN
             IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group R)) <=>
             ?a b d. ring_unit R a /\ b IN ring_carrier R /\ ring_unit R d /\
                     al = h a /\ be = h b /\ ga = h d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:B`; `d:B`] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `c = ring_0 (R:B ring)` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `c:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ring_mat2 (a:B) b c d IN group_carrier(general_linear_group R)` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a:B`; `b:B`; `d:B`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_mat2 (a:B) b (ring_0 R) d IN
      group_carrier(general_linear_group R)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER];
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
     (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `ring_mat2 (a:B) b (ring_0 R) d` THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                    RING_MAT2_EQ] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0]]);;

(* The value of a Hecke function at the chosen element of a left coset.      *)
let CBDY_HECKE_FUNCTION_LEFT_COSET = prove
 (`!(G:A group) u (r0:X ring) (f:A->X) x.
        u subgroup_of G /\ f IN hecke_functions G u r0 /\
        x IN group_carrier G
        ==> f(@y. y IN left_coset G x u) = f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `left_coset G (x:A) u`]
    GL2_LEFT_COSET_SELECT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y = @y:A. y IN left_coset G x u` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`; `y:A`]
    LEFT_COSET_EQ_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    fst(strip_comb(lhand(concl th))) = `left_coset:A
      group->A->(A->bool)->A->bool`))
  THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(f:A->X) IN hecke_functions G u r0` THEN
  ASM_REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* The twisted centralizer is a closed subgroup.                             *)
let CBDY_GROUP_LEMMA_1 = GROUP_RULE
 `!G t d st:A.
        t IN group_carrier G /\ d IN group_carrier G /\ st IN group_carrier G
        ==> (group_mul G (group_mul G t d) (group_inv G st) = d <=>
             group_mul G t d = group_mul G d st)`;;

let CBDY_GROUP_LEMMA_2 = GROUP_RULE
 `!G t d st:A.
        t IN group_carrier G /\ d IN group_carrier G /\ st IN group_carrier G
        ==> (group_mul G t d = group_mul G d st <=>
             group_mul G (group_inv G t) d = group_mul G d (group_inv G st))`;;

let CBDY_TWISTED_CENTRALIZER_SUBGROUP = prove
 (`!(G:A group) (s:A->A) d.
        group_homomorphism(G,G) s /\ d IN group_carrier G
        ==> {t | t IN group_carrier G /\
                 group_mul G (group_mul G t d) (group_inv G (s t)) = d}
            subgroup_of G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> s x IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{t | t IN group_carrier G /\
         group_mul G (group_mul G t d) (group_inv G ((s:A->A) t)) = d} =
    {t | t IN group_carrier G /\ group_mul G t d = group_mul G d (s t)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:A` THEN
    ASM_CASES_TAC `(t:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDY_GROUP_LEMMA_1 THEN CBDY_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th ->
    CBDY_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th;
                 MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 REWRITE_RULE[group_homomorphism] th;
                 GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_MUL_LID;
                 GROUP_MUL_RID]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `t:A`; `d:A`; `(s:A->A) t`]
      CBDY_GROUP_LEMMA_2) THEN
    CBDY_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`t1:A`; `t2:A`] THEN STRIP_TAC THEN
    CBDY_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN
    CBDY_SIMP_TAC[GROUP_MUL_ASSOC]]);;

let CBDY_TWISTED_CENTRALIZER_CLOSED = prove
 (`!(G:A group) top (s:A->A) d.
        topological_group G top /\ hausdorff_space top /\
        continuous_map (top,top) s /\ d IN group_carrier G
        ==> closed_in top
              {t | t IN group_carrier G /\
                   group_mul G (group_mul G t d) (group_inv G (s t)) = d}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  MP_TAC(ISPECL
   [`\t:A. group_mul G (group_mul G t d) (group_inv G ((s:A->A) t))`;
    `top:A topology`; `top:A topology`; `{d:A}`]
   CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN ASM_REWRITE_TAC[]]);;

(* L = f - c on K, the twisted centralizer of a diagonal element.            *)

let CBDY_GL2_TWISTED_BASICS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p
        ==> field K /\ integral_domain R /\
            ring_monomorphism(R,K) h /\ ring_homomorphism(R,K) h /\
            (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\ h x = h y
                   ==> x = y) /\
            ring_homomorphism(K,K) f /\ ring_homomorphism(R,R) g /\
            (!r. r IN ring_carrier R ==> f(h r) = h(g r)) /\
            p IN ring_carrier R /\ ring_unit K (h p) /\ f(h p) = h p /\
            (!m. ring_unit K (group_zpow (unit_group K) (h p) m) /\
                 group_zpow (unit_group K) (h p) m IN ring_carrier K /\
                 f(group_zpow (unit_group K) (h p) m) =
                 group_zpow (unit_group K) (h p) m) /\
            IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R):B^2^2->bool)
            subgroup_of general_linear_group K /\
            group_homomorphism
             (general_linear_group K:(A^2^2)group,general_linear_group K)
             (ring_matrix_map f) /\
            IMAGE (ring_matrix_map f)
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R):B^2^2->bool))
            SUBSET
            IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(K,K) (f:A->A) /\ ring_homomorphism(R,R) (g:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier R /\ y IN ring_carrier R /\ (h:B->A) x = h y
          ==> x = y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(R,K) (h:B->A)` THEN
    SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p) /\ (f:A->A)(h p) = h p`
  STRIP_ASSUME_TAC THENL
   [CBDY_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `m:int`]
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `f:A->A`]
      GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `m:int`] o
      MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[];
    CBDY_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`y11:B`; `y12:B`; `y21:B`; `y22:B`] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_matrix_map (g:B->B) (ring_mat2 y11 y12 y21 y22)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
      REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN CBDY_SIMP_TAC[];
      MP_TAC(ISPECL [`R:B ring`; `R:B ring`; `g:B->B`]
        (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[]]]);;

(* The operator L = f - c0 on K is injective if it is on R.                  *)
let CBDY_TWISTED_EIGEN_FIELD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) c0.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        c0 IN ring_carrier R /\
        (!z. z IN ring_carrier R /\ g z = ring_mul R c0 z ==> z = ring_0 R)
        ==> !z. z IN ring_carrier K /\ f z = ring_mul K (h c0) z
                ==> z = ring_0 K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `z:A`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `k:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC `zq = group_zpow (unit_group K) ((h:B->A) p) k` THEN
  SUBGOAL_THEN
   `ring_unit K (zq:A) /\ zq IN ring_carrier K /\ (f:A->A) zq = zq`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:B->B) u = ring_mul R c0 u` ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:B->B) u IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A)((g:B->B) u) = h(ring_mul R c0 u)` MP_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[RING_MUL]] THEN
    CBDY_SIMP_TAC[RING_MUL;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`)] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `zq:A`] THEN
    SUBGOAL_THEN
     `(h:B->A) u IN ring_carrier K /\ h c0 IN ring_carrier K /\
      h(g u) IN ring_carrier K /\ ~(zq = ring_0 K)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; FIELD_UNIT]; ALL_TAC] THEN
    CBDY_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
    UNDISCH_TAC
     `(f:A->A)(ring_mul K ((h:B->A) u) zq) =
      ring_mul K (h c0) (ring_mul K (h u) zq)` THEN
    CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(K,K) (f:A->A)`)] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `u = ring_0 (R:B ring)` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]);;

(* identities for the orbital integral at a twisted diagonal element.        *)

(* (x n)^-1 (x dl sx^-1) (sx sn) = n^-1 dl sn                                *)
let CBDY_GROUP_LEMMA_3 = GROUP_RULE
 `!G x n dl sx sn:A.
        x IN group_carrier G /\ n IN group_carrier G /\
        dl IN group_carrier G /\ sx IN group_carrier G /\
        sn IN group_carrier G
        ==> group_mul G (group_inv G (group_mul G x n))
              (group_mul G
                 (group_mul G x (group_mul G dl (group_inv G sx)))
                 (group_mul G sx sn)) =
            group_mul G (group_inv G n) (group_mul G dl sn)`;;

(* t (x dl sx^-1) = (x dl sx^-1) st  <=>  (x^-1 t x) dl = dl (sx^-1 st sx)   *)
let CBDY_GROUP_LEMMA_4 = GROUP_RULE
 `!G x t dl sx st:A.
        x IN group_carrier G /\ t IN group_carrier G /\
        dl IN group_carrier G /\ sx IN group_carrier G /\
        st IN group_carrier G
        ==> (group_mul G t (group_mul G x (group_mul G dl (group_inv G sx))) =
             group_mul G (group_mul G x (group_mul G dl (group_inv G sx))) st
             <=>
             group_mul G (group_mul G (group_inv G x) (group_mul G t x)) dl =
             group_mul G dl
               (group_mul G (group_inv G sx) (group_mul G st sx)))`;;

(* (a y u)^-1 d (sa sy su) = u^-1 (y^-1 ((a^-1 (d sa)) sy)) su               *)
let CBDY_GROUP_LEMMA_5 = GROUP_RULE
 `!G a y u d sa sy su:A.
        a IN group_carrier G /\ y IN group_carrier G /\
        u IN group_carrier G /\ d IN group_carrier G /\
        sa IN group_carrier G /\ sy IN group_carrier G /\
        su IN group_carrier G
        ==> group_mul G (group_inv G (group_mul G (group_mul G a y) u))
              (group_mul G d (group_mul G (group_mul G sa sy) su)) =
            group_mul G
              (group_mul G (group_inv G u)
                 (group_mul G (group_inv G y)
                    (group_mul G
                       (group_mul G (group_inv G a) (group_mul G d sa)) sy)))
              su`;;

(* x (((ta nn) ep) u) = ((x ta x^-1) (x nn)) (ep u)                          *)
let CBDY_GROUP_LEMMA_6 = GROUP_RULE
 `!G x ta nn ep u:A.
        x IN group_carrier G /\ ta IN group_carrier G /\
        nn IN group_carrier G /\ ep IN group_carrier G /\
        u IN group_carrier G
        ==> group_mul G x
              (group_mul G (group_mul G (group_mul G ta nn) ep) u) =
            group_mul G
              (group_mul G
                 (group_mul G x (group_mul G ta (group_inv G x)))
                 (group_mul G x nn))
              (group_mul G ep u)`;;

(* (x ta x^-1) (x n1) u = x n2  <=>  (ta n1) u = n2                          *)
let CBDY_GROUP_LEMMA_7 = GROUP_RULE
 `!G x ta n1 n2 u:A.
        x IN group_carrier G /\ ta IN group_carrier G /\
        n1 IN group_carrier G /\ n2 IN group_carrier G /\
        u IN group_carrier G
        ==> (group_mul G x n2 =
             group_mul G
               (group_mul G
                  (group_mul G x (group_mul G ta (group_inv G x)))
                  (group_mul G x n1)) u <=>
             n2 = group_mul G (group_mul G ta n1) u)`;;

(* y^-1 (x ta x^-1) y = u  <=>  ta (x^-1 y) = (x^-1 y) u                     *)
let CBDY_GROUP_LEMMA_8 = GROUP_RULE
 `!G x ta y u:A.
        x IN group_carrier G /\ ta IN group_carrier G /\
        y IN group_carrier G /\ u IN group_carrier G
        ==> (group_mul G (group_inv G y)
               (group_mul G
                  (group_mul G x (group_mul G ta (group_inv G x))) y) = u <=>
             group_mul G ta (group_mul G (group_inv G x) y) =
             group_mul G (group_mul G (group_inv G x) y) u)`;;

(* ta ((b ep) u') = ((b ep) u') u  <=>  ta b = b ((ep u') u (ep u')^-1)      *)
let CBDY_GROUP_LEMMA_9 = GROUP_RULE
 `!G ta b w u:A.
        ta IN group_carrier G /\ b IN group_carrier G /\
        w IN group_carrier G /\ u IN group_carrier G
        ==> (group_mul G ta (group_mul G b w) =
             group_mul G (group_mul G b w) u <=>
             group_mul G ta b =
             group_mul G b (group_mul G w (group_mul G u (group_inv G w))))`;;

let CBDY_GL2_UNIPOTENT = prove
 (`!(K:A ring) z w.
        z IN ring_carrier K /\ w IN ring_carrier K
        ==> ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K) IN
            group_carrier(general_linear_group K) /\
            group_inv (general_linear_group K)
              (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K)) =
            ring_mat2 (ring_1 K) (ring_neg K z) (ring_0 K) (ring_1 K) /\
            group_mul (general_linear_group K)
              (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))
              (ring_mat2 (ring_1 K) w (ring_0 K) (ring_1 K)) =
            ring_mat2 (ring_1 K) (ring_add K z w) (ring_0 K) (ring_1 K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; GENERAL_LINEAR_GROUP] THEN
  CBDY_SIMP_TAC[RING_UNIT_1; RING_MATRIX_INV_MAT2_DET_1; RING_0; RING_1;
               RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0;
               RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_MUL_LZERO;
               RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL_RID; RING_ADD;
               RING_MUL] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]);;

let CBDY_GL2_UNIPOTENT_INV = prove
 (`!(K:A ring) z.
        z IN ring_carrier K
        ==> ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K) IN
            group_carrier(general_linear_group K) /\
            group_inv (general_linear_group K)
              (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K)) =
            ring_mat2 (ring_1 K) (ring_neg K z) (ring_0 K) (ring_1 K)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `z:A`] CBDY_GL2_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* diag(a,b) n(v) = [[a, a v],[0, b]].                                       *)
let CBDY_GL2_DIAG_UNIPOTENT = prove
 (`!(K:A ring) a b v.
        ring_unit K a /\ ring_unit K b /\ v IN ring_carrier K
        ==> ring_mat2 a (ring_0 K) (ring_0 K) b IN
            group_carrier(general_linear_group K) /\
            group_mul (general_linear_group K)
              (ring_mat2 a (ring_0 K) (ring_0 K) b)
              (ring_mat2 (ring_1 K) v (ring_0 K) (ring_1 K)) =
            ring_mat2 a (ring_mul K a v) (ring_0 K) b /\
            ring_mat2 a (ring_mul K a v) (ring_0 K) b IN
            group_carrier(general_linear_group K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; GENERAL_LINEAR_GROUP] THEN
  CBDY_SIMP_TAC[RING_0; RING_1; RING_UNIT_IN_CARRIER; RING_MUL;
               RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_MUL_LZERO;
               RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL_RID]);;

let CBDY_RING_LEMMA_16 = RING_RULE
 `!(r:A ring) a b cq z fz.
        a IN ring_carrier r /\ b IN ring_carrier r /\ cq IN ring_carrier r /\
        z IN ring_carrier r /\ fz IN ring_carrier r /\
        b = ring_mul r a cq
        ==> ring_add r (ring_mul r a fz) (ring_mul r (ring_neg r z) b) =
            ring_mul r a (ring_sub r fz (ring_mul r cq z))`;;

(* The orbit map at x n(z): (x n(z))^-1 d f(x n(z)) = diag(a,b) n(L z) for   *)
(* d = x diag(a,b) f(x)^-1, b = a cq, L z = f z - cq z.                      *)
let CBDY_GL2_TWISTED_ORBIT_MAP = prove
 (`!(K:A ring) (f:A->A) (x:A^2^2) a b cq z.
        ring_homomorphism(K,K) f /\
        x IN group_carrier(general_linear_group K) /\
        ring_unit K a /\ ring_unit K b /\ cq IN ring_carrier K /\
        ring_mul K a cq = b /\ z IN ring_carrier K
        ==> group_mul (general_linear_group K)
              (group_inv (general_linear_group K)
                 (group_mul (general_linear_group K) x
                    (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))))
              (group_mul (general_linear_group K)
                 (group_mul (general_linear_group K) x
                    (group_mul (general_linear_group K)
                       (ring_mat2 a (ring_0 K) (ring_0 K) b)
                       (group_inv (general_linear_group K)
                          (ring_matrix_map f x))))
                 (ring_matrix_map f
                    (group_mul (general_linear_group K) x
                       (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))))) =
            group_mul (general_linear_group K)
              (ring_mat2 a (ring_0 K) (ring_0 K) b)
              (ring_mat2 (ring_1 K)
                 (ring_sub K (f z) (ring_mul K cq z)) (ring_0 K) (ring_1 K))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group K:(A^2^2)group,general_linear_group K)
     (ring_matrix_map (f:A->A))`
  ASSUME_TAC THENL
   [CBDY_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) z IN ring_carrier K /\ (a:A) IN ring_carrier K /\
    (b:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `z:A`] CBDY_GL2_UNIPOTENT) THEN
  MP_TAC(ISPECL [`K:A ring`; `(f:A->A) z`; `(f:A->A) z`]
    CBDY_GL2_UNIPOTENT) THEN
  MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `(f:A->A) z`]
    CBDY_GL2_DIAG_UNIPOTENT) THEN
  MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`;
                 `ring_sub K ((f:A->A) z) (ring_mul K cq z)`]
    CBDY_GL2_DIAG_UNIPOTENT) THEN
  CBDY_SIMP_TAC[RING_SUB; RING_MUL] THEN
  REPLICATE_TAC 4 (DISCH_THEN(STRIP_ASSUME_TAC o check (K true))) THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:A->A)
      (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K)) =
    ring_mat2 (ring_1 K) (f z) (ring_0 K) (ring_1 K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:A->A) (x:A^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (general_linear_group K:(A^2^2)group,general_linear_group K)
       (ring_matrix_map (f:A->A))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    CBDY_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    CBDY_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
  CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_3] THEN
  CBDY_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MUL_MAT2; RING_0; RING_1;
               RING_NEG; RING_MUL; RING_MAT2_EQ; RING_MUL_LID;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
               RING_ADD_LZERO] THEN
  MATCH_MP_TAC CBDY_RING_LEMMA_16 THEN ASM_REWRITE_TAC[]);;

let CBDY_RING_LEMMA_17 = RING_RULE
 `!(r:A ring) hg hc hz pm hu ze.
        hg IN ring_carrier r /\ hc IN ring_carrier r /\
        hz IN ring_carrier r /\ pm IN ring_carrier r /\
        hu IN ring_carrier r /\ ze IN ring_carrier r /\
        ring_sub r hg (ring_mul r hc hz) = ring_mul r pm hu
        ==> ring_sub r (ring_mul r hg ze) (ring_mul r hc (ring_mul r hz ze)) =
            ring_mul r hu (ring_mul r pm ze)`;;

(* The operator L = f - c0 on K is onto if p^m R lies in L(R).               *)
let CBDY_TWISTED_DIFFERENCE_FIELD_SURJECTIVE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) c0 m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        c0 IN ring_carrier R /\
        (!r. r IN ring_carrier R
             ==> ?z. z IN ring_carrier R /\
                     ring_sub R (g z) (ring_mul R c0 z) =
                     ring_mul R (ring_pow R p m) r)
        ==> !w. w IN ring_carrier K
                ==> ?z. z IN ring_carrier K /\
                        ring_sub K (f z) (ring_mul K (h c0) z) = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:B->A) c0 IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `w = ring_0 (K:A ring)` THENL
   [EXISTS_TAC `ring_0 K:A` THEN
    CBDY_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_SUB_REFL;
                 MATCH_MP RING_HOMOMORPHISM_0
                  (ASSUME `ring_homomorphism(K,K) (f:A->A)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `w:A`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `k:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:B` o check (fun th ->
    is_forall(concl th) && free_in `m:num` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `ze = group_zpow (unit_group K) ((h:B->A) p) (k - &m)` THEN
  SUBGOAL_THEN
   `(ze:A) IN ring_carrier K /\ (f:A->A) ze = ze /\
    group_zpow (unit_group K) ((h:B->A) p) k =
    ring_mul K (ring_pow K (h p) m) ze`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "ze" THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM UNIT_GROUP_POW; GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `&m:int`;
                   `k - &m:int`] GROUP_ZPOW_ADD) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul K ((h:B->A) z0) ze` THEN
  SUBGOAL_THEN
   `(h:B->A) z0 IN ring_carrier K /\ h u IN ring_carrier K /\
    (g:B->B) z0 IN ring_carrier R /\ h(g z0) IN ring_carrier K /\
    (h:B->A) p IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CBDY_SIMP_TAC[RING_MUL;
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(K,K) (f:A->A)`)] THEN
  MATCH_MP_TAC CBDY_RING_LEMMA_17 THEN CBDY_SIMP_TAC[RING_POW] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:B->A` o check (fun th ->
    is_eq(concl th) && free_in `z0:B` (concl th) &&
    free_in `c0:B` (concl th))) THEN
  CBDY_SIMP_TAC[RING_MUL; RING_POW;
               MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(R,K) (h:B->A)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(R,K) (h:B->A)`);
               MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(R,K) (h:B->A)`)]);;

let CBDY_GL_MUL = prove
 (`!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
              ring_matrix_mul r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let CBDY_RING_LEMMA_15 = RING_RULE
 `!(r:A ring) v cq fv iv.
        v IN ring_carrier r /\ cq IN ring_carrier r /\ fv IN ring_carrier r /\
        iv IN ring_carrier r /\ v = ring_mul r cq fv /\
        ring_mul r v iv = ring_1 r
        ==> ring_mul r fv (ring_mul r cq iv) = ring_1 r`;;

let CBDY_RING_LEMMA_18 = RING_RULE
 `!(r:A ring) a x y.
        a IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r x a = ring_mul r a y
        ==> ring_mul r a y = ring_mul r a x`;;

let CBDY_RING_LEMMA_19 = RING_RULE
 `!(r:A ring) a b cq x y.
        a IN ring_carrier r /\ b IN ring_carrier r /\ cq IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r a cq = b /\ ring_mul r x b = ring_mul r a y
        ==> ring_mul r a y = ring_mul r a (ring_mul r cq x)`;;

let CBDY_RING_LEMMA_20 = RING_RULE
 `!(r:A ring) a b cq x y.
        a IN ring_carrier r /\ b IN ring_carrier r /\ cq IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r a cq = b /\ ring_mul r x a = ring_mul r b y
        ==> ring_mul r a x = ring_mul r a (ring_mul r cq y)`;;

(* t diag(a,b) = diag(a,b) f(t) forces t diagonal with fixed entries,        *)
(* when f z = (b/a) z has only the zero solution.                            *)
let CBDY_GL2_TWISTED_CENTRALIZER_DIAGONAL = prove
 (`!(K:A ring) (f:A->A) a b cq (t:A^2^2).
        field K /\ ring_homomorphism(K,K) f /\
        ring_unit K a /\ ring_unit K b /\ cq IN ring_carrier K /\
        ring_mul K a cq = b /\
        (!z. z IN ring_carrier K /\ f z = ring_mul K cq z ==> z = ring_0 K) /\
        t IN group_carrier(general_linear_group K) /\
        group_mul (general_linear_group K) t
          (ring_mat2 a (ring_0 K) (ring_0 K) b) =
        group_mul (general_linear_group K)
          (ring_mat2 a (ring_0 K) (ring_0 K) b) (ring_matrix_map f t)
        ==> ?t1 t2. ring_unit K t1 /\ ring_unit K t2 /\
                    f t1 = t1 /\ f t2 = t2 /\
                    t = ring_mat2 t1 (ring_0 K) (ring_0 K) t2`,
  REPLICATE_TAC 5 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`t11:A`; `t12:A`; `t21:A`; `t22:A`] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; CBDY_GL_MUL] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(t11:A) IN ring_carrier K /\ t12 IN ring_carrier K /\
    t21 IN ring_carrier K /\ t22 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (t11:A) t12 t21 t22 IN
      group_carrier(general_linear_group K)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier K /\ b IN ring_carrier K /\
    ~(a = ring_0 K) /\ ~(b = ring_0 K) /\
    (f:A->A) t11 IN ring_carrier K /\ f t12 IN ring_carrier K /\
    f t21 IN ring_carrier K /\ f t22 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && free_in `t22:A` (concl th))) THEN
  CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ; RING_MUL_RZERO;
               RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) t11 = t11 /\ f t12 = ring_mul K cq t12 /\
    t21 = ring_mul K cq (f t21) /\ f t22 = t22`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THENL
     [MAP_EVERY EXISTS_TAC [`K:A ring`; `a:A`] THEN CBDY_SIMP_TAC[] THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_18 THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`K:A ring`; `a:A`] THEN
      CBDY_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_19 THEN EXISTS_TAC `b:A` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`K:A ring`; `a:A`] THEN
      CBDY_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_20 THEN EXISTS_TAC `b:A` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`K:A ring`; `b:A`] THEN CBDY_SIMP_TAC[] THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_18 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t12 = ring_0 (K:A ring)` SUBST_ALL_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `t21 = ring_0 (K:A ring)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit K (t21:A)` ASSUME_TAC THENL
     [CBDY_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    ABBREV_TAC `iv = ring_inv K (t21:A)` THEN
    SUBGOAL_THEN
     `(iv:A) IN ring_carrier K /\ ring_mul K t21 iv = ring_1 K /\
      (f:A->A) iv = ring_inv K (f t21)`
    STRIP_ASSUME_TAC THENL
     [CBDY_EXPAND_TAC "iv" THEN
      CBDY_SIMP_TAC[RING_INV; RING_MUL_RINV;
                   MATCH_MP RING_HOMOMORPHISM_INV
                    (ASSUME `ring_homomorphism(K,K) (f:A->A)`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `iv = ring_0 (K:A ring)` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN CBDY_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_15 THEN EXISTS_TAC `t21:A` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `ring_mul K (t21:A) iv = ring_1 K` THEN
      CBDY_SIMP_TAC[RING_MUL_RZERO] THEN ASM_SMT_TAC[field]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`t11:A`; `t22:A`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_mat2 (t11:A) (ring_0 K) (ring_0 K) t22 IN
    group_carrier(general_linear_group K)` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN SIMP_TAC[]);;

let CBDY_GROUP_LEMMA_10 = GROUP_RULE
 `!G x t:A.
        x IN group_carrier G /\ t IN group_carrier G
        ==> group_mul G x
              (group_mul G
                 (group_mul G (group_inv G x) (group_mul G t x))
                 (group_inv G x)) = t`;;

let CBDY_GROUP_LEMMA_11 = GROUP_RULE
 `!G x t:A.
        x IN group_carrier G /\ t IN group_carrier G
        ==> group_mul G (group_inv G x)
              (group_mul G (group_mul G x (group_mul G t (group_inv G x))) x) =
            t`;;

(* For d = x diag(a,b) f(x)^-1: the twisted centralizer of d is the          *)
(* conjugate by x of the diagonal matrices with entries fixed by f.          *)
let CBDY_GL2_TWISTED_CENTRALIZER_CONJ = prove
 (`!(K:A ring) (f:A->A) (x:A^2^2) a b cq.
        field K /\ ring_homomorphism(K,K) f /\
        x IN group_carrier(general_linear_group K) /\
        ring_unit K a /\ ring_unit K b /\ cq IN ring_carrier K /\
        ring_mul K a cq = b /\
        (!z. z IN ring_carrier K /\ f z = ring_mul K cq z ==> z = ring_0 K)
        ==> {t | t IN group_carrier(general_linear_group K) /\
                 group_mul (general_linear_group K)
                   (group_mul (general_linear_group K) t
                      (group_mul (general_linear_group K) x
                         (group_mul (general_linear_group K)
                            (ring_mat2 a (ring_0 K) (ring_0 K) b)
                            (group_inv (general_linear_group K)
                               (ring_matrix_map f x)))))
                   (group_inv (general_linear_group K)
                      (ring_matrix_map f t)) =
                 group_mul (general_linear_group K) x
                   (group_mul (general_linear_group K)
                      (ring_mat2 a (ring_0 K) (ring_0 K) b)
                      (group_inv (general_linear_group K)
                         (ring_matrix_map f x)))} =
            {group_mul (general_linear_group K) x
               (group_mul (general_linear_group K)
                  (ring_mat2 t1 (ring_0 K) (ring_0 K) t2)
                  (group_inv (general_linear_group K) x)) | t1,t2 |
             ring_unit K t1 /\ ring_unit K t2 /\ f t1 = t1 /\ f t2 = t2}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group K:(A^2^2)group,general_linear_group K)
     (ring_matrix_map (f:A->A))`
  ASSUME_TAC THENL
   [CBDY_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC `dl:A^2^2 = ring_mat2 a (ring_0 K) (ring_0 K) b` THEN
  SUBGOAL_THEN
   `!y:A^2^2. y IN group_carrier G
              ==> ring_matrix_map (f:A->A) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:(A^2^2)group,G) (ring_matrix_map
     (f:A->A))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dl:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["dl"; "G"] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  ABBREV_TAC `sx:A^2^2 = ring_matrix_map (f:A->A) x` THEN
  SUBGOAL_THEN `(sx:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "sx" THEN CBDY_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `d:A^2^2 = group_mul G x (group_mul G dl (group_inv G sx))` THEN
  SUBGOAL_THEN `(d:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "d" THEN CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:A^2^2` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    ABBREV_TAC `st:A^2^2 = ring_matrix_map (f:A->A) t` THEN
    SUBGOAL_THEN `(st:A^2^2) IN group_carrier G` ASSUME_TAC THENL
     [CBDY_EXPAND_TAC "st" THEN CBDY_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:(A^2^2)group`; `t:A^2^2`; `d:A^2^2`; `st:A^2^2`]
      CBDY_GROUP_LEMMA_1) THEN
    ASM_REWRITE_TAC[] THEN CBDY_EXPAND_TAC "d" THEN
    MP_TAC(ISPECL [`G:(A^2^2)group`; `x:A^2^2`; `t:A^2^2`; `dl:A^2^2`;
                   `sx:A^2^2`; `st:A^2^2`] CBDY_GROUP_LEMMA_4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`K:A ring`; `f:A->A`; `a:A`; `b:A`; `cq:A`;
      `group_mul G (group_inv G x) (group_mul G t (x:A^2^2))`]
     CBDY_GL2_TWISTED_CENTRALIZER_DIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      FIRST_ASSUM(fun th ->
        CBDY_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                     MATCH_MP GROUP_HOMOMORPHISM_INV th;
                     GROUP_MUL; GROUP_INV]);
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t1:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t2:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && free_in `t2:A` (concl th) &&
      free_in `t:A^2^2` (concl th))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDY_GROUP_LEMMA_10 THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t1:A` (X_CHOOSE_THEN `t2:A`
      STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `dg:A^2^2 = ring_mat2 t1 (ring_0 K) (ring_0 K) t2` THEN
    SUBGOAL_THEN
     `(dg:A^2^2) IN group_carrier G /\
      ring_matrix_map (f:A->A) dg = dg /\
      group_mul G dg dl = group_mul G dl dg`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY CBDY_UNABBREV_TAC ["dg"; "dl"; "G"] THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                      RING_MATRIX_MAP_MAT2; CBDY_GL_MUL] THEN
      SUBGOAL_THEN
       `(t1:A) IN ring_carrier K /\ t2 IN ring_carrier K /\
        (a:A) IN ring_carrier K /\ b IN ring_carrier K`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ;
                   RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO;
                   RING_ADD_RZERO; RING_MUL;
                   MATCH_MP RING_HOMOMORPHISM_0
                    (ASSUME `ring_homomorphism(K,K) (f:A->A)`)] THEN
      ASM_SMT_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:A^2^2) IN group_carrier G` ASSUME_TAC THENL
     [CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `t:A^2^2`)) THEN
    ABBREV_TAC
     `tq:A^2^2 = group_mul G x (group_mul G dg (group_inv G x))` THEN
    ABBREV_TAC `st:A^2^2 = ring_matrix_map (f:A->A) tq` THEN
    SUBGOAL_THEN
     `(st:A^2^2) IN group_carrier G /\
      st = group_mul G sx (group_mul G dg (group_inv G sx))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY CBDY_EXPAND_TAC ["st"; "tq"] THEN
      FIRST_ASSUM(fun th ->
        CBDY_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                     MATCH_MP GROUP_HOMOMORPHISM_INV th;
                     GROUP_MUL; GROUP_INV]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:(A^2^2)group`; `tq:A^2^2`; `d:A^2^2`; `st:A^2^2`]
      CBDY_GROUP_LEMMA_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CBDY_EXPAND_TAC "d" THEN
    MP_TAC(ISPECL [`G:(A^2^2)group`; `x:A^2^2`; `tq:A^2^2`; `dl:A^2^2`;
                   `sx:A^2^2`; `st:A^2^2`] CBDY_GROUP_LEMMA_4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CBDY_EXPAND_TAC "tq" THEN CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_11]]);;

(* An upper triangular matrix times an element of the image of GL2(R) that   *)
(* is again upper triangular.                                                *)
let CBDY_GL2_UPPER_MUL_INTEGRAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) a1 b1 c1 a2 b2 c2 (u:A^2^2).
        field K /\ ring_monomorphism(R,K) h /\
        a1 IN ring_carrier K /\ b1 IN ring_carrier K /\
        c1 IN ring_carrier K /\ ~(c1 = ring_0 K) /\
        u IN IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group R)) /\
        ring_matrix_mul K (ring_mat2 a1 b1 (ring_0 K) c1) u =
        ring_mat2 a2 b2 (ring_0 K) c2
        ==> ?v1 r v2. ring_unit R v1 /\ r IN ring_carrier R /\
                      ring_unit R v2 /\
                      a2 = ring_mul K a1 (h v1) /\
                      b2 = ring_add K (ring_mul K a1 (h r))
                                      (ring_mul K b1 (h v2)) /\
                      c2 = ring_mul K c1 (h v2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE; EXISTS_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u11:B` (X_CHOOSE_THEN `u12:B`
   (X_CHOOSE_THEN `u21:B` (X_CHOOSE_THEN `u22:B`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) o
    check (is_exists o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(u11:B) IN ring_carrier R /\ u12 IN ring_carrier R /\
    u21 IN ring_carrier R /\ u22 IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (u11:B) u12 u21 u22 IN
      group_carrier(general_linear_group R)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A) u11 IN ring_carrier K /\ h u12 IN ring_carrier K /\
    h u21 IN ring_carrier K /\ h u22 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && free_in `c2:A` (concl th))) THEN
  CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ; RING_MUL_LZERO;
               RING_ADD_LZERO; RING_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `u21 = ring_0 (R:B ring)` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `u21:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`K:A ring`; `c1:A`; `(h:B->A) u21`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u11:B`; `u12:B`; `u22:B`] THEN
  UNDISCH_TAC
   `ring_mat2 (u11:B) u12 (ring_0 R) u22 IN
    group_carrier(general_linear_group R)` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (rand(concl th) = `a2:A` || rand(concl th) = `b2:A` ||
     rand(concl th) = `c2:A`)))) THEN
  CBDY_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL;
               MATCH_MP RING_HOMOMORPHISM_0
                (ASSUME `ring_homomorphism(R,K) (h:B->A)`)]);;

(* If p^i is the image of a unit of R then i = 0.                            *)
let CBDY_DVR_ZPOW_EQ_UNIT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p v i.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_unit R v /\ group_zpow (unit_group K) (h p) i = h v
        ==> i = &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CBDO_VDET_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `ring_1 R:B`; `v:B`] THEN
  ASM_REWRITE_TAC[RING_UNIT_1; GROUP_ZPOW_0; UNIT_GROUP] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `(h:B->A) v IN ring_carrier K` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CBDY_SIMP_TAC[RING_MUL_LID; RING_MUL_RID;
               MATCH_MP RING_HOMOMORPHISM_1
                (ASSUME `ring_homomorphism(R,K) (h:B->A)`)]);;

(* x {diag(p^i,p^j)} x^-1 meets the conjugates of U trivially; n(z) modulo  *)
(* that lattice and U.                                                       *)

let CBDY_GROUP_LEMMA_12 = GROUP_RULE
 `!G x y:A.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G x (group_mul G (group_inv G x) y) = y`;;

(* Every y is (x diag(p^i,p^j) x^-1) (x n(z)) u with u in U.                 *)
let CBDY_GL2_IWASAWA_CONJ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (x:A^2^2) (y:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN group_carrier(general_linear_group K) /\
        y IN group_carrier(general_linear_group K)
        ==> ?i j z u.
              z IN ring_carrier K /\
              u IN IMAGE (ring_matrix_map h)
                         (group_carrier(general_linear_group R)) /\
              y = group_mul (general_linear_group K)
                    (group_mul (general_linear_group K)
                       (group_mul (general_linear_group K) x
                          (group_mul (general_linear_group K)
                             (ring_mat2
                                (group_zpow (unit_group K) (h p) i)
                                (ring_0 K) (ring_0 K)
                                (group_zpow (unit_group K) (h p) j))
                             (group_inv (general_linear_group K) x)))
                       (group_mul (general_linear_group K) x
                          (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))))
                    u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`;
    `group_mul (general_linear_group K)
       (group_inv (general_linear_group K) x) (y:A^2^2)`]
   GL2_IWASAWA_DECOMPOSITION_DIAG) THEN
  CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `a1:A`
   (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `u':A^2^2` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `a1:A`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `a2:A`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier K /\ ~(a1 = ring_0 K) /\
    (a2:A) IN ring_carrier K /\ ~(a2 = ring_0 K)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v2:B` (X_CHOOSE_THEN `j:int`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:B` (X_CHOOSE_THEN `i:int`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `qi = group_zpow (unit_group K) ((h:B->A) p) i` THEN
  ABBREV_TAC `qj = group_zpow (unit_group K) ((h:B->A) p) j` THEN
  ABBREV_TAC `qn = ring_inv K (qi:A)` THEN
  SUBGOAL_THEN
   `ring_unit K (qi:A) /\ qi IN ring_carrier K /\
    ring_unit K (qj:A) /\ qj IN ring_carrier K /\
    (qn:A) IN ring_carrier K /\ ring_mul K qi qn = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["qn"; "qi"; "qj"] THEN
    CBDY_SIMP_TAC[RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v1:B) IN ring_carrier R /\ (v2:B) IN ring_carrier R /\
    (h:B->A) v1 IN ring_carrier K /\ h v2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K (ring_mul K z qj) (qn:A) IN ring_carrier K`
  ASSUME_TAC THENL [CBDY_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`i:int`; `j:int`; `ring_mul K (ring_mul K z qj) (qn:A)`;
    `group_mul (general_linear_group K)
       (ring_mat2 ((h:B->A) v1) (ring_0 K) (ring_0 K) (h v2))
       (u':A^2^2)`] THEN
  CBDY_SIMP_TAC[RING_MUL] THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC
   `U = IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring)):B^2^2->bool)`
                THEN
  SUBGOAL_THEN
   `ring_mat2 ((h:B->A) v1) (ring_0 K) (ring_0 K) (h v2) IN
    (U:A^2^2->bool)`
  ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "U" THEN CBDY_SIMP_TAC[CBDY_GL2_INTEGRAL_UPPER] THEN
    MAP_EVERY EXISTS_TAC [`v1:B`; `ring_0 R:B`; `v2:B`] THEN
    ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(U:A^2^2->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A^2^2. w IN U ==> w IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(U:A^2^2->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ta:A^2^2 = ring_mat2 (qi:A) (ring_0 K) (ring_0 K) qj` THEN
  ABBREV_TAC
   `nn:A^2^2 =
    ring_mat2 (ring_1 K) (ring_mul K (ring_mul K z qj) (qn:A))
              (ring_0 K) (ring_1 K)` THEN
  ABBREV_TAC
   `ep:A^2^2 = ring_mat2 ((h:B->A) v1) (ring_0 K) (ring_0 K) (h v2)` THEN
  SUBGOAL_THEN
   `(ta:A^2^2) IN group_carrier G /\ (nn:A^2^2) IN group_carrier G /\
    (ep:A^2^2) IN group_carrier G /\ (u':A^2^2) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CBDY_SIMP_TAC[] THEN MAP_EVERY CBDY_EXPAND_TAC ["ta"; "nn"; "G"] THEN
    CBDY_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1;
                 RING_MUL];
    ALL_TAC] THEN
  CBDY_SIMP_TAC[GSYM CBDY_GROUP_LEMMA_6] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_mul G ta nn) ep) (u':A^2^2) =
    group_mul G (group_inv G x) y`
  SUBST1_TAC THENL
   [ALL_TAC; CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_12]] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && free_in `y:A^2^2` (concl th) &&
    free_in `u':A^2^2` (concl th))) THEN
  CBDY_EXPAND_TAC "G" THEN REWRITE_TAC[CBDY_GL_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MAP_EVERY CBDY_UNABBREV_TAC ["ta"; "nn"; "ep"] THEN
  CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
               RING_MAT2_EQ; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID] THEN
  REPEAT CONJ_TAC THEN
  CBDY_RING_TAC [ASSUME `ring_mul K (qi:A) qn = ring_1 K`]);;

(* the lattice and U).                                                       *)

(* (x diag(p^i,p^j) x^-1) (x n(z1)) u = x n(z2) with u in U forces           *)
(* z2 = z1 + h r with r in R (and i = j = 0).                                *)
let CBDY_GL2_UNIPOTENT_EQUIV = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (x:A^2^2) z1 z2 i j (u:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN group_carrier(general_linear_group K) /\
        z1 IN ring_carrier K /\ z2 IN ring_carrier K /\
        u IN IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group R)) /\
        group_mul (general_linear_group K) x
          (ring_mat2 (ring_1 K) z2 (ring_0 K) (ring_1 K)) =
        group_mul (general_linear_group K)
          (group_mul (general_linear_group K)
             (group_mul (general_linear_group K) x
                (group_mul (general_linear_group K)
                   (ring_mat2 (group_zpow (unit_group K) (h p) i)
                              (ring_0 K) (ring_0 K)
                              (group_zpow (unit_group K) (h p) j))
                   (group_inv (general_linear_group K) x)))
             (group_mul (general_linear_group K) x
                (ring_mat2 (ring_1 K) z1 (ring_0 K) (ring_1 K))))
          u
        ==> ?r. r IN ring_carrier R /\ z2 = ring_add K z1 (h r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; I_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `qi = group_zpow (unit_group K) ((h:B->A) p) i` THEN
  ABBREV_TAC `qj = group_zpow (unit_group K) ((h:B->A) p) j` THEN
  SUBGOAL_THEN
   `ring_unit K (qi:A) /\ qi IN ring_carrier K /\
    ring_unit K (qj:A) /\ qj IN ring_carrier K /\ ~(qj = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["qi"; "qj"] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group R):B^2^2->bool)
      subgroup_of general_linear_group K` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && free_in `z2:A` (concl th))) THEN
  MP_TAC(ISPECL
   [`general_linear_group K:(A^2^2)group`; `x:A^2^2`;
    `ring_mat2 (qi:A) (ring_0 K) (ring_0 K) qj`;
    `ring_mat2 (ring_1 K) (z1:A) (ring_0 K) (ring_1 K)`;
    `ring_mat2 (ring_1 K) (z2:A) (ring_0 K) (ring_1 K)`;
    `u:A^2^2`] CBDY_GROUP_LEMMA_7) THEN
  CBDY_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0] THEN
  DISCH_THEN(K ALL_TAC) THEN
  CBDY_SIMP_TAC[CBDY_GL_MUL; RING_MATRIX_MUL_MAT2; RING_0; RING_1;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL_RID; RING_MUL] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `qi:A`; `ring_mul K qi (z1:A)`;
    `qj:A`; `ring_1 K:A`; `z2:A`; `ring_1 K:A`; `u:A^2^2`]
   CBDY_GL2_UPPER_MUL_INTEGRAL) THEN
  CBDY_SIMP_TAC[RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:B` (X_CHOOSE_THEN `r:B`
   (X_CHOOSE_THEN `v2:B` (STRIP_ASSUME_TAC o GSYM)))) THEN
  SUBGOAL_THEN
   `(h:B->A) v1 IN ring_carrier K /\ h v2 IN ring_carrier K /\
    h r IN ring_carrier K /\ h(ring_1 R) = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `i:int = &0 /\ j:int = &0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDO_VDET_UNIQUE THENL
     [MAP_EVERY EXISTS_TAC
       [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `v1:B`; `ring_1 R:B`];
      MAP_EVERY EXISTS_TAC
       [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `v2:B`; `ring_1 R:B`]] THEN
    ASM_REWRITE_TAC[RING_UNIT_1; GROUP_ZPOW_0; UNIT_GROUP] THENL
     [CBDY_RING_ASM_TAC [`v1:B`]; CBDY_RING_ASM_TAC [`v2:B`]];
    ALL_TAC] THEN
  MAP_EVERY CBDY_UNABBREV_TAC ["qi"; "qj"] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    mem (fst(dest_var(lhand(concl th)))) ["i"; "j"]))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GROUP_ZPOW_0; UNIT_GROUP]) THEN
  EXISTS_TAC `r:B` THEN ASM_REWRITE_TAC[] THEN
  CBDY_RING_ASM_TAC [`v2:B`; `z2:A`]);;

(* y^-1 (x diag(p^i,p^j) x^-1) y in U forces i = j = 0.                      *)
let CBDY_GL2_CONJ_DIAG_INTEGRAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (x:A^2^2) (y:A^2^2) i j.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN group_carrier(general_linear_group K) /\
        y IN group_carrier(general_linear_group K) /\
        group_mul (general_linear_group K)
          (group_inv (general_linear_group K) y)
          (group_mul (general_linear_group K)
             (group_mul (general_linear_group K) x
                (group_mul (general_linear_group K)
                   (ring_mat2 (group_zpow (unit_group K) (h p) i)
                              (ring_0 K) (ring_0 K)
                              (group_zpow (unit_group K) (h p) j))
                   (group_inv (general_linear_group K) x)))
             y) IN
        IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R))
        ==> i = &0 /\ j = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; I_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `qi = group_zpow (unit_group K) ((h:B->A) p) i` THEN
  ABBREV_TAC `qj = group_zpow (unit_group K) ((h:B->A) p) j` THEN
  SUBGOAL_THEN
   `ring_unit K (qi:A) /\ qi IN ring_carrier K /\
    ring_unit K (qj:A) /\ qj IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["qi"; "qj"] THEN ASM_REWRITE_TAC[]; ALL_TAC]
     THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC
   `U = IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring)):B^2^2->bool)`
                THEN
  ABBREV_TAC `ta:A^2^2 = ring_mat2 (qi:A) (ring_0 K) (ring_0 K) qj` THEN
  SUBGOAL_THEN `(ta:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["ta"; "G"] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:A^2^2. w IN U ==> w IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(U:A^2^2->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u:A^2^2 =
    group_mul G (group_inv G y)
      (group_mul G (group_mul G x (group_mul G ta (group_inv G x))) y)` THEN
  SUBGOAL_THEN `(u:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [CBDY_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A^2^2)group`; `x:A^2^2`; `ta:A^2^2`; `y:A^2^2`;
                 `u:A^2^2`] CBDY_GROUP_LEMMA_8) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`;
    `group_mul G (group_inv G x) (y:A^2^2)`]
   GL2_IWASAWA_DECOMPOSITION_DIAG) THEN
  CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `a1:A`
   (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `u':A^2^2` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier K /\ ~(a1 = ring_0 K) /\
    (a2:A) IN ring_carrier K /\ ~(a2 = ring_0 K)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (K:A ring)
      (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))
      (ring_mat2 a1 (ring_0 K) (ring_0 K) a2) =
    ring_mat2 a1 (ring_mul K z a2) (ring_0 K) a2`
  SUBST_ALL_TAC THENL
   [CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL; RING_MAT2_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `bq:A^2^2 = ring_mat2 a1 (ring_mul K z a2) (ring_0 K) a2` THEN
  SUBGOAL_THEN `(bq:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["bq"; "G"] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
    CBDY_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G x) (y:A^2^2) = group_mul G bq u'`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN CBDY_EXPAND_TAC "G" THEN
    REWRITE_TAC[CBDY_GL_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A^2^2)group`; `ta:A^2^2`; `bq:A^2^2`; `u':A^2^2`;
                 `u:A^2^2`] CBDY_GROUP_LEMMA_9) THEN
  CBDY_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC
   `w:A^2^2 = group_mul G u' (group_mul G u (group_inv G u'))` THEN
  SUBGOAL_THEN `(w:A^2^2) IN U` ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "w" THEN UNDISCH_TAC `(U:A^2^2->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  CBDY_UNABBREV_TAC "bq" THEN
  MAP_EVERY CBDY_EXPAND_TAC ["ta"; "G"] THEN REWRITE_TAC[CBDY_GL_MUL] THEN
  CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MUL; RING_MUL_LZERO;
               RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `a1:A`; `ring_mul K z (a2:A)`;
    `a2:A`; `ring_mul K qi (a1:A)`; `ring_mul K qi (ring_mul K z (a2:A))`;
    `ring_mul K qj (a2:A)`; `w:A^2^2`] CBDY_GL2_UPPER_MUL_INTEGRAL) THEN
  CBDY_SIMP_TAC[RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:B` (X_CHOOSE_THEN `r:B`
   (X_CHOOSE_THEN `v2:B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(h:B->A) v1 IN ring_carrier K /\ h v2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  CONJ_TAC THEN MATCH_MP_TAC CBDY_DVR_ZPOW_EQ_UNIT THENL
   [MAP_EVERY EXISTS_TAC
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `v1:B`];
    MAP_EVERY EXISTS_TAC
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `v2:B`]] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THENL
   [MAP_EVERY EXISTS_TAC [`K:A ring`; `a1:A`];
    MAP_EVERY EXISTS_TAC [`K:A ring`; `a2:A`]] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_MUL_SYM]);;

let CBDY_GROUP_LEMMA_15 = GROUP_RULE
 `!G d n n':A.
        d IN group_carrier G /\ n IN group_carrier G /\ n' IN group_carrier G
        ==> group_mul G (group_inv G (group_mul G d n)) (group_mul G d n') =
            group_mul G (group_inv G n) n'`;;

(* diag(a,b) n(eta0) U = diag(a,b) n(eta0') U iff eta0' - eta0 is in h(R).   *)
let CBDY_GL2_DIAG_UNIPOTENT_COSET_EQ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) a b eta0 eta0'.
        ring_monomorphism(R,K) h /\
        ring_unit K a /\ ring_unit K b /\
        eta0 IN ring_carrier K /\ eta0' IN ring_carrier K
        ==> (left_coset (general_linear_group K)
               (group_mul (general_linear_group K)
                  (ring_mat2 a (ring_0 K) (ring_0 K) b)
                  (ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K)))
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) =
             left_coset (general_linear_group K)
               (group_mul (general_linear_group K)
                  (ring_mat2 a (ring_0 K) (ring_0 K) b)
                  (ring_mat2 (ring_1 K) eta0' (ring_0 K) (ring_1 K)))
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) <=>
             ?r. r IN ring_carrier R /\
                 ring_add K (ring_neg K eta0) eta0' = h r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
   (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_GL_SUBGROUP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 a (ring_0 K) (ring_0 K) b IN
    group_carrier(general_linear_group (K:A ring)) /\
    ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K) IN
    group_carrier(general_linear_group (K:A ring)) /\
    ring_mat2 (ring_1 K) eta0' (ring_0 K) (ring_1 K) IN
    group_carrier(general_linear_group (K:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                    RING_UNIT_1];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o lhand o snd) THEN
  CBDY_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_15; CBDY_GL2_UNIPOTENT_INV;
                CBDY_GL2_UNIPOTENT; RING_NEG; CBDY_GL2_INTEGRAL_UPPER] THEN
  EQ_TAC THENL
   [MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`ring_1 R:B`; `r:B`; `ring_1 R:B`] THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1]]);;

let CBDY_RING_LEMMA_28 = RING_RULE
 `!(r:A ring) a b q1 q2 v1 v2 cq z.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        q1 IN ring_carrier r /\ q2 IN ring_carrier r /\
        v1 IN ring_carrier r /\ v2 IN ring_carrier r /\
        cq IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r v1 q1 = a /\ ring_mul r v2 q2 = b /\
        ring_mul r a cq = b
        ==> a = ring_mul r q1 v1 /\
            ring_mul r a (ring_mul r cq z) =
            ring_mul r (ring_mul r z q2) v2 /\
            b = ring_mul r q2 v2`;;

(* The cosets of the constant term are the cosets diag(a,b) n(eta0) U.       *)
let CBDY_GL2_CONSTANT_TERM_COSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) a b u1 u2 k1 k2 cq z.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_unit R u1 /\
        ring_mul K (h u1) (group_zpow (unit_group K) (h p) k1) = a /\
        ring_unit R u2 /\
        ring_mul K (h u2) (group_zpow (unit_group K) (h p) k2) = b /\
        cq IN ring_carrier K /\ ring_mul K a cq = b /\
        z IN ring_carrier K
        ==> left_coset (general_linear_group K)
              (group_mul (general_linear_group K)
                 (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))
                 (group_mul (general_linear_group K)
                    (group_zpow (general_linear_group K)
                       (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) k1)
                    (group_zpow (general_linear_group K)
                       (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
                       k2)))
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group R))) =
            left_coset (general_linear_group K)
              (group_mul (general_linear_group K)
                 (ring_mat2 a (ring_0 K) (ring_0 K) b)
                 (ring_mat2 (ring_1 K) (ring_mul K cq z)
                            (ring_0 K) (ring_1 K)))
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; I_THM] THEN STRIP_TAC THEN
  CBDY_SIMP_TAC[CBDY_GL2_DIAG_ZPOW_MUL] THEN
  ABBREV_TAC `q1 = group_zpow (unit_group K) ((h:B->A) p) k1` THEN
  ABBREV_TAC `q2 = group_zpow (unit_group K) ((h:B->A) p) k2` THEN
  SUBGOAL_THEN
   `ring_unit K (q1:A) /\ q1 IN ring_carrier K /\
    ring_unit K (q2:A) /\ q2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["q1"; "q2"] THEN ASM_REWRITE_TAC[]; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `(u1:B) IN ring_carrier R /\ (u2:B) IN ring_carrier R /\
    (h:B->A) u1 IN ring_carrier K /\ h u2 IN ring_carrier K /\
    ring_unit K (h u1) /\ ring_unit K (h u2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K (a:A) /\ ring_unit K (b:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_mul K ((h:B->A) u1) q1 = a`;
      `ring_mul K ((h:B->A) u2) q2 = b`] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN CBDY_SIMP_TAC[RING_UNIT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier K /\ (b:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ_EXISTS o snd) THEN
  CBDY_SIMP_TAC[CBDY_GL2_DIAG_UNIPOTENT; GROUP_MUL; RING_UNIT_1;
               RING_MUL; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `ring_mat2 ((h:B->A) u1) (ring_0 K) (ring_0 K) (h u2)` THEN
  CONJ_TAC THENL
   [CBDY_SIMP_TAC[CBDY_GL2_INTEGRAL_UPPER] THEN
    MAP_EVERY EXISTS_TAC [`u1:B`; `ring_0 R:B`; `u2:B`] THEN
    ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  CBDY_SIMP_TAC[CBDY_GL_MUL; RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
               RING_ADD; RING_MAT2_EQ; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID] THEN
  MP_TAC(ISPECL
   [`K:A ring`; `a:A`; `b:A`; `q1:A`; `q2:A`; `(h:B->A) u1`; `(h:B->A) u2`;
    `cq:A`; `z:A`] CBDY_RING_LEMMA_28) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CBDY_GROUP_LEMMA_13 = GROUP_RULE
 `!G x s t:A.
        x IN group_carrier G /\ s IN group_carrier G /\ t IN group_carrier G
        ==> group_mul G (group_mul G x (group_mul G s (group_inv G x)))
                        (group_mul G x (group_mul G t (group_inv G x))) =
            group_mul G x (group_mul G (group_mul G s t) (group_inv G x))`;;

let CBDY_GROUP_LEMMA_14 = GROUP_RULE
 `!G x s:A.
        x IN group_carrier G /\ s IN group_carrier G
        ==> group_inv G (group_mul G x (group_mul G s (group_inv G x))) =
            group_mul G x (group_mul G (group_inv G s) (group_inv G x))`;;

let CBDY_GROUP_LEMMA_16 = GROUP_RULE
 `!G x:A.
        x IN group_carrier G
        ==> group_mul G x (group_mul G (group_id G) (group_inv G x)) =
            group_id G`;;

(* (a (x n1)) (n2 u) = (a (x (n1 n2))) u                                     *)
let CBDY_GROUP_LEMMA_17 = GROUP_RULE
 `!G a x n1 n2 u:A.
        a IN group_carrier G /\ x IN group_carrier G /\
        n1 IN group_carrier G /\ n2 IN group_carrier G /\
        u IN group_carrier G
        ==> group_mul G (group_mul G a (group_mul G x (group_mul G n1 n2))) u =
            group_mul G (group_mul G a (group_mul G x n1)) (group_mul G n2
              u)`;;

(* (t d) st^-1 = d  <=>  t^-1 (d st) = d                                     *)
let CBDY_GROUP_LEMMA_18 = GROUP_RULE
 `!G t d st:A.
        t IN group_carrier G /\ d IN group_carrier G /\
        st IN group_carrier G
        ==> (group_mul G (group_mul G t d) (group_inv G st) = d <=>
             group_mul G (group_inv G t) (group_mul G d st) = d)`;;

(* The image of L = s - c is a normal subgroup of the additive group.        *)
let CBDY_TWISTED_DIFFERENCE_IMAGE_SUBGROUP = prove
 (`!(r:A ring) (s:A->A) c.
        ring_homomorphism(r,r) s /\ c IN ring_carrier r
        ==> IMAGE (\z. ring_sub r (s z) (ring_mul r c z)) (ring_carrier r)
            normal_subgroup_of ring_additive_group r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->A`; `c:A`]
    CBDY_TWISTED_DIFFERENCE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [CBDY_SIMP_TAC[];
    EXISTS_TAC `ring_0 r:A` THEN ASM_REWRITE_TAC[RING_0];
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXISTS_TAC `ring_neg r y:A` THEN
    CBDY_SIMP_TAC[RING_NEG];
    X_GEN_TAC `y1:A` THEN DISCH_TAC THEN X_GEN_TAC `y2:A` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_add r y1 y2:A` THEN CBDY_SIMP_TAC[RING_ADD]]);;

(* The diagonal matrices diag(q^i,q^j) form a group.                         *)
let CBDY_GL2_ZPOW_DIAG_GROUP = prove
 (`!(K:A ring) q.
        ring_unit K q
        ==> (!i j. ring_mat2 (group_zpow (unit_group K) q i) (ring_0 K)
                             (ring_0 K) (group_zpow (unit_group K) q j) IN
                   group_carrier(general_linear_group K)) /\
            ring_mat2 (group_zpow (unit_group K) q (&0)) (ring_0 K)
                      (ring_0 K) (group_zpow (unit_group K) q (&0)) =
            group_id(general_linear_group K) /\
            (!i j. group_inv (general_linear_group K)
                     (ring_mat2 (group_zpow (unit_group K) q i) (ring_0 K)
                                (ring_0 K) (group_zpow (unit_group K) q j)) =
                   ring_mat2 (group_zpow (unit_group K) q (--i)) (ring_0 K)
                             (ring_0 K) (group_zpow (unit_group K) q (--j))) /\
            (!i j i' j'.
                   group_mul (general_linear_group K)
                     (ring_mat2 (group_zpow (unit_group K) q i) (ring_0 K)
                                (ring_0 K) (group_zpow (unit_group K) q j))
                     (ring_mat2 (group_zpow (unit_group K) q i') (ring_0 K)
                                (ring_0 K) (group_zpow (unit_group K) q j')) =
                   ring_mat2 (group_zpow (unit_group K) q (i + i')) (ring_0 K)
                             (ring_0 K)
                             (group_zpow (unit_group K) q (j + j')))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. ring_unit K (group_zpow (unit_group K) (q:A) k) /\
        group_zpow (unit_group K) (q:A) k IN ring_carrier K`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `q:A`; `k:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  CBDY_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; CBDY_GL2_DIAG_INV;
               GROUP_ZPOW_0; UNIT_GROUP; GENERAL_LINEAR_GROUP;
               RING_MATRIX_1_MAT2] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group (K:A ring)`; `q:A`; `i:int`]
        GROUP_ZPOW_NEG);
      MP_TAC(ISPECL [`unit_group (K:A ring)`; `q:A`; `j:int`]
        GROUP_ZPOW_NEG)] THEN
    CBDY_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    REPEAT GEN_TAC THEN
    CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group (K:A ring)`; `q:A`; `i:int`; `i':int`]
        GROUP_ZPOW_ADD);
      MP_TAC(ISPECL [`unit_group (K:A ring)`; `q:A`; `j:int`; `j':int`]
        GROUP_ZPOW_ADD)] THEN
    CBDY_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM]]);;

(* A unit of K fixed by f is a power of the uniformizer times the image of   *)
(* a unit of R fixed by f.                                                   *)
let CBDY_GL2_TWISTED_FIXED_UNIT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) t.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        ring_unit K t /\ f t = t
        ==> ?v i. ring_unit R v /\ f(h v) = h v /\
                  t = ring_mul K (group_zpow (unit_group K) (h p) i) (h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `t:A`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B` THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:int` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A) v IN ring_carrier K /\ (g:B->B) v IN ring_carrier R /\
    (h:B->A)(g v) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `zq = group_zpow (unit_group K) ((h:B->A) p) i` THEN
  SUBGOAL_THEN
   `ring_unit K (zq:A) /\ zq IN ring_carrier K /\ (f:A->A) zq = zq /\
    ~(zq = ring_0 K)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  CONJ_TAC THENL
   [CBDY_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `zq:A`] THEN
    CBDY_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    UNDISCH_TAC `(f:A->A) t = t` THEN ASM_REWRITE_TAC[] THEN
    CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(K,K) (f:A->A)`)];
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The orbital integral at a twisted diagonal element.                       *)
(* ========================================================================= *)

let CBDY_RING_LEMMA_23 = RING_RULE
 `!(r:A ring) e e' hr hr' hl.
        e IN ring_carrier r /\ e' IN ring_carrier r /\
        hr IN ring_carrier r /\ hr' IN ring_carrier r /\
        hl IN ring_carrier r /\
        ring_add r e' hr' = ring_add r (ring_add r e hr) hl
        ==> ring_add r (ring_neg r e) e' =
            ring_sub r (ring_add r hr hl) hr'`;;
let CBDY_RING_LEMMA_24 = RING_RULE
 `!(r:A ring) e hr hr' hl.
        e IN ring_carrier r /\ hr IN ring_carrier r /\
        hr' IN ring_carrier r /\ hl IN ring_carrier r /\
        ring_add r e hr' = ring_add r (ring_add r e hr) hl
        ==> hr' = ring_add r hr hl`;;
let CBDY_RING_LEMMA_25 = RING_RULE
 `!(r:A ring) x l.
        x IN ring_carrier r /\ l IN ring_carrier r
        ==> ring_sub r (ring_add r x l) x = l`;;

let CBDY_RING_LEMMA_31 = RING_RULE
 `!(r:A ring) lz lz1 lh e hr1 hro.
        lz IN ring_carrier r /\ lz1 IN ring_carrier r /\
        lh IN ring_carrier r /\ e IN ring_carrier r /\
        hr1 IN ring_carrier r /\ hro IN ring_carrier r /\
        ring_add r (ring_neg r e) lz = hr1 /\
        lz1 = ring_add r e hro /\ lh = ring_sub r hr1 hro
        ==> lz = ring_add r lz1 lh`;;

(* ------------------------------------------------------------------------- *)
(* The general theorem, for a twisted datum (R,K,h,p,f,g): a discrete        *)
(* valuation ring R with fraction field K and finite residue field, an       *)
(* automorphism f of K inducing g on R with g p = p. For x in GL2(K),        *)
(* a = h(u1) p^k1, b = h(u2) p^k2 with units u1, u2, b = a h(c0) with c0 in  *)
(* R, and d = x diag(a,b) f(x)^-1: if L = g - c0 is injective on R, its      *)
(* image contains p^m R and has finite index, then the twisted orbital       *)
(* integral of a spherical Hecke function psi at d is the index of L(R) in   *)
(* R times the constant term of psi at (k1,k2), divided by the measure of    *)
(* the stabilizer of x U in the twisted centralizer of d. The proof applies  *)
(* the orbit sum theorem of cbd_inert_orbits.ml.                             *)
(* ------------------------------------------------------------------------- *)

let CBDY_GL2_TWISTED_ORBITAL_INTEGRAL_DIAGONAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B)
   (top:(A^2^2)topology) (mu:(A^2^2)measure_space)
   (nu:(A^2^2)measure_space) (x:A^2^2) a b u1 u2 k1 k2 c0 m
   (d:A^2^2) (psi:A^2^2->complex).
     DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
     FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
     lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
     haar_measure (general_linear_group K) top mu /\
     open_in top (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R))) /\
     compact_in top (IMAGE (ring_matrix_map h)
                           (group_carrier(general_linear_group R))) /\
     measure_value mu (IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group R))) = &1 /\
     continuous_map (top,top) (ring_matrix_map f) /\
     x IN group_carrier(general_linear_group K) /\
     ring_unit R u1 /\
     ring_mul K (h u1) (group_zpow (unit_group K) (h p) k1) = a /\
     ring_unit R u2 /\
     ring_mul K (h u2) (group_zpow (unit_group K) (h p) k2) = b /\
     c0 IN ring_carrier R /\ ring_mul K a (h c0) = b /\
     (!z. z IN ring_carrier R /\ g z = ring_mul R c0 z ==> z = ring_0 R) /\
     (!r. r IN ring_carrier R
          ==> ?z. z IN ring_carrier R /\
                  ring_sub R (g z) (ring_mul R c0 z) =
                  ring_mul R (ring_pow R p m) r) /\
     FINITE(group_carrier(quotient_group (ring_additive_group R)
              (IMAGE (\z. ring_sub R (g z) (ring_mul R c0 z))
                     (ring_carrier R)))) /\
     group_mul (general_linear_group K) x
       (group_mul (general_linear_group K)
          (ring_mat2 a (ring_0 K) (ring_0 K) b)
          (group_inv (general_linear_group K) (ring_matrix_map f x))) = d /\
     haar_measure
       (subgroup_generated (general_linear_group K)
          {t | t IN group_carrier (general_linear_group K) /\
               group_mul (general_linear_group K)
                 (group_mul (general_linear_group K) t d)
                 (group_inv (general_linear_group K)
                    (ring_matrix_map f t)) = d})
       (subtopology top
          {t | t IN group_carrier (general_linear_group K) /\
               group_mul (general_linear_group K)
                 (group_mul (general_linear_group K) t d)
                 (group_inv (general_linear_group K)
                    (ring_matrix_map f t)) = d}) nu /\
     psi IN hecke_functions (general_linear_group K)
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) complex_ring
     ==> is_twisted_orbital_integral_on (general_linear_group K) top
           (ring_matrix_map f) d mu nu psi
           (Cx(&(CARD(group_carrier(quotient_group (ring_additive_group R)
                    (IMAGE (\z. ring_sub R (g z) (ring_mul R c0 z))
                           (ring_carrier R))))) /
               measure_value nu
                {t | t IN {t | t IN group_carrier (general_linear_group K) /\
                               group_mul (general_linear_group K)
                                 (group_mul (general_linear_group K) t d)
                                 (group_inv (general_linear_group K)
                                    (ring_matrix_map f t)) = d} /\
                     group_mul (general_linear_group K)
                       (group_inv (general_linear_group K) x)
                       (group_mul (general_linear_group K) t x) IN
                     IMAGE (ring_matrix_map h)
                           (group_carrier(general_linear_group R))}) *
            gl2_hecke_constant_term K
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group R)))
              (h p) complex_ring psi (k1,k2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`;
                 `c0:B`] CBDY_TWISTED_EIGEN_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "linj") THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`;
                 `c0:B`; `m:num`] CBDY_TWISTED_DIFFERENCE_FIELD_SURJECTIVE)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lsur") THEN
  SUBGOAL_THEN `(h:B->A) c0 IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `cq = (h:B->A) c0` THEN
  SUBGOAL_THEN `ring_unit K (a:A) /\ ring_unit K (b:A)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit K (ring_mul K ((h:B->A) u1)
                     (group_zpow (unit_group K) (h p) k1)) /\
      ring_unit K (ring_mul K ((h:B->A) u2)
                     (group_zpow (unit_group K) (h p) k2))`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier K /\ (b:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K (cq:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_DIVISOR THEN EXISTS_TAC `b:A` THEN
    ASM_REWRITE_TAC[ring_divides] THEN EXISTS_TAC `a:A` THEN
    ASM_SMT_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC
   `U = IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring)):B^2^2->bool)`
                THEN
  SUBGOAL_THEN
   `!y:A^2^2. y IN group_carrier G
              ==> ring_matrix_map (f:A->A) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:(A^2^2)group,G) (ring_matrix_map
     (f:A->A))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:A^2^2. w IN U ==> w IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(U:A^2^2->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `dl:A^2^2 = ring_mat2 a (ring_0 K) (ring_0 K) b` THEN
  SUBGOAL_THEN `(dl:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["dl"; "G"] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:A->A) (x:A^2^2) IN group_carrier G`
  ASSUME_TAC THENL [CBDY_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "d" THEN CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group G (top:(A^2^2)topology) /\ hausdorff_space top`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure G (top:(A^2^2)topology) mu` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `f:A->A`; `x:A^2^2`; `a:A`; `b:A`; `cq:A`]
    CBDY_GL2_TWISTED_CENTRALIZER_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `H = {t:A^2^2 | t IN group_carrier G /\
                   group_mul G (group_mul G t d)
                     (group_inv G (ring_matrix_map (f:A->A) t)) = d}` THEN
  SUBGOAL_THEN `(H:A^2^2->bool) subgroup_of G /\ closed_in top H`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "H" THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDY_TWISTED_CENTRALIZER_SUBGROUP THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CBDY_TWISTED_CENTRALIZER_CLOSED THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A^2^2. t IN H
              ==> t IN group_carrier G /\
                  group_mul G (group_mul G t d)
                    (group_inv G (ring_matrix_map (f:A->A) t)) = d`
  ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A^2^2. t IN H
              ==> group_mul G (group_mul G t d)
                    (group_inv G (ring_matrix_map (f:A->A) t)) = d`
  ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "H" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hexp" o SYM) THEN
  SUBGOAL_THEN
   `!t t':A^2^2. t IN H /\ t' IN H ==> group_mul G t t' = group_mul G t' t`
  ASSUME_TAC THENL
   [USE_THEN "hexp" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`y1:A^2^2`; `y2:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:A` (X_CHOOSE_THEN `s2:A` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `t1:A` (X_CHOOSE_THEN `t2:A` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mat2 (s1:A) (ring_0 K) (ring_0 K) s2 IN group_carrier G /\
      ring_mat2 (t1:A) (ring_0 K) (ring_0 K) t2 IN group_carrier G /\
      group_mul G (ring_mat2 (s1:A) (ring_0 K) (ring_0 K) s2)
                  (ring_mat2 (t1:A) (ring_0 K) (ring_0 K) t2) =
      group_mul G (ring_mat2 (t1:A) (ring_0 K) (ring_0 K) t2)
                  (ring_mat2 (s1:A) (ring_0 K) (ring_0 K) s2)`
    STRIP_ASSUME_TAC THENL
     [CBDY_EXPAND_TAC "G" THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                      CBDY_GL_MUL] THEN
      SUBGOAL_THEN
       `(s1:A) IN ring_carrier K /\ s2 IN ring_carrier K /\
        (t1:A) IN ring_carrier K /\ t2 IN ring_carrier K`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ;
                   RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO;
                   RING_ADD_RZERO; RING_MUL] THEN
      ASM_SMT_TAC[RING_MUL_SYM];
      CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_13]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y u1 u2:A^2^2.
        y IN group_carrier G /\ u1 IN U /\ u2 IN U
        ==> (psi:A^2^2->complex)(group_mul G (group_mul G u1 y) u2) = psi y`
  (LABEL_TAC "psiinv") THENL
   [UNDISCH_TAC `(psi:A^2^2->complex) IN hecke_functions G U complex_ring` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    REPEAT STRIP_TAC THEN CBDY_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`] CBDY_GL2_ZPOW_DIAG_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Z = {group_mul G x
           (group_mul G
              (ring_mat2 (group_zpow (unit_group K) ((h:B->A) p) i)
                         (ring_0 K) (ring_0 K)
                         (group_zpow (unit_group K) (h p) j))
              (group_inv G x)) | i,j | T}` THEN
  SUBGOAL_THEN `(Z:A^2^2->bool) SUBSET H` ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "Z" THEN USE_THEN "hexp" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`group_zpow (unit_group K) ((h:B->A) p) i`;
      `group_zpow (unit_group K) ((h:B->A) p) j`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Z:A^2^2->bool) subgroup_of G` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET; subgroup_of]; ALL_TAC] THEN
    CBDY_EXPAND_TAC "Z" THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&0:int`; `&0:int`] THEN
      CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_16];
      MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN
      MAP_EVERY EXISTS_TAC [`--i:int`; `--j:int`] THEN
      CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_14];
      MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN
      MAP_EVERY X_GEN_TAC [`i':int`; `j':int`] THEN
      MAP_EVERY EXISTS_TAC [`i + i':int`; `j + j':int`] THEN
      CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_13]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a' y:A^2^2.
        a' IN Z /\ y IN group_carrier G /\
        group_mul G (group_inv G y) (group_mul G a' y) IN U
        ==> a' = group_id G`
  ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "Z" THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN X_GEN_TAC `y:A^2^2` THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A^2^2`;
                   `y:A^2^2`; `i:int`; `j:int`]
      CBDY_GL2_CONJ_DIAG_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_16];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `g:B->B`; `c0:B`]
    CBDY_TWISTED_DIFFERENCE_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:B ring`; `g:B->B`; `c0:B`]
    CBDY_TWISTED_DIFFERENCE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `f:A->A`; `cq:A`]
    CBDY_TWISTED_DIFFERENCE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `N = IMAGE (\z. ring_sub R ((g:B->B) z) (ring_mul R c0 z))
              (ring_carrier R)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group (R:B ring)`; `N:B->bool`]
    CBDY_QUOTIENT_GROUP_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; group_div; GSYM ring_sub] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:B->bool` STRIP_ASSUME_TAC) THEN
  USE_THEN "lsur" (MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `li:A->A` (LABEL_TAC "li")) THEN
  ASM_REWRITE_TAC[gl2_hecke_constant_term] THEN
  SUBGOAL_THEN
   `{left_coset G
       (group_mul G (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))
          (group_mul G
             (group_zpow G
                (ring_mat2 ((h:B->A) p) (ring_0 K) (ring_0 K) (ring_1 K)) k1)
             (group_zpow G
                (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) k2)))
       U | z | z IN ring_carrier K} =
    {left_coset G
       (group_mul G dl (ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K)))
       (U:A^2^2->bool) | eta0 | eta0 IN ring_carrier K}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!z. z IN ring_carrier K
          ==> left_coset G
                (group_mul G (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))
                   (group_mul G
                      (group_zpow G
                         (ring_mat2 ((h:B->A) p) (ring_0 K) (ring_0 K)
                                    (ring_1 K)) k1)
                      (group_zpow G
                         (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
                         k2)))
                U =
              left_coset G
                (group_mul G dl
                   (ring_mat2 (ring_1 K) (ring_mul K cq z)
                              (ring_0 K) (ring_1 K)))
                (U:A^2^2->bool)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `a:A`; `b:A`; `u1:B`;
        `u2:B`; `k1:int`; `k2:int`; `cq:A`; `z:A`]
       CBDY_GL2_CONSTANT_TERM_COSET) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `ring_mul K cq (z:A)` THEN CBDY_SIMP_TAC[RING_MUL];
      X_GEN_TAC `eta0:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `ring_mul K (ring_inv K cq) (eta0:A)` THEN
      CBDY_SIMP_TAC[RING_MUL; RING_INV] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN
      CBDY_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_LID]];
    ALL_TAC] THEN
  ABBREV_TAC
   `CC = {left_coset G
            (group_mul G dl (ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K)))
            (U:A^2^2->bool) | eta0 | eta0 IN ring_carrier K}` THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM RING_SUM_SUPPORT] THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC
   `C0 = {c | c IN CC /\
              ~((psi:A^2^2->complex)(@y. y IN c) = ring_0 complex_ring)}` THEN
  SUBGOAL_THEN
   `!eta0. eta0 IN ring_carrier K
          ==> group_mul G dl
                (ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K)) IN
              group_carrier G /\
              (psi:A^2^2->complex)
               (@y. y IN left_coset G
                      (group_mul G dl
                         (ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K)))
                      U) =
              psi(group_mul G dl
                   (ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `eta0:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN CBDY_EXPAND_TAC "G"
       THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
      DISCH_TAC THEN MATCH_MP_TAC CBDY_HECKE_FUNCTION_LEFT_COSET THEN
      EXISTS_TAC `complex_ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(C0:(A^2^2->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{left_coset G y (U:A^2^2->bool) | y |
       y IN group_carrier G /\
       ~((psi:A^2^2->complex) y = ring_0 complex_ring)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `(psi:A^2^2->complex) IN hecke_functions G U complex_ring` THEN
      SIMP_TAC[hecke_functions; IN_ELIM_THM];
      MAP_EVERY CBDY_EXPAND_TAC ["C0"; "CC"] THEN
      REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; IN_ELIM_THM;
                  LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `c:A^2^2->bool` THEN X_GEN_TAC `eta0:A` THEN
      DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
      CBDY_SIMP_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC
       `group_mul G dl
          (ring_mat2 (ring_1 K) (eta0:A) (ring_0 K) (ring_1 K))` THEN
      CBDY_SIMP_TAC[]];
    ALL_TAC] THEN
  CBDY_SIMP_TAC[COMPLEX_RING_SUM] THEN
  SUBGOAL_THEN
   `?et. !c. c IN C0
             ==> et c IN ring_carrier K /\
                 c = left_coset G
                       (group_mul G dl
                          (ring_mat2 (ring_1 K) ((et:(A^2^2->bool)->A) c)
                                     (ring_0 K) (ring_1 K)))
                       (U:A^2^2->bool)`
  (X_CHOOSE_THEN `et:(A^2^2->bool)->A` (LABEL_TAC "et")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    MAP_EVERY CBDY_EXPAND_TAC ["C0"; "CC"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* L on K is injective in the additive form *)
  SUBGOAL_THEN
   `!v v':A. v IN ring_carrier K /\ v' IN ring_carrier K /\
             ring_sub K ((f:A->A) v) (ring_mul K cq v) =
             ring_sub K (f v') (ring_mul K cq v')
             ==> v = v'`
  (LABEL_TAC "linj2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `v:A`; `v':A`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "linj" MATCH_MP_TAC THEN CBDY_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`K:A ring`; `(f:A->A)(ring_sub K v v')`;
                   `ring_mul K cq (ring_sub K v (v':A))`] RING_SUB_EQ_0) THEN
    CBDY_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_REFL] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SUB];
    ALL_TAC] THEN
  (* L(h r) = h(L_R r) *)
  SUBGOAL_THEN
   `!r. r IN ring_carrier R
        ==> (h:B->A) r IN ring_carrier K /\
            ring_sub K ((f:A->A)(h r)) (ring_mul K cq (h r)) =
            h(ring_sub R ((g:B->B) r) (ring_mul R c0 r))`
  (LABEL_TAC "lh") THENL
   [X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:B->B) r IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CBDY_EXPAND_TAC "cq" THEN
    CBDY_SIMP_TAC[RING_MUL;
                 MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`)] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  (* the core separation statement *)
  SUBGOAL_THEN
   `!c c' r r' ro.
        c IN C0 /\ c' IN C0 /\ r IN R0 /\ r' IN R0 /\
        ro IN ring_carrier R /\
        (li:A->A)(ring_add K ((et:(A^2^2->bool)->A) c') ((h:B->A) r')) =
        ring_add K (li(ring_add K (et c) (h r))) (h ro)
        ==> c' = c /\ r' = r`
  (LABEL_TAC "core") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(et:(A^2^2->bool)->A) c IN ring_carrier K /\
    et c' IN ring_carrier K /\
    (r:B) IN ring_carrier R /\ (r':B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `l = ring_sub R ((g:B->B) ro) (ring_mul R c0 ro)` THEN
  SUBGOAL_THEN `(l:B) IN ring_carrier R /\ l IN N` STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "l" THEN CBDY_SIMP_TAC[] THEN CBDY_EXPAND_TAC "N" THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ro:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A) r IN ring_carrier K /\ h r' IN ring_carrier K /\
    (h:B->A) ro IN ring_carrier K /\ h l IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `w = ring_add K ((et:(A^2^2->bool)->A) c) ((h:B->A) r)` THEN
  ABBREV_TAC `w' = ring_add K ((et:(A^2^2->bool)->A) c') ((h:B->A) r')` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier K /\ (w':A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["w"; "w'"] THEN CBDY_SIMP_TAC[RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `w':A = ring_add K w ((h:B->A) l)` MP_TAC THENL
   [CBDY_INST_THEN "li" [`w:A`] (ASM_REWRITE_TAC[]) THEN
    CBDY_INST_THEN "li" [`w':A`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN STRIP_TAC THEN
    CBDY_INST_THEN "lh" [`ro:B`] (ASM_REWRITE_TAC[]) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [SYM th] THEN
      check (fun _ -> rand(concl th) = `w':A`) ALL_TAC) THEN
    CBDY_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    mem (fst(dest_var(rand(concl th)))) ["w"; "w'"]))) THEN
  SUBGOAL_THEN `c':A^2^2->bool = c` SUBST_ALL_TAC THENL
   [USE_THEN "et" (fun th ->
      MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(c:A^2^2->bool) IN C0`))) THEN
      MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(c':A^2^2->bool) IN C0`)))) THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `a:A`; `b:A`;
      `(et:(A^2^2->bool)->A) c`; `(et:(A^2^2->bool)->A) c'`]
     CBDY_GL2_DIAG_UNIPOTENT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ring_sub R (ring_add R r l) (r':B)` THEN
    CBDY_SIMP_TAC[RING_SUB; RING_ADD;
                 MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`);
                 MATCH_MP RING_HOMOMORPHISM_ADD
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`)] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_23 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `r':B = ring_add R r l` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (try let v = fst(dest_forall(concl th)) in
           type_of v = `:B` && free_in `h:B->A` (concl th) &&
           is_eq(rand(snd(strip_forall(concl th)))) &&
           not(free_in `g:B->B` (concl th))
       with Failure _ -> false))) THEN
    CBDY_SIMP_TAC[RING_ADD;
                 MATCH_MP RING_HOMOMORPHISM_ADD
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`)] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_24 THEN
    EXISTS_TAC `(et:(A^2^2->bool)->A) c` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && free_in `R0:B->bool` (concl th) &&
    free_in `N:B->bool` (concl th) &&
    is_eq(rand(snd(strip_forall(concl th)))))) THEN
  CBDY_SIMP_TAC[CBDY_RING_LEMMA_25];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier K
        ==> group_mul G x (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K)) IN
            group_carrier G /\
            ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K) IN group_carrier G /\
            group_mul G
              (group_inv G
                 (group_mul G x
                    (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))))
              (group_mul G d
                 (ring_matrix_map (f:A->A)
                    (group_mul G x
                       (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))))) =
            group_mul G dl
              (ring_mat2 (ring_1 K)
                 (ring_sub K (f z) (ring_mul K cq z)) (ring_0 K) (ring_1 K))`
  (LABEL_TAC "orb") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 K) (z:A) (ring_0 K) (ring_1 K) IN group_carrier G`
    ASSUME_TAC THENL
     [CBDY_EXPAND_TAC "G" THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
      ALL_TAC] THEN
    CBDY_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL [`K:A ring`; `f:A->A`; `x:A^2^2`; `a:A`; `b:A`; `cq:A`;
                   `z:A`] CBDY_GL2_TWISTED_ORBIT_MAP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* periodicity of psi(dl n(eta0)) *)
  SUBGOAL_THEN
   `!eta0 r. eta0 IN ring_carrier K /\ r IN ring_carrier R
            ==> (psi:A^2^2->complex)
                 (group_mul G dl
                   (ring_mat2 (ring_1 K) (ring_add K eta0 ((h:B->A) r))
                              (ring_0 K) (ring_1 K))) =
                psi(group_mul G dl
                     (ring_mat2 (ring_1 K) eta0 (ring_0 K) (ring_1 K)))`
  (LABEL_TAC "per") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:B->A) r IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `eta0:A`; `(h:B->A) r`] CBDY_GL2_UNIPOTENT) THEN
    MP_TAC(ISPECL [`K:A ring`; `(h:B->A) r`; `eta0:A`] CBDY_GL2_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `ring_mat2 (ring_1 K) (ring_add K eta0 ((h:B->A) r))
                 (ring_0 K) (ring_1 K)`)) THEN
    CBDY_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    UNDISCH_TAC
     `(psi:A^2^2->complex) IN hecke_functions G U complex_ring` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_mat2 (ring_1 K) ((h:B->A) r) (ring_0 K) (ring_1 K)`;
      `group_mul G dl
         (ring_mat2 (ring_1 K) (eta0:A) (ring_0 K) (ring_1 K))`] o
     check (is_forall o concl)) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CBDY_SIMP_TAC[GROUP_MUL] THEN CBDY_EXPAND_TAC "U" THEN
    CBDY_SIMP_TAC[CBDY_GL2_INTEGRAL_UPPER] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 R:B`; `r:B`; `ring_1 R:B`] THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  (* the points *)
  SUBGOAL_THEN
   `!c r. c IN C0 /\ r IN R0
          ==> (et:(A^2^2->bool)->A) c IN ring_carrier K /\
              (r:B) IN ring_carrier R /\ (h:B->A) r IN ring_carrier K /\
              ring_add K (et c) (h r) IN ring_carrier K /\
              (li:A->A)(ring_add K (et c) (h r)) IN ring_carrier K /\
              ring_sub K ((f:A->A)(li(ring_add K (et c) (h r))))
                         (ring_mul K cq (li(ring_add K (et c) (h r)))) =
              ring_add K (et c) (h r)`
  (LABEL_TAC "pt") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(et:(A^2^2->bool)->A) c IN ring_carrier K /\ (r:B) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) r IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CBDY_SIMP_TAC[RING_ADD] THEN
    CBDY_INST_THEN "li"
     [`ring_add K ((et:(A^2^2->bool)->A) c) ((h:B->A) r)`]
     (CBDY_SIMP_TAC[RING_ADD]);
    ALL_TAC] THEN
  ABBREV_TAC
   `P = IMAGE (\cr. group_mul G x
                     (ring_mat2 (ring_1 K)
                        ((li:A->A)
                          (ring_add K ((et:(A^2^2->bool)->A) (FST cr))
                                      ((h:B->A) (SND cr))))
                        (ring_0 K) (ring_1 K)))
              ((C0:(A^2^2->bool)->bool) CROSS (R0:B->bool))` THEN
  SUBGOAL_THEN `FINITE(P:A^2^2->bool) /\ P SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "P" THEN CONJ_TAC THENL
     [CBDY_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN
    CBDY_INST_THEN "pt" [`p1:A^2^2->bool`; `p2:B`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    CBDY_INST_THEN "orb"
     [`(li:A->A)(ring_add K ((et:(A^2^2->bool)->A) p1) ((h:B->A) p2))`]
     (ASM_REWRITE_TAC[]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x' y a' u:A^2^2.
        x' IN P /\ y IN P /\ a' IN Z /\ u IN U /\
        y = group_mul G (group_mul G a' x') u
        ==> y = x'`
  ASSUME_TAC THENL
   [MAP_EVERY CBDY_EXPAND_TAC ["P"; "Z"] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`y1:A^2^2`; `y2:A^2^2`; `a':A^2^2`; `u:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:A^2^2->bool` (X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC))
     MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c':A^2^2->bool` (X_CHOOSE_THEN `r':B` STRIP_ASSUME_TAC))
     MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhand(concl th)) &&
      mem (fst(dest_var(lhand(concl th)))) ["y1"; "y2"; "a'"]))) THEN
    DISCH_TAC THEN
    CBDY_INST_THEN "pt" [`c:A^2^2->bool`; `r:B`] (ASM_REWRITE_TAC[]) THEN
    CBDY_INST_THEN "pt" [`c':A^2^2->bool`; `r':B`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A^2^2`;
      `(li:A->A)(ring_add K ((et:(A^2^2->bool)->A) c) ((h:B->A) r))`;
      `(li:A->A)(ring_add K ((et:(A^2^2->bool)->A) c') ((h:B->A) r'))`;
      `i:int`; `j:int`; `u:A^2^2`] CBDY_GL2_UNIPOTENT_EQUIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ro:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "core" (MP_TAC o SPECL
     [`c:A^2^2->bool`; `c':A^2^2->bool`; `r:B`; `r':B`; `ro:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    FIRST_ASSUM(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A^2^2.
        y IN group_carrier G /\
        ~((psi:A^2^2->complex)
           (group_mul G (group_inv G y)
              (group_mul G d (ring_matrix_map (f:A->A) y))) = vec 0)
        ==> ?y' a' u. y' IN P /\ a' IN Z /\ u IN U /\
                      y = group_mul G (group_mul G a' y') u`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A^2^2`;
                   `y:A^2^2`] CBDY_GL2_IWASAWA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
     (X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC)))) THEN
    ABBREV_TAC
     `a':A^2^2 =
      group_mul G x
        (group_mul G
           (ring_mat2 (group_zpow (unit_group K) ((h:B->A) p) i)
                      (ring_0 K) (ring_0 K)
                      (group_zpow (unit_group K) (h p) j))
           (group_inv G x))` THEN
    SUBGOAL_THEN `(a':A^2^2) IN Z` ASSUME_TAC THENL
     [MAP_EVERY CBDY_EXPAND_TAC ["Z"; "a'"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`i:int`; `j:int`] THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(a':A^2^2) IN H /\ a' IN group_carrier G /\
      (u:A^2^2) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; subgroup_of]; ALL_TAC] THEN
    ABBREV_TAC
     `y1:A^2^2 =
      group_mul G x (ring_mat2 (ring_1 K) (z:A) (ring_0 K) (ring_1 K))` THEN
    CBDY_INST_THEN "orb" [`z:A`] (ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    (* the value at y is the value at y1 *)
    SUBGOAL_THEN
     `(psi:A^2^2->complex)
       (group_mul G (group_inv G y)
          (group_mul G d (ring_matrix_map (f:A->A) y))) =
      psi(group_mul G dl
           (ring_mat2 (ring_1 K)
              (ring_sub K (f z) (ring_mul K cq z)) (ring_0 K) (ring_1 K)))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && free_in `dl:A^2^2` (concl th) &&
        free_in `y1:A^2^2` (concl th))) THEN
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th] THEN
        check (fun _ -> is_eq(concl th) && lhand(concl th) = `y:A^2^2`)
          ALL_TAC) THEN
      FIRST_ASSUM(fun th ->
        CBDY_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_MUL]) THEN
      CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_5; GROUP_MUL] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G a')
          (group_mul G d (ring_matrix_map (f:A->A) a')) = (d:A^2^2)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`G:(A^2^2)group`; `a':A^2^2`; `d:A^2^2`;
                       `ring_matrix_map (f:A->A) (a':A^2^2)`]
          CBDY_GROUP_LEMMA_18) THEN
        CBDY_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "psiinv" MATCH_MP_TAC THEN
      CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      UNDISCH_TAC `(U:A^2^2->bool) subgroup_of G` THEN
      REWRITE_TAC[subgroup_of] THEN
      UNDISCH_TAC
       `IMAGE (ring_matrix_map (f:A->A)) U SUBSET (U:A^2^2->bool)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `lz = ring_sub K ((f:A->A) z) (ring_mul K cq z)` THEN
    SUBGOAL_THEN `(lz:A) IN ring_carrier K` ASSUME_TAC THENL
     [CBDY_EXPAND_TAC "lz" THEN
      ASM_SMT_TAC[RING_SUB; RING_MUL; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ABBREV_TAC
     `c = left_coset G
           (group_mul G dl
              (ring_mat2 (ring_1 K) (lz:A) (ring_0 K) (ring_1 K)))
           (U:A^2^2->bool)` THEN
    SUBGOAL_THEN `(c:A^2^2->bool) IN C0` ASSUME_TAC THENL
     [MAP_EVERY CBDY_EXPAND_TAC ["C0"; "CC"; "c"] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `lz:A` THEN ASM_REWRITE_TAC[];
        CBDY_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN
        ASM_SMT_TAC[COMPLEX_VEC_0]];
      ALL_TAC] THEN
    CBDY_INST_THEN "et" [`c:A^2^2->bool`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `a:A`; `b:A`;
      `(et:(A^2^2->bool)->A) c`; `lz:A`]
     CBDY_GL2_DIAG_UNIPOTENT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r1:B` o check (fun th ->
      is_forall(concl th) && free_in `R0:B->bool` (concl th) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ro:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `N:B->bool` (concl th) && free_in `r1:B` (concl th))) THEN
    CBDY_EXPAND_TAC "N" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `r2:B` STRIP_ASSUME_TAC) THEN
    CBDY_INST_THEN "pt" [`c:A^2^2->bool`; `ro:B`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    ABBREV_TAC
     `z1 = (li:A->A)(ring_add K ((et:(A^2^2->bool)->A) c) ((h:B->A) ro))` THEN
    CBDY_INST_THEN "lh" [`r2:B`] (ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(h:B->A) r1 IN ring_carrier K /\ (h:B->A) ro IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `z1:A`; `(h:B->A) r2`] CBDY_GL2_UNIPOTENT) THEN
    MP_TAC(ISPECL [`K:A ring`; `(h:B->A) r2`; `z1:A`] CBDY_GL2_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "nadd" o CONJUNCT2)) THEN
    SUBGOAL_THEN `z:A = ring_add K z1 ((h:B->A) r2)` ASSUME_TAC THENL
     [USE_THEN "linj2" MATCH_MP_TAC THEN CBDY_SIMP_TAC[RING_ADD] THEN
      MATCH_MP_TAC CBDY_RING_LEMMA_31 THEN
      MAP_EVERY EXISTS_TAC
       [`(et:(A^2^2->bool)->A) c`; `(h:B->A) r1`; `(h:B->A) ro`] THEN
      CBDY_SIMP_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && free_in `r2:B` (concl th) &&
        free_in `r1:B` (concl th))) THEN
      CBDY_SIMP_TAC[RING_SUB;
                   MATCH_MP RING_HOMOMORPHISM_SUB
                    (ASSUME `ring_homomorphism(R,K) (h:B->A)`)] THEN
      ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul G x (ring_mat2 (ring_1 K) (z1:A) (ring_0 K) (ring_1 K))`;
      `a':A^2^2`;
      `group_mul G
         (ring_mat2 (ring_1 K) ((h:B->A) r2) (ring_0 K) (ring_1 K))
         (u:A^2^2)`] THEN
    REPEAT CONJ_TAC THENL
     [CBDY_EXPAND_TAC "P" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS]
       THEN
      MAP_EVERY EXISTS_TAC [`c:A^2^2->bool`; `ro:B`] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `(U:A^2^2->bool) subgroup_of G` THEN
      REWRITE_TAC[subgroup_of] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN CBDY_EXPAND_TAC "U" THEN
      CBDY_SIMP_TAC[CBDY_GL2_INTEGRAL_UPPER] THEN
      MAP_EVERY EXISTS_TAC [`ring_1 R:B`; `r2:B`; `ring_1 R:B`] THEN
      ASM_REWRITE_TAC[RING_UNIT_1] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      TRY(FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC LAND_CONV [th] THEN
        check (fun _ -> is_eq(concl th) && lhand(concl th) = `y:A^2^2`)
          ALL_TAC)) THEN
      CBDY_EXPAND_TAC "y1" THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `z:A`)) THEN
      USE_THEN "nadd" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CBDY_GROUP_LEMMA_17 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:(A^2^2)group`; `top:(A^2^2)topology`;
    `ring_matrix_map (f:A->A):A^2^2->A^2^2`; `mu:(A^2^2)measure_space`;
    `nu:(A^2^2)measure_space`; `H:A^2^2->bool`; `U:A^2^2->bool`;
    `Z:A^2^2->bool`; `P:A^2^2->bool`; `d:A^2^2`; `x:A^2^2`;
    `psi:A^2^2->complex`] TWISTED_ORBITAL_INTEGRAL_ORBIT_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CBDY_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{left_coset G t
       (group_setmul G Z
          {t:A^2^2 | t IN H /\
                     group_mul G (group_inv G x) (group_mul G t x) IN U}) |
     t | t IN H} = {H:A^2^2->bool}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `group_setmul G Z
        {t:A^2^2 | t IN H /\
                   group_mul G (group_inv G x) (group_mul G t x) IN U} = H`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
        ASM_SMT_TAC[subgroup_of; SUBSET];
        USE_THEN "hexp" (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        MAP_EVERY X_GEN_TAC [`t1:A`; `t2:A`] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                       `g:B->B`; `t1:A`] CBDY_GL2_TWISTED_FIXED_UNIT) THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                       `g:B->B`; `t2:A`] CBDY_GL2_TWISTED_FIXED_UNIT) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `v2:B` (X_CHOOSE_THEN `j:int`
          STRIP_ASSUME_TAC)) THEN
        DISCH_THEN(X_CHOOSE_THEN `v1:B` (X_CHOOSE_THEN `i:int`
          STRIP_ASSUME_TAC)) THEN
        REWRITE_TAC[IN_GROUP_SETMUL] THEN
        MAP_EVERY EXISTS_TAC
         [`group_mul G x
             (group_mul G
                (ring_mat2 (group_zpow (unit_group K) ((h:B->A) p) i)
                           (ring_0 K) (ring_0 K)
                           (group_zpow (unit_group K) (h p) j))
                (group_inv G x))`;
          `group_mul G x
             (group_mul G
                (ring_mat2 ((h:B->A) v1) (ring_0 K) (ring_0 K) (h v2))
                (group_inv G x))`] THEN
        SUBGOAL_THEN
         `ring_unit K ((h:B->A) v1) /\ ring_unit K ((h:B->A) v2)`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mat2 ((h:B->A) v1) (ring_0 K) (ring_0 K) (h v2) IN
          group_carrier G`
        ASSUME_TAC THENL
         [CBDY_EXPAND_TAC "G" THEN
          ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
          ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [CBDY_EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC [`i:int`; `j:int`] THEN REWRITE_TAC[];
          REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
           [USE_THEN "hexp" (SUBST1_TAC o SYM) THEN
            REWRITE_TAC[IN_ELIM_THM] THEN
            MAP_EVERY EXISTS_TAC [`(h:B->A) v1`; `(h:B->A) v2`] THEN
            ASM_REWRITE_TAC[];
            CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_11] THEN CBDY_EXPAND_TAC "U" THEN
            CBDY_SIMP_TAC[CBDY_GL2_INTEGRAL_UPPER] THEN
            MAP_EVERY EXISTS_TAC [`v1:B`; `ring_0 R:B`; `v2:B`] THEN
            ASM_REWRITE_TAC[RING_0] THEN
            ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
          CBDY_SIMP_TAC[CBDY_GROUP_LEMMA_13] THEN
          AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          CBDY_EXPAND_TAC "G" THEN REWRITE_TAC[CBDY_GL_MUL] THEN
          CBDY_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ;
                       RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                       RING_ADD_RZERO; RING_MUL; RING_UNIT_IN_CARRIER]]];
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `c:A^2^2->bool` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `t:A^2^2`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        ASM_SMT_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET];
        DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:A^2^2` THEN
        ASM_SMT_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; GROUP_ID]]];
    REWRITE_TAC[CARD_SING]] THEN
  SUBGOAL_THEN
   `vsum P (\y. (psi:A^2^2->complex)
                 (group_mul G (group_inv G y)
                    (group_mul G d (ring_matrix_map (f:A->A) y)))) =
    Cx(&(CARD(R0:B->bool))) * vsum C0 (\c. psi(@y. y IN c))`
  SUBST1_TAC THENL
   [CBDY_EXPAND_TAC "P" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [CBDY_SIMP_TAC[FINITE_CROSS] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC
       [`c:A^2^2->bool`; `r:B`; `c':A^2^2->bool`; `r':B`] THEN
      STRIP_TAC THEN
      USE_THEN "core" (MATCH_MP_TAC o SPECL
       [`c':A^2^2->bool`; `c:A^2^2->bool`; `r':B`; `r:B`; `ring_0 R:B`]) THEN
      ASM_REWRITE_TAC[RING_0] THEN
      CBDY_INST_THEN "pt" [`c:A^2^2->bool`; `r:B`] (ASM_REWRITE_TAC[]) THEN
      CBDY_INST_THEN "pt" [`c':A^2^2->bool`; `r':B`] (ASM_REWRITE_TAC[]) THEN
      STRIP_TAC THEN STRIP_TAC THEN
      ABBREV_TAC
       `z1 = (li:A->A)(ring_add K ((et:(A^2^2->bool)->A) c) ((h:B->A) r))` THEN
      ABBREV_TAC
       `z2 = (li:A->A)(ring_add K ((et:(A^2^2->bool)->A) c')
                                  ((h:B->A) r'))` THEN
      USE_THEN "orb" (fun th ->
        ASSUME_TAC(CONJUNCT1(CONJUNCT2
         (MATCH_MP th (ASSUME `(z1:A) IN ring_carrier K`)))) THEN
        ASSUME_TAC(CONJUNCT1(CONJUNCT2
         (MATCH_MP th (ASSUME `(z2:A) IN ring_carrier K`))))) THEN
      CBDY_SIMP_TAC[RING_ADD_RZERO;
                   MATCH_MP RING_HOMOMORPHISM_0
                    (ASSUME `ring_homomorphism(R,K) (h:B->A)`)] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && free_in `x:A^2^2` (concl th) &&
        free_in `z1:A` (concl th) && free_in `z2:A` (concl th))) THEN
      CBDY_SIMP_TAC[GROUP_MUL_LCANCEL; RING_MAT2_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    CBDY_SIMP_TAC[VSUM_CROSS] THEN
    REWRITE_TAC[GSYM COMPLEX_CMUL; GSYM VSUM_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A^2^2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `CARD(R0:B->bool)`
      then REWRITE_TAC[SYM th] else NO_TAC) THEN
    SUBGOAL_THEN
     `&(CARD(R0:B->bool)) % (psi:A^2^2->complex)(@y. y IN c) =
      vsum R0 (\n. psi(@y. y IN (c:A^2^2->bool)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_CONST THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    CBDY_INST_THEN "pt" [`c:A^2^2->bool`; `r:B`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    CBDY_INST_THEN "orb"
     [`(li:A->A)(ring_add K ((et:(A^2^2->bool)->A) c) ((h:B->A) r))`]
     (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    USE_THEN "per" (fun th -> CBDY_SIMP_TAC[th]) THEN
    USE_THEN "et" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o ONCE_DEPTH_CONV)
       [CONJUNCT2(MATCH_MP th (ASSUME `(c:A^2^2->bool) IN C0`))]) THEN
    CBDY_SIMP_TAC[];
    ASM_REWRITE_TAC[COMPLEX_CMUL; REAL_MUL_LID; real_div; CX_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

(* ========================================================================= *)
(* The statements for orbital integrals.                                     *)
(* ========================================================================= *)

(* DIAGONAL) from the general theorem.                                       *)

let CBDY_RING_MATRIX_MAP_ID_FUN = prove
 (`ring_matrix_map (\x:A. x) = (\m:A^N^M. m)`,
  REWRITE_TAC[FUN_EQ_THM; RING_MATRIX_MAP_ID]);;

(* Finiteness of R/(e) for a nonzero e in a discrete valuation ring with     *)
(* finite residue field.                                                     *)
let CBDY_DVR_FINITE_QUOTIENT = prove
 (`!(R:B ring) p e.
        DVR R /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        e IN ring_carrier R /\ ~(e = ring_0 R)
        ==> FINITE(ring_carrier(quotient_ring R (ideal_generated R {e})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `e:B`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `u:B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ideal_generated R {ring_mul R (ring_pow R p m) (u:B)} =
    ideal_pow R (ideal_generated R {p}) m`
  SUBST1_TAC THENL
   [CBDY_SIMP_TAC[IDEAL_POW_PRINCIPAL; IDEAL_GENERATED_SING; RING_POW;
                 RING_MUL; RING_UNIT_IN_CARRIER;
                 CBDY_RING_DIVIDES_MUL_UNIT];
    MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_MESON_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_NOETHERIAN]]);;

let CBDY_PLAIN_DIFFERENCE_IMAGE = prove
 (`!(R:B ring) c0.
        c0 IN ring_carrier R
        ==> IMAGE (\z. ring_sub R z (ring_mul R c0 z))
                  (ring_carrier R) =
            ideal_generated R {ring_sub R (ring_1 R) c0}`,
  REPEAT STRIP_TAC THEN
  CBDY_SIMP_TAC[IDEAL_GENERATED_SING_ALT; RING_SUB; RING_1] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!c z:B. ring_sub R z (ring_mul R c z) =
            ring_mul R (ring_sub R (ring_1 R) c) z`) THEN
  ASM_REWRITE_TAC[]);;

let CBDY_RING_LEMMA_22 = RING_RULE
 `!(r:B ring) c0 pm v vi x.
        c0 IN ring_carrier r /\ pm IN ring_carrier r /\ v IN ring_carrier r /\
        vi IN ring_carrier r /\ x IN ring_carrier r /\
        ring_sub r (ring_1 r) c0 = ring_mul r pm v /\
        ring_mul r v vi = ring_1 r
        ==> ring_sub r (ring_mul r vi x) (ring_mul r c0 (ring_mul r vi x)) =
            ring_mul r pm x`;;

(* s fixes the image under j of a matrix over K.                             *)
let CBDY_UNRAMIFIED_MATRIX_MAP_FIXED = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (x:A^2^2).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        x IN group_carrier(general_linear_group K)
        ==> ring_matrix_map j x IN group_carrier(general_linear_group K') /\
            ring_matrix_map s (ring_matrix_map j x) = ring_matrix_map j x`,
  REPLICATE_TAC 12 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`x11:A`; `x12:A`; `x21:A`; `x22:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    CBDY_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN CBDY_SIMP_TAC[]]);;

(* The norm of h'(y) is h' of the norm.                                      *)
let CBDY_UNRAMIFIED_NORM_EMBED = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) y.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        y IN ring_carrier R'
        ==> ring_product K' {i | i < n} (\i. ITER i s (h' y)) =
            h'(ring_product R' {i | i < n} (\i. ITER i s' y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  SUBGOAL_THEN
   `!k x. x IN ring_carrier R'
          ==> ITER k s' x IN ring_carrier R' /\
              ITER k (s:C->C) (h' x) = (h':D->C) (ITER k s' x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN CBDY_SIMP_TAC[ITER] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT th) o rand o snd)) THEN
  CBDY_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN CBDY_SIMP_TAC[o_THM]);;

let CBDY_RING_LEMMA_32 = RING_RULE
 `!(r:B ring) c z.
        c IN ring_carrier r /\ z IN ring_carrier r /\ z = ring_mul r c z
        ==> ring_mul r (ring_sub r (ring_1 r) c) z = ring_0 r`;;

let GL2_ORBITAL_INTEGRAL_DIAGONAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (top:(A^2^2)topology)
  (mu:(A^2^2)measure_space) (nu:(A^2^2)measure_space) (x:A^2^2) a b u1 u2 k1 k2
    c0
  (psi:A^2^2->complex).
   DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
     FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
   haar_measure (general_linear_group K) top mu /\ open_in top (IMAGE
     (ring_matrix_map h) (group_carrier(general_linear_group R))) /\ compact_in
     top (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
     measure_value mu (IMAGE (ring_matrix_map h)
     (group_carrier(general_linear_group R))) = &1 /\
   x IN group_carrier(general_linear_group K) /\
   ring_unit R u1 /\ a = ring_mul K (h u1) (group_zpow (unit_group K) (h p) k1)
     /\ ring_unit R u2 /\ b = ring_mul K (h u2) (group_zpow (unit_group K) (h
     p) k2) /\ c0 IN ring_carrier R /\ b = ring_mul K a (h c0) /\ ~(a = b) /\
   haar_measure (subgroup_generated (general_linear_group K) (group_centralizer
     (general_linear_group K) {(group_mul (general_linear_group K) x (group_mul
     (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0 K) b) (group_inv
     (general_linear_group K) x)))})) (subtopology top (group_centralizer
     (general_linear_group K) {(group_mul (general_linear_group K) x (group_mul
     (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0 K) b) (group_inv
     (general_linear_group K) x)))})) nu /\
   psi IN hecke_functions (general_linear_group K) (IMAGE (ring_matrix_map h)
     (group_carrier(general_linear_group R))) complex_ring
   ==> is_orbital_integral_on (general_linear_group K) top
         (group_mul (general_linear_group K) x (group_mul (general_linear_group
           K) (ring_mat2 a (ring_0 K) (ring_0 K) b) (group_inv
           (general_linear_group K) x))) mu nu psi
         (Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R {ring_sub R
           (ring_1 R) c0})))) /
             measure_value nu ({t | t IN group_centralizer
               (general_linear_group K) {(group_mul (general_linear_group K) x
               (group_mul (general_linear_group K) (ring_mat2 a (ring_0 K)
               (ring_0 K) b) (group_inv (general_linear_group K) x)))} /\
               group_mul (general_linear_group K) (group_inv
               (general_linear_group K) x) (group_mul (general_linear_group K)
               t x) IN IMAGE (ring_matrix_map h)
               (group_carrier(general_linear_group R))})) *
          gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) complex_ring psi
            (k1,k2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && is_var(lhand(concl th)) &&
       mem (fst(dest_var(lhand(concl th)))) ["a"; "b"]
    then SYM th else th) THEN
  REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u1:B) IN ring_carrier R /\ (u2:B) IN ring_carrier R /\
    ring_unit K ((h:B->A) u1) /\ ring_unit K (h u2) /\
    h c0 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K (a:A) /\ ring_unit K (b:A)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit K (ring_mul K ((h:B->A) u1)
                     (group_zpow (unit_group K) (h p) k1)) /\
      ring_unit K (ring_mul K ((h:B->A) u2)
                     (group_zpow (unit_group K) (h p) k2))`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier K /\ (b:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `e0 = ring_sub R (ring_1 R) (c0:B)` THEN
  SUBGOAL_THEN `(e0:B) IN ring_carrier R /\ ~(e0 = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "e0" THEN CBDY_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]
     THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `~(a:A = b)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `b:A` &&
      free_in `a:A` (concl th))) THEN
    CBDY_SIMP_TAC[RING_MUL_RID;
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `e0:B`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `v:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  SUBGOAL_THEN `(v:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `vi = ring_inv R (v:B)` THEN
  SUBGOAL_THEN `(vi:B) IN ring_carrier R /\ ring_mul R v vi = ring_1 R`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "vi" THEN CBDY_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC]
     THEN
  ABBREV_TAC
   `cx:A^2^2 =
    group_mul (general_linear_group K) x
      (group_mul (general_linear_group K)
         (ring_mat2 a (ring_0 K) (ring_0 K) b)
         (group_inv (general_linear_group K) x))` THEN
  SUBGOAL_THEN `(cx:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "cx" THEN
    CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                 RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `\x:A. x`; `\x:B. x`;
    `top:(A^2^2)topology`; `mu:(A^2^2)measure_space`;
    `nu:(A^2^2)measure_space`; `x:A^2^2`; `a:A`; `b:A`; `u1:B`; `u2:B`;
    `k1:int`; `k2:int`; `c0:B`; `m:num`; `cx:A^2^2`; `psi:A^2^2->complex`]
   CBDY_GL2_TWISTED_ORBITAL_INTEGRAL_DIAGONAL) THEN
  REWRITE_TAC[CBDY_RING_MATRIX_MAP_ID_FUN] THEN
  CBDY_SIMP_TAC[CONTINUOUS_MAP_ID; REWRITE_RULE[I_DEF] LATTICE_INTEGRAL_AUT_I;
               CBDO_TWISTED_CENTRALIZER_ID; CBDY_PLAIN_DIFFERENCE_IMAGE;
               GROUP_CARRIER_QUOTIENT_RING_ADDITIVE_GROUP;
               RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `e0:B`; `z:B`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`R:B ring`; `c0:B`; `z:B`] CBDY_RING_LEMMA_32) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_mul R vi (r:B)` THEN CBDY_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_22 THEN EXISTS_TAC `v:B` THEN
    CBDY_SIMP_TAC[RING_POW];
    MATCH_MP_TAC CBDY_DVR_FINITE_QUOTIENT THEN EXISTS_TAC `p:B` THEN
    ASM_REWRITE_TAC[]]);;

(* k2 = n m2.                                                                *)

(* The norm of a unit of R' is a unit of R'.                                 *)
let CBDY_UNRAMIFIED_NORM_UNIT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) y.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit R' y
        ==> ring_unit R' (ring_product R' {i | i < n} (\i. ITER i s' y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  SIMP_TAC[RING_UNIT_PRODUCT; FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `R':D ring` THEN
  CBDY_SIMP_TAC[RING_HOMOMORPHISM_ITER]);;

(* If the norm of h'(v) (h' j' p)^m is the image of h u (h p)^k then         *)
(* k = n m.                                                                  *)
let CBDY_UNRAMIFIED_NORM_VALUATION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) u k v m.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit R u /\ ring_unit R' v /\
        ring_product K' {i | i < n}
          (\i. ITER i s
                (ring_mul K' (h' v)
                   (group_zpow (unit_group K') (h'(j' p)) m))) =
        j(ring_mul K (h u) (group_zpow (unit_group K) (h p) k))
        ==> k = &n * m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `v:D`;
    `m:int`] CBDY_UNRAMIFIED_NORM_UNIT_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  SUBGOAL_THEN
   `(j:A->C)(ring_mul K ((h:B->A) u) (group_zpow (unit_group K) (h p) k)) =
    ring_mul K' ((h':D->C)((j':B->D) u))
                (group_zpow (unit_group K') (h'(j' p)) k)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `k:int`]
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
      GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `k:int`] o
      MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(u:B) IN ring_carrier R /\ (h:B->A) u IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(K,K') (j:A->C)`)];
    ALL_TAC] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
    `ring_product R' {i | i < n} (\i. ITER i (s':D->D) v)`;
    `(j':B->D) u`] CBDO_VDET_UNIQUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDY_UNRAMIFIED_NORM_UNIT THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]]);;

let CBDY_UNRAMIFIED_NORM_INTEGRAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) x.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        x IN ring_carrier K' /\
        ring_product K' {i | i < n} (\i. ITER i s x) IN
        IMAGE h' (ring_carrier R')
        ==> x IN IMAGE h' (ring_carrier R')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  ASM_CASES_TAC `x = ring_0 (K':C ring)` THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 R':D` THEN
    ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `x:C`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:D` (X_CHOOSE_THEN `e:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `v:D`;
    `e:int`] CBDY_UNRAMIFIED_NORM_UNIT_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `v:D`]
   CBDY_UNRAMIFIED_NORM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `nv = ring_product R' {i | i < n} (\i. ITER i (s':D->D) v)` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE] o check (fun th ->
    free_in `nv:D` (concl th) && not(is_eq(concl th)) &&
    not(free_in `ring_unit (R':D ring)` (concl th)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `nv:D`;
                 `&n * e:int`] DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(r = ring_0 (R':D ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`; `r:D`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ep:num` (X_CHOOSE_THEN `w:D`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `&n * e:int = &ep` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `nv:D`; `w:D`]
     CBDO_VDET_UNIQUE) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check (fun th ->
      concl th = `ring_unit R' (w:D)`)) THEN
    CBDY_SIMP_TAC[RING_POW;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R',K') (h':D->C)`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(R',K') (h':D->C)`)] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int <= e` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&n:int`; `e:int`] (CONJUNCT1 INT_LE_MUL_EQ)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_POS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ring_mul R' v (ring_pow R' ((j':B->D) p) (num_of_int e))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check (fun th ->
    concl th = `ring_unit R' (v:D)`)) THEN
  CBDY_SIMP_TAC[RING_MUL; RING_POW;
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(R',K') (h':D->C)`);
               MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(R',K') (h':D->C)`)] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[GSYM UNIT_GROUP_POW; GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  AP_TERM_TAC THEN CBDY_SIMP_TAC[INT_OF_NUM_OF_INT]);;

let CBDY_UNRAMIFIED_QUOTIENT_INTEGRAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) a b c0 a' b'.
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')
          (s,s') p n /\
        ring_unit K a /\ c0 IN ring_carrier R /\ ring_mul K a (h c0) = b /\
        ring_unit K' a' /\ ring_unit K' b' /\
        ring_product K' {i | i < n} (\i. ITER i s a') = j a /\
        ring_product K' {i | i < n} (\i. ITER i s b') = j b
        ==> ?c'. c' IN ring_carrier R' /\ ring_mul K' a' (h' c') = b' /\
                 ring_product R' {i | i < n} (\i. ITER i s' c') = j' c0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  ABBREV_TAC `ai = ring_inv K' (a':C)` THEN
  SUBGOAL_THEN
   `(a':C) IN ring_carrier K' /\ (b':C) IN ring_carrier K' /\
    (ai:C) IN ring_carrier K' /\ ring_mul K' a' ai = ring_1 K' /\
    (a:A) IN ring_carrier K /\ (h:B->A) c0 IN ring_carrier K /\
    (j:A->C) a IN ring_carrier K' /\ ~(j a = ring_0 K')`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "ai" THEN CBDY_SIMP_TAC[RING_MUL_RINV] THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_HOMOMORPHISM_0; RING_0; FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `ro = ring_mul K' (b':C) ai` THEN
  SUBGOAL_THEN `(ro:C) IN ring_carrier K' /\ ring_mul K' a' ro = b'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [CBDY_EXPAND_TAC "ro" THEN CBDY_SIMP_TAC[RING_MUL];
      CBDY_RING_ASM_TAC [`ai:C`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product K' {i | i < n} (\i. ITER i (s:C->C) ro) =
    (h':D->C)((j':B->D) c0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K':C ring`; `(j:A->C) a`] THEN
    CBDY_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_PRODUCT] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K':C ring`; `s:C->C`; `n:num`; `a':C`; `ro:C`]
      CBDY_RING_NORM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `b:A`)) THEN
    CBDY_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(K,K') (j:A->C)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `ro:C`]
   CBDY_UNRAMIFIED_NORM_INTEGRAL) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN ANTS_TAC THENL
   [EXISTS_TAC `(j':B->D) c0` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':D` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  EXISTS_TAC `c':D` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && free_in `h':D->C` (concl th) &&
    not(free_in `s:C->C` (concl th)) &&
    (try is_eq(rand(snd(strip_forall(concl th)))) &&
         type_of(lhand(rand(snd(strip_forall(concl th))))) = `:D`
     with Failure _ -> false))) THEN
  CBDY_SIMP_TAC[RING_PRODUCT] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c':D`]
   CBDY_UNRAMIFIED_NORM_EMBED) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let CBDY_RING_LEMMA_30 = RING_RULE
 `!(r:A ring) ee pm jv jvi x.
        ee IN ring_carrier r /\ pm IN ring_carrier r /\
        jv IN ring_carrier r /\ jvi IN ring_carrier r /\
        x IN ring_carrier r /\
        ee = ring_mul r pm jv /\ ring_mul r jv jvi = ring_1 r
        ==> ring_mul r ee (ring_mul r jvi x) = ring_mul r pm x`;;

let UNRAMIFIED_TWISTED_ORBITAL_INTEGRAL_DIAGONAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (top:(C^2^2)topology)
  (mu:(C^2^2)measure_space) (nu:(C^2^2)measure_space) (x:A^2^2) a b u1 u2 k1 k2
    c0
  (d:C^2^2) (psi:C^2^2->complex).
   unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p n /\
   haar_measure (general_linear_group K') top mu /\ open_in top (IMAGE
     (ring_matrix_map h') (group_carrier(general_linear_group R'))) /\
     compact_in top (IMAGE (ring_matrix_map h')
     (group_carrier(general_linear_group R'))) /\ measure_value mu (IMAGE
     (ring_matrix_map h') (group_carrier(general_linear_group R'))) = &1 /\
   continuous_map (top,top) (ring_matrix_map s) /\
   x IN group_carrier(general_linear_group K) /\
   ring_unit R u1 /\ a = ring_mul K (h u1) (group_zpow (unit_group K) (h p) k1)
     /\ ring_unit R u2 /\ b = ring_mul K (h u2) (group_zpow (unit_group K) (h
     p) k2) /\ c0 IN ring_carrier R /\ b = ring_mul K a (h c0) /\ ~(a = b) /\
   d IN group_carrier(general_linear_group K') /\
   sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
     ring_matrix_map j (group_mul (general_linear_group K) x (group_mul
     (general_linear_group K) (ring_mat2 a (ring_0 K) (ring_0 K) b) (group_inv
     (general_linear_group K) x))) /\
   haar_measure (subgroup_generated (general_linear_group K') ({t | t IN
     group_carrier (general_linear_group K') /\ group_mul (general_linear_group
     K') (group_mul (general_linear_group K') t d) (group_inv
     (general_linear_group K') ((ring_matrix_map s) t)) = d})) (subtopology top
     ({t | t IN group_carrier (general_linear_group K') /\ group_mul
     (general_linear_group K') (group_mul (general_linear_group K') t d)
     (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d})) nu /\
   psi IN hecke_functions (general_linear_group K') (IMAGE (ring_matrix_map h')
     (group_carrier(general_linear_group R'))) complex_ring
   ==> ?m1 m2.
         k1 = &n * m1 /\ k2 = &n * m2 /\
         is_twisted_orbital_integral_on (general_linear_group K') top
           (ring_matrix_map s) d mu nu psi
           (Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R {ring_sub
             R (ring_1 R) c0})))) /
               measure_value nu ({t | t IN {t | t IN group_carrier
                 (general_linear_group K') /\ group_mul (general_linear_group
                 K') (group_mul (general_linear_group K') t d) (group_inv
                 (general_linear_group K') ((ring_matrix_map s) t)) = d} /\
                 group_mul (general_linear_group K') (group_inv
                 (general_linear_group K') (ring_matrix_map j x)) (group_mul
                 (general_linear_group K') t (ring_matrix_map j x)) IN IMAGE
                 (ring_matrix_map h') (group_carrier(general_linear_group
                 R'))})) *
            gl2_hecke_constant_term K' (IMAGE (ring_matrix_map h')
              (group_carrier(general_linear_group R'))) (h' (j' p))
              complex_ring psi (m1,m2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && is_var(lhand(concl th)) &&
       mem (fst(dest_var(lhand(concl th)))) ["a"; "b"]
    then SYM th else th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_FIELD_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDY_UNRAMIFIED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`]
    CBDY_GL2_TWISTED_BASICS) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u1:B) IN ring_carrier R /\ (u2:B) IN ring_carrier R /\
    ring_unit K ((h:B->A) u1) /\ ring_unit K (h u2) /\
    h c0 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K (a:A) /\ ring_unit K (b:A)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit K (ring_mul K ((h:B->A) u1)
                     (group_zpow (unit_group K) (h p) k1)) /\
      ring_unit K (ring_mul K ((h:B->A) u2)
                     (group_zpow (unit_group K) (h p) k2))`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier K /\ (b:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c0 = ring_1 (R:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(a:A = b)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `b:A` &&
      free_in `a:A` (concl th))) THEN
    CBDY_SIMP_TAC[RING_MUL_RID;
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(R,K) (h:B->A)`)];
    ALL_TAC] THEN
  (* xx = j x is fixed by s *)
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `x:A^2^2`]
   CBDY_UNRAMIFIED_MATRIX_MAP_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group K':(C^2^2)group,general_linear_group K')
     (ring_matrix_map (s:C->C)) /\
    group_homomorphism
     (general_linear_group K:(A^2^2)group,
      general_linear_group K':(C^2^2)group) (ring_matrix_map (j:A->C))`
  STRIP_ASSUME_TAC THENL
   [CBDY_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 a (ring_0 K) (ring_0 K) b IN
    group_carrier(general_linear_group (K:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (ring_mat2 a (ring_0 K) (ring_0 K) b) IN
    group_carrier(general_linear_group (K':C ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (general_linear_group K:(A^2^2)group,
        general_linear_group K':(C^2^2)group) (ring_matrix_map (j:A->C))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    CBDY_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `xx:C^2^2 = ring_matrix_map (j:A->C) x` THEN
  ABBREV_TAC `G' = general_linear_group (K':C ring):(C^2^2)group` THEN
  (* d2 = xx^-1 d xx has norm j(diag(a,b)) *)
  ABBREV_TAC
   `d2:C^2^2 = group_mul G' (group_inv G' xx) (group_mul G' d xx)` THEN
  SUBGOAL_THEN `(d2:C^2^2) IN group_carrier G'` ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "d2" THEN CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `sigma_norm_pow G' (ring_matrix_map (s:C->C)) n d2 =
    ring_matrix_map (j:A->C) (ring_mat2 a (ring_0 K) (ring_0 K) b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G':(C^2^2)group`; `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `n:num`;
      `xx:C^2^2`; `d:C^2^2`] SIGMA_NORM_POW_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CBDY_SIMP_TAC[ITER_FIXPOINT] THEN
    CBDY_SIMP_TAC[GROUP_MUL; GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
       `group_homomorphism
         (general_linear_group K:(A^2^2)group,G':(C^2^2)group)
         (ring_matrix_map (j:A->C))`);
      MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
       `group_homomorphism
         (general_linear_group K:(A^2^2)group,G':(C^2^2)group)
         (ring_matrix_map (j:A->C))`)] THEN
    MATCH_MP_TAC CBDY_GROUP_LEMMA_11 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `a:A`; `b:A`;
    `d2:C^2^2`] UNRAMIFIED_NORM_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':C` (X_CHOOSE_THEN `b':C`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`G':(C^2^2)group`; `xx:C^2^2`; `d:C^2^2`]
    CBDY_GROUP_LEMMA_10) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* valuations of a', b' *)
  SUBGOAL_THEN
   `(a':C) IN ring_carrier K' /\ ~(a' = ring_0 K') /\
    (b':C) IN ring_carrier K' /\ ~(b' = ring_0 K')`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `a':C`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `b':C`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v2:D` (X_CHOOSE_THEN `m2:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:D` (X_CHOOSE_THEN `m1:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MAP_EVERY EXISTS_TAC [`m1:int`; `m2:int`] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `u1:B`; `k1:int`;
    `v1:D`; `m1:int`] CBDY_UNRAMIFIED_NORM_VALUATION) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `u2:B`; `k2:int`;
    `v2:D`; `m2:int`] CBDY_UNRAMIFIED_NORM_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  (* the quotient c' = b'/a' *)
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `a:A`; `b:A`;
    `c0:B`; `a':C`; `b':C`] CBDY_UNRAMIFIED_QUOTIENT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':D` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e0 = ring_sub R (ring_1 R) (c0:B)` THEN
  SUBGOAL_THEN `(e0:B) IN ring_carrier R /\ ~(e0 = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "e0" THEN CBDY_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]
     THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c':D`; `c0:B`]
   UNRAMIFIED_TWISTED_INDEX) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c':D`; `c0:B`]
   CBDY_UNRAMIFIED_TWISTED_INDEX_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cl2" o CONJUNCT1 o CONJUNCT2) THEN STRIP_TAC THEN
  (* 1 - c0 = p^m w *)
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `e0:B`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `wi = ring_inv R (w:B)` THEN
  SUBGOAL_THEN `(wi:B) IN ring_carrier R /\ ring_mul R w wi = ring_1 R`
  STRIP_ASSUME_TAC THENL
   [CBDY_EXPAND_TAC "wi" THEN CBDY_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `(j':B->D) wi IN ring_carrier R' /\ j' w IN ring_carrier R' /\
    j' e0 IN ring_carrier R' /\
    ring_pow R' (j' p) m IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j':B->D) e0 = ring_mul R' (ring_pow R' (j' p) m) (j' w)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `e0:B` &&
      free_in `m:num` (concl th))) THEN
    CBDY_SIMP_TAC[RING_POW;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(R,R') (j':B->D)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul R' ((j':B->D) w) (j' wi) = ring_1 R'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:B`; `wi:B`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(R,R') (j':B->D)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier R'
        ==> ?z. z IN ring_carrier R' /\
                ring_sub R' ((s':D->D) z) (ring_mul R' c' z) =
                ring_mul R' (ring_pow R' ((j':B->D) p) m) r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:D` THEN DISCH_TAC THEN
    CBDY_INST_THEN "cl2" [`ring_mul R' ((j':B->D) wi) r`]
     (CBDY_SIMP_TAC[RING_MUL]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:D` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDY_RING_LEMMA_30 THEN EXISTS_TAC `(j':B->D) w` THEN
    ASM_REWRITE_TAC[] THEN CBDY_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`; `s':D->D`;
    `top:(C^2^2)topology`; `mu:(C^2^2)measure_space`;
    `nu:(C^2^2)measure_space`; `xx:C^2^2`; `a':C`; `b':C`; `v1:D`; `v2:D`;
    `m1:int`; `m2:int`; `c':D`; `m:num`; `d:C^2^2`; `psi:C^2^2->complex`]
   CBDY_GL2_TWISTED_ORBITAL_INTEGRAL_DIAGONAL) THEN
  ASM_REWRITE_TAC[]);;

the_interface := cbd_inert_hyperbolic_saved_interface;;
type_invention_error := cbd_inert_hyperbolic_saved_tie;;
