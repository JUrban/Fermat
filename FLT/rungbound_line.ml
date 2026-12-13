(* ========================================================================= *)
(* The cotangent bound for adding the line condition at a prime, for rings   *)
(* that carry a representation: the ring form of the bound of                *)
(* FLT/ml_rt_line_bound.ml.                                                  *)
(*                                                                           *)
(* The setting is that of FLT/rungbound_insert.ml: l is a local              *)
(* principal ideal domain, not a field, with maximal ideal m and residue map *)
(* pl onto k; rr is a noetherian l-algebra with a homomorphism rho of a      *)
(* group G to GL_2(rr); th : rr -> t is a surjection of l-algebras and x0 a  *)
(* point of t; isub and sg are an inertia group and a Frobenius element at a *)
(* prime q other than the residue characteristic p, with the tame relations, *)
(* and dsub is the decomposition group. a and q are the trace and the        *)
(* determinant of x0 o th o rho at sg, alpha is a root of X^2 - a X + q in l *)
(* and z0 = pl alpha, with pl q different from z0^2: alpha is a simple root. *)
(*                                                                           *)
(* Two hypotheses on the ring homomorphisms ps of rr to the dual numbers     *)
(* over l / m^(n+1) that lift x0 o th and have second component 0 on l:      *)
(* ps o rho has the line condition at (dsub,isub,sg) with the residual       *)
(* scalar z0 (ml_line_frob_condition of FLT/ml_rt_line.ml); and if           *)
(* ps o rho is trivial on the conjugates of isub, then ps kills the kernel   *)
(* of th.                                                                    *)
(*                                                                           *)
(* The result (LENGTH_COTANGENT_LE_ADD_LINE_REP): if the cotangent module of *)
(* t at x0 has finite length, then so has that of rr at x0 o th, and         *)
(*                                                                           *)
(*   length Phi_rr <= length Phi_t + length l / (alpha^2 - 1).               *)
(*                                                                           *)
(* The proof. For a functional ph on the cotangent module of rr with values  *)
(* in l / j0 the line condition of its point in the dual numbers gives a     *)
(* vector (a0,a1) over l / j0 with a unit coordinate on whose line lie the   *)
(* columns of the matrix of ph at every element of isub and the columns of   *)
(* F - alpha, F the matrix of sg at the point: the scalar of the line        *)
(* condition and alpha are roots of the characteristic polynomial of F over  *)
(* z0, hence equal (COTANGENT_LINE_SHAPE_REP). The trace a minus 2 alpha is  *)
(* a unit (RESIDUE_MAP_QUADRATIC_ROOT_SIMPLE). So the module count           *)
(* ML_MODULE_LENGTH_QUOTIENT_LE_LINE of FLT/ml_rt_line_bound.ml bounds       *)
(* the functionals with values in l / m^(n+1) modulo those that vanish on    *)
(* the kernel of Phi_rr -> Phi_t (LEVEL_QUOTIENT_LENGTH_LE_LINE_REP, with    *)
(* COTANGENT_FUNCTION_VANISHES_INERTIA_REP of FLT/rungbound_insert.ml),      *)
(* and the levels are put together by LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS of *)
(* FLT/numcrit.ml.                                                           *)
(* ========================================================================= *)

let rungbound_line_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_line_bound.ml";;
type_invention_error := false;;
needs "FLT/rungbound_insert.ml";;
needs "FLT/ml_rt_linecond.ml";;
type_invention_error := true;;

let rungbound_line_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A root alpha of X^2 - a X + d over a local ring whose residue z0 has z0^2 *)
(* different from the residue of d is a simple root: a - 2 alpha is a unit.  *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_MAP_QUADRATIC_ROOT_SIMPLE = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) a d alpha z0.
        residue_map (l,k) pl /\
        a IN ring_carrier l /\ d IN ring_carrier l /\
        alpha IN ring_carrier l /\ pl alpha = z0 /\
        ring_add l (ring_sub l (ring_pow l alpha 2) (ring_mul l a alpha)) d =
        ring_0 l /\
        ~(pl d = ring_mul k z0 z0)
        ==> ring_unit l (ring_sub l a (ring_add l alpha alpha))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     (zip ["res"; "ha"; "hd"; "hal"; "pal"; "eq"; "ne"] (CONJUNCTS th0))) THEN
  SUBGOAL_THEN `ring_homomorphism (l,k) (pl:L->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(z0:K) IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "pal" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `k:K ring`; `pl:L->K`;
    `ring_sub (l:L ring) a (ring_add l alpha alpha)`] RESIDUE_MAP_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  REMOVE_THEN "eq" (MP_TAC o AP_TERM `pl:L->K`) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW] THEN
  REMOVE_THEN "ne" MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th0 ->
    is_eq(concl th0) && rhs(concl th0) = `ring_0 (k:K ring)` &&
    can (find_term ((=) `z0:K`)) (concl th0))) THEN
  RING_ATOMS_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The shape of a tangent vector. A functional ph on the cotangent module at *)
(* the point x0 o th with values in l / j0 is a point of rr in the dual      *)
(* numbers over l / j0 (COTANGENT_POINT_DUAL_NUMBERS of                      *)
(* FLT/levelbounds.ml); if the points have the line condition, there is      *)
(* a vector (a0,a1) over l / j0 with a unit coordinate on whose line lie the *)
(* columns of the matrix of ph at every element s of isub and the columns of *)
(* F - alpha, F the matrix of sg at the point: the scalar of the line        *)
(* condition is a root of the characteristic polynomial of F over z0, and so *)
(* is alpha (RESIDUE_MAP_QUADRATIC_ROOT_UNIQUE of FLT/ml_rt_line.ml).        *)
(* ------------------------------------------------------------------------- *)

let COTANGENT_LINE_SHAPE_REP =
  let ps =
   `\y:R. ring_coset (l:L ring) j0 (((x0:T->L) o (th:R->T)) y),
          (ph:(R->bool)->(L->bool))
            (right_coset
               (subgroup_generated (ring_additive_group rr)
                  (ring_kernel(rr,l) (x0 o th)))
               (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2)
               (ring_sub rr y ((h:L->R)((x0 o th) y))))` in
  let psv = `psv:R->(L->bool)#(L->bool)`
  and i1 = `1` and i2 = `2` in
  let rrps = vsubst [ps,psv]
    `\gg:H. ring_matrix_map (psv:R->(L->bool)#(L->bool))
              ((rho:H->R^2^2) gg)`
  and rm s0 = vsubst [ps,psv; s0,`sv:H`]
    `ring_matrix_map (psv:R->(L->bool)#(L->bool)) ((rho:H->R^2^2) sv)`
  and re i j = vsubst [i,`i:num`; j,`j:num`] `((rho:H->R^2^2) sg)$i$j` in
  let fl i j = vsubst [re i j,`xv:R`] `((x0:T->L) o (th:R->T)) (xv:R)` in
  let cf i j = vsubst [fl i j,`xv:L`] `ring_coset (l:L ring) j0 (xv:L)`
  and conj4 f = list_mk_conj (map (fun (i,j) -> f i j)
                                  [i1,i1; i1,i2; i2,i1; i2,i2])
  and in_r x = vsubst [x,`xv:R`] `(xv:R) IN ring_carrier (rr:R ring)`
  and in_l x = vsubst [x,`xv:L`] `(xv:L) IN ring_carrier (l:L ring)`
  and in_k x = vsubst [x,`xv:K`] `(xv:K) IN ring_carrier (k:K ring)`
  and in_e x = vsubst [x,`xv:L->bool`]
    `(xv:L->bool) IN ring_carrier(quotient_ring (l:L ring) j0)`
  and rmat mv = vsubst [mv,`mv:((L->bool)#(L->bool))^2^2`]
    `ring_matrix (dual_numbers_ring(quotient_ring (l:L ring) j0))
       (mv:((L->bool)#(L->bool))^2^2)` in
  let pe = `ring_quotient_lift (l:L ring) j0 (pl:L->K)`
  and zz = `FST(z:(L->bool)#(L->bool))`
  and ca = `ring_coset (l:L ring) j0 alpha`
  and ft i j = vsubst [i,`i:num`; j,`j:num`]
    `((x0:T->L) o (th:R->T)) (((rho:H->R^2^2) s)$i$j)`
  and sub4l tm = vsubst [fl i1 i1,`f11:L`; fl i1 i2,`f12:L`;
                         fl i2 i1,`f21:L`; fl i2 i2,`f22:L`] tm
  and sub4e tm = vsubst [cf i1 i1,`c11:L->bool`; cf i1 i2,`c12:L->bool`;
                         cf i2 i1,`c21:L->bool`; cf i2 i2,`c22:L->bool`] tm
  and carr_tac =
    REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
           MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE
           CONJ_TAC) THEN
    ASM_REWRITE_TAC[] in
  let plf i j = mk_comb(`pl:L->K`,fl i j) in
  let te = sub4e `ring_add (quotient_ring (l:L ring) j0) c11 c22`
  and de = sub4e
    `ring_sub (quotient_ring (l:L ring) j0)
       (ring_mul (quotient_ring l j0) c11 c22)
       (ring_mul (quotient_ring l j0) c12 c21)` in
  prove
 (`!(G:H group) (k:K ring) (l:L ring) (pl:L->K) (rr:R ring) (h:L->R)
    (t:T ring) (th:R->T) (x0:T->L) (rho:H->R^2^2) dsub isub sg z0 j0 ph
    alpha.
        residue_map (l,k) pl /\
        ring_homomorphism(l,rr) h /\ ring_homomorphism(rr,t) th /\
        ring_homomorphism(t,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(th(h c)) = c) /\
        group_homomorphism (G,general_linear_group rr) rho /\
        isub subgroup_of G /\
        (!s. s IN isub
             ==> ring_matrix_map (x0 o th) (rho s) = ring_matrix_1 l) /\
        ring_ideal l j0 /\ j0 SUBSET ring_kernel(l,k) pl /\
        (!ps. ring_homomorphism
                (rr,dual_numbers_ring (quotient_ring l j0)) ps /\
              (!y. y IN ring_carrier rr
                   ==> FST(ps y) = ring_coset l j0 (x0(th y))) /\
              (!c. c IN ring_carrier l
                   ==> SND(ps(h c)) = ring_0(quotient_ring l j0))
              ==> ml_line_frob_condition dsub isub sg z0
                    (dual_numbers_ring (quotient_ring l j0),
                     (\x. ring_coset l j0 x,ring_0(quotient_ring l j0)),
                     ring_quotient_lift l j0 pl o FST)
                    (matrix_action (dual_numbers_ring (quotient_ring l j0))
                       (\gg. ring_matrix_map ps (rho gg)))) /\
        ph IN group_carrier(FST(hom_module l
               (cotangent_module l (rr,h) (x0 o th),
                quotient_module (ring_module l) j0))) /\
        sg IN group_carrier G /\
        alpha IN ring_carrier l /\ pl alpha = z0 /\
        ring_add l
          (ring_sub l (ring_pow l alpha 2)
             (ring_mul l
                (ring_matrix_trace l (ring_matrix_map (x0 o th) (rho sg)))
                alpha))
          (ring_matrix_det l (ring_matrix_map (x0 o th) (rho sg))) =
        ring_0 l /\
        ~(pl(ring_matrix_det l (ring_matrix_map (x0 o th) (rho sg))) =
          ring_mul k z0 z0)
        ==> !s (xm:(L->bool)^2^2).
              s IN isub /\
              xm =
              (lambda i u.
                ph(right_coset
                     (subgroup_generated (ring_additive_group rr)
                        (ring_kernel(rr,l) (x0 o th)))
                     (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2)
                     (ring_sub rr ((rho s)$i$u)
                        (h((x0 o th) ((rho s)$i$u)))))):(L->bool)^2^2
              ==> ?a0 a1.
                    a0 IN ring_carrier(quotient_ring l j0) /\
                    a1 IN ring_carrier(quotient_ring l j0) /\
                    (ring_unit (quotient_ring l j0) a0 \/
                     ring_unit (quotient_ring l j0) a1) /\
                    ring_mul (quotient_ring l j0) a0 (xm$2$1) =
                    ring_mul (quotient_ring l j0) a1 (xm$1$1) /\
                    ring_mul (quotient_ring l j0) a0 (xm$2$2) =
                    ring_mul (quotient_ring l j0) a1 (xm$1$2) /\
                    ring_mul (quotient_ring l j0) a0
                      (ring_coset l j0
                         ((ring_matrix_map (x0 o th) (rho sg))$2$1)) =
                    ring_mul (quotient_ring l j0) a1
                      (ring_sub (quotient_ring l j0)
                         (ring_coset l j0
                            ((ring_matrix_map (x0 o th) (rho sg))$1$1))
                         (ring_coset l j0 alpha)) /\
                    ring_mul (quotient_ring l j0) a0
                      (ring_sub (quotient_ring l j0)
                         (ring_coset l j0
                            ((ring_matrix_map (x0 o th) (rho sg))$2$2))
                         (ring_coset l j0 alpha)) =
                    ring_mul (quotient_ring l j0) a1
                      (ring_coset l j0
                         ((ring_matrix_map (x0 o th) (rho sg))$1$2))`,

  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     (zip ["res"; "hh"; "hth"; "hx0"; "sec"; "hrho"; "hsub"; "triv"; "hj0";
           "jsub"; "line"; "hph"; "hsg"; "hal"; "pal"; "aleq"; "ndet"]
          (CONJUNCTS th0))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(rr:R ring,l:L ring) ((x0:T->L) o (th:R->T)) /\
    (!c. c IN ring_carrier l ==> ((x0:T->L) o (th:R->T)) ((h:L->R) c) = c) /\
    ring_homomorphism(l,quotient_ring l j0) (ring_coset (l:L ring) j0) /\
    ring_homomorphism(l,k) (pl:L->K)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:T ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[o_THM];
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[residue_map; ring_epimorphism]];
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
  MP_TAC(ISPECL
   [`l:L ring`; `rr:R ring`; `h:L->R`; `(x0:T->L) o (th:R->T)`; `j0:L->bool`;
    `ph:(R->bool)->(L->bool)`] COTANGENT_POINT_DUAL_NUMBERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pt")] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `rr:R ring`; `h:L->R`; `(x0:T->L) o (th:R->T)`; `j0:L->bool`;
    `ph:(R->bool)->(L->bool)`] COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dl0" o last o CONJUNCTS)] THEN
  USE_THEN "line" (MP_TAC o SPEC ps) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pt" ACCEPT_TAC;
      REWRITE_TAC[FST; o_THM];
      REWRITE_TAC[SND] THEN USE_THEN "dl0" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ml_line_frob_condition] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->(L->bool)#(L->bool)`
   (X_CHOOSE_THEN `z:(L->bool)#(L->bool)` (fun th0 ->
      MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
       (zip ["u1"; "u2"; "ud"; "ui"; "z1"; "z2"; "zf"] (CONJUNCTS th0))))) THEN
  MAP_EVERY (fun th0 -> ASSUME_TAC(MATCH_MP th0
     (ASSUME `ring_homomorphism (l,quotient_ring l j0)
                (ring_coset (l:L ring) j0)`)))
    [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
     REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER] THEN
  SUBGOAL_THEN
   `!gg:H. gg IN group_carrier G ==> ring_matrix (rr:R ring) (rho gg:R^2^2)`
  ASSUME_TAC THENL
   [USE_THEN "hrho" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`gg:H`,mk_imp(`(gg:H) IN group_carrier G`,rmat (rm `gg:H`))))
  (LABEL_TAC "rmg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `rr:R ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (rr:R ring) ((rho:H->R^2^2) sg) /\
    ring_matrix (l:L ring)
      (ring_matrix_map ((x0:T->L) o (th:R->T)) ((rho:H->R^2^2) sg)) /\
    isub SUBSET group_carrier (G:H group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `rr:R ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN

  SUBGOAL_THEN (conj4 (fun i j -> in_r (re i j))) STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rr:R ring`; `(rho:H->R^2^2) sg`] RING_MATRIX_2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (conj4 (fun i j -> in_l (fl i j))) STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rr:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(conj4 (fun i j -> in_e (cf i j)),in_e ca))
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "rmg" (ASSUME_TAC o C MATCH_MP
    (ASSUME `(sg:H) IN group_carrier G`)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`quotient_ring (l:L ring) j0`; rrps; `u:num->(L->bool)#(L->bool)`;
    `z:(L->bool)#(L->bool)`; `sg:H`] ML_LINE_DUAL_NUMBERS_SHAPE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 5 (CONJUNCTS th0)))) THEN
  SUBGOAL_THEN
   (vsubst [pe,`pmv:(L->bool)->K`]
     `residue_map (quotient_ring (l:L ring) j0,(k:K ring))
        (pmv:(L->bool)->K)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_QUOTIENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (quotient_ring l j0,k)
      (ring_quotient_lift (l:L ring) j0 (pl:L->K)) /\
    (!x. x IN ring_carrier l
         ==> ring_quotient_lift l j0 pl (ring_coset l j0 x) = pl x)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RING_QUOTIENT_LIFT THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "jsub" MP_TAC THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun th0 -> ASSUME_TAC(MATCH_MP th0
     (ASSUME `ring_homomorphism (quotient_ring l j0,k)
                (ring_quotient_lift (l:L ring) j0 (pl:L->K))`)))
    [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_0] THEN
  MAP_EVERY (fun th0 -> ASSUME_TAC(MATCH_MP th0
     (ASSUME `ring_homomorphism (l,k) (pl:L->K)`)))
    [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL] THEN
  SUBGOAL_THEN
   (conj4 (fun i j -> mk_eq(mk_comb(pe,cf i j),plf i j)))
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj
     [in_e zz; mk_eq(mk_comb(pe,zz),`z0:K`); mk_eq(mk_comb(pe,ca),`z0:K`);
      `(z0:K) IN ring_carrier k`])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "z1" MP_TAC THEN SIMP_TAC[DUAL_NUMBERS_RING_COMPONENTS];
      USE_THEN "z2" MP_TAC THEN REWRITE_TAC[o_THM];
      ASM_SIMP_TAC[];
      USE_THEN "pal" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (conj4 (fun i j -> in_k (plf i j))) STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (l:L ring) j0`; `FST((u:num->(L->bool)#(L->bool)) 0)`;
    `FST((u:num->(L->bool)#(L->bool)) 1)`; cf i1 i1; cf i1 i2; cf i2 i1;
    cf i2 i2; zz] ML_LINE_SHAPE_CHARPOLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "zeq")] THEN

  SUBGOAL_THEN
   (sub4l
     `ring_add l f11 f22 IN ring_carrier (l:L ring) /\
      ring_mul l (ring_add l f11 f22) alpha IN ring_carrier l /\
      ring_pow l alpha 2 IN ring_carrier l /\
      ring_sub l (ring_pow l alpha 2) (ring_mul l (ring_add l f11 f22) alpha)
      IN ring_carrier l /\
      ring_mul l f11 f22 IN ring_carrier l /\
      ring_mul l f12 f21 IN ring_carrier l /\
      ring_sub l (ring_mul l f11 f22) (ring_mul l f12 f21) IN ring_carrier l`)
  STRIP_ASSUME_TAC THENL [carr_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   (vsubst [ca,`cav:L->bool`; te,`tev:L->bool`; de,`dev:L->bool`]
     `ring_add (quotient_ring (l:L ring) j0)
        (ring_sub (quotient_ring l j0)
           (ring_mul (quotient_ring l j0) cav cav)
           (ring_mul (quotient_ring l j0) tev cav)) dev =
      ring_0 (quotient_ring l j0)`)
  (LABEL_TAC "aeq") THENL
   [REMOVE_THEN "aleq" (MP_TAC o AP_TERM `ring_coset (l:L ring) j0`) THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[] THEN
    ABBREV_TAC `qe = quotient_ring (l:L ring) j0` THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (vsubst [zz,`zv:L->bool`; te,`tev:L->bool`; de,`dev:L->bool`]
     `ring_mul (quotient_ring (l:L ring) j0) zv zv IN
      ring_carrier(quotient_ring l j0) /\
      tev IN ring_carrier(quotient_ring l j0) /\
      ring_mul (quotient_ring l j0) tev zv IN
      ring_carrier(quotient_ring l j0) /\
      ring_sub (quotient_ring l j0)
        (ring_mul (quotient_ring l j0) zv zv)
        (ring_mul (quotient_ring l j0) tev zv) IN
      ring_carrier(quotient_ring l j0) /\
      dev IN ring_carrier(quotient_ring l j0)`)
  STRIP_ASSUME_TAC THENL [carr_tac; ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (l:L ring) j0`; `k:K ring`; pe; te; de; zz; ca]
    RESIDUE_MAP_QUADRATIC_ROOT_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "zeq" (MP_TAC o AP_TERM pe) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REMOVE_THEN "ndet" MP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th0 -> is_eq(concl th0) &&
      lhs(concl th0) = `ring_add (k:K ring) z0 z0`)) THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC] THEN

  MAP_EVERY X_GEN_TAC [`s:H`; `xm:(L->bool)^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`FST((u:num->(L->bool)#(L->bool)) 0)`;
    `FST((u:num->(L->bool)#(L->bool)) 1)`] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  SUBGOAL_THEN `(s:H) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
      check (fun th0 -> concl th0 = `isub SUBSET group_carrier (G:H group)`))
    THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "rmg" (ASSUME_TAC o C MATCH_MP
    (ASSUME `(s:H) IN group_carrier G`)) THEN
  USE_THEN "ui" (fun th0 ->
    ASSUME_TAC(GEN_REWRITE_RULE I [FREE_MODULE_2_LINE_1]
      (REWRITE_RULE[ASSUME `(s:H) IN isub`] (ISPEC `s:H` th0)))) THEN
  SUBGOAL_THEN
   (list_mk_conj
     [mk_eq(ft i1 i1,`ring_1 (l:L ring)`); mk_eq(ft i1 i2,`ring_0 (l:L ring)`);
      mk_eq(ft i2 i1,`ring_0 (l:L ring)`);
      mk_eq(ft i2 i2,`ring_1 (l:L ring)`)])
  STRIP_ASSUME_TAC THENL
   [USE_THEN "triv" (MP_TAC o SPEC `s:H`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\M:L^2^2. M$1$1,M$1$2,M$2$1,M$2$2`) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT;
             DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`quotient_ring (l:L ring) j0`; rrps; `u:num->(L->bool)#(L->bool)`;
    `ring_1 (dual_numbers_ring(quotient_ring (l:L ring) j0))`; `s:H`]
   ML_LINE_DUAL_NUMBERS_SHAPE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[FST; SND; DUAL_NUMBERS_RING_COMPONENTS] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bound at one level: the functionals on the cotangent module of rr     *)
(* with values in l / m^(n+1), modulo those that vanish on the kernel of the *)
(* map to the cotangent module of t, have length at most that of             *)
(* l / (alpha^2 - 1).                                                        *)
(* ------------------------------------------------------------------------- *)

let LEVEL_QUOTIENT_LENGTH_LE_LINE_REP =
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
 (`!(G:H group) (k:K ring) (l:L ring) (pl:L->K) m (rr:R ring) (h:L->R)
    (t:T ring) (th:R->T) (x0:T->L) (rho:H->R^2^2) isub sg gm p q a n dsub z0
    alpha.
        residue_map (l,k) pl /\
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
        (!ps. ring_homomorphism
                (rr,dual_numbers_ring
                      (quotient_ring l (ideal_pow l m (SUC n)))) ps /\
              (!y. y IN ring_carrier rr
                   ==> FST(ps y) =
                       ring_coset l (ideal_pow l m (SUC n)) (x0(th y))) /\
              (!c. c IN ring_carrier l
                   ==> SND(ps(h c)) =
                       ring_0(quotient_ring l (ideal_pow l m (SUC n))))
              ==> ml_line_frob_condition dsub isub sg z0
                    (dual_numbers_ring
                       (quotient_ring l (ideal_pow l m (SUC n))),
                     (\x. ring_coset l (ideal_pow l m (SUC n)) x,
                          ring_0(quotient_ring l (ideal_pow l m (SUC n)))),
                     ring_quotient_lift l (ideal_pow l m (SUC n)) pl o FST)
                    (matrix_action
                       (dual_numbers_ring
                          (quotient_ring l (ideal_pow l m (SUC n))))
                       (\gg. ring_matrix_map ps (rho gg)))) /\
        alpha IN ring_carrier l /\ pl alpha = z0 /\
        ring_add l (ring_sub l (ring_pow l alpha 2) (ring_mul l a alpha))
                   (ring_of_num l q) = ring_0 l /\
        ~(pl(ring_of_num l q) = ring_mul k z0 z0) /\
        ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l) /\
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
                    {ring_sub l (ring_pow l alpha 2) (ring_1 l)}))`,

  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     (zip ["res"; "pid"; "loc"; "nf"; "max"; "hh"; "hth"; "onto"; "hx0";
           "sec"; "hrho"; "hsub"; "det1"; "triv"; "hsg"; "hgm"; "pp"; "pq";
           "pneq"; "pm"; "tame1"; "tame2"; "tr"; "dt"; "line"; "hal"; "pal";
           "aleq"; "ndet"; "cst"; "star"]
          (CONJUNCTS th0))) THEN
  SUBGOAL_THEN `ring_ideal l (ideal_pow (l:L ring) m (SUC n))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_pow (l:L ring) m (SUC n) SUBSET ring_kernel(l:L ring,k:K ring) pl`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `m = ring_kernel(l:L ring,k:K ring) pl`
      (SUBST1_TAC o SYM) THENL
     [ASM_SMT_TAC[residue_map; LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `1`; `SUC n`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
                 ARITH_RULE `1 <= SUC n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (ring_of_num l q:L)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_OF_NUM_COPRIME_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC [`m:L->bool`; `p:num`] THEN
    ASM_SIMP_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:L) IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "tr" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER];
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
    `p:num`; `q:num`; `n:num`;
    `ring_matrix_map ((x0:T->L) o (th:R->T)) ((rho:H->R^2^2) sg)`;
    `ring_matrix_map ((x0:T->L) o (th:R->T))
       ((rho:H->R^2^2) (group_inv G sg))`;
    `a:L`; mk_icomb(`FST:A#B->A`,hm); mk_icomb(`SND:A#B->B`,hm); lam]
   ML_MODULE_LENGTH_QUOTIENT_LE_LINE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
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
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
    MATCH_MP_TAC RESIDUE_MAP_QUADRATIC_ROOT_SIMPLE THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `pl:L->K`; `ring_of_num (l:L ring) q`; `z0:K`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    X_GEN_TAC `x:(R->bool)->(L->bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:H group`; `k:K ring`; `l:L ring`; `pl:L->K`; `rr:R ring`; `h:L->R`;
      `t:T ring`; `th:R->T`; `x0:T->L`; `rho:H->R^2^2`; `dsub:H->bool`;
      `isub:H->bool`; `sg:H`; `z0:K`; `ideal_pow (l:L ring) m (SUC n)`;
      `x:(R->bool)->(L->bool)`; `alpha:L`] COTANGENT_LINE_SHAPE_REP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `gm:H`) THEN
    ASM_REWRITE_TAC[FORALL_UNWIND_THM2]]);;

(* ------------------------------------------------------------------------- *)
(* The bound: the level bounds for all n, put together.                      *)
(* ------------------------------------------------------------------------- *)

let LENGTH_COTANGENT_LE_ADD_LINE_REP = prove
 (`!(G:H group) (k:K ring) (l:L ring) (pl:L->K) m (rr:R ring) (h:L->R)
   (t:T ring) (ht:L->T) (th:R->T) (x0:T->L) (rho:H->R^2^2) isub sg
   (gm:num->H) p q a dsub z0 alpha.
        residue_map (l,k) pl /\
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
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!c. c IN ring_carrier l ==> SND(ps(h c)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n))))
            ==> ml_line_frob_condition dsub isub sg z0
                  (dual_numbers_ring (quotient_ring l (ideal_pow l m (SUC n))),
                   (\x. ring_coset l (ideal_pow l m (SUC n)) x,
                        ring_0 (quotient_ring l (ideal_pow l m (SUC n)))),
                   ring_quotient_lift l (ideal_pow l m (SUC n)) pl o FST)
                  (matrix_action
                     (dual_numbers_ring (quotient_ring l (ideal_pow l m (SUC
                       n))))
                     (\gg. ring_matrix_map ps (rho gg)))) /\
        alpha IN ring_carrier l /\ pl alpha = z0 /\
        ring_add l (ring_sub l (ring_pow l alpha 2) (ring_mul l a alpha))
                   (ring_of_num l q) = ring_0 l /\
        ~(pl(ring_of_num l q) = ring_mul k z0 z0) /\
        ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l) /\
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
              (quotient_module (ring_module l) (ideal_generated l {ring_sub l
                (ring_pow l alpha 2) (ring_1 l)}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 ->
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     (zip ["res"; "pid"; "loc"; "nf"; "max"; "noe"; "hh"; "hht"; "hth";
           "onto"; "tri"; "hx0"; "sect"; "hrho"; "hsub"; "det1"; "triv";
           "hsg"; "hgm"; "pp"; "pq"; "pneq"; "pm"; "tame1"; "tame2"; "tr";
           "dt"; "line"; "hal"; "pal"; "aleq"; "ndet"; "cst"; "star"; "fin"]
          (CONJUNCTS th0))) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l ==> (x0:T->L)((th:R->T)((h:L->R) c)) = c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS THEN
  EXISTS_TAC `m:L->bool` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`G:H group`; `k:K ring`; `l:L ring`; `pl:L->K`; `m:L->bool`; `rr:R ring`;
    `h:L->R`; `t:T ring`; `th:R->T`; `x0:T->L`; `rho:H->R^2^2`;
    `isub:H->bool`; `sg:H`; `(gm:num->H) n`; `p:num`; `q:num`; `a:L`;
    `n:num`; `dsub:H->bool`; `z0:K`; `alpha:L`]
   LEVEL_QUOTIENT_LENGTH_LE_LINE_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "hgm" (ACCEPT_TAC o SPEC `n:num`);
      USE_THEN "tame1" (ACCEPT_TAC o SPEC `SUC n`);
      USE_THEN "tame2" (ACCEPT_TAC o SPEC `n:num`);
      USE_THEN "line" (ACCEPT_TAC o SPEC `n:num`);
      USE_THEN "star" (ACCEPT_TAC o SPEC `n:num`)];
    DISCH_THEN ACCEPT_TAC]);;

the_interface := rungbound_line_saved_interface;;
type_invention_error := rungbound_line_saved_tie;;
