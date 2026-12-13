(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Weil     *)
(* representation of a quadratic algebra over a nonarchimedean local         *)
(* field, part 4: the relations between the operators n(b), d(a), w, the     *)
(* representation r of SL2(k) on S(l) by the Bruhat normal form, its         *)
(* smoothness, the torus and the action of the pairs.                        *)
(*                                                                           *)
(* Setting (FLT/weildatum.ml): D = (k,l,h,nv,p0,psi,mu), k a local           *)
(* field with the absolute value nv and the uniformizer p0, l a quadratic    *)
(* k-algebra through h, N = algebra_norm (k,l) h, B = weil_polar D the polar *)
(* form of N, psi an additive character of level n, mu a Haar measure of l;  *)
(* weil_datum D n top and weil_selfdual D are assumed, f is in S(l)          *)
(* (weil_schwartz D f). The operators on functions on l:                     *)
(*     n(b) f (x) = psi(b N x) f(x)                  weil_n D b f            *)
(*     d(a) f (x) = eta(a) nv(a) f(a x)              weil_d D a f            *)
(*     w f (x) = gamma * integral of f(y) psi(B(x,y))    weil_w D f          *)
(*     r(g) f = n(a b) d(a) f for g = [a b; 0 d], and                        *)
(*            = n(a/c) d(-1/c) w n(d/c) f for g = [a b; c d], c not 0        *)
(*                                                   weil_rep D g f          *)
(*     L(t) f (x) = sqrt(nv(N t)) f(x t)             weil_torus D t f        *)
(*     rho(g,t) f = L(t) r(diag(N t,1)^-1 g) f       weil_pair D (g,t) f     *)
(*                                                                           *)
(* The statements:                                                           *)
(* WEIL_RELATIONS                                                            *)
(*     (O5) w w = d(-1); (O4) w d(a) = d(1/a) w; (O6) w n(b) w = d(-1/b)     *)
(*     n(-b) w n(-1/b); (O3) d(a) n(b) = n(a^2 b) d(a); (O2) d(a) d(c) =     *)
(*     d(a c); (O1) n(b) n(c) = n(b + c): equalities of functions on the     *)
(*     whole type, on f in S(l).                                             *)
(* WEIL_REP_MUL                                                              *)
(*     For g, g' in SL2(k): r(g) f is in S(l), r(g g') f = r(g) (r(g') f),   *)
(*     r(1) f = f, r(g) is linear, and r of [1 b; 0 1], [a 0; 0 1/a],        *)
(*     [0 1; -1 0] is n(b), d(a), w.                                         *)
(* WEIL_REP_SMOOTH                                                           *)
(*     There is m with: r(g) f = f for the g in SL2(k) with all entries of   *)
(*     g - 1 of absolute value at most nv p0 ^ m; f(x t) = f(x) for the      *)
(*     units t of O_l with t - 1 in ball m; rho(g,t) f = f for the g in      *)
(*     GL2(k) and the t in O_l that are 1 modulo p^m with det g = N t.       *)
(* WEIL_PAIR_MUL                                                             *)
(*     For g, g' in GL2(k) and units t, t' of l with det g = N t, det g' =   *)
(*     N t': rho(g,t) f is in S(l); rho(g g',t t') f = rho(g,t) (rho(g',t')  *)
(*     f); rho(g,1) = r(g); rho(diag(N t,1),t) = L(t); rho(z,h z) f =        *)
(*     eta(z) f for the scalar matrix z in k^x; rho(g,t) is linear.          *)
(* WEIL_PAIR_LINEAR                                                          *)
(*     rho(g,t) of a multiple, a sum and a finite sum of functions of S(l)   *)
(*     is the multiple, the sum, the finite sum of the images, and these     *)
(*     functions are in S(l).                                                *)
(*                                                                           *)
(* Further theorems (prefix WREP_).                                          *)
(* General lemmas (first section; they do not mention the Weil notions):     *)
(*     WREP_SL2_BRUHAT: the Bruhat normal form of SL2 over a field, [a b;    *)
(*     0 d] = n(a b) d(a) and [a b; c d] = n(a/c) d(-1/c) w0 n(d/c) for c    *)
(*     not 0, with n(u) = [1 u; 0 1], d(u) = [u 0; 0 1/u], w0 = [0 1; -1     *)
(*     0]; WREP_MAT2_MUL_UNIPOTENT, _DIAGONAL, _WEYL: the product of n(u),   *)
(*     d(u), w0 with a matrix; WREP_SL2_IWAHORI: [a b; c d] = l(c/a) d(a)    *)
(*     n(b/a) for a not 0, with l(u) = [1 0; u 1] (these are corollaries of  *)
(*     theorems of Library/matrix_groups.ml, which has the general forms     *)
(*     and l(u) = w0^-1 n(-u) w0); WREP_GL2_SL2: diag(det g,1)^-1 g is in    *)
(*     SL2.                                                                  *)
(*     WREP_BRUHAT_ACTION: operators opn b, opd a, opw on a set of vectors   *)
(*     with the relations (O1) to (O6), opn 0 = id and opd 1 = id give an    *)
(*     action of SL2(k) by the Bruhat normal form (the direction "relations  *)
(*     give a representation" of the presentation of SL2 over a field);      *)
(*     WREP_BRUHAT_TWIST:                                                    *)
(*     an operator that normalizes them as L(t) does conjugates the action   *)
(*     by diag(u,1) (T2). Also WREP_MAT2_MUL_DIAG1,                          *)
(*     WREP_SL2_MATRIX, _MUL, _UNIPOTENT, _DIAGONAL (matrices of size 2:     *)
(*     corollaries of theorems of Library/matrix_groups.ml, which also has   *)
(*     the scalar matrices and w0 in SL2), WREP_FIELD_INV_NEG, _INV_INV      *)
(*     (inverses in a field: from Library/ringtheory.ml),                    *)
(*     WREP_COMPLEX_IDEMPOTENT_NORM_1, WREP_LEVEL_EXISTS (numbers),          *)
(*     and the tactics: WREP_FIELD_TAC (FIELD_TAC for a field of any name,   *)
(*     with the assumptions of the goal), WREP_COND_REWRITE_TAC,             *)
(*     WREP_MAT2_MUL_TAC, WREP_SL2_TAC and others.                           *)
(* The datum: WREP_DATUM (what is used of weil_datum: field, absolute value, *)
(*     psi additive and trivial on the ball of level n, the carrier of mu),  *)
(*     WREP_ETA (eta from WEIL_GAMMA_ETA: multiplicative, eta(1/a) = eta(a), *)
(*     gamma^2 = eta(-1), gamma not 0), WREP_CLOSED (S(l) is stable under    *)
(*     n(b), d(a), w, L(t), products with psi(B(x,.)), multiples and sums),  *)
(*     WREP_SCHWARTZ_POLAR, WREP_INTEGRAL_CMUL, WREP_UNIT_NORM, WREP_POLAR_  *)
(*     RADD, _RSCALAR, WREP_SCHWARTZ_ZERO.                                   *)
(* The relations one by one: WREP_N_N, WREP_N_0, WREP_D_D, WREP_D_1,         *)
(*     WREP_D_N, WREP_W_D, WREP_W_W, WREP_W_N_W (with WREP_GAUSS_OPERATOR).  *)
(* The representation: WREP_REP (the action, for all g, g', f at once),      *)
(*     WREP_REP_LINEAR, WREP_N_LINEAR, WREP_D_LINEAR, WREP_W_LINEAR, WREP_   *)
(*     TORUS_LINEAR.                                                         *)
(* The torus: WREP_TORUS_TORUS, _1, _N, _D, _W (T1), WREP_TORUS_             *)
(*     REP and WREP_REP_TORUS (T2); the pairs: WREP_PAIR_MAT2, _SCHWARTZ,    *)
(*     _MUL, _1, _TORUS, _SCALAR, _LINEAR, with WREP_NORM_1, WREP_SCHWARTZ_0.*)
(* Smoothness: WREP_N_FIXED, WREP_D_FIXED, WREP_TRANSLATE_FIXED, WREP_W_     *)
(*     SUPPORT (w f vanishes off the dual of a ball under which f is         *)
(*     periodic), WREP_BALL_HOM, WREP_UNIT_BALL, WREP_NV_NEAR_1, WREP_       *)
(*     NEAR_1.                                                               *)
(*                                                                           *)
(* Route of the proofs.                                                      *)
(* a. (O1), (O2), (O3) are pointwise (N(a x) = a^2 N x, eta and nv are       *)
(*    multiplicative). (O4): the substitution y -> y / a in the integral     *)
(*    (WEIL_INTEGRAL_SUBST with the unit h(1/a) of l, B(x,y/a) = B(x/a,y)).  *)
(*    (O5): WEIL_FOURIER_INVERSION and gamma^2 = eta(-1). (O6): WEIL_GAUSS_  *)
(*    OPERATOR_RAW gives the left side as gamma^2 G(b) times the integral of *)
(*    f(z) psi(-N(x + z)/b); N(x + z) = N x + N z + B(x,z) turns it into     *)
(*    psi(-N x/b) times the integral of (n(-1/b) f)(z) psi(B(-x/b,z)), and   *)
(*    gamma^2 G(b) = gamma eta(-1/b) / nv b by WEIL_GAUSS_ETA. Constants in  *)
(*    front of integrals are moved by WREP_INTEGRAL_CMUL (functions of S(l)  *)
(*    are integrable; integrals depend on the values on l only).             *)
(* b. WREP_BRUHAT_ACTION: left multiplication by n(u), d(u), w0 on the two   *)
(*    normal forms, by cases with (O1) to (O6) (the tactic WREP_BRUHAT_STEP_ *)
(*    TAC applies one relation, WREP_PARAM_TAC compares the parameters of    *)
(*    two normal forms by the field tactic); then g = n d or n d w0 n as     *)
(*    matrices (WREP_SL2_BRUHAT). The instance for S(l) is WREP_REP.         *)
(* d. (T1) pointwise, and for w by the substitution y -> y t (WEIL_          *)
(*    INTEGRAL_SUBST, B(x t,y t) = N t B(x,y), eta(N t) = 1); (T2) is        *)
(*    WREP_BRUHAT_TWIST for L(t); then rho(g,t) rho(g',t') = L(t) r(g1)      *)
(*    L(t') r(g1') = L(t t') r(g2 g1') with g1 = diag(N t,1)^-1 g, g2 =      *)
(*    diag(N t',1)^-1 g1 diag(N t',1), and g2 g1' = diag(N(t t'),1)^-1 g g'. *)
(* e. From the linear clause of d, and induction on the finite set.          *)
(* c. See the comment before WEIL_REP_SMOOTH. For the pairs: det g = N t is  *)
(*    1 modulo p^m, so diag(N t,1)^-1 g is in SL2 and 1 modulo p^m           *)
(*    (WREP_NEAR_1), and L(t) fixes f.                                       *)
(*                                                                           *)
(* The main theorems of FLT/weillattice.ml, FLT/weilfourier.ml               *)
(* and FLT/weilconst.ml are used.                                            *)
(*                                                                           *)
(* Ingredients of the tree: ring_mat2, ring_matrix_mul, special_linear_      *)
(* group, general_linear_group, ring_matrix_scalar and their theorems for 2  *)
(* x 2 matrices (Library/matrix_groups.ml); FIELD_TAC, RING_RULE, RING_      *)
(* CARRIER_TAC (Library/ringtheory.ml); absolute values (ANT/dedekind_       *)
(* absolute.ml); MEASURE_INTEGRAL_EQ_ON (FLT/haarmeasure.ml),                *)
(* MEASURE_INTEGRAL_COMPLEX_LMUL (FLT/measureintegral.ml).                   *)
(*                                                                           *)
(* Loading: the four needs lines below. The file sets its numeral            *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilrep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilconst.ml";;
type_invention_error := weilrep_saved_tie;;

let weilrep_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A theorem !k l h nv p0 psi mu n top xs. p at the datum of the context     *)
(* (the variables k, l, h, nv, p0, psi, mu, n, top) and at given xs. The     *)
(* main theorems of the other files are always used in this way, by the      *)
(* position of their variables (not by the names of their bound variables).  *)
(* ------------------------------------------------------------------------- *)

let wrep_spec th tms =
  ISPECL tms
   (SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
           `psi:A->complex`; `mu:B measure_space`; `n:int`;
           `top:B topology`] th);;

(* ------------------------------------------------------------------------- *)
(* WREP_FACT_TAC th ttac: th is |- !k l h nv p0 psi mu n top xs. p1 /\ ...   *)
(* /\ pn ==> q; it is taken at the datum of the context, the xs are          *)
(* specialized to themselves, the pi are taken from the assumptions of the   *)
(* goal, and ttac is applied to |- q (q is not rewritten).                   *)
(* ------------------------------------------------------------------------- *)

let WREP_FACT_TAC (th:thm) (ttac:thm_tactic) : tactic =
  fun (asl,w as gl) ->
    let th1 = SPEC_ALL(wrep_spec th []) in
    let ant = lhand(concl th1) in
    let get c =
      try snd(find (fun (_,a) -> aconv (concl a) c) asl)
      with Failure _ ->
        failwith("WREP_FACT_TAC: no assumption " ^ string_of_term c) in
    ttac (MP th1 (end_itlist CONJ (map get (conjuncts ant)))) gl;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Rewriting with a conditional equation |- !xs. p ==> s = t at the first    *)
(* instance of s in the part (sel w) of the goal w; the instance of p is     *)
(* split into its conjuncts, which sidetac has to solve.                     *)
(* ------------------------------------------------------------------------- *)

let WREP_COND_REWRITE_TAC (sidetac:tactic) (sel:term->term) (th:thm)
     : tactic =
  fun (asl,w as gl) ->
    let tm = find_term (can (PART_MATCH (lhand o rand) th)) (sel w) in
    (MP_TAC(PART_MATCH (lhand o rand) th tm) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN sidetac; DISCH_THEN SUBST1_TAC]) gl;;

(* ------------------------------------------------------------------------- *)
(* Inverses in a field (ring_inv is 0 at 0): cases of theorems of            *)
(* Library/ringtheory.ml for any ring.                                       *)
(* ------------------------------------------------------------------------- *)

let WREP_FIELD_INV_NEG = prove
 (`!f x:A. field f /\ x IN ring_carrier f
           ==> ring_inv f (ring_neg f x) = ring_neg f (ring_inv f x)`,
  SIMP_TAC[RING_INV_NEG]);;

let WREP_FIELD_INV_INV = prove
 (`!f x:A. field f /\ x IN ring_carrier f
           ==> ring_inv f (ring_inv f x) = x`,
  MESON_TAC[RING_INV_INV_EQ; FIELD_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* A field tactic for goals about the elements of one field k:A ring. The    *)
(* quotients and the inverses of negatives, inverses and products in the     *)
(* goal are rewritten first; then the assumptions that speak of elements of  *)
(* k only, by the ring operations, are moved into the goal, the field is     *)
(* renamed to f, and FIELD_TAC of Library/ringtheory.ml is called; it has to *)
(* solve the goal.                                                           *)
(* ------------------------------------------------------------------------- *)

let WREP_FIELD_TAC : tactic =
  let aty = `:A` and rty = `:A ring` in
  let consts =
   ["ring_0"; "ring_1"; "ring_add"; "ring_mul"; "ring_neg"; "ring_sub";
    "ring_inv"; "ring_div"; "ring_carrier"; "field"; "IN"; "="; "~";
    "/\\"; "\\/"; "==>"; "T"; "F"] in
  let ok th =
    let t = concl th in
    forall (fun v -> let ty = type_of v in ty = aty || ty = rty) (frees t) &&
    forall (fun c -> mem (fst(dest_const c)) consts) (find_terms is_const t) in
  let side = FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC in
  REWRITE_TAC[ring_div] THEN
  REPEAT(FIRST
   [WREP_COND_REWRITE_TAC side I RING_INV_MUL;
    WREP_COND_REWRITE_TAC side I WREP_FIELD_INV_NEG;
    WREP_COND_REWRITE_TAC side I WREP_FIELD_INV_INV]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check ok)) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  W(fun (asl,w) ->
      match filter (fun v -> type_of v = rty) (frees w) with
        [r] -> SPEC_TAC(r,`f:A ring`)
      | _ -> failwith "WREP_FIELD_TAC: no field, or several") THEN
  GEN_TAC THEN FIELD_TAC THEN NO_TAC;;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices over a commutative ring: the products of the matrices      *)
(* n(u) = [1 u; 0 1], d(u) = [u 0; 0 1/u] and w0 = [0 1; -1 0] with any      *)
(* matrix, and n(u), d(u) as elements of SL2 (corollaries of theorems of     *)
(* Library/matrix_groups.ml, which also has w0 in SL2).                      *)
(* ------------------------------------------------------------------------- *)

let WREP_MAT2_MUL_UNIPOTENT = prove
 (`!(k:A ring) a b c d u.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\ u IN ring_carrier k
        ==> ring_matrix_mul k
              (ring_mat2 (ring_1 k) u (ring_0 k) (ring_1 k))
              (ring_mat2 a b c d) =
            ring_mat2 (ring_add k a (ring_mul k u c))
                      (ring_add k b (ring_mul k u d)) c d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 RING_MATRIX_MUL_MAT2_UNIPOTENT]);;

let WREP_MAT2_MUL_DIAGONAL = prove
 (`!(k:A ring) a b c d u.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\ u IN ring_carrier k
        ==> ring_matrix_mul k
              (ring_mat2 u (ring_0 k) (ring_0 k) (ring_inv k u))
              (ring_mat2 a b c d) =
            ring_mat2 (ring_mul k u a) (ring_mul k u b)
                      (ring_mul k (ring_inv k u) c)
                      (ring_mul k (ring_inv k u) d)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 RING_MATRIX_MUL_MAT2_DIAGONAL; RING_INV]);;

let WREP_MAT2_MUL_WEYL = prove
 (`!(k:A ring) a b c d.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k
        ==> ring_matrix_mul k
              (ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k))
                         (ring_0 k))
              (ring_mat2 a b c d) =
            ring_mat2 c d (ring_neg k a) (ring_neg k b)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 RING_MATRIX_MUL_MAT2_WEYL]);;

let WREP_SL2_MATRIX = prove
 (`!(k:A ring) (g:A^2^2).
        g IN group_carrier(special_linear_group k) ==> ring_matrix k g`,
  REWRITE_TAC[RING_MATRIX_SPECIAL_LINEAR_GROUP]);;

let WREP_SL2_MUL = prove
 (`!(k:A ring) (g:A^2^2) (g':A^2^2).
        g IN group_carrier(special_linear_group k) /\
        g' IN group_carrier(special_linear_group k)
        ==> ring_matrix_mul k g g' IN group_carrier(special_linear_group k)`,
  REWRITE_TAC[RING_MATRIX_MUL_SPECIAL_LINEAR_GROUP]);;

let WREP_SL2_UNIPOTENT = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> ring_mat2 (ring_1 k) u (ring_0 k) (ring_1 k) IN
            group_carrier(special_linear_group k)`,
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_INV_1]);;

let WREP_SL2_DIAGONAL = prove
 (`!(k:A ring) u.
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> ring_mat2 u (ring_0 k) (ring_0 k) (ring_inv k u) IN
            group_carrier(special_linear_group k)`,
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER; FIELD_UNIT; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for goals "x IN ring_carrier k", "~(x = y)" in a field, "m is in  *)
(* SL2" and "m is a matrix over k" for products of the matrices above.       *)
(* ------------------------------------------------------------------------- *)

let WREP_SL2_TAC : tactic =
  REPEAT(FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC WREP_SL2_MUL THEN CONJ_TAC;
    MATCH_MP_TAC WREP_SL2_UNIPOTENT THEN RING_CARRIER_TAC;
    MATCH_MP_TAC WREP_SL2_DIAGONAL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; RING_CARRIER_TAC; WREP_FIELD_TAC];
    MATCH_ACCEPT_TAC(CONJUNCT1(SPEC_ALL IN_SPECIAL_LINEAR_GROUP_MAT2_WEYL));
    MATCH_ACCEPT_TAC(CONJUNCT2(SPEC_ALL IN_SPECIAL_LINEAR_GROUP_MAT2_WEYL))]);;

let WREP_MATRIX_TAC : tactic =
  FIRST
   [MATCH_ACCEPT_TAC RING_MATRIX_MUL;
    MATCH_MP_TAC WREP_SL2_MATRIX THEN WREP_SL2_TAC THEN NO_TAC;
    REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC];;

let WREP_MAT2_MUL_TAC : tactic =
  let side = RING_CARRIER_TAC in
  REPEAT(FIRST
   [WREP_COND_REWRITE_TAC side I WREP_MAT2_MUL_UNIPOTENT;
    WREP_COND_REWRITE_TAC side I WREP_MAT2_MUL_DIAGONAL;
    WREP_COND_REWRITE_TAC side I WREP_MAT2_MUL_WEYL;
    WREP_COND_REWRITE_TAC side I RING_MATRIX_MUL_MAT2]);;

let WREP_MAT2_ASSOC_TAC (sel:term->term) : tactic =
  REPEAT(fun (asl,w as gl) ->
    let tm = find_term (can (PART_MATCH (rand o rand) RING_MATRIX_MUL_ASSOC))
                       (sel w) in
    (MP_TAC(PART_MATCH (rand o rand) RING_MATRIX_MUL_ASSOC tm) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN WREP_MATRIX_TAC;
       DISCH_THEN(SUBST1_TAC o SYM)]) gl);;

(* ------------------------------------------------------------------------- *)
(* The Bruhat normal form of SL2 over a field: [a b; 0 d] = n(a b) d(a) and, *)
(* for c not 0, [a b; c d] = n(a/c) d(-1/c) w0 n(d/c) (from                  *)
(* SPECIAL_LINEAR_GROUP_MAT2_BRUHAT of Library/matrix_groups.ml).            *)
(* ------------------------------------------------------------------------- *)

let WREP_SL2_BRUHAT = prove
 (`!(k:A ring) a b c d.
        field k /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k)
        ==> (c = ring_0 k
             ==> ring_mat2 a b c d =
                 ring_matrix_mul k
                   (ring_mat2 (ring_1 k) (ring_mul k a b)
                              (ring_0 k) (ring_1 k))
                   (ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a))) /\
            (~(c = ring_0 k)
             ==> ring_mat2 a b c d =
                 ring_matrix_mul k
                   (ring_mat2 (ring_1 k) (ring_div k a c)
                              (ring_0 k) (ring_1 k))
                   (ring_matrix_mul k
                     (ring_mat2 (ring_neg k (ring_inv k c)) (ring_0 k)
                        (ring_0 k)
                        (ring_inv k (ring_neg k (ring_inv k c))))
                     (ring_matrix_mul k
                       (ring_mat2 (ring_0 k) (ring_1 k)
                                  (ring_neg k (ring_1 k)) (ring_0 k))
                       (ring_mat2 (ring_1 k) (ring_div k d c)
                                  (ring_0 k) (ring_1 k)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SPECIAL_LINEAR_GROUP_MAT2_BRUHAT) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_NEG; RING_INV; RING_MUL_LNEG; RING_MUL_RNEG;
               RING_NEG_NEG; RING_MUL; RING_1; FIELD_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The Iwahori factorization of a matrix of SL2 over a field with upper left *)
(* entry a not 0: [a b; c d] = l(c/a) d(a) n(b/a) with l(u) = [1 0; u 1]     *)
(* (from SPECIAL_LINEAR_GROUP_MAT2_LDU of Library/matrix_groups.ml, which    *)
(* also has l(u) = w0^-1 n(-u) w0).                                          *)
(* ------------------------------------------------------------------------- *)

let WREP_SL2_IWAHORI = prove
 (`!(k:A ring) a b c d.
        field k /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        ~(a = ring_0 k)
        ==> ring_mat2 a b c d =
            ring_matrix_mul k
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_div k c a) (ring_1 k))
              (ring_matrix_mul k
                 (ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a))
                 (ring_mat2 (ring_1 k) (ring_div k b a)
                            (ring_0 k) (ring_1 k)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SPECIAL_LINEAR_GROUP_MAT2_LDU THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  ASM_SIMP_TAC[FIELD_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* The product of the matrix diag(u,1) with a matrix of size 2 (a case of    *)
(* RING_MATRIX_MUL_MAT2_DIAGONAL of Library/matrix_groups.ml).               *)
(* ------------------------------------------------------------------------- *)

let WREP_MAT2_MUL_DIAG1 = prove
 (`!(k:A ring) a b c d u.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\ u IN ring_carrier k
        ==> ring_matrix_mul k
              (ring_mat2 u (ring_0 k) (ring_0 k) (ring_1 k))
              (ring_mat2 a b c d) =
            ring_mat2 (ring_mul k u a) (ring_mul k u b) c d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 RING_MATRIX_MUL_MAT2_DIAGONAL; RING_1;
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* g in GL2 over a field: diag(det g,1)^-1 g is in SL2.                      *)
(* ------------------------------------------------------------------------- *)

let WREP_GL2_SL2 = prove
 (`!(k:A ring) a b c d u.
        field k /\
        ring_mat2 a b c d IN group_carrier(general_linear_group k) /\
        ring_sub k (ring_mul k a d) (ring_mul k b c) = u
        ==> u IN ring_carrier k /\ ~(u = ring_0 k) /\
            a IN ring_carrier k /\ b IN ring_carrier k /\
            c IN ring_carrier k /\ d IN ring_carrier k /\
            ring_mat2 (ring_mul k (ring_inv k u) a)
                      (ring_mul k (ring_inv k u) b) c d IN
            group_carrier(special_linear_group k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN WREP_FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two facts on complex and integer numbers: a complex idempotent of         *)
(* absolute value 1 is 1; finitely many integers and natural numbers are     *)
(* below a natural number.                                                   *)
(* ------------------------------------------------------------------------- *)

let WREP_COMPLEX_IDEMPOTENT_NORM_1 = prove
 (`!z:complex. z * z = z /\ norm z = &1 ==> z = Cx(&1)`,
  GEN_TAC THEN ASM_CASES_TAC `z = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_OF_NUM_EQ; ARITH];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC COMPLEX_FIELD]);;

let WREP_LEVEL_EXISTS = prove
 (`!(a:int) (b:int) (c:int) p q.
        ?m:num. p <= m /\ q <= m /\ a <= &m /\ b <= &m /\ c <= &m`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `p + q + num_of_int(abs a) + num_of_int(abs b) +
              num_of_int(abs c)` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  MP_TAC(SPEC `p:num` INT_POS) THEN MP_TAC(SPEC `q:num` INT_POS) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Operators with the relations of the Bruhat presentation of SL2 over a     *)
(* field k. Let sp be a set of vectors that is stable under operators opn b  *)
(* (b in k), opd a (a in k, a not 0) and opw which satisfy on sp             *)
(*   opn 0 = id, opd 1 = id,                                                 *)
(*   (O1) opn b o opn c = opn (b + c)    (O2) opd a o opd c = opd (a c)      *)
(*   (O3) opd a o opn b = opn (a^2 b) o opd a                                *)
(*   (O4) opw o opd a = opd (1/a) o opw  (O5) opw o opw = opd (-1)           *)
(*   (O6) opw o opn b o opw = opd (-1/b) o opn (-b) o opw o opn (-1/b)       *)
(*        (b not 0),                                                         *)
(* and let opr g be defined by the Bruhat normal form of g = [a b; c d]:     *)
(* opn (a b) o opd a if c = 0, and opn (a/c) o opd (-1/c) o opw o opn (d/c)  *)
(* otherwise. Then opr is an action of SL2(k) on sp by these operators,      *)
(* with opr of [1 b; 0 1], [a 0; 0 1/a], [0 1; -1 0] equal to opn b, opd a,  *)
(* opw. (This is the direction "relations give a representation" of the      *)
(* presentation of SL2(k) by these generators and relations.)                *)
(* The tactics below are for this proof and the next one: the hypotheses     *)
(* are labelled assumptions.                                                 *)
(* ------------------------------------------------------------------------- *)

let WREP_UASM_REWRITE_TAC ths : tactic = fun (asl,w as gl) ->
  REWRITE_TAC(map snd (filter (fun (s,_) -> s = "") asl) @ ths) gl;;

let WREP_UASM_SIMP_TAC ths : tactic = fun (asl,w as gl) ->
  SIMP_TAC(map snd (filter (fun (s,_) -> s = "") asl) @ ths) gl;;

let WREP_BRUHAT_SIDE_TAC : tactic =
  let closed_tac =
    REPEAT(FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cw" MATCH_MP_TAC;
      USE_THEN "cl" MATCH_MP_TAC;
      USE_THEN "cn" MATCH_MP_TAC THEN CONJ_TAC THENL
       [RING_CARRIER_TAC; ALL_TAC];
      USE_THEN "cd" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; WREP_FIELD_TAC; ALL_TAC];
      USE_THEN "cr" MATCH_MP_TAC THEN CONJ_TAC THENL
       [WREP_SL2_TAC THEN NO_TAC; ALL_TAC]]) in
  fun (asl,w as gl) ->
    if is_neg w then WREP_FIELD_TAC gl
    else if can (term_match [] `(x:A) IN ring_carrier r`) w
    then RING_CARRIER_TAC gl
    else if can (term_match []
                  `(m:A^2^2) IN group_carrier(special_linear_group r)`) w
    then (WREP_SL2_TAC THEN NO_TAC) gl
    else (closed_tac THEN NO_TAC) gl;;

let WREP_BRUHAT_STEP_TAC (sel:term->term) (lab:string) : tactic =
  USE_THEN lab (WREP_COND_REWRITE_TAC WREP_BRUHAT_SIDE_TAC sel);;

let rec WREP_PARAM_TAC : tactic = fun (asl,w as gl) ->
  let l,r = dest_eq w in
  if aconv l r then REFL_TAC gl
  else if type_of l = `:A` then WREP_FIELD_TAC gl
  else (MK_COMB_TAC THEN WREP_PARAM_TAC) gl;;

let WREP_BRUHAT_ACTION = prove
 (`!(k:A ring) (sp:V->bool) (opn:A->V->V) (opd:A->V->V) (opw:V->V)
    (opr:A^2^2->V->V).
        field k /\
        (!b v. b IN ring_carrier k /\ sp v ==> sp (opn b v)) /\
        (!a v. a IN ring_carrier k /\ ~(a = ring_0 k) /\ sp v
               ==> sp (opd a v)) /\
        (!v. sp v ==> sp (opw v)) /\
        (!v. sp v ==> opn (ring_0 k) v = v) /\
        (!v. sp v ==> opd (ring_1 k) v = v) /\
        (!b c v. b IN ring_carrier k /\ c IN ring_carrier k /\ sp v
                 ==> opn b (opn c v) = opn (ring_add k b c) v) /\
        (!a c v. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                 c IN ring_carrier k /\ ~(c = ring_0 k) /\ sp v
                 ==> opd a (opd c v) = opd (ring_mul k a c) v) /\
        (!a b v. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                 b IN ring_carrier k /\ sp v
                 ==> opd a (opn b v) =
                     opn (ring_mul k (ring_mul k a a) b) (opd a v)) /\
        (!a v. a IN ring_carrier k /\ ~(a = ring_0 k) /\ sp v
               ==> opw (opd a v) = opd (ring_inv k a) (opw v)) /\
        (!v. sp v ==> opw (opw v) = opd (ring_neg k (ring_1 k)) v) /\
        (!b v. b IN ring_carrier k /\ ~(b = ring_0 k) /\ sp v
               ==> opw (opn b (opw v)) =
                   opd (ring_neg k (ring_inv k b))
                      (opn (ring_neg k b)
                          (opw (opn (ring_neg k (ring_inv k b)) v)))) /\
        (!g v. opr g v =
               if g$2$1 = ring_0 k
               then opn (ring_mul k (g$1$1) (g$1$2)) (opd (g$1$1) v)
               else opn (ring_div k (g$1$1) (g$2$1))
                       (opd (ring_neg k (ring_inv k (g$2$1)))
                           (opw (opn (ring_div k (g$2$2) (g$2$1)) v))))
        ==> (!g v. g IN group_carrier(special_linear_group k) /\ sp v
                   ==> sp (opr g v)) /\
            (!g g' v. g IN group_carrier(special_linear_group k) /\
                      g' IN group_carrier(special_linear_group k) /\ sp v
                      ==> opr (ring_matrix_mul k g g') v = opr g (opr g' v)) /\
            (!v. sp v ==> opr (ring_matrix_1 k) v = v) /\
            (!b v. b IN ring_carrier k /\ sp v
                   ==> opr (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) v =
                       opn b v) /\
            (!a v. a IN ring_carrier k /\ ~(a = ring_0 k) /\ sp v
                   ==> opr (ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a))
                          v =
                       opd a v) /\
            (!v. sp v
                 ==> opr (ring_mat2 (ring_0 k) (ring_1 k)
                                   (ring_neg k (ring_1 k)) (ring_0 k)) v =
                     opw v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  INTRO_TAC "cn cd cw n0 d1 o1 o2 o3 o4 o5 o6 rdef" THEN
  (* (O3) read from right to left *)
  SUBGOAL_THEN
   `!a b (v:V). a IN ring_carrier k /\ ~(a = ring_0 k) /\
                b IN ring_carrier k /\ sp v
                ==> (opn:A->V->V) b ((opd:A->V->V) a v) =
                    opd a (opn (ring_div k b (ring_mul k a a)) v)`
   (LABEL_TAC "o3r") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "o3" (MP_TAC o SPECL
      [`a:A`; `ring_div k b (ring_mul k a a):A`; `v:V`]) THEN
    ANTS_TAC THENL
     [WREP_UASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN WREP_FIELD_TAC;
    ALL_TAC] THEN
  (* opr maps sp to sp *)
  SUBGOAL_THEN
   `!(g:A^2^2) (v:V).
        g IN group_carrier(special_linear_group k) /\ sp v
        ==> sp ((opr:A^2^2->V->V) g v)`
   (LABEL_TAC "cr") THENL
   [REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `v:V`] THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
    COND_CASES_TAC THEN WREP_BRUHAT_SIDE_TAC;
    ALL_TAC] THEN
  (* (S1) for n(u) *)
  SUBGOAL_THEN
   `!u (g:A^2^2) (v:V).
        u IN ring_carrier k /\
        g IN group_carrier(special_linear_group k) /\ sp v
        ==> (opr:A^2^2->V->V)
              (ring_matrix_mul k
                 (ring_mat2 (ring_1 k) u (ring_0 k) (ring_1 k)) g) v =
            (opn:A->V->V) u (opr g v)`
   (LABEL_TAC "s1n") THENL
   [GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `v:V`] THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    WREP_UASM_SIMP_TAC[WREP_MAT2_MUL_UNIPOTENT] THEN
    USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    WREP_BRUHAT_STEP_TAC rand "o1" THEN WREP_PARAM_TAC;
    ALL_TAC] THEN
  (* (S1) for d(u) *)
  SUBGOAL_THEN
   `!u (g:A^2^2) (v:V).
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        g IN group_carrier(special_linear_group k) /\ sp v
        ==> (opr:A^2^2->V->V)
              (ring_matrix_mul k
                 (ring_mat2 u (ring_0 k) (ring_0 k) (ring_inv k u)) g) v =
            (opd:A->V->V) u (opr g v)`
   (LABEL_TAC "s1d") THENL
   [GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `v:V`] THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    WREP_UASM_SIMP_TAC[WREP_MAT2_MUL_DIAGONAL] THEN
    USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
    SUBGOAL_THEN
     `ring_mul k (ring_inv k u) c = ring_0 k <=> c:A = ring_0 k`
    SUBST1_TAC THENL [WREP_FIELD_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    WREP_BRUHAT_STEP_TAC rand "o3" THEN
    WREP_BRUHAT_STEP_TAC rand "o2" THEN WREP_PARAM_TAC;
    ALL_TAC] THEN
  (* (S1) for w0 *)
  SUBGOAL_THEN
   `!(g:A^2^2) (v:V).
        g IN group_carrier(special_linear_group k) /\ sp v
        ==> (opr:A^2^2->V->V)
              (ring_matrix_mul k
                 (ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k))
                            (ring_0 k)) g) v =
            (opw:V->V) (opr g v)`
   (LABEL_TAC "s1w") THENL
   [REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `v:V`] THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    WREP_UASM_SIMP_TAC[WREP_MAT2_MUL_WEYL] THEN
    USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
    WREP_UASM_SIMP_TAC[RING_NEG_EQ_0] THEN
    ASM_CASES_TAC `c:A = ring_0 k` THEN WREP_UASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
       [WREP_FIELD_TAC; WREP_UASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN `ring_div k (ring_0 k) (ring_neg k a):A = ring_0 k`
      SUBST1_TAC THENL [WREP_FIELD_TAC; ALL_TAC] THEN
      WREP_BRUHAT_STEP_TAC lhand "n0" THEN
      WREP_BRUHAT_STEP_TAC rand "o3r" THEN
      WREP_BRUHAT_STEP_TAC rand "o4" THEN WREP_PARAM_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `a:A = ring_0 k` THEN WREP_UASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `ring_div k (ring_0 k) c:A = ring_0 k`
      SUBST1_TAC THENL [WREP_FIELD_TAC; ALL_TAC] THEN
      WREP_BRUHAT_STEP_TAC rand "n0" THEN
      WREP_BRUHAT_STEP_TAC rand "o4" THEN
      WREP_BRUHAT_STEP_TAC rand "o5" THEN
      WREP_BRUHAT_STEP_TAC rand "o2" THEN
      WREP_BRUHAT_STEP_TAC rand "o3" THEN WREP_PARAM_TAC;
      ALL_TAC] THEN
    WREP_BRUHAT_STEP_TAC rand "o3r" THEN
    WREP_BRUHAT_STEP_TAC rand "o4" THEN
    WREP_BRUHAT_STEP_TAC rand "o6" THEN
    WREP_BRUHAT_STEP_TAC rand "o2" THEN
    WREP_BRUHAT_STEP_TAC rand "o1" THEN
    WREP_BRUHAT_STEP_TAC rand "o3" THEN WREP_PARAM_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cr" ACCEPT_TAC;
    (* (S2) *)
    GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `g':A^2^2`; `v:V`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:A`]
      WREP_SL2_BRUHAT) THEN
    WREP_UASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
    USE_THEN "rdef" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_CASES_TAC `c:A = ring_0 k` THEN WREP_UASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o LAND_CONV) [th])
    THENL
     [SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
       [WREP_FIELD_TAC; ALL_TAC] THEN
      WREP_MAT2_ASSOC_TAC lhand THEN
      WREP_BRUHAT_STEP_TAC lhand "s1n" THEN
      WREP_BRUHAT_STEP_TAC lhand "s1d" THEN REFL_TAC;
      WREP_MAT2_ASSOC_TAC lhand THEN
      WREP_BRUHAT_STEP_TAC lhand "s1n" THEN
      WREP_BRUHAT_STEP_TAC lhand "s1d" THEN
      WREP_BRUHAT_STEP_TAC lhand "s1w" THEN
      WREP_BRUHAT_STEP_TAC lhand "s1n" THEN REFL_TAC];
    (* the identity and the generators *)
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    USE_THEN "rdef" (fun th ->
      REWRITE_TAC[th; RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT]) THEN
    SIMP_TAC[RING_MUL_RZERO; RING_1] THEN
    WREP_BRUHAT_STEP_TAC lhand "d1" THEN
    WREP_BRUHAT_STEP_TAC lhand "n0" THEN REFL_TAC;
    MAP_EVERY X_GEN_TAC [`b:A`; `v:V`] THEN STRIP_TAC THEN
    USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
    WREP_UASM_SIMP_TAC[RING_MUL_LID] THEN
    WREP_BRUHAT_STEP_TAC lhand "d1" THEN REFL_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `v:V`] THEN STRIP_TAC THEN
    USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
    WREP_UASM_SIMP_TAC[RING_MUL_RZERO] THEN
    WREP_BRUHAT_STEP_TAC lhand "n0" THEN REFL_TAC;
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
    SUBGOAL_THEN `~(ring_neg k (ring_1 k):A = ring_0 k)`
     (fun th -> REWRITE_TAC[th]) THENL [WREP_FIELD_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div k (ring_0 k) (ring_neg k (ring_1 k)):A = ring_0 k /\
      ring_neg k (ring_inv k (ring_neg k (ring_1 k))):A = ring_1 k`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN WREP_FIELD_TAC; ALL_TAC] THEN
    WREP_BRUHAT_STEP_TAC lhand "n0" THEN
    WREP_BRUHAT_STEP_TAC lhand "d1" THEN
    WREP_BRUHAT_STEP_TAC lhand "n0" THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same setting, with one more operator opl that satisfies               *)
(*   opl o opn b = opn (b u) o opl,  opl o opd a = opd a o opl,              *)
(*   opl o opw = opd u o opw o opl                                           *)
(* for an element u of k, not 0: then opl o opr g = opr g' o opl for the     *)
(* conjugate g' = diag(u,1) g diag(u,1)^-1 = [a, u b; c/u, d].               *)
(* ------------------------------------------------------------------------- *)

let WREP_BRUHAT_TWIST = prove
 (`!(k:A ring) (sp:V->bool) (opn:A->V->V) (opd:A->V->V) (opw:V->V)
    (opr:A^2^2->V->V) (opl:V->V) u.
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
        (!b v. b IN ring_carrier k /\ sp v ==> sp (opn b v)) /\
        (!a v. a IN ring_carrier k /\ ~(a = ring_0 k) /\ sp v
               ==> sp (opd a v)) /\
        (!v. sp v ==> sp (opw v)) /\
        (!v. sp v ==> sp (opl v)) /\
        (!a c v. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                 c IN ring_carrier k /\ ~(c = ring_0 k) /\ sp v
                 ==> opd a (opd c v) = opd (ring_mul k a c) v) /\
        (!b v. b IN ring_carrier k /\ sp v
               ==> opl (opn b v) = opn (ring_mul k b u) (opl v)) /\
        (!a v. a IN ring_carrier k /\ ~(a = ring_0 k) /\ sp v
               ==> opl (opd a v) = opd a (opl v)) /\
        (!v. sp v ==> opl (opw v) = opd u (opw (opl v))) /\
        (!g v. opr g v =
               if g$2$1 = ring_0 k
               then opn (ring_mul k (g$1$1) (g$1$2)) (opd (g$1$1) v)
               else opn (ring_div k (g$1$1) (g$2$1))
                       (opd (ring_neg k (ring_inv k (g$2$1)))
                           (opw (opn (ring_div k (g$2$2) (g$2$1)) v))))
        ==> !g v. g IN group_carrier(special_linear_group k) /\ sp v
                  ==> opl (opr g v) =
                      opr (ring_mat2 (g$1$1) (ring_mul k u (g$1$2))
                                    (ring_div k (g$2$1) u) (g$2$2))
                         (opl v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  INTRO_TAC "cn cd cw cl o2 ln ld lw rdef" THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `v:V`] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
  USE_THEN "rdef" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
  SUBGOAL_THEN `ring_div k c u = ring_0 k <=> c:A = ring_0 k`
  SUBST1_TAC THENL [WREP_FIELD_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [WREP_BRUHAT_STEP_TAC lhand "ln" THEN
    WREP_BRUHAT_STEP_TAC lhand "ld" THEN WREP_PARAM_TAC;
    WREP_BRUHAT_STEP_TAC lhand "ln" THEN
    WREP_BRUHAT_STEP_TAC lhand "ld" THEN
    WREP_BRUHAT_STEP_TAC lhand "lw" THEN
    WREP_BRUHAT_STEP_TAC lhand "ln" THEN
    WREP_BRUHAT_STEP_TAC lhand "o2" THEN WREP_PARAM_TAC]);;

(* ========================================================================= *)
(* The datum: the facts that are used below.                                 *)
(* ========================================================================= *)

let WREP_DATUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> field k /\ absolute_value k nv /\
            nonarchimedean_absolute_value k nv /\
            p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
            ring_homomorphism (k,l) h /\
            measure_carrier mu = ring_carrier l /\
            psi(ring_0 k) = Cx(&1) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> psi(ring_add k x y) = psi x * psi y) /\
            (!x. x IN ring_carrier k /\ nv x <= nv p0 zpow (--n)
                 ==> psi x = Cx(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SIMP_TAC[left_invariant_measure; RING_ADDITIVE_GROUP];
    MATCH_MP_TAC WREP_COMPLEX_IDEMPOTENT_NORM_1 THEN
    ASM_SMT_TAC[RING_0; RING_ADD_LZERO];
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_INV_ZPOW] THEN ASM_REWRITE_TAC[]]);;

let WREP_SCHWARTZ_ZERO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu f x.
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ ~(x IN ring_carrier l)
        ==> f x = Cx(&0)`,
  SIMP_TAC[weil_schwartz]);;

(* ------------------------------------------------------------------------- *)
(* The polar form in the second argument; f in S(l) and x in l: the          *)
(* function y |-> f y psi(B(x,y)) is in S(l); the integral of a multiple     *)
(* of a function of S(l); the norm of a unit.                                *)
(* ------------------------------------------------------------------------- *)

let WREP_POLAR_RADD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top x y z.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        x IN ring_carrier l /\ y IN ring_carrier l /\ z IN ring_carrier l
        ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_add l y z) =
            ring_add k (weil_polar (k,l,h,nv,p0,psi,mu) x y)
                       (weil_polar (k,l,h,nv,p0,psi,mu) x z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(wrep_spec WEIL_POLAR_BILINEAR []) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SMT_TAC[RING_ADD]);;

let WREP_POLAR_RSCALAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top a x y.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        a IN ring_carrier k /\ x IN ring_carrier l /\ y IN ring_carrier l
        ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_mul l (h a) y) =
            ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WEIL_POLAR_BILINEAR []) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER]);;

let WREP_SCHWARTZ_POLAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ x IN ring_carrier l
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\y. f y * psi(weil_polar (k,l,h,nv,p0,psi,mu) x y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WEIL_BALL_LATTICE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (LABEL_TAC "nest") (CONJUNCTS_THEN2 (LABEL_TAC "exh") (K ALL_TAC)))) THEN
  MP_TAC(wrep_spec WEIL_DUAL_BALL []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (LABEL_TAC "dual")) THEN
  USE_THEN "exh" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `i':int`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_schwartz]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN STRIP_TAC THEN
  REWRITE_TAC[weil_schwartz] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`i:int`; `max (j:int) (--i' - n)`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                        psi:A->complex,mu:B measure_space) j /\
    z IN weil_ball (k,l,h,nv,p0,psi,mu) (--i' - n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `(z:B) IN s ==> s SUBSET t ==> z IN t`)) THEN
    USE_THEN "nest" MATCH_MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                          psi:A->complex,mu:B measure_space) j` THEN
    SIMP_TAC[weil_ball; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:A->complex)
      (weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space) x z) = Cx(&1)`
  ASSUME_TAC THENL
   [USE_THEN "dual" (MP_TAC o CONJUNCT1 o SPEC `i':int`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
    ASM_REWRITE_TAC[weil_dual; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                psi:A->complex,mu:B measure_space) x y IN ring_carrier k /\
    weil_polar (k,l,h,nv,p0,psi,mu) x z IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[WEIL_POLAR_BILINEAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[WREP_POLAR_RADD; COMPLEX_MUL_RID]);;

let WREP_INTEGRAL_CMUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f' c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        (!y. y IN ring_carrier l ==> f' y = c * f y)
        ==> measure_integral mu f' = c * measure_integral mu f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  TRANS_TAC EQ_TRANS
   `measure_integral mu (\y:B. c * (f:B->complex) y)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`mu:B measure_space`; `f':B->complex`;
                   `\y:B. c * (f:B->complex) y`] MEASURE_INTEGRAL_EQ_ON) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`mu:B measure_space`; `f:B->complex`; `c:complex`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(wrep_spec WEIL_INTEGRAL_SUBST [`f:B->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[]]);;

let WREP_UNIT_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ ring_unit l t
        ==> t IN ring_carrier l /\
            algebra_norm (k,l) h t IN ring_carrier k /\
            ~(algebra_norm (k,l) h t = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  WREP_FACT_TAC WEIL_NORM_TRACE (fun th ->
    MP_TAC(SPEC `t:B` (el 0 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `t:B` (el 4 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S(l) is stable under the operators.                                       *)
(* ------------------------------------------------------------------------- *)

let WREP_CLOSED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!b f. b IN ring_carrier k /\ weil_schwartz (k,l,h,nv,p0,psi,mu) f
                   ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                         (weil_n (k,l,h,nv,p0,psi,mu) b f)) /\
            (!a f. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                   weil_schwartz (k,l,h,nv,p0,psi,mu) f
                   ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                         (weil_d (k,l,h,nv,p0,psi,mu) a f)) /\
            (!f. weil_schwartz (k,l,h,nv,p0,psi,mu) f
                 ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                       (weil_w (k,l,h,nv,p0,psi,mu) f)) /\
            (!t f. ring_unit l t /\ weil_schwartz (k,l,h,nv,p0,psi,mu) f
                   ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                         (weil_torus (k,l,h,nv,p0,psi,mu) t f)) /\
            (!f x. weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
                   x IN ring_carrier l
                   ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                        (\y. f y *
                             psi(weil_polar (k,l,h,nv,p0,psi,mu) x y))) /\
            (!f c. weil_schwartz (k,l,h,nv,p0,psi,mu) f
                   ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (\x. c * f x)) /\
            (!f f'. weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
                    weil_schwartz (k,l,h,nv,p0,psi,mu) f'
                    ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                          (\x. f x + f' x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f f'. weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                          psi:A->complex,mu:B measure_space) f /\
           weil_schwartz (k,l,h,nv,p0,psi,mu) f'
           ==> (!b. b IN ring_carrier k
                    ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                          (weil_n (k,l,h,nv,p0,psi,mu) b f)) /\
               (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
                    ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                          (weil_d (k,l,h,nv,p0,psi,mu) a f)) /\
               weil_schwartz (k,l,h,nv,p0,psi,mu)
                 (weil_w (k,l,h,nv,p0,psi,mu) f) /\
               (!t. ring_unit l t
                    ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                          (weil_torus (k,l,h,nv,p0,psi,mu) t f)) /\
               (!c. weil_schwartz (k,l,h,nv,p0,psi,mu)
                      (\x. c * f x + f' x))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(wrep_spec WEIL_SCHWARTZ_OPERATORS
     [`f:B->complex`; `f':B->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_SCHWARTZ_POLAR THEN
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->complex`; `f:B->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c - Cx(&1)` o last o CONJUNCTS) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->complex`; `f':B->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&1)` o last o CONJUNCTS) THEN
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The character eta and the constant gamma (from WEIL_GAMMA_ETA).           *)
(* ------------------------------------------------------------------------- *)

let WREP_ETA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu)
        ==> weil_eta (k,l,h,nv,p0,psi,mu) (ring_1 k) = Cx(&1) /\
            (!a. weil_eta (k,l,h,nv,p0,psi,mu) a *
                 weil_eta (k,l,h,nv,p0,psi,mu) a = Cx(&1)) /\
            (!a b. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                   b IN ring_carrier k /\ ~(b = ring_0 k)
                   ==> weil_eta (k,l,h,nv,p0,psi,mu) (ring_mul k a b) =
                       weil_eta (k,l,h,nv,p0,psi,mu) a *
                       weil_eta (k,l,h,nv,p0,psi,mu) b) /\
            (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
                 ==> weil_eta (k,l,h,nv,p0,psi,mu) (ring_inv k a) =
                     weil_eta (k,l,h,nv,p0,psi,mu) a) /\
            (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
                 ==> weil_eta (k,l,h,nv,p0,psi,mu) (ring_neg k a) =
                     weil_eta (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_1 k)) *
                     weil_eta (k,l,h,nv,p0,psi,mu) a) /\
            weil_gamma (k,l,h,nv,p0,psi,mu) pow 2 =
            weil_eta (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_1 k)) /\
            ~(weil_gamma (k,l,h,nv,p0,psi,mu) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WEIL_GAMMA_ETA []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (CONJUNCTS_THEN2
   (LABEL_TAC "g2") (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
    (LABEL_TAC "nm") (CONJUNCTS_THEN2 (LABEL_TAC "pm") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `weil_eta (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) (ring_1 k) = Cx(&1)`
   (LABEL_TAC "e1") THENL
   [USE_THEN "nm" (MP_TAC o SPEC `ring_1 l:B`) THEN
    REWRITE_TAC[RING_UNIT_1] THEN
    MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A` o el 3 o CONJUNCTS) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    SIMP_TAC[RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. weil_eta (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
                  mu:B measure_space) a *
        weil_eta (k,l,h,nv,p0,psi,mu) a = Cx(&1)`
   (LABEL_TAC "sq") THENL
   [GEN_TAC THEN USE_THEN "pm" (DISJ_CASES_TAC o SPEC `a:A`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "e1" ACCEPT_TAC;
    USE_THEN "sq" ACCEPT_TAC;
    USE_THEN "mul" ACCEPT_TAC;
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`a:A`; `ring_inv k a:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k a (ring_inv k a):A = ring_1 k` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    USE_THEN "e1" SUBST1_TAC THEN
    USE_THEN "sq" (MP_TAC o SPEC `a:A`) THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`ring_neg k (ring_1 k):A`; `a:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_1; RING_NEG_EQ_0] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (ring_neg k (ring_1 k)) a:A = ring_neg k a`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID]; REWRITE_TAC[]];
    USE_THEN "g2" ACCEPT_TAC;
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    USE_THEN "g1" (fun th -> REWRITE_TAC[th; COMPLEX_NORM_CX]) THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* a. The relations between the operators n(b), d(a), w (O1 to O6).          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (O1) n(b) n(c) = n(b + c), n(0) = id;  (O3) d(a) n(b) = n(a^2 b) d(a).    *)
(* ------------------------------------------------------------------------- *)

let WREP_N_N = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f b c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        b IN ring_carrier k /\ c IN ring_carrier k
        ==> weil_n (k,l,h,nv,p0,psi,mu) b
              (weil_n (k,l,h,nv,p0,psi,mu) c f) =
            weil_n (k,l,h,nv,p0,psi,mu) (ring_add k b c) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_n] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [ALL_TAC;
    SUBGOAL_THEN `(f:B->complex) x = Cx(&0)` SUBST1_TAC THENL
     [ASM_SMT_TAC[WREP_SCHWARTZ_ZERO]; REWRITE_TAC[COMPLEX_MUL_RZERO]]] THEN
  SUBGOAL_THEN `algebra_norm (k,l) (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[WEIL_NORM_TRACE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL; COMPLEX_MUL_ASSOC]);;

let WREP_N_0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. ~(x IN ring_carrier l) ==> f x = Cx(&0))
        ==> weil_n (k,l,h,nv,p0,psi,mu) (ring_0 k) f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_n] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN `algebra_norm (k,l) (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[WEIL_NORM_TRACE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; COMPLEX_MUL_LID]);;

let WREP_D_N = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f a b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> weil_d (k,l,h,nv,p0,psi,mu) a
              (weil_n (k,l,h,nv,p0,psi,mu) b f) =
            weil_n (k,l,h,nv,p0,psi,mu) (ring_mul k (ring_mul k a a) b)
              (weil_d (k,l,h,nv,p0,psi,mu) a f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_d; weil_n] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `x:B` (el 0 (CONJUNCTS th))) THEN
    MP_TAC(SPECL [`a:A`; `x:B`] (el 2 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`algebra_norm (k,l) (h:A->B) x`,`u:A`) THEN GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k b (ring_mul k (ring_mul k a a) u):A =
    ring_mul k (ring_mul k (ring_mul k a a) b) u`
  SUBST1_TAC THENL [WREP_FIELD_TAC; REWRITE_TAC[COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* (O2) d(a) d(c) = d(a c), d(1) = id.                                       *)
(* ------------------------------------------------------------------------- *)

let WREP_D_D = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f a c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> weil_d (k,l,h,nv,p0,psi,mu) a
              (weil_d (k,l,h,nv,p0,psi,mu) c f) =
            weil_d (k,l,h,nv,p0,psi,mu) (ring_mul k a c) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MUL; CX_MUL; MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  SUBGOAL_THEN `(nv:A->real) (ring_mul k a c) = nv a * nv c` SUBST1_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) c) (ring_mul l (h a) x) =
    ring_mul l (ring_mul l (h a) (h c)) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r q (ring_mul r p x):B = ring_mul r (ring_mul r p q) x`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC]]);;

let WREP_D_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        (!x. ~(x IN ring_carrier l) ==> f x = Cx(&0))
        ==> weil_d (k,l,h,nv,p0,psi,mu) (ring_1 k) f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  SUBGOAL_THEN `(nv:A->real) (ring_1 k) = &1` SUBST1_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* (O5) w w = d(-1).                                                         *)
(* ------------------------------------------------------------------------- *)

let WREP_W_W = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f
        ==> weil_w (k,l,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu) f) =
            weil_d (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_1 k)) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [ALL_TAC; ASM_REWRITE_TAC[weil_w; weil_d]] THEN
  MP_TAC(wrep_spec WEIL_FOURIER_INVERSION [`f:B->complex`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[weil_d] THEN
  SUBGOAL_THEN `(nv:A->real) (ring_neg k (ring_1 k)) = &1` SUBST1_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL;
                  RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) (ring_neg k (ring_1 k))) x = ring_neg l x`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
               MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* (O4) w d(a) = d(1/a) w: the substitution y -> y / a.                      *)
(* ------------------------------------------------------------------------- *)

let WREP_W_D = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f a.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> weil_w (k,l,h,nv,p0,psi,mu) (weil_d (k,l,h,nv,p0,psi,mu) a f) =
            weil_d (k,l,h,nv,p0,psi,mu) (ring_inv k a)
              (weil_w (k,l,h,nv,p0,psi,mu) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [ALL_TAC; ASM_REWRITE_TAC[weil_w; weil_d]] THEN
  SUBGOAL_THEN
   `(nv:A->real) (ring_inv k a) = inv(nv a) /\ ~(nv a = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `ia:A = ring_inv k a` THEN
  SUBGOAL_THEN
   `(ia:A) IN ring_carrier k /\ ring_mul k a ia = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ia" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h ia IN ring_carrier l /\
    ring_mul l (h a) (h ia) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((h:A->B) ia)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(h:A->B) a` THEN ASM_SMT_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  ABBREV_TAC `x':B = ring_mul l ((h:A->B) ia) x` THEN
  SUBGOAL_THEN `(x':B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [weil_w] THEN
  GEN_REWRITE_TAC RAND_CONV [weil_d] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [weil_w] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `hh = \y:B. weil_d (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                       psi:A->complex,mu:B measure_space) a f y *
               psi(weil_polar (k,l,h,nv,p0,psi,mu) x y)` THEN
  ABBREV_TAC
   `ff = \y:B. (f:B->complex) y *
               psi(weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                               psi:A->complex,mu:B measure_space) x' y)` THEN
  SUBGOAL_THEN
   `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space) hh /\
    weil_schwartz (k,l,h,nv,p0,psi,mu) ff`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["hh"; "ff"] THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  (* the substitution y -> y / a in the integral of hh *)
  MP_TAC(wrep_spec WEIL_INTEGRAL_SUBST [`hh:B->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(h:A->B) ia` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ff:B->complex`;
                 `\y:B. (hh:B->complex) (ring_mul l y ((h:A->B) ia))`;
                 `weil_eta (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                            psi:A->complex,mu:B measure_space) a *
                  Cx(nv a)`]
   (GENL [`f:B->complex`; `f':B->complex`; `c:complex`]
     (SPEC_ALL WREP_INTEGRAL_CMUL))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["hh"; "ff"] THEN REWRITE_TAC[weil_d] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) a) (ring_mul l y (h ia)) = y`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_mul l (ring_mul l ((h:A->B) a) (h ia)) y` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul r p (ring_mul r y q):B =
          ring_mul r (ring_mul r p q) y`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                  psi:A->complex,mu:B measure_space)
                 x (ring_mul l y (h ia)) =
      weil_polar (k,l,h,nv,p0,psi,mu) x' y`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_mul l y ((h:A->B) ia) = ring_mul l (h ia) y`
      SUBST1_TAC THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
      MP_TAC(wrep_spec WREP_POLAR_RSCALAR [`ia:A`; `x:B`; `y:B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "x'" THEN CONV_TAC SYM_CONV THEN
      WREP_FACT_TAC WEIL_POLAR_BILINEAR
       (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_MUL_AC]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `algebra_norm (k,l) (h:A->B) (h ia) = ring_mul k ia ia`
  SUBST1_TAC THENL [ASM_SMT_TAC[WEIL_NORM_TRACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(nv:A->real) (ring_mul k ia ia) = inv(nv a) * inv(nv a)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ia:A`; `ia:A`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_MUL; REAL_INV_INV; CX_MUL; CX_INV] THEN
  SUBGOAL_THEN `~(Cx((nv:A->real) a) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* (O6) w n(b) w = d(-1/b) n(-b) w n(-1/b): the Gauss identity of            *)
(* weilfourier.ml with the value of the Gauss integral of weilconst.ml.      *)
(* ------------------------------------------------------------------------- *)

let WREP_GAUSS_OPERATOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f b x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\ x IN ring_carrier l
        ==> measure_integral mu
              (\y. weil_n (k,l,h,nv,p0,psi,mu) b
                     (weil_w (k,l,h,nv,p0,psi,mu) f) y *
                   psi(weil_polar (k,l,h,nv,p0,psi,mu) x y)) =
            (weil_gamma (k,l,h,nv,p0,psi,mu) *
             weil_gauss (k,l,h,nv,p0,psi,mu) b *
             psi(ring_mul k (ring_neg k (ring_inv k b))
                            (algebra_norm (k,l) h x))) *
            measure_integral mu
              (\z. weil_n (k,l,h,nv,p0,psi,mu)
                     (ring_neg k (ring_inv k b)) f z *
                   psi(weil_polar (k,l,h,nv,p0,psi,mu)
                         (ring_mul l (h(ring_neg k (ring_inv k b))) x) z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  ABBREV_TAC `be:A = ring_neg k (ring_inv k b)` THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) be IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `x':B = ring_mul l ((h:A->B) be) x` THEN
  SUBGOAL_THEN `(x':B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(wrep_spec WEIL_POLAR_BILINEAR []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pol1") (CONJUNCTS_THEN2
    (LABEL_TAC "pol2") (LABEL_TAC "pol3"))) THEN
  ABBREV_TAC
   `h1 = \y:B. weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                       psi:A->complex,mu:B measure_space) b
                 (weil_w (k,l,h,nv,p0,psi,mu) f) y *
               psi(weil_polar (k,l,h,nv,p0,psi,mu) x y)` THEN
  ABBREV_TAC
   `h2 = \z:B. weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                       psi:A->complex,mu:B measure_space) be f z *
               psi(weil_polar (k,l,h,nv,p0,psi,mu) x' z)` THEN
  SUBGOAL_THEN
   `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space) h1 /\
    weil_schwartz (k,l,h,nv,p0,psi,mu) h2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h1"; "h2"] THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  (* the raw integral of weilfourier.ml *)
  MP_TAC(wrep_spec WEIL_GAUSS_OPERATOR_RAW [`f:B->complex`; `b:A`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`h1:B->complex`;
    `\y:B. (psi:A->complex)(ring_mul k b (algebra_norm (k,l) (h:A->B) y)) *
           measure_integral mu
            (\z. (f:B->complex) z *
                 psi(weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                                 psi:A->complex,mu:B measure_space) y z)) *
           psi(weil_polar (k,l,h,nv,p0,psi,mu) x y)`;
    `inv(weil_gamma (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                     psi:A->complex,mu:B measure_space))`]
   (GENL [`f:B->complex`; `f':B->complex`; `c:complex`]
     (SPEC_ALL WREP_INTEGRAL_CMUL))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXPAND_TAC "h1" THEN
    ASM_REWRITE_TAC[weil_n; weil_w] THEN
    ABBREV_TAC
     `i0 = measure_integral mu
            (\z. (f:B->complex) z *
                 psi(weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                                 psi:A->complex,mu:B measure_space) y z))` THEN
    UNDISCH_TAC
     `~(weil_gamma (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                    psi:A->complex,mu:B measure_space) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`h2:B->complex`;
    `\z:B. (f:B->complex) z *
           psi(ring_neg k (ring_div k
                 (algebra_norm (k,l) (h:A->B) (ring_add l x z)) b))`;
    `(psi:A->complex)(ring_mul k be (algebra_norm (k,l) (h:A->B) x))`]
   (GENL [`f:B->complex`; `f':B->complex`; `c:complex`]
     (SPEC_ALL WREP_INTEGRAL_CMUL))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN EXPAND_TAC "h2" THEN
    REWRITE_TAC[weil_n] THEN
    USE_THEN "pol1" (MP_TAC o SPECL [`x:B`; `z:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN SUBST1_TAC(last(CONJUNCTS th))) THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                  psi:A->complex,mu:B measure_space) x' z =
      ring_mul k be (weil_polar (k,l,h,nv,p0,psi,mu) x z)`
    SUBST1_TAC THENL
     [EXPAND_TAC "x'" THEN USE_THEN "pol3" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `algebra_norm (k,l) (h:A->B) x IN ring_carrier k /\
      algebra_norm (k,l) h z IN ring_carrier k`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                  psi:A->complex,mu:B measure_space) x z IN
      ring_carrier k` THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [`weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space) x z`,`q:A`;
      `algebra_norm (k,l) (h:A->B) z`,`v:A`;
      `algebra_norm (k,l) (h:A->B) x`,`u:A`] THEN
    REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_neg k (ring_div k (ring_add k (ring_add k u v) q) b):A =
      ring_add k (ring_mul k be u)
                 (ring_add k (ring_mul k be v) (ring_mul k be q))`
    SUBST1_TAC THENL [EXPAND_TAC "be" THEN WREP_FIELD_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN REWRITE_TAC[COMPLEX_MUL_AC];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
   `inv g * i1 = gb * p * i2
    ==> ~(g = Cx(&0)) ==> i1 = (g * gb * p) * i2`)) THEN
  ASM_REWRITE_TAC[]);;

let WREP_W_N_W = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> weil_w (k,l,h,nv,p0,psi,mu)
              (weil_n (k,l,h,nv,p0,psi,mu) b
                 (weil_w (k,l,h,nv,p0,psi,mu) f)) =
            weil_d (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_inv k b))
              (weil_n (k,l,h,nv,p0,psi,mu) (ring_neg k b)
                 (weil_w (k,l,h,nv,p0,psi,mu)
                    (weil_n (k,l,h,nv,p0,psi,mu)
                       (ring_neg k (ring_inv k b)) f)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [ALL_TAC; ASM_REWRITE_TAC[weil_w; weil_d]] THEN
  GEN_REWRITE_TAC LAND_CONV [weil_w] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL WREP_GAUSS_OPERATOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(wrep_spec WEIL_GAUSS_ETA [`b:A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `weil_eta (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) (ring_neg k (ring_inv k b)) =
    weil_eta (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_1 k)) *
    weil_eta (k,l,h,nv,p0,psi,mu) b`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `b:A` (el 3 (CONJUNCTS th))) THEN
      MP_TAC(SPEC `ring_inv k b:A` (el 4 (CONJUNCTS th)))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nv:A->real) (ring_neg k (ring_inv k b)) = inv(nv b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_INV; RING_INV];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 5 o CONJUNCTS) THEN
  ABBREV_TAC `be:A = ring_neg k (ring_inv k b)` THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) be IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[weil_d; weil_n; weil_w] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `x:B` (el 0 (CONJUNCTS th))) THEN
    MP_TAC(SPECL [`be:A`; `x:B`] (el 2 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`algebra_norm (k,l) (h:A->B) x`,`u:A`) THEN GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_neg k b) (ring_mul k (ring_mul k be be) u):A =
    ring_mul k be u`
  SUBST1_TAC THENL [EXPAND_TAC "be" THEN WREP_FIELD_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `i0 = measure_integral mu
          (\z. ((psi:A->complex)
                  (ring_mul k be (algebra_norm (k,l) (h:A->B) z)) * f z) *
               psi(weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                               psi:A->complex,mu:B measure_space)
                     (ring_mul l (h be) x) z))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) =
                              "weil_gamma")) (lhand(concl th)))) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The six relations (O1 to O6).                                             *)
(* ------------------------------------------------------------------------- *)

let WEIL_RELATIONS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\
   weil_selfdual (k,l,h,nv,p0,psi,mu) /\
   weil_schwartz (k,l,h,nv,p0,psi,mu) f
   ==> weil_w (k,l,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu) f) =
       weil_d (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_1 k)) f /\
       (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
            ==> weil_w (k,l,h,nv,p0,psi,mu)
                  (weil_d (k,l,h,nv,p0,psi,mu) a f) =
                weil_d (k,l,h,nv,p0,psi,mu) (ring_inv k a)
                  (weil_w (k,l,h,nv,p0,psi,mu) f)) /\
       (!b. b IN ring_carrier k /\ ~(b = ring_0 k)
            ==> weil_w (k,l,h,nv,p0,psi,mu)
                  (weil_n (k,l,h,nv,p0,psi,mu) b
                     (weil_w (k,l,h,nv,p0,psi,mu) f)) =
                weil_d (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_inv k b))
                  (weil_n (k,l,h,nv,p0,psi,mu) (ring_neg k b)
                     (weil_w (k,l,h,nv,p0,psi,mu)
                        (weil_n (k,l,h,nv,p0,psi,mu)
                           (ring_neg k (ring_inv k b)) f)))) /\
       (!a b. a IN ring_carrier k /\ ~(a = ring_0 k) /\ b IN ring_carrier k
              ==> weil_d (k,l,h,nv,p0,psi,mu) a
                    (weil_n (k,l,h,nv,p0,psi,mu) b f) =
                  weil_n (k,l,h,nv,p0,psi,mu)
                    (ring_mul k (ring_mul k a a) b)
                    (weil_d (k,l,h,nv,p0,psi,mu) a f)) /\
       (!a c. a IN ring_carrier k /\ ~(a = ring_0 k) /\
              c IN ring_carrier k /\ ~(c = ring_0 k)
              ==> weil_d (k,l,h,nv,p0,psi,mu) a
                    (weil_d (k,l,h,nv,p0,psi,mu) c f) =
                  weil_d (k,l,h,nv,p0,psi,mu) (ring_mul k a c) f) /\
       (!b c. b IN ring_carrier k /\ c IN ring_carrier k
              ==> weil_n (k,l,h,nv,p0,psi,mu) b
                    (weil_n (k,l,h,nv,p0,psi,mu) c f) =
                  weil_n (k,l,h,nv,p0,psi,mu) (ring_add k b c) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN TRY STRIP_TAC THENL
   [MATCH_MP_TAC WREP_W_W; MATCH_MP_TAC WREP_W_D; MATCH_MP_TAC WREP_W_N_W;
    MATCH_MP_TAC WREP_D_N; MATCH_MP_TAC WREP_D_D; MATCH_MP_TAC WREP_N_N] THEN
  ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* b. The representation r of SL2(k) on S(l).                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Linearity of the operators.                                               *)
(* ------------------------------------------------------------------------- *)

let WREP_N_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu b c f f'.
        weil_n (k,l,h,nv,p0,psi,mu) b (\x. c * f x + f' x) =
        (\x. c * weil_n (k,l,h,nv,p0,psi,mu) b f x +
             weil_n (k,l,h,nv,p0,psi,mu) b f' x)`,
  REWRITE_TAC[FUN_EQ_THM; weil_n] THEN REPEAT GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let WREP_D_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu a c f f'.
        weil_d (k,l,h,nv,p0,psi,mu) a (\x. c * f x + f' x) =
        (\x. c * weil_d (k,l,h,nv,p0,psi,mu) a f x +
             weil_d (k,l,h,nv,p0,psi,mu) a f' x)`,
  REWRITE_TAC[FUN_EQ_THM; weil_d] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let WREP_TORUS_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu t c f f'.
        weil_torus (k,l,h,nv,p0,psi,mu) t (\x. c * f x + f' x) =
        (\x. c * weil_torus (k,l,h,nv,p0,psi,mu) t f x +
             weil_torus (k,l,h,nv,p0,psi,mu) t f' x)`,
  REWRITE_TAC[FUN_EQ_THM; weil_torus] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let WREP_W_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f' c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f'
        ==> weil_w (k,l,h,nv,p0,psi,mu) (\x. c * f x + f' x) =
            (\x. c * weil_w (k,l,h,nv,p0,psi,mu) f x +
                 weil_w (k,l,h,nv,p0,psi,mu) f' x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(wrep_spec WEIL_SCHWARTZ_OPERATORS
   [`f:B->complex`; `f':B->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* r is an action of SL2(k) on S(l): the instance of                         *)
(* WREP_BRUHAT_ACTION for the operators n(b), d(a), w on S(l).               *)
(* ------------------------------------------------------------------------- *)

let WREP_REP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu)
        ==> (!g f. g IN group_carrier(special_linear_group k) /\
                   weil_schwartz (k,l,h,nv,p0,psi,mu) f
                   ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                         (weil_rep (k,l,h,nv,p0,psi,mu) g f)) /\
            (!g g' f. g IN group_carrier(special_linear_group k) /\
                      g' IN group_carrier(special_linear_group k) /\
                      weil_schwartz (k,l,h,nv,p0,psi,mu) f
                      ==> weil_rep (k,l,h,nv,p0,psi,mu)
                            (ring_matrix_mul k g g') f =
                          weil_rep (k,l,h,nv,p0,psi,mu) g
                            (weil_rep (k,l,h,nv,p0,psi,mu) g' f)) /\
            (!f. weil_schwartz (k,l,h,nv,p0,psi,mu) f
                 ==> weil_rep (k,l,h,nv,p0,psi,mu) (ring_matrix_1 k) f = f) /\
            (!b f. b IN ring_carrier k /\
                   weil_schwartz (k,l,h,nv,p0,psi,mu) f
                   ==> weil_rep (k,l,h,nv,p0,psi,mu)
                         (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) f =
                       weil_n (k,l,h,nv,p0,psi,mu) b f) /\
            (!a f. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                   weil_schwartz (k,l,h,nv,p0,psi,mu) f
                   ==> weil_rep (k,l,h,nv,p0,psi,mu)
                         (ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a))
                         f =
                       weil_d (k,l,h,nv,p0,psi,mu) a f) /\
            (!f. weil_schwartz (k,l,h,nv,p0,psi,mu) f
                 ==> weil_rep (k,l,h,nv,p0,psi,mu)
                       (ring_mat2 (ring_0 k) (ring_1 k)
                                  (ring_neg k (ring_1 k)) (ring_0 k)) f =
                     weil_w (k,l,h,nv,p0,psi,mu) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                    psi:A->complex,mu:B measure_space)`;
    `weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
             psi:A->complex,mu:B measure_space)`;
    `weil_d (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
             psi:A->complex,mu:B measure_space)`;
    `weil_w (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
             psi:A->complex,mu:B measure_space)`;
    `weil_rep (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
               psi:A->complex,mu:B measure_space)`]
   WREP_BRUHAT_ACTION) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_N_0 THEN
    ASM_SMT_TAC[WREP_SCHWARTZ_ZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_D_1 THEN
    ASM_SMT_TAC[WREP_SCHWARTZ_ZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_N_N THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_D_D THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_D_N THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_W_D THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_W_W THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_W_N_W THEN ASM_SMT_TAC[];
    REWRITE_TAC[weil_rep]]);;

let WREP_REP_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f' (g:A^2^2) c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f' /\
        g$2$1 IN ring_carrier k /\ g$2$2 IN ring_carrier k
        ==> weil_rep (k,l,h,nv,p0,psi,mu) g (\x. c * f x + f' x) =
            (\x. c * weil_rep (k,l,h,nv,p0,psi,mu) g f x +
                 weil_rep (k,l,h,nv,p0,psi,mu) g f' x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  REWRITE_TAC[weil_rep] THEN COND_CASES_TAC THEN
  REWRITE_TAC[WREP_N_LINEAR; WREP_D_LINEAR; ETA_AX] THEN
  MP_TAC(ISPECL
   [`weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
             mu:B measure_space) (ring_div k ((g:A^2^2)$2$2) (g$2$1)) f`;
    `weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
             mu:B measure_space) (ring_div k ((g:A^2^2)$2$2) (g$2$1)) f'`;
    `c:complex`]
   (GENL [`f:B->complex`; `f':B->complex`; `c:complex`]
     (SPEC_ALL WREP_W_LINEAR))) THEN
  ASM_SIMP_TAC[RING_DIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[WREP_N_LINEAR; WREP_D_LINEAR; ETA_AX]);;

let WEIL_REP_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f'
    (g:A^2^2) (g':A^2^2).
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\
   weil_selfdual (k,l,h,nv,p0,psi,mu) /\
   weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
   weil_schwartz (k,l,h,nv,p0,psi,mu) f' /\
   g IN group_carrier(special_linear_group k) /\
   g' IN group_carrier(special_linear_group k)
   ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
         (weil_rep (k,l,h,nv,p0,psi,mu) g f) /\
       weil_rep (k,l,h,nv,p0,psi,mu) (ring_matrix_mul k g g') f =
       weil_rep (k,l,h,nv,p0,psi,mu) g
         (weil_rep (k,l,h,nv,p0,psi,mu) g' f) /\
       weil_rep (k,l,h,nv,p0,psi,mu) (ring_matrix_1 k) f = f /\
       (!c. weil_rep (k,l,h,nv,p0,psi,mu) g (\x. c * f x + f' x) =
            (\x. c * weil_rep (k,l,h,nv,p0,psi,mu) g f x +
                 weil_rep (k,l,h,nv,p0,psi,mu) g f' x)) /\
       (!b. b IN ring_carrier k
            ==> weil_rep (k,l,h,nv,p0,psi,mu)
                  (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) f =
                weil_n (k,l,h,nv,p0,psi,mu) b f) /\
       (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
            ==> weil_rep (k,l,h,nv,p0,psi,mu)
                  (ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a)) f =
                weil_d (k,l,h,nv,p0,psi,mu) a f) /\
       weil_rep (k,l,h,nv,p0,psi,mu)
         (ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k))
                    (ring_0 k)) f =
       weil_w (k,l,h,nv,p0,psi,mu) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL WREP_REP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC WREP_REP_LINEAR THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(g:A^2^2) IN group_carrier(special_linear_group k)` THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2;
           FORALL_1_2_2]);;

(* ========================================================================= *)
(* d. The torus and the action of the pairs.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* L(t) L(t') = L(t t'), L(1) = id, and (T1): L(t) n(b) = n(b N t) L(t),     *)
(* L(t) d(a) = d(a) L(t), L(t) w = d(N t) w L(t).                            *)
(* ------------------------------------------------------------------------- *)

let WREP_TORUS_TORUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f t t'.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        t IN ring_carrier l /\ t' IN ring_carrier l
        ==> weil_torus (k,l,h,nv,p0,psi,mu) t
              (weil_torus (k,l,h,nv,p0,psi,mu) t' f) =
            weil_torus (k,l,h,nv,p0,psi,mu) (ring_mul l t t') f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`t:B`; `t':B`] (el 1 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `t:B` (el 0 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `t':B` (el 0 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(nv:A->real) (ring_mul k (algebra_norm (k,l) (h:A->B) t)
                             (algebra_norm (k,l) h t')) =
    nv (algebra_norm (k,l) h t) * nv (algebra_norm (k,l) h t')`
  SUBST1_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; CX_MUL; RING_MUL_ASSOC] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let WREP_TORUS_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. ~(x IN ring_carrier l) ==> f x = Cx(&0))
        ==> weil_torus (k,l,h,nv,p0,psi,mu) (ring_1 l) f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[RING_MUL_RID] THEN
  SUBGOAL_THEN `algebra_norm (k,l) (h:A->B) (ring_1 l) = ring_1 k`
  SUBST1_TAC THENL
   [MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A` o el 3 o CONJUNCTS) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    SIMP_TAC[RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) (ring_1 k) = &1` SUBST1_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[SQRT_1; COMPLEX_MUL_LID]);;

let WREP_TORUS_N = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f t b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        t IN ring_carrier l /\ b IN ring_carrier k
        ==> weil_torus (k,l,h,nv,p0,psi,mu) t
              (weil_n (k,l,h,nv,p0,psi,mu) b f) =
            weil_n (k,l,h,nv,p0,psi,mu)
              (ring_mul k b (algebra_norm (k,l) h t))
              (weil_torus (k,l,h,nv,p0,psi,mu) t f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus; weil_n] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`x:B`; `t:B`] (el 1 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `t:B` (el 0 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `x:B` (el 0 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul k b (ring_mul k (algebra_norm (k,l) (h:A->B) x)
                             (algebra_norm (k,l) h t)) =
    ring_mul k (ring_mul k b (algebra_norm (k,l) h t))
               (algebra_norm (k,l) h x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r b (ring_mul r u v):A = ring_mul r (ring_mul r b v) u`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

let WREP_TORUS_D = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f t a.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        t IN ring_carrier l /\ a IN ring_carrier k
        ==> weil_torus (k,l,h,nv,p0,psi,mu) t
              (weil_d (k,l,h,nv,p0,psi,mu) a f) =
            weil_d (k,l,h,nv,p0,psi,mu) a
              (weil_torus (k,l,h,nv,p0,psi,mu) t f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* (T1), third part: L(t) w = d(N t) w L(t), by the substitution y -> y t.   *)
(* ------------------------------------------------------------------------- *)

let WREP_TORUS_W = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ ring_unit l t
        ==> weil_torus (k,l,h,nv,p0,psi,mu) t
              (weil_w (k,l,h,nv,p0,psi,mu) f) =
            weil_d (k,l,h,nv,p0,psi,mu) (algebra_norm (k,l) h t)
              (weil_w (k,l,h,nv,p0,psi,mu)
                 (weil_torus (k,l,h,nv,p0,psi,mu) t f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  MP_TAC(wrep_spec WEIL_GAMMA_ETA []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(wrep_spec WREP_UNIT_NORM [`t:B`]) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u:A = algebra_norm (k,l) (h:A->B) t` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) u IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  GEN_REWRITE_TAC LAND_CONV [weil_torus] THEN
  GEN_REWRITE_TAC RAND_CONV [weil_d] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[weil_w] THEN ASM_SIMP_TAC[RING_MUL] THEN
  ABBREV_TAC
   `ff = \y:B. (f:B->complex) y *
               psi(weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                               psi:A->complex,mu:B measure_space)
                              (ring_mul l x t) y)` THEN
  ABBREV_TAC
   `gg = \y:B. weil_torus (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                           psi:A->complex,mu:B measure_space) t f y *
               psi(weil_polar (k,l,h,nv,p0,psi,mu)
                              (ring_mul l (h u) x) y)` THEN
  SUBGOAL_THEN
   `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space) ff /\
    weil_schwartz (k,l,h,nv,p0,psi,mu) gg`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ff"; "gg"] THEN ASM_SIMP_TAC[ETA_AX; RING_MUL];
    ALL_TAC] THEN
  (* substitution y -> y t in the integral of ff *)
  MP_TAC(wrep_spec WEIL_INTEGRAL_SUBST [`ff:B->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`gg:B->complex`;
                 `\y:B. (ff:B->complex) (ring_mul l y t)`;
                 `inv(Cx(sqrt((nv:A->real) u)))`]
   (GENL [`f:B->complex`; `f':B->complex`; `c:complex`]
     (SPEC_ALL WREP_INTEGRAL_CMUL))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["ff"; "gg"] THEN
    ASM_REWRITE_TAC[weil_torus] THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                  psi:A->complex,mu:B measure_space)
                 (ring_mul l x t) (ring_mul l y t) =
      weil_polar (k,l,h,nv,p0,psi,mu) (ring_mul l (h u) x) y`
    SUBST1_TAC THENL
     [MP_TAC(wrep_spec WEIL_POLAR_BILINEAR []) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPECL [`u:A`; `x:B`; `y:B`] (CONJUNCT2(CONJUNCT2 th))) THEN
        MP_TAC(SPECL [`x:B`; `y:B`; `t:B`] (CONJUNCT1(CONJUNCT2 th)))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(sqrt((nv:A->real) u)) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; SQRT_EQ_0] THEN
      ASM_MESON_TAC[ABSOLUTE_VALUE_EQ_0];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < (nv:A->real) u` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx((nv:A->real) u) = Cx(sqrt(nv u)) * Cx(sqrt(nv u)) /\
    ~(Cx(sqrt(nv u)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; GSYM REAL_POW_2; SQRT_EQ_0] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[CX_INV] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* (T2) L(t) r(g) = r(g') L(t) for g' = diag(N t,1) g diag(N t,1)^-1: the    *)
(* instance of WREP_BRUHAT_TWIST for L(t).                                   *)
(* ------------------------------------------------------------------------- *)

let WREP_TORUS_REP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f t (g:A^2^2).
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ ring_unit l t /\
        g IN group_carrier(special_linear_group k)
        ==> weil_torus (k,l,h,nv,p0,psi,mu) t
              (weil_rep (k,l,h,nv,p0,psi,mu) g f) =
            weil_rep (k,l,h,nv,p0,psi,mu)
              (ring_mat2 (g$1$1)
                         (ring_mul k (algebra_norm (k,l) h t) (g$1$2))
                         (ring_div k (g$2$1) (algebra_norm (k,l) h t))
                         (g$2$2))
              (weil_torus (k,l,h,nv,p0,psi,mu) t f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  MP_TAC(wrep_spec WREP_UNIT_NORM [`t:B`]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                    psi:A->complex,mu:B measure_space)`;
    `weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
             psi:A->complex,mu:B measure_space)`;
    `weil_d (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
             psi:A->complex,mu:B measure_space)`;
    `weil_w (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
             psi:A->complex,mu:B measure_space)`;
    `weil_rep (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
               psi:A->complex,mu:B measure_space)`;
    `weil_torus (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                 psi:A->complex,mu:B measure_space) t`;
    `algebra_norm (k,l) (h:A->B) t`] WREP_BRUHAT_TWIST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_D_D THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_TORUS_N THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_TORUS_D THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_TORUS_W THEN ASM_SMT_TAC[];
    REWRITE_TAC[weil_rep]]);;

(* ------------------------------------------------------------------------- *)
(* (T2) read from right to left, for g = [a b; c d].                         *)
(* ------------------------------------------------------------------------- *)

let WREP_REP_TORUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f t a b c d.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ ring_unit l t /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k)
        ==> ring_mat2 a (ring_div k b (algebra_norm (k,l) h t))
                      (ring_mul k c (algebra_norm (k,l) h t)) d IN
            group_carrier(special_linear_group k) /\
            weil_rep (k,l,h,nv,p0,psi,mu) (ring_mat2 a b c d)
              (weil_torus (k,l,h,nv,p0,psi,mu) t f) =
            weil_torus (k,l,h,nv,p0,psi,mu) t
              (weil_rep (k,l,h,nv,p0,psi,mu)
                 (ring_mat2 a (ring_div k b (algebra_norm (k,l) h t))
                            (ring_mul k c (algebra_norm (k,l) h t)) d) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WREP_UNIT_NORM [`t:B`]) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u:A = algebra_norm (k,l) (h:A->B) t` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN WREP_FIELD_TAC;
    DISCH_TAC] THEN
  MP_TAC(wrep_spec WREP_TORUS_REP
   [`f:B->complex`; `t:B`;
    `ring_mat2 a (ring_div k b u) (ring_mul k c u) d:A^2^2`]) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN WREP_FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pairs: rho(g,t) = L(t) r(diag(N t,1)^-1 g).                           *)
(* ------------------------------------------------------------------------- *)

let WREP_PAIR_MAT2 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top a b c d t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        ring_mat2 a b c d IN group_carrier(general_linear_group k) /\
        ring_unit l t /\
        ring_matrix_det k (ring_mat2 a b c d) = algebra_norm (k,l) h t
        ==> algebra_norm (k,l) h t IN ring_carrier k /\
            ~(algebra_norm (k,l) h t = ring_0 k) /\
            t IN ring_carrier l /\
            a IN ring_carrier k /\ b IN ring_carrier k /\
            c IN ring_carrier k /\ d IN ring_carrier k /\
            ring_sub k (ring_mul k a d) (ring_mul k b c) =
            algebra_norm (k,l) h t /\
            ring_mat2 (ring_mul k (ring_inv k (algebra_norm (k,l) h t)) a)
                      (ring_mul k (ring_inv k (algebra_norm (k,l) h t)) b)
                      c d IN
            group_carrier(special_linear_group k) /\
            (!f. weil_pair (k,l,h,nv,p0,psi,mu) (ring_mat2 a b c d,t) f =
                 weil_torus (k,l,h,nv,p0,psi,mu) t
                   (weil_rep (k,l,h,nv,p0,psi,mu)
                     (ring_mat2
                        (ring_mul k (ring_inv k (algebra_norm (k,l) h t)) a)
                        (ring_mul k (ring_inv k (algebra_norm (k,l) h t)) b)
                        c d) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k a d) (ring_mul k b c) =
    algebra_norm (k,l) (h:A->B) t`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                                "ring_matrix_det")) (concl th))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_DET_MAT2 THEN
    ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:A`;
                 `algebra_norm (k,l) (h:A->B) t`] WREP_GL2_SL2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[weil_pair] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  GEN_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC WREP_MAT2_MUL_DIAG1 THEN ASM_SIMP_TAC[RING_INV]);;

let WREP_PAIR_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f
    (g:A^2^2) (g':A^2^2) t t'.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        g IN group_carrier(general_linear_group k) /\
        g' IN group_carrier(general_linear_group k) /\
        ring_unit l t /\ ring_unit l t' /\
        ring_matrix_det k g = algebra_norm (k,l) h t /\
        ring_matrix_det k g' = algebra_norm (k,l) h t'
        ==> weil_pair (k,l,h,nv,p0,psi,mu)
              (ring_matrix_mul k g g',ring_mul l t t') f =
            weil_pair (k,l,h,nv,p0,psi,mu) (g,t)
              (weil_pair (k,l,h,nv,p0,psi,mu) (g',t') f)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v)) [`g':A^2^2`; `g:A^2^2`] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:A`; `b:A`; `c:A`; `d:A`; `a':A`; `b':A`; `c':A`; `d':A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(SPEC_ALL WREP_REP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "rs" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "rm" (el 1 (CONJUNCTS th))) THEN
  MP_TAC(wrep_spec WREP_PAIR_MAT2 [`a:A`; `b:A`; `c:A`; `d:A`; `t:B`]) THEN
  MP_TAC(wrep_spec WREP_PAIR_MAT2
   [`a':A`; `b':A`; `c':A`; `d':A`; `t':B`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:B`; `t':B`] o el 1 o CONJUNCTS) THEN
  ABBREV_TAC `u:A = algebra_norm (k,l) (h:A->B) t` THEN
  ABBREV_TAC `u':A = algebra_norm (k,l) (h:A->B) t'` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_norm (k,l) (h:A->B) (ring_mul l t t') = ring_mul k u u'`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [weil_pair] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f1 = weil_rep (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space)
           (ring_mat2 (ring_mul k (ring_inv k u') a')
                      (ring_mul k (ring_inv k u') b') c' d') f` THEN
  SUBGOAL_THEN
   `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space) f1`
  ASSUME_TAC THENL
   [EXPAND_TAC "f1" THEN USE_THEN "rs" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(wrep_spec WREP_REP_TORUS
   [`f1:B->complex`; `t':B`; `ring_mul k (ring_inv k u) a:A`;
    `ring_mul k (ring_inv k u) b:A`; `c:A`; `d:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(wrep_spec WREP_TORUS_TORUS
   [`weil_rep (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
               psi:A->complex,mu:B measure_space)
       (ring_mat2 (ring_mul k (ring_inv k u) a)
                  (ring_div k (ring_mul k (ring_inv k u) b) u')
                  (ring_mul k c u') d) f1`;
    `t:B`; `t':B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "f1" THEN
  USE_THEN "rm" (fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) th o rand o rand o snd)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  WREP_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN WREP_FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* rho(z,h z) = eta(z) for the scalar matrix z; rho(g,t) is linear.          *)
(* ------------------------------------------------------------------------- *)

let WREP_PAIR_SCALAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f z.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (ring_matrix_scalar k z,h z) f =
            (\x. weil_eta (k,l,h,nv,p0,psi,mu) z * f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(SPEC_ALL WREP_ETA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sq" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "inv" (el 3 (CONJUNCTS th))) THEN
  MP_TAC(SPEC_ALL WREP_REP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "rd" o el 4 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `algebra_norm (k,l) (h:A->B) (h z) = ring_mul k z z`
  ASSUME_TAC THENL [ASM_SMT_TAC[WEIL_NORM_TRACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(nv:A->real) (ring_mul k z z) = nv z * nv z /\
    nv (ring_inv k z) = inv(nv z) /\ &0 < nv z`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV;
                 ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_eta (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) (ring_inv k z) =
    weil_eta (k,l,h,nv,p0,psi,mu) z`
  ASSUME_TAC THENL
   [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `iz:A = ring_inv k z` THEN
  SUBGOAL_THEN
   `(iz:A) IN ring_carrier k /\ ~(iz = ring_0 k) /\
    ring_mul k iz z = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "iz" THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_LINV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[weil_pair; RING_MATRIX_SCALAR_EQ_MAT2] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k
      (ring_mat2 (ring_inv k (ring_mul k z z)) (ring_0 k) (ring_0 k)
                 (ring_1 k))
      (ring_mat2 z (ring_0 k) (ring_0 k) z):A^2^2 =
    ring_mat2 iz (ring_0 k) (ring_0 k) (ring_inv k iz)`
  SUBST1_TAC THENL
   [WREP_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    EXPAND_TAC "iz" THEN REPEAT CONJ_TAC THEN WREP_FIELD_TAC;
    ALL_TAC] THEN
  USE_THEN "rd" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `(f:B->complex) x = Cx(&0)` SUBST1_TAC THENL
     [ASM_SMT_TAC[WREP_SCHWARTZ_ZERO]; REWRITE_TAC[COMPLEX_MUL_RZERO]]] THEN
  SUBGOAL_THEN
   `(h:A->B) z IN ring_carrier l /\ h iz IN ring_carrier l /\
    ring_mul l (h iz) (h z) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) iz) (ring_mul l x (h z)) = x`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul l (ring_mul l ((h:A->B) iz) (h z)) x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r p (ring_mul r x q):B = ring_mul r (ring_mul r p q) x`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN
  ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[CX_INV] THEN
  SUBGOAL_THEN `~(Cx((nv:A->real) z) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD]);;

let WREP_PAIR_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f' (g:A^2^2) t c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f' /\
        g IN group_carrier(general_linear_group k) /\ ring_unit l t /\
        ring_matrix_det k g = algebra_norm (k,l) h t
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (g,t) (\x. c * f x + f' x) =
            (\x. c * weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f x +
                 weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f' x)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:A^2^2`,`g:A^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c':A`; `d:A`] THEN STRIP_TAC THEN
  MP_TAC(wrep_spec WREP_PAIR_MAT2 [`a:A`; `b:A`; `c':A`; `d:A`; `t:B`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(wrep_spec WREP_REP_LINEAR
   [`f:B->complex`; `f':B->complex`;
    `ring_mat2 (ring_mul k (ring_inv k (algebra_norm (k,l) (h:A->B) t)) a)
               (ring_mul k (ring_inv k (algebra_norm (k,l) h t)) b)
               c' d:A^2^2`;
    `c:complex`]) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[WREP_TORUS_LINEAR; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* rho(g,t) f is in S(l); rho(g,1) = r(g); rho(diag(N t,1),t) = L(t).        *)
(* ------------------------------------------------------------------------- *)

let WREP_NORM_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> algebra_norm (k,l) h (ring_1 l) = ring_1 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 k:A` o el 3 o CONJUNCTS) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  SIMP_TAC[RING_1; RING_MUL_LID]);;

let WREP_PAIR_SCHWARTZ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f (g:A^2^2) t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        g IN group_carrier(general_linear_group k) /\ ring_unit l t /\
        ring_matrix_det k g = algebra_norm (k,l) h t
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
              (weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:A^2^2`,`g:A^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  MP_TAC(wrep_spec WREP_PAIR_MAT2 [`a:A`; `b:A`; `c:A`; `d:A`; `t:B`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL WREP_REP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 0 o CONJUNCTS) THEN ASM_SMT_TAC[]);;

let WREP_PAIR_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f (g:A^2^2).
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        g IN group_carrier(general_linear_group k) /\
        ring_matrix_det k g = algebra_norm (k,l) h (ring_1 l)
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (g,ring_1 l) f =
            weil_rep (k,l,h,nv,p0,psi,mu) g f`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:A^2^2`,`g:A^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  MP_TAC(wrep_spec WREP_PAIR_MAT2
   [`a:A`; `b:A`; `c:A`; `d:A`; `ring_1 l:B`]) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP WREP_NORM_1) THEN
  REWRITE_TAC[RING_INV_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_1 k) a = a /\ ring_mul k (ring_1 k) b:A = b`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WREP_TORUS_1 THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL WREP_REP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 0 o CONJUNCTS) THEN
  ASM_SMT_TAC[WREP_SCHWARTZ_ZERO]);;

let WREP_PAIR_TORUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ ring_unit l t
        ==> weil_pair (k,l,h,nv,p0,psi,mu)
              (ring_mat2 (algebra_norm (k,l) h t) (ring_0 k) (ring_0 k)
                         (ring_1 k),t) f =
            weil_torus (k,l,h,nv,p0,psi,mu) t f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WREP_UNIT_NORM [`t:B`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[weil_pair] THEN
  SPEC_TAC(`algebra_norm (k,l) (h:A->B) t`,`u:A`) THEN GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul k
      (ring_mat2 (ring_inv k u) (ring_0 k) (ring_0 k) (ring_1 k))
      (ring_mat2 u (ring_0 k) (ring_0 k) (ring_1 k)):A^2^2 =
    ring_matrix_1 k`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MATRIX_1_MAT2] THEN WREP_MAT2_MUL_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN WREP_FIELD_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL WREP_REP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->complex` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pairs: the statement.                                                 *)
(* ------------------------------------------------------------------------- *)

let WEIL_PAIR_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f'
    (g:A^2^2) (g':A^2^2) t t'.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\
   weil_selfdual (k,l,h,nv,p0,psi,mu) /\
   weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
   weil_schwartz (k,l,h,nv,p0,psi,mu) f' /\
   g IN group_carrier(general_linear_group k) /\
   g' IN group_carrier(general_linear_group k) /\
   ring_unit l t /\ ring_unit l t' /\
   ring_matrix_det k g = algebra_norm (k,l) h t /\
   ring_matrix_det k g' = algebra_norm (k,l) h t'
   ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
         (weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f) /\
       weil_pair (k,l,h,nv,p0,psi,mu)
         (ring_matrix_mul k g g',ring_mul l t t') f =
       weil_pair (k,l,h,nv,p0,psi,mu) (g,t)
         (weil_pair (k,l,h,nv,p0,psi,mu) (g',t') f) /\
       (t = ring_1 l
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f =
            weil_rep (k,l,h,nv,p0,psi,mu) g f) /\
       weil_pair (k,l,h,nv,p0,psi,mu)
         (ring_mat2 (algebra_norm (k,l) h t) (ring_0 k) (ring_0 k)
                    (ring_1 k),t) f =
       weil_torus (k,l,h,nv,p0,psi,mu) t f /\
       (!z. z IN ring_carrier k /\ ~(z = ring_0 k)
            ==> weil_pair (k,l,h,nv,p0,psi,mu)
                  (ring_matrix_scalar k z,h z) f =
                (\x. weil_eta (k,l,h,nv,p0,psi,mu) z * f x)) /\
       (!c. weil_pair (k,l,h,nv,p0,psi,mu) (g,t) (\x. c * f x + f' x) =
            (\x. c * weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f x +
                 weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f' x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC WREP_PAIR_SCHWARTZ THEN ASM_SMT_TAC[];
    MATCH_MP_TAC WREP_PAIR_MUL THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC WREP_PAIR_1 THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC WREP_PAIR_TORUS THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_PAIR_SCALAR THEN
    ASM_SMT_TAC[];
    GEN_TAC THEN MATCH_MP_TAC WREP_PAIR_LINEAR THEN ASM_SMT_TAC[]]);;

(* ========================================================================= *)
(* e. Linearity of the pairs.                                                *)
(* ========================================================================= *)

let WREP_SCHWARTZ_0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu.
        weil_schwartz (k,l,h,nv,p0,psi,mu) (\x. Cx(&0))`,
  REWRITE_TAC[weil_schwartz]);;

let WEIL_PAIR_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (g:A^2^2) t.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\
   weil_selfdual (k,l,h,nv,p0,psi,mu) /\
   g IN group_carrier(general_linear_group k) /\ ring_unit l t /\
   ring_matrix_det k g = algebra_norm (k,l) h t
   ==> (!c f. weil_schwartz (k,l,h,nv,p0,psi,mu) f
              ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (\x. c * f x) /\
                  weil_pair (k,l,h,nv,p0,psi,mu) (g,t) (\x. c * f x) =
                  (\x. c * weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f x)) /\
       (!f f'. weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
               weil_schwartz (k,l,h,nv,p0,psi,mu) f'
               ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (\x. f x + f' x) /\
                   weil_pair (k,l,h,nv,p0,psi,mu) (g,t) (\x. f x + f' x) =
                   (\x. weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f x +
                        weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f' x)) /\
       (!(s:C->bool) (ff:C->B->complex).
               FINITE s /\
               (!b. b IN s ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (ff b))
               ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                     (\x. vsum s (\b. ff b x)) /\
                   weil_pair (k,l,h,nv,p0,psi,mu) (g,t)
                     (\x. vsum s (\b. ff b x)) =
                   (\x. vsum s
                         (\b. weil_pair (k,l,h,nv,p0,psi,mu) (g,t)
                                (ff b) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  SUBGOAL_THEN
   `!f f' c.
        weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                       psi:A->complex,mu:B measure_space) f /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f'
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (g:A^2^2,t)
              (\x. c * f x + f' x) =
            (\x. c * weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f x +
                 weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f' x)`
   (LABEL_TAC "lin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_PAIR_LINEAR THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c f.
        weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                       psi:A->complex,mu:B measure_space) f
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (g:A^2^2,t) (\x. c * f x) =
            (\x. c * weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f x)`
   (LABEL_TAC "cmul") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`f:B->complex`; `f:B->complex`; `c - Cx(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [AP_TERM_TAC; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f f'.
        weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                       psi:A->complex,mu:B measure_space) f /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f'
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (g:A^2^2,t) (\x. f x + f' x) =
            (\x. weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f x +
                 weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f' x)`
   (LABEL_TAC "add") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`f:B->complex`; `f':B->complex`; `Cx(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `ff:C->B->complex` THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[WREP_SCHWARTZ_0] THEN
    USE_THEN "cmul" (MP_TAC o SPECL [`Cx(&0)`; `\x:B. Cx(&0)`]) THEN
    REWRITE_TAC[WREP_SCHWARTZ_0; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `s:C->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 VSUM_CLAUSES) th]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "add" (MP_TAC o SPECL
   [`(ff:C->B->complex) a`;
    `\x:B. vsum s (\b:C. (ff:C->B->complex) b x)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  WREP_FACT_TAC WREP_CLOSED (fun th -> MP_TAC(ISPECL
   [`(ff:C->B->complex) a`;
    `\x:B. vsum s (\b:C. (ff:C->B->complex) b x)`]
   (el 6 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

(* ========================================================================= *)
(* c. Smoothness.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* n(b) fixes a function that vanishes off a set on which the norm is small. *)
(* ------------------------------------------------------------------------- *)

let WREP_N_FIXED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f s b e1 e2.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. ~(x IN s) ==> f x = Cx(&0)) /\
        (!x. x IN s
             ==> x IN ring_carrier l /\
                 nv(algebra_norm (k,l) h x) <= nv p0 zpow e2) /\
        b IN ring_carrier k /\ nv b <= nv p0 zpow e1 /\ --n <= e1 + e2
        ==> weil_n (k,l,h,nv,p0,psi,mu) b f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_n] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN s` THENL
   [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  SUBGOAL_THEN
   `(psi:A->complex)(ring_mul k b (algebra_norm (k,l) (h:A->B) x)) = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier l /\
    (nv:A->real)(algebra_norm (k,l) (h:A->B) x) <= nv p0 zpow e2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `algebra_norm (k,l) (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[WEIL_NORM_TRACE]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `(nv:A->real)(ring_mul k b (algebra_norm (k,l) (h:A->B) x)) =
    nv b * nv(algebra_norm (k,l) h x)`
  SUBST1_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(nv:A->real) p0 zpow e1 * nv p0 zpow e2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
    ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* w f vanishes off the dual of a ball under which f is periodic.            *)
(* ------------------------------------------------------------------------- *)

let WREP_W_SUPPORT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f j x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        (!x y. x IN ring_carrier l /\
               y IN weil_ball (k,l,h,nv,p0,psi,mu) j
               ==> f(ring_add l x y) = f x) /\
        ~(x IN weil_dual (k,l,h,nv,p0,psi,mu)
                 (weil_ball (k,l,h,nv,p0,psi,mu) j))
        ==> weil_w (k,l,h,nv,p0,psi,mu) f x = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_CLOSED) THEN
  REWRITE_TAC[weil_w] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  UNDISCH_TAC
   `~((x:B) IN weil_dual (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                          psi:A->complex,mu:B measure_space)
                 (weil_ball (k,l,h,nv,p0,psi,mu) j))` THEN
  ASM_REWRITE_TAC[weil_dual; IN_ELIM_THM; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                          psi:A->complex,mu:B measure_space) j` THEN
    SIMP_TAC[weil_ball; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `ff = \y:B. (f:B->complex) y *
               psi(weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                               psi:A->complex,mu:B measure_space) x y)` THEN
  SUBGOAL_THEN
   `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                   psi:A->complex,mu:B measure_space) ff`
  ASSUME_TAC THENL [EXPAND_TAC "ff" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(wrep_spec WEIL_INTEGRAL_SUBST [`ff:B->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:B` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ff:B->complex`;
                 `\y:B. (ff:B->complex) (ring_add l y z)`;
                 `(psi:A->complex)
                    (weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                                 psi:A->complex,mu:B measure_space) x z)`]
   (GENL [`f:B->complex`; `f':B->complex`; `c:complex`]
     (SPEC_ALL WREP_INTEGRAL_CMUL))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXPAND_TAC "ff" THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                  `psi:A->complex`; `mu:B measure_space`; `n:int`;
                  `top:B topology`; `x:B`; `y:B`; `z:B`]
      WREP_POLAR_RADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                  psi:A->complex,mu:B measure_space) x y IN ring_carrier k /\
      weil_polar (k,l,h,nv,p0,psi,mu) x z IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[WEIL_POLAR_BILINEAR]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_AC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `~((psi:A->complex)
        (weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                     psi:A->complex,mu:B measure_space) x z) = Cx(&1))`
  MP_TAC THENL
   [MP_TAC(wrep_spec WEIL_POLAR_BILINEAR []) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `z:B`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* h u is in ball m if nv u <= nv p0 ^ m; multiplication by a unit of O_l    *)
(* preserves every ball; translation invariance near 1.                      *)
(* ------------------------------------------------------------------------- *)

let WREP_BALL_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top u m.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        u IN ring_carrier k /\ nv u <= nv p0 pow m
        ==> h u IN weil_ball (k,l,h,nv,p0,psi,mu) (&m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:A` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_OF_NUM_MUL; REAL_ZPOW_NUM] THEN
  SUBGOAL_THEN `&0 <= (nv:A->real) u` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    SUBGOAL_THEN `(nv:A->real) (ring_mul k u u) = nv u * nv u`
    SUBST1_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL]; ALL_TAC] THEN
    REWRITE_TAC[MULT_2; REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `u:A`; `u:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let WREP_UNIT_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top t x e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        nv(algebra_norm (k,l) h t) = &1 /\ x IN ring_carrier l
        ==> (ring_mul l x t IN weil_ball (k,l,h,nv,p0,psi,mu) e <=>
             x IN weil_ball (k,l,h,nv,p0,psi,mu) e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(wrep_spec WEIL_BALL_LATTICE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "prod" (el 5 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `t:B` (el 7 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [USE_THEN "prod" (MP_TAC o SPECL
     [`ring_mul l x t:B`; `ring_inv l t:B`; `e:int`; `&0:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[INT_ADD_RID]] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RINV;
                 RING_MUL_RID];
    USE_THEN "prod" (MP_TAC o SPECL
     [`x:B`; `t:B`; `e:int`; `&0:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[INT_ADD_RID]] THEN
    SIMP_TAC[]]);;

let WREP_TRANSLATE_FIXED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f i j e t x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) (--i))
             ==> f x = Cx(&0)) /\
        (!x y. x IN ring_carrier l /\
               y IN weil_ball (k,l,h,nv,p0,psi,mu) j
               ==> f(ring_add l x y) = f x) /\
        t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        nv(algebra_norm (k,l) h t) = &1 /\
        ring_sub l t (ring_1 l) IN weil_ball (k,l,h,nv,p0,psi,mu) e /\
        i + j <= e /\ x IN ring_carrier l
        ==> f(ring_mul l x t) = f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--i:int` (GEN `e:int` (SPEC_ALL WREP_UNIT_BALL))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `(x:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                        psi:A->complex,mu:B measure_space) (--i)`
  THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  MP_TAC(wrep_spec WEIL_BALL_LATTICE []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "nest" (el 1 (CONJUNCTS th)) THEN
    MP_TAC(SPECL [`x:B`; `ring_sub l t (ring_1 l):B`; `--i:int`; `e:int`]
     (el 5 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `t:B` (el 7 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l x t:B =
    ring_add l x (ring_mul l x (ring_sub l t (ring_1 l)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r x t:B =
      ring_add r x (ring_mul r x (ring_sub r t (ring_1 r)))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
   `(z:B) IN s ==> s SUBSET t ==> z IN t`)) THEN
  USE_THEN "nest" MATCH_MP_TAC THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An element that is 1 modulo p^m (m >= 1) has absolute value 1; d(a)       *)
(* fixes f for a = 1 modulo p^m, m large.                                    *)
(* ------------------------------------------------------------------------- *)

let WREP_NV_NEAR_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top a m.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        a IN ring_carrier k /\ 1 <= m /\
        nv(ring_sub k a (ring_1 k)) <= nv p0 pow m
        ==> nv a = &1 /\ ~(a = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  SUBGOAL_THEN `(nv:A->real) (ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) p0 pow m <= nv p0 pow 1` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REWRITE_TAC[REAL_POW_1] THEN DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_1 k:A`;
                   `ring_sub k a (ring_1 k):A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_1; RING_SUB] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add r (ring_1 r) (ring_sub r a (ring_1 r)):A = a`) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real) (ring_0 k) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC]);;

let WREP_D_FIXED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f i j a m.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) (--i))
             ==> f x = Cx(&0)) /\
        (!x y. x IN ring_carrier l /\
               y IN weil_ball (k,l,h,nv,p0,psi,mu) j
               ==> f(ring_add l x y) = f x) /\
        a IN ring_carrier k /\ 1 <= m /\
        nv(ring_sub k a (ring_1 k)) <= nv p0 pow m /\
        i + j <= &m /\ weil_eta (k,l,h,nv,p0,psi,mu) a = Cx(&1)
        ==> weil_d (k,l,h,nv,p0,psi,mu) a f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WREP_NV_NEAR_1 [`a:A`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[weil_ball; IN_ELIM_THM]] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) a) x = ring_mul l x (h a)`
  SUBST1_TAC THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC WREP_TRANSLATE_FIXED THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `nv:A->real`; `p0:A`; `psi:A->complex`;
    `mu:B measure_space`; `n:int`; `top:B topology`; `i:int`; `j:int`;
    `&m:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(wrep_spec WREP_BALL_HOM [`a:A`; `0`]) THEN
    ASM_REWRITE_TAC[real_pow; REAL_LE_REFL];
    MP_TAC(wrep_spec WEIL_NORM_TRACE []) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `a:A`; `a:A`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    MP_TAC(wrep_spec WREP_BALL_HOM
     [`ring_sub k a (ring_1 k):A`; `m:num`]) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1])]);;

(* ------------------------------------------------------------------------- *)
(* A matrix that is 1 modulo p^m (m >= 1): its determinant u is 1 modulo     *)
(* p^m, and diag(u,1)^-1 g is 1 modulo p^m.                                  *)
(* ------------------------------------------------------------------------- *)

let WREP_NEAR_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top a b c d u m.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\ 1 <= m /\
        nv(ring_sub k a (ring_1 k)) <= nv p0 pow m /\
        nv b <= nv p0 pow m /\ nv c <= nv p0 pow m /\
        nv(ring_sub k d (ring_1 k)) <= nv p0 pow m /\
        ring_sub k (ring_mul k a d) (ring_mul k b c) = u
        ==> nv u = &1 /\
            nv(ring_sub k (ring_mul k (ring_inv k u) a) (ring_1 k)) <=
            nv p0 pow m /\
            nv(ring_mul k (ring_inv k u) b) <= nv p0 pow m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  MP_TAC(wrep_spec WREP_NV_NEAR_1 [`a:A`; `m:num`]) THEN
  MP_TAC(wrep_spec WREP_NV_NEAR_1 [`d:A`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `&0 <= (nv:A->real) p0 pow m /\ nv p0 pow m < &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LET_TRANS `(nv:A->real) p0 pow 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[REAL_POW_1]];
    ALL_TAC] THEN
  ABBREV_TAC `r = (nv:A->real) p0 pow m` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) (ring_sub k u (ring_1 k)) <= r` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k u (ring_1 k):A =
      ring_add k (ring_mul k (ring_sub k a (ring_1 k)) d)
                 (ring_sub k (ring_sub k d (ring_1 k)) (ring_mul k b c))`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN WREP_FIELD_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `nv:A->real`;
      `ring_mul k (ring_sub k a (ring_1 k)) d:A`;
      `ring_sub k (ring_sub k d (ring_1 k)) (ring_mul k b c):A`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `nv:A->real`; `ring_sub k d (ring_1 k):A`;
      `ring_mul k b c:A`] NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1] THEN
    SUBGOAL_THEN
     `(nv:A->real) (ring_mul k (ring_sub k a (ring_1 k)) d) =
      nv (ring_sub k a (ring_1 k)) * nv d /\
      nv (ring_mul k b c) = nv b * nv c`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_1]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN
    SUBGOAL_THEN `(nv:A->real) b * nv c <= r * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
        CONJ_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(wrep_spec WREP_NV_NEAR_1 [`u:A`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(nv:A->real) (ring_inv k u) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_INV; REAL_INV_1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_inv k u) a) (ring_1 k):A =
      ring_mul k (ring_inv k u)
        (ring_sub k (ring_sub k a (ring_1 k)) (ring_sub k u (ring_1 k)))`
    SUBST1_TAC THENL [WREP_FIELD_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `nv:A->real`; `ring_sub k a (ring_1 k):A`;
      `ring_sub k u (ring_1 k):A`] NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    SUBGOAL_THEN
     `(nv:A->real)
        (ring_mul k (ring_inv k u)
          (ring_sub k (ring_sub k a (ring_1 k)) (ring_sub k u (ring_1 k)))) =
      nv (ring_inv k u) *
      nv (ring_sub k (ring_sub k a (ring_1 k)) (ring_sub k u (ring_1 k)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_1; RING_INV];
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN
     `(nv:A->real) (ring_mul k (ring_inv k u) b) = nv (ring_inv k u) * nv b`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; RING_INV];
      ASM_REWRITE_TAC[REAL_MUL_LID]]]);;

(* ------------------------------------------------------------------------- *)
(* Side conditions of the clauses of WREP_REP: assumptions, membership in    *)
(* SL2 of products of the matrices n(u), d(u), w0, w0^-1, elements of k.     *)
(* ------------------------------------------------------------------------- *)

let WREP_REP_SIDE_TAC : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC; WREP_SL2_TAC THEN NO_TAC; RING_CARRIER_TAC];;

(* ------------------------------------------------------------------------- *)
(* Smoothness: the statement. For f zero off ball(-i) and periodic under     *)
(* ball j, c the constant of WEIL_DUAL_BALL and m0 the level of eta, any     *)
(* m >= 1, m0, 2i - n, i + j, 2j + n + c works: a matrix g = [a b; c d]      *)
(* of SL2 that is 1 modulo p^m is l(c/a) d(a) n(b/a), l(u) = w0^-1 n(-u)     *)
(* w0, and n(b/a), d(a) fix f, n(-c/a) fixes                                 *)
(* w f.                                                                      *)
(* ------------------------------------------------------------------------- *)

let WEIL_REP_SMOOTH = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\
   weil_selfdual (k,l,h,nv,p0,psi,mu) /\
   weil_schwartz (k,l,h,nv,p0,psi,mu) f
   ==> ?m. (!(g:A^2^2).
                g IN group_carrier(special_linear_group k) /\
                (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                       ==> nv(ring_sub k (g$i$j)
                                (if i = j then ring_1 k else ring_0 k)) <=
                           nv p0 pow m)
                ==> weil_rep (k,l,h,nv,p0,psi,mu) g f = f) /\
           (!t x. t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                  nv(algebra_norm (k,l) h t) = &1 /\
                  ring_sub l t (ring_1 l) IN
                  weil_ball (k,l,h,nv,p0,psi,mu) (&m) /\
                  x IN ring_carrier l
                  ==> f(ring_mul l x t) = f x) /\
           (!(g:A^2^2) t.
                g IN group_carrier(general_linear_group k) /\
                (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                       ==> nv(ring_sub k (g$i$j)
                                (if i = j then ring_1 k else ring_0 k)) <=
                           nv p0 pow m) /\
                t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                ring_sub l t (ring_1 l) IN
                weil_ball (k,l,h,nv,p0,psi,mu) (&m) /\
                ring_matrix_det k g = algebra_norm (k,l) h t
                ==> weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f = f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WREP_DATUM) THEN
  (* the support and the period of f *)
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_schwartz]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fs") (LABEL_TAC "fp")) THEN
  SUBGOAL_THEN
   `!x. ~(x IN weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                          psi:A->complex,mu:B measure_space) (--i))
        ==> (f:B->complex) x = Cx(&0)`
   (LABEL_TAC "fz") THENL
   [GEN_TAC THEN ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the constants and the level *)
  MP_TAC(wrep_spec WEIL_DUAL_BALL []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:num` (LABEL_TAC "dual")) THEN
  MP_TAC(wrep_spec WEIL_GAMMA_ETA []) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (LABEL_TAC "eta1") o last o CONJUNCTS) THEN
  X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC
   (SPECL [`&2 * i - n:int`; `i + j:int`; `&2 * j + n + &c0:int`;
           `1`; `m0:num`] WREP_LEVEL_EXISTS) THEN
  EXISTS_TAC `m:num` THEN
  MP_TAC(SPEC_ALL WREP_REP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "rs" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "rm" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "r1" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "rn" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "rd" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "rw" (el 5 (CONJUNCTS th))) THEN
  (* the torus *)
  SUBGOAL_THEN
   `!t x. t IN weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                          psi:A->complex,mu:B measure_space) (&0) /\
          nv(algebra_norm (k,l) h t) = &1 /\
          ring_sub l t (ring_1 l) IN
          weil_ball (k,l,h,nv,p0,psi,mu) (&m) /\
          x IN ring_carrier l
          ==> (f:B->complex)(ring_mul l x t) = f x`
   (LABEL_TAC "c2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_TRANSLATE_FIXED THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `nv:A->real`; `p0:A`; `psi:A->complex`;
      `mu:B measure_space`; `n:int`; `top:B topology`; `i:int`; `j:int`;
      `&m:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* SL2 *)
  SUBGOAL_THEN
   `!a b c d.
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        (nv:A->real)(ring_sub k a (ring_1 k)) <= nv p0 pow m /\
        nv(ring_sub k b (ring_0 k)) <= nv p0 pow m /\
        nv(ring_sub k c (ring_0 k)) <= nv p0 pow m /\
        nv(ring_sub k d (ring_1 k)) <= nv p0 pow m
        ==> weil_rep (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                      psi:A->complex,mu:B measure_space)
                     (ring_mat2 a b c d) f = f`
   (LABEL_TAC "c1") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
    SUBGOAL_THEN
     `ring_sub k b (ring_0 k):A = b /\ ring_sub k c (ring_0 k) = c`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
    MP_TAC(wrep_spec WREP_NV_NEAR_1 [`a:A`; `m:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) (ring_div k b a) f = f`
    ASSUME_TAC THENL
     [MATCH_MP_TAC WREP_N_FIXED THEN
      MAP_EVERY EXISTS_TAC
       [`n:int`; `top:B topology`;
        `weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                    psi:A->complex,mu:B measure_space) (--i)`;
        `&m:int`; `&2 * --i:int`] THEN
      ASM_REWRITE_TAC[REAL_ZPOW_NUM] THEN REPEAT CONJ_TAC THENL
       [SIMP_TAC[weil_ball; IN_ELIM_THM];
        RING_CARRIER_TAC;
        SUBGOAL_THEN `(nv:A->real) (ring_div k b a) = nv b`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; REAL_DIV_1]; ASM_REWRITE_TAC[]];
        ASM_INT_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `weil_d (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) a f = f`
    ASSUME_TAC THENL
     [MATCH_MP_TAC WREP_D_FIXED THEN
      MAP_EVERY EXISTS_TAC
       [`n:int`; `top:B topology`; `i:int`; `j:int`; `m:num`] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "eta1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `(nv:A->real) p0 pow m` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) (ring_neg k (ring_div k c a))
             (weil_w (k,l,h,nv,p0,psi,mu) f) =
      weil_w (k,l,h,nv,p0,psi,mu) f`
    ASSUME_TAC THENL
     [MATCH_MP_TAC WREP_N_FIXED THEN
      MAP_EVERY EXISTS_TAC
       [`n:int`; `top:B topology`;
        `weil_dual (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                    psi:A->complex,mu:B measure_space)
                   (weil_ball (k,l,h,nv,p0,psi,mu) j)`;
        `&m:int`; `--(&2 * j) - &2 * n - &c0:int`] THEN
      ASM_REWRITE_TAC[REAL_ZPOW_NUM] THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC WREP_W_SUPPORT THEN
        MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `j:int`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
         [POP_ASSUM MP_TAC THEN SIMP_TAC[weil_dual; IN_ELIM_THM];
          USE_THEN "dual" (fun th ->
            MATCH_MP_TAC(el 8 (CONJUNCTS(SPEC `j:int` th)))) THEN
          ASM_REWRITE_TAC[]];
        RING_CARRIER_TAC;
        SUBGOAL_THEN `(nv:A->real) (ring_neg k (ring_div k c a)) = nv c`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_DIV; ABSOLUTE_VALUE_DIV;
                       REAL_DIV_1];
          ASM_REWRITE_TAC[]];
        ASM_INT_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,
                     psi:A->complex,mu:B measure_space)
                    (weil_w (k,l,h,nv,p0,psi,mu) f)`
    ASSUME_TAC THENL
     [WREP_FACT_TAC WREP_CLOSED (fun th ->
        MATCH_MP_TAC(el 2 (CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k) IN
      group_carrier(special_linear_group (k:A ring)) /\
      ring_mat2 (ring_0 k) (ring_neg k (ring_1 k)) (ring_1 k) (ring_0 k) IN
      group_carrier(special_linear_group k) /\
      ring_mat2 (ring_1 k) (ring_div k b a) (ring_0 k) (ring_1 k) IN
      group_carrier(special_linear_group k) /\
      ring_mat2 (ring_1 k) (ring_neg k (ring_div k c a)) (ring_0 k)
                (ring_1 k) IN
      group_carrier(special_linear_group k) /\
      ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a) IN
      group_carrier(special_linear_group k)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN WREP_SL2_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:A`]
      WREP_SL2_IWAHORI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `ring_div k c a:A`]
      RING_MAT2_LOWER_UNIPOTENT_WEYL) THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `weil_rep (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
                mu:B measure_space)
        (ring_matrix_mul k
          (ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a))
          (ring_mat2 (ring_1 k) (ring_div k b a) (ring_0 k) (ring_1 k))) f =
      f`
    ASSUME_TAC THENL
     [USE_THEN "rm" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC lhand) THEN
      USE_THEN "rn" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC lhand) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "rd" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC lhand) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "rm" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC lhand) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rm" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC lhand) THEN
    USE_THEN "rm" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC (rand o lhand)) THEN
    USE_THEN "rw" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC lhand) THEN
    USE_THEN "rn" (WREP_COND_REWRITE_TAC WREP_REP_SIDE_TAC lhand) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rw" (MP_TAC o SPEC `f:B->complex`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "rm" (MP_TAC o SPECL
     [`ring_mat2 (ring_0 k) (ring_neg k (ring_1 k)) (ring_1 k)
                 (ring_0 k):A^2^2`;
      `ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k))
                 (ring_0 k):A^2^2`;
      `f:B->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k
        (ring_mat2 (ring_0 k) (ring_neg k (ring_1 k)) (ring_1 k) (ring_0 k))
        (ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k))
                   (ring_0 k)):A^2^2 =
      ring_matrix_1 k`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_MATRIX_1_MAT2] THEN WREP_MAT2_MUL_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN WREP_FIELD_TAC;
      USE_THEN "r1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_RING_MAT2] THEN
    REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT; ARITH_EQ] THEN
    USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "c2" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the pairs *)
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `t:B`] THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT; ARITH_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier k /\ b IN ring_carrier k /\
    c IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k b (ring_0 k):A = b /\ ring_sub k c (ring_0 k) = c`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k a d) (ring_mul k b c) =
    algebra_norm (k,l) (h:A->B) t`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                                "ring_matrix_det")) (concl th))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_DET_MAT2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(wrep_spec WREP_NEAR_1
   [`a:A`; `b:A`; `c:A`; `d:A`; `algebra_norm (k,l) (h:A->B) t`;
    `m:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_binary "real_le" (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    STRIP_TAC] THEN
  WREP_FACT_TAC WEIL_BALL_LATTICE (fun th ->
    MP_TAC(SPEC `t:B` (el 7 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(wrep_spec WREP_PAIR_MAT2 [`a:A`; `b:A`; `c:A`; `d:A`; `t:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "c1" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o rand o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_binary "real_le" (concl th)))) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_MUL; RING_INV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[SQRT_1; COMPLEX_MUL_LID] THEN
    USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN USE_THEN "f0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

the_interface := weilrep_saved_interface;;
