(* ========================================================================= *)
(* cbd_inert_hecke.ml -- the spherical Hecke algebra of GL2 in the proof of  *)
(* the fundamental lemma at an inert unramified place (Langlands-Tunnell):   *)
(* constant terms of the basis, the fixed point formula, the base change     *)
(* homomorphism. Setting: a plain datum (R,K,h,p) of cbd_inert_defs.ml (a    *)
(* discrete valuation ring R with field of fractions K through h, an         *)
(* irreducible p, finite residue field with q elements), G = GL2(K), U the   *)
(* image of GL2(R); T = the indicator of U diag(p,1) U, the indicators       *)
(* e(m,r) of U diag(p^m,p^r) U (m <= r) are the basis of the Hecke functions *)
(* (localgl2.ml); CT = gl2_hecke_constant_term K U (h p) r0.                 *)
(*                                                                           *)
(* Main theorems (the statements that cbd_inert_matching.ml uses):           *)
(*  GL2_HECKE_CONSTANT_TERM_BASIS   CT(e(m,r)) (a,b) = 0 unless a + b =      *)
(*      m + r and m <= a <= r, and then 1 (a = m), q^(r-m) (a = r),          *)
(*      (q-1) q^(a-m-1) (else); any coefficient ring.                        *)
(*  GL2_TWISTED_FIXED_POINT_FORMULA, GL2_FIXED_POINT_FORMULA   for an        *)
(*      automorphism of the tree with a finite nonempty fixed set (N         *)
(*      vertices) or with an inverted edge (N = 0), det of valuation k: the  *)
(*      sum over the Cartan cells (m,r), m + r = k, of (number of vertices   *)
(*      displaced by r - m) * psi(diag(p^m,p^r)) is                          *)
(*      gl2_fixed_point_sum r0 k N (CT psi).                                 *)
(*  GL2_FIXED_POINT_SUM_DILATE, GL2_FIXED_POINT_SUM_VANISH   the fixed       *)
(*      point sum when the exponents are multiplied by n.                    *)
(*  GL2_HECKE_BASE_CHANGE   for two plain data with q' = q^n: a map b of the *)
(*      Hecke functions (complex coefficients) of the upper datum to those   *)
(*      of the lower one, additive, linear, multiplicative, unit to unit,    *)
(*      b T' = pw n (the n-th power sum of the Satake parameters), b R' =    *)
(*      the indicator of the scalar p^n, CT(b f)(n a,n c) = CT'(f)(a,c) and  *)
(*      CT(b f) = 0 off (nZ)^2.                                              *)
(*                                                                           *)
(* Method. The constant term is the map S of GL2_EXISTS_HECKE_SATAKE_ALGHOM  *)
(* (localgl2.ml): additive, linear, multiplicative for the convolution on    *)
(* Z^2, with known values at 1, T and R = the indicator of the scalar p      *)
(* (CBDH_CONSTANT_TERM_CLAUSES). The indicators E(N) of diag(1,p^N) satisfy  *)
(* T * E(N+1) = E(N+2) + (q + [N = 0]) R * E(N)                              *)
(* (GL2_HECKE_INDICATOR_DIAG_PI_MUL_DIAG_POW); the constant term turns this  *)
(* into a recursion which the closed formula satisfies                       *)
(* (CBDH_BASIS_COEFF_ARITH), and e(m,r) = R^m * E(r-m). No coset is counted. *)
(* The fixed point formula: both sides are additive and linear in psi, so by *)
(* the basis theorem (CBDH_GL2_HECKE_LINEAR_EQ) it is enough to take psi =   *)
(* e(m,r); there the left side is the number of vertices displaced by r - m  *)
(* (the spheres of bruhat_tits_fixed.ml, bruhat_tits_actions.ml and the      *)
(* parities), the right side a geometric sum of the closed formula           *)
(* (CBDH_FIXED_POINT_SUM_COEFF). The homomorphism b is the map of the        *)
(* universal property GL2_EXISTS_UNIQUE_ALGHOM_HECKE_INDICATOR_EQ with       *)
(* target the ring of Hecke functions of the lower datum (the new constant   *)
(* hecke_function_ring); its constant terms are computed on the basis by an  *)
(* induction along the recursion above on both sides (no evaluation          *)
(* homomorphisms, no group ring of Z^2) and in general by linearity.         *)
(*                                                                           *)
(* The lemmas of the first section are general.                              *)
(* ========================================================================= *)

let cbd_inert_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "FLT/lattice_unit_orbital.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;
type_invention_error := true;;

let cbd_inert_hecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tactics: linear arithmetic from the assumptions that speak only of        *)
(* integers and natural numbers (resp. only of natural numbers), and the     *)
(* evaluation of a conditional whose condition is decided in that way.       *)
(* ------------------------------------------------------------------------- *)

let CBDH_HAS_INT tm = can (find_term (fun t -> type_of t = `:int`)) tm;;

let CBDH_INT_ARITH_TAC : tactic =
  fun (asl,w) ->
    let ok tm =
      forall (fun v -> let ty = type_of v in ty = `:int` || ty = `:num`)
             (frees tm) &&
      not(is_forall tm) && CBDH_HAS_INT tm in
    (MAP_EVERY (MP_TAC o snd) (filter (ok o concl o snd) asl) THEN
     INT_ARITH_TAC) (asl,w);;

let CBDH_NUM_ARITH_TAC : tactic =
  fun (asl,w) ->
    let ok tm =
      forall (fun v -> type_of v = `:num`) (frees tm) &&
      not(is_forall tm) && not(CBDH_HAS_INT tm) in
    (MAP_EVERY (MP_TAC o snd) (filter (ok o concl o snd) asl) THEN
     ARITH_TAC) (asl,w);;

let CBDH_COND_ARITH_TAC : tactic =
  fun (asl,w) ->
    let fvs = frees w in
    let conds = rev(find_terms
      (fun t -> is_cond t && subset (frees(fst(dest_cond t))) fvs) w) in
    let try_cond t =
      let p = fst(dest_cond t) in
      let prover =
        if CBDH_HAS_INT p then CBDH_INT_ARITH_TAC else CBDH_NUM_ARITH_TAC in
      (SUBGOAL_THEN p ASSUME_TAC THENL
        [prover; POP_ASSUM(fun th -> REWRITE_TAC[EQT_INTRO th])]) ORELSE
      (SUBGOAL_THEN (mk_neg p) ASSUME_TAC THENL
        [prover; POP_ASSUM(fun th -> REWRITE_TAC[EQF_INTRO th])]) in
    FIRST (map try_cond conds) (asl,w);;

(* COMPLEX_RING after generalizing, in the complex equations of the goal,    *)
(* the maximal subterms that are not sums, products, negations, powers with  *)
(* a numeral exponent or rational constants (COMPLEX_RING itself fails on    *)
(* conditionals with an equation inside and on variable exponents).          *)
let CBDH_COMPLEX_RING_TAC : tactic =
  let binops = map (fun t -> rator(rator t))
    [`(x:complex) + y`; `(x:complex) - y`; `(x:complex) * y`]
  and neg_tm = rator `--(x:complex)`
  and pow_tm = rator(rator `(x:complex) pow n`)
  and cx_tm = `Cx` in
  fun (asl,w) ->
    let rec atoms t acc =
      match t with
        Comb(Comb(op,l),r) when mem op binops -> atoms l (atoms r acc)
      | Comb(op,l) when op = neg_tm -> atoms l acc
      | Comb(Comb(op,l),n) when op = pow_tm && is_numeral n -> atoms l acc
      | Comb(op,r) when op = cx_tm && is_ratconst r -> acc
      | _ -> if is_var t then acc else insert t acc in
    let rec eqs t acc =
      match t with
        Comb(Comb(Const("=",_),l),r) when type_of l = `:complex` ->
          atoms l (atoms r acc)
      | Comb(l,r) -> eqs l (eqs r acc)
      | Abs(_,b) -> eqs b acc
      | _ -> acc in
    let rec size t =
      match t with
        Comb(l,r) -> size l + size r
      | Abs(_,b) -> 1 + size b
      | _ -> 1 in
    let ats = sort (fun s t -> size s >= size t) (eqs w []) in
    (MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t))) ats THEN
     CONV_TAC COMPLEX_RING) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Sums over an arbitrary index set of functions with finite support.        *)
let CBDH_RING_SUM_ADD_FINITE_SUPPORT = prove
 (`!(r:A ring) (f:K->A) (g:K->A) s.
        FINITE {x | x IN s /\ ~(f x = ring_0 r)} /\
        FINITE {x | x IN s /\ ~(g x = ring_0 r)} /\
        (!x. x IN s ==> f x IN ring_carrier r /\ g x IN ring_carrier r)
        ==> ring_sum r s (\x. ring_add r (f x) (g x)) =
            ring_add r (ring_sum r s f) (ring_sum r s g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?t. FINITE(t:K->bool) /\ t SUBSET s /\
        (!x. x IN s /\ ~(x IN t)
             ==> (f:K->A) x = ring_0 r /\ (g:K->A) x = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `{x:K | x IN s /\ ~((f:K->A) x = ring_0 r)} UNION
      {x | x IN s /\ ~((g:K->A) x = ring_0 r)}` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ff:K->A. (!x. x IN s /\ ~(x IN t) ==> ff x = ring_0 r)
              ==> ring_sum r s ff = ring_sum r t ff`
  (fun th -> MP_TAC(ISPEC `\x. ring_add r ((f:K->A) x) (g x)` th) THEN
             MP_TAC(ISPEC `f:K->A` th) THEN MP_TAC(ISPEC `g:K->A` th))
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_0] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC RING_SUM_ADD THEN ASM SET_TAC[]);;

let CBDH_RING_SUM_LMUL_FINITE_SUPPORT = prove
 (`!(r:A ring) (f:K->A) c s.
        c IN ring_carrier r /\
        FINITE {x | x IN s /\ ~(f x = ring_0 r)} /\
        (!x. x IN s ==> f x IN ring_carrier r)
        ==> ring_sum r s (\x. ring_mul r c (f x)) =
            ring_mul r c (ring_sum r s f)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = {x:K | x IN s /\ ~((f:K->A) x = ring_0 r)}` THEN
  SUBGOAL_THEN
   `(t:K->bool) SUBSET s /\
    (!x. x IN s /\ ~(x IN t) ==> (f:K->A) x = ring_0 r)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r s (\x. ring_mul r c ((f:K->A) x)) =
    ring_sum r t (\x. ring_mul r c (f x)) /\
    ring_sum r s (f:K->A) = ring_sum r t f`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* A sum over all indices against a function supported at one or at two      *)
(* points (the convolution with a monomial or a binomial).                   *)
let CBDH_RING_SUM_DELTA_MUL = prove
 (`!(r:A ring) (i:K) c (w:K->A).
        c IN ring_carrier r /\ (!j. w j IN ring_carrier r)
        ==> ring_sum r (:K)
              (\j. ring_mul r (if j = i then c else ring_0 r) (w j)) =
            ring_mul r c (w i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\j:K. ring_mul r (if j = i then c else ring_0 r) ((w:K->A) j)) =
    (\j. if j = i then ring_mul r c (w i) else ring_0 r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
    ASM_CASES_TAC `j:K = i` THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_UNIV; RING_MUL]]);;

let CBDH_RING_SUM_DELTA2_MUL = prove
 (`!(r:A ring) (i1:K) i2 c1 c2 (w:K->A).
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
        (!j. w j IN ring_carrier r)
        ==> ring_sum r (:K)
              (\j. ring_mul r
                     (ring_add r (if j = i1 then c1 else ring_0 r)
                                 (if j = i2 then c2 else ring_0 r)) (w j)) =
            ring_add r (ring_mul r c1 (w i1)) (ring_mul r c2 (w i2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!j:K. (if j = i1 then c1 else ring_0 r:A) IN ring_carrier r) /\
    (!j:K. (if j = i2 then c2 else ring_0 r:A) IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (:K)
     (\j. ring_add r
           (ring_mul r (if j = i1 then c1 else ring_0 r) ((w:K->A) j))
           (ring_mul r (if j = i2 then c2 else ring_0 r) (w j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD_RDISTRIB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j:K. ring_mul r (if j = i1 then c1 else ring_0 r) ((w:K->A) j)`;
    `\j:K. ring_mul r (if j = i2 then c2 else ring_0 r) ((w:K->A) j)`;
    `(:K)`] CBDH_RING_SUM_ADD_FINITE_SUPPORT) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `{i1:K}`; EXISTS_TAC `{i2:K}`] THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `j:K` THENL
     [ASM_CASES_TAC `j:K = i1`; ASM_CASES_TAC `j:K = i2`] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN MATCH_MP_TAC CBDH_RING_SUM_DELTA_MUL THEN
  ASM_REWRITE_TAC[]);;

(* Small facts: conditionals, a geometric sum of natural numbers in a ring,  *)
(* parity, integers.                                                         *)
let CBDH_RING_OF_NUM_COND = prove
 (`!(r:A ring) c n. (if c then ring_of_num r n else ring_0 r) IN
                    ring_carrier r`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM; RING_0]);;

let CBDH_COND_MUL = prove
 (`!(r:A ring) d n x.
        x IN ring_carrier r
        ==> (if d then ring_mul r n x else ring_0 r) =
            ring_mul r (if d then n else ring_0 r) x`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO]);;

let CBDH_RING_SUM_GEOMETRIC = prove
 (`!(r:A ring) q J.
        1 <= q
        ==> ring_sum r {j | j < J}
              (\j. ring_of_num r
                    (if j = 0 then 1 else (q - 1) * q EXP (j - 1))) =
            ring_of_num r (if J = 0 then 0 else q EXP (J - 1))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; RING_SUM_CLAUSES;
                RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `{j | j < SUC J} = J INSERT {j | j < J}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
               RING_OF_NUM] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_ADD; NOT_SUC; SUC_SUB1] THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `J = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `?l. J = SUC l` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `J - 1` THEN CBDH_NUM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1; EXP] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(el 2 (CONJUNCTS MULT_CLAUSES))] THEN
  REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CBDH_NUM_ARITH_TAC);;

let CBDH_INT_2_DIVIDES_DOUBLE_ADD = prove
 (`!m i. (&2:int) divides m + (m + &i) <=> EVEN i`,
  REWRITE_TAC[INT_2_DIVIDES_ADD; TAUT `(p <=> (p <=> q)) <=> q`;
              GSYM num_divides; DIVIDES_2]);;

let CBDH_INT_SUB1_EQ = prove
 (`!(x:int) j. x - &1 = &j <=> x = &(j + 1)`,
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let CBDH_INT_DIVIDES_0_REFL = prove
 (`(!n:int. n divides &0) /\ (!n:int. n divides n)`,
  REWRITE_TAC[int_divides] THEN CONJ_TAC THEN GEN_TAC THENL
   [EXISTS_TAC `&0:int`; EXISTS_TAC `&1:int`] THEN
  INT_ARITH_TAC);;

let CBDH_COND_CX_MUL = prove
 (`!c v. (if c then v else Cx(&0)) = (if c then Cx(&1) else Cx(&0)) * v`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]);;

(* Hecke functions of a pair (G,u): values, the zero function, finite        *)
(* linear combinations, linear functionals on them.                          *)
let CBDH_HECKE_FUNCTIONS_IN_CARRIER = prove
 (`!(G:A group) (u:A->bool) (r0:X ring) f x.
        f IN hecke_functions G u r0 ==> f x IN ring_carrier r0`,
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_SIMP_TAC[RING_0]);;

let CBDH_HECKE_FUNCTIONS_0 = prove
 (`!(G:A group) (u:A->bool) (r0:X ring).
        (\x. ring_0 r0) IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM; RING_0] THEN
  MATCH_MP_TAC(MESON[FINITE_EMPTY]
   `s = {} ==> FINITE(s:(A->bool)->bool)`) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]);;

let CBDH_HECKE_FUNCTIONS_NEG = prove
 (`!(G:A group) (u:A->bool) (r0:X ring) f.
        f IN hecke_functions G u r0
        ==> (\x. ring_neg r0 (f x)) IN hecke_functions G u r0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. ring_neg r0 ((f:A->X) x)) =
    (\x. ring_mul r0 (ring_neg r0 (ring_1 r0)) (f x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    SUBGOAL_THEN `(f:A->X) x IN ring_carrier r0` ASSUME_TAC THENL
     [ASM_MESON_TAC[CBDH_HECKE_FUNCTIONS_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
    MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN
    ASM_SIMP_TAC[RING_NEG; RING_1]]);;

let CBDH_HECKE_FUNCTIONS_RING_SUM = prove
 (`!(G:A group) (u:A->bool) (r0:X ring) (s:K->bool) (c:K->X) (e:K->A->X).
        FINITE s /\
        (!i. i IN s
             ==> c i IN ring_carrier r0 /\ e i IN hecke_functions G u r0)
        ==> (\x. ring_sum r0 s (\i. ring_mul r0 (c i) (e i x))) IN
            hecke_functions G u r0`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; CBDH_HECKE_FUNCTIONS_0] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:K->X`; `e:K->A->X`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. (e:K->A->X) i x IN ring_carrier r0` ASSUME_TAC THENL
   [ASM_SMT_TAC[CBDH_HECKE_FUNCTIONS_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. ring_sum r0 (i INSERT s)
            (\j:K. ring_mul r0 ((c:K->X) j) ((e:K->A->X) j x))) =
    (\x. ring_add r0 (ring_mul r0 (c i) (e i x))
                     (ring_sum r0 s (\j. ring_mul r0 (c j) (e j x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC HECKE_FUNCTIONS_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CBDH_HECKE_LINEAR_RING_SUM = prove
 (`!(G:A group) (u:A->bool) (r0:X ring) (L:(A->X)->X)
    (s:K->bool) (c:K->X) (e:K->A->X).
        (!f1 f2. f1 IN hecke_functions G u r0 /\
                 f2 IN hecke_functions G u r0
                 ==> L(\x. ring_add r0 (f1 x) (f2 x)) =
                     ring_add r0 (L f1) (L f2)) /\
        (!a f. a IN ring_carrier r0 /\ f IN hecke_functions G u r0
               ==> L(\x. ring_mul r0 a (f x)) = ring_mul r0 a (L f)) /\
        (!f. f IN hecke_functions G u r0 ==> L f IN ring_carrier r0) /\
        FINITE s /\
        (!i. i IN s
             ==> c i IN ring_carrier r0 /\ e i IN hecke_functions G u r0)
        ==> L(\x. ring_sum r0 s (\i. ring_mul r0 (c i) (e i x))) =
            ring_sum r0 s (\i. ring_mul r0 (c i) (L(e i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2
   (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "car") MP_TAC))) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`e:K->A->X`; `c:K->X`; `s:K->bool`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM_CLAUSES] THEN
    REMOVE_THEN "mul" (MP_TAC o SPECL
     [`ring_0 r0:X`; `(\x. ring_0 r0):A->X`]) THEN
    REMOVE_THEN "car" (MP_TAC o SPEC `(\x. ring_0 r0):A->X`) THEN
    REWRITE_TAC[CBDH_HECKE_FUNCTIONS_0; RING_0] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:K->X`; `e:K->A->X`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. (e:K->A->X) i x IN ring_carrier r0` ASSUME_TAC THENL
   [ASM_SMT_TAC[CBDH_HECKE_FUNCTIONS_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. ring_sum r0 (i INSERT s)
            (\j:K. ring_mul r0 ((c:K->X) j) ((e:K->A->X) j x))) =
    (\x. ring_add r0 (ring_mul r0 (c i) (e i x))
                     (ring_sum r0 s (\j. ring_mul r0 (c j) (e j x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`(\x. ring_mul r0 ((c:K->X) i) ((e:K->A->X) i x)):A->X`;
    `(\x. ring_sum r0 s
           (\j:K. ring_mul r0 ((c:K->X) j) ((e:K->A->X) j x))):A->X`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_RING_SUM THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(L:(A->X)->X) ((e:K->A->X) i) IN ring_carrier r0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "mul" (MP_TAC o SPECL [`(c:K->X) i`; `(e:K->A->X) i`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:K->X`; `e:K->A->X`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL]);;

let CBDH_HECKE_LINEAR_EQ_SPAN = prove
 (`!(G:A group) (u:A->bool) (r0:X ring) (L1:(A->X)->X) (L2:(A->X)->X)
    (s0:K->bool) (e:K->A->X) (c:K->X) f.
        (!f1 f2. f1 IN hecke_functions G u r0 /\
                 f2 IN hecke_functions G u r0
                 ==> L1(\x. ring_add r0 (f1 x) (f2 x)) =
                     ring_add r0 (L1 f1) (L1 f2)) /\
        (!a f. a IN ring_carrier r0 /\ f IN hecke_functions G u r0
               ==> L1(\x. ring_mul r0 a (f x)) = ring_mul r0 a (L1 f)) /\
        (!f. f IN hecke_functions G u r0 ==> L1 f IN ring_carrier r0) /\
        (!f1 f2. f1 IN hecke_functions G u r0 /\
                 f2 IN hecke_functions G u r0
                 ==> L2(\x. ring_add r0 (f1 x) (f2 x)) =
                     ring_add r0 (L2 f1) (L2 f2)) /\
        (!a f. a IN ring_carrier r0 /\ f IN hecke_functions G u r0
               ==> L2(\x. ring_mul r0 a (f x)) = ring_mul r0 a (L2 f)) /\
        (!f. f IN hecke_functions G u r0 ==> L2 f IN ring_carrier r0) /\
        (!i. i IN s0 ==> e i IN hecke_functions G u r0) /\
        (!i. i IN s0 ==> L1(e i) = L2(e i)) /\
        (!i. c i IN ring_carrier r0) /\
        (!i. ~(i IN s0) ==> c i = ring_0 r0) /\
        FINITE {i | ~(c i = ring_0 r0)} /\
        f = (\x. ring_sum r0 s0 (\i. ring_mul r0 (c i) (e i x)))
        ==> L1 f = L2 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `t = {i:K | ~((c:K->X) i = ring_0 r0)}` THEN
  SUBGOAL_THEN `(t:K->bool) SUBSET s0` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:K. i IN t
          ==> (c:K->X) i IN ring_carrier r0 /\
              (e:K->A->X) i IN hecke_functions G u r0`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `f = (\x:A. ring_sum r0 t
                (\i:K. ring_mul r0 ((c:K->X) i) ((e:K->A->X) i x)))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:K` THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SMT_TAC[CBDH_HECKE_FUNCTIONS_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `r0:X ring`; `L1:(A->X)->X`;
    `t:K->bool`; `c:K->X`; `e:K->A->X`] CBDH_HECKE_LINEAR_RING_SUM) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `r0:X ring`; `L2:(A->X)->X`;
    `t:K->bool`; `c:K->X`; `e:K->A->X`] CBDH_HECKE_LINEAR_RING_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM SET_TAC[]);;

(* The Hecke functions of a commutative Hecke pair as a ring.                *)
let hecke_function_ring = new_definition
 `hecke_function_ring (G:A group) (u:A->bool) (r0:X ring) =
    ring(hecke_functions G u r0,
         (\x. ring_0 r0),
         hecke_indicator G u r0 (group_id G),
         (\f x. ring_neg r0 (f x)),
         (\f g x. ring_add r0 (f x) (g x)),
         hecke_convolution G u r0)`;;

let CBDH_HECKE_FUNCTION_RING = prove
 (`!(G:A group) (u:A->bool) (r0:X ring).
        u subgroup_of G /\
        (!f1 f2. f1 IN hecke_functions G u r0 /\
                 f2 IN hecke_functions G u r0
                 ==> hecke_convolution G u r0 f1 f2 =
                     hecke_convolution G u r0 f2 f1)
        ==> ring_carrier(hecke_function_ring G u r0) =
            hecke_functions G u r0 /\
            ring_0(hecke_function_ring G u r0) = (\x. ring_0 r0) /\
            ring_1(hecke_function_ring G u r0) =
            hecke_indicator G u r0 (group_id G) /\
            ring_neg(hecke_function_ring G u r0) =
            (\f x. ring_neg r0 (f x)) /\
            ring_add(hecke_function_ring G u r0) =
            (\f g x. ring_add r0 (f x) (g x)) /\
            ring_mul(hecke_function_ring G u r0) =
            hecke_convolution G u r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  PURE_REWRITE_TAC[hecke_function_ring] THEN
  MAP_EVERY ABBREV_TAC
   [`z0:X = ring_0 r0`; `ng:X->X = ring_neg r0`; `ad:X->X->X = ring_add r0`]
       THEN
  PURE_REWRITE_TAC
   [GSYM PAIR_EQ; ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul;
    BETA_THM; PAIR] THEN
  PURE_REWRITE_TAC[GSYM(CONJUNCT2 ring_tybij)] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(rand(concl th))))) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(f:A->X) x. f IN hecke_functions G u r0 ==> f x IN ring_carrier r0`
  ASSUME_TAC THENL
   [MESON_TAC[CBDH_HECKE_FUNCTIONS_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CBDH_HECKE_FUNCTIONS_0];
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:X ring`; `group_id G:A`]
      HECKE_INDICATOR_CENTRAL_UNIT) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_NEG THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_FUNCTIONS_ADD THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS
        THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_ADD_ASSOC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_ADD_LZERO THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_ADD_LNEG THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_ASSOC THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_LID THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_RADD THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The plain datum (R,K,h,p): facts used throughout.                         *)
(* ------------------------------------------------------------------------- *)

let CBDH_GL2_SETUP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> field K /\ ring_homomorphism (R,K) h /\
            h p IN ring_carrier K /\ ~(h p = ring_0 K) /\
            ring_unit K (h p) /\ ~(ring_1 K = ring_0 K) /\
            (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                subgroup_of (general_linear_group (K:A ring):(A^2^2)group) /\
            (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) IN group_carrier
                (general_linear_group K) /\
            (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) IN group_carrier
                (general_linear_group K) /\
            (ring_mat2 (h p) (ring_0 K) (ring_0 K) (h p)) IN group_carrier
                (general_linear_group K) /\
            (!n. (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (ring_pow K (h p)
                (n))) IN group_carrier (general_linear_group K)) /\
            (!x. x IN group_carrier (general_linear_group K)
                 ==> group_mul (general_linear_group K) (ring_mat2 (h p)
                     (ring_0 K) (ring_0 K) (h p)) x = group_mul
                     (general_linear_group K) x (ring_mat2 (h p) (ring_0 K)
                     (ring_0 K) (h p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 (K:A ring) = ring_0 K)` ASSUME_TAC THENL
   [UNDISCH_TAC `field (K:A ring)` THEN SIMP_TAC[field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`] GL2_SATAKE_DIAG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0;
                 RING_UNIT_POW]]);;

let CBDH_GL2_HECKE_INDICATOR = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) (g:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\ g
            IN group_carrier (general_linear_group K)
        ==> (hecke_indicator (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0 (g)) IN
            (hecke_functions (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
    ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM];
    MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[]]);;

let CBDH_GL2_HECKE_FUNCTION_RING = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (r0:X ring).
        DVR R /\ field_of_fractions (R,K) h
        ==> ring_carrier(hecke_function_ring (general_linear_group (K:A
            ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) r0)
            = (hecke_functions (general_linear_group (K:A ring):(A^2^2)group)
            (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            (r0:X ring)) /\
            ring_0(hecke_function_ring (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                r0) =
            (\x:A^2^2. ring_0 r0) /\
            ring_1(hecke_function_ring (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                r0) = (hecke_indicator (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                (r0:X ring) ((group_id (general_linear_group (K:A
                ring):(A^2^2)group)))) /\
            ring_neg(hecke_function_ring (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                r0) =
            (\f (x:A^2^2). ring_neg r0 (f x)) /\
            ring_add(hecke_function_ring (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                r0) =
            (\f g (x:A^2^2). ring_add r0 (f x) (g x)) /\
            ring_mul(hecke_function_ring (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                r0) = (hecke_convolution (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                (r0:X ring))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDH_HECKE_FUNCTION_RING THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
    ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GL2_LOCAL_HECKE_MUL_COMM THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The constant term: the clauses of GL2_EXISTS_HECKE_SATAKE_ALGHOM for the  *)
(* constant gl2_hecke_constant_term.                                         *)
(* ------------------------------------------------------------------------- *)

let CBDH_CONSTANT_TERM_IN_CARRIER = prove
 (`!(K:A ring) (U:A^2^2->bool) x (r0:X ring) f mn.
        gl2_hecke_constant_term K U x r0 f mn IN ring_carrier r0`,
  REWRITE_TAC[gl2_hecke_constant_term; RING_SUM]);;

let CBDH_CONSTANT_TERM_CLAUSES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> (!(f:A^2^2->X).
                f IN (hecke_functions (general_linear_group K) (IMAGE
                    (ring_matrix_map h) (group_carrier(general_linear_group
                    R))) r0) ==> FINITE {mn | ~((gl2_hecke_constant_term K
                    (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) (h p) r0 (f)) mn =
                    ring_0 r0)}) /\
            (!(f:A^2^2->X) g mn.
                f IN (hecke_functions (general_linear_group K) (IMAGE
                    (ring_matrix_map h) (group_carrier(general_linear_group
                    R))) r0) /\ g IN (hecke_functions (general_linear_group K)
                    (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) r0)
                ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) (h p) r0 (\z.
                    ring_add r0 (f z) (g z))) mn =
                    ring_add r0 ((gl2_hecke_constant_term K (IMAGE
                        (ring_matrix_map h) (group_carrier(general_linear_group
                        R))) (h p) r0 (f)) mn) ((gl2_hecke_constant_term K
                        (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R))) (h p) r0 (g))
                        mn)) /\
            (!c (f:A^2^2->X) mn.
                c IN ring_carrier r0 /\ f IN (hecke_functions
                    (general_linear_group K) (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) r0)
                ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) (h p) r0 (\z.
                    ring_mul r0 c (f z))) mn =
                    ring_mul r0 c ((gl2_hecke_constant_term K (IMAGE
                        (ring_matrix_map h) (group_carrier(general_linear_group
                        R))) (h p) r0 (f)) mn)) /\
            (!(f:A^2^2->X) g m n.
                f IN (hecke_functions (general_linear_group K) (IMAGE
                    (ring_matrix_map h) (group_carrier(general_linear_group
                    R))) r0) /\ g IN (hecke_functions (general_linear_group K)
                    (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) r0)
                ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group R))) (h p) r0
                    ((hecke_convolution (general_linear_group K) (IMAGE
                    (ring_matrix_map h) (group_carrier(general_linear_group
                    R))) r0) f g)) (m,n) =
                    ring_sum r0 (:int#int)
                     (\ij. ring_mul r0 ((gl2_hecke_constant_term K (IMAGE
                         (ring_matrix_map h)
                         (group_carrier(general_linear_group R))) (h p) r0 (f))
                         ij)
                             ((gl2_hecke_constant_term K (IMAGE
                                 (ring_matrix_map h)
                                 (group_carrier(general_linear_group R))) (h p)
                                 r0 (g)) (m - FST ij,n - SND ij)))) /\
            (!m n. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group R))) (h p) r0
                ((hecke_indicator (general_linear_group K) (IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
                ((group_id (general_linear_group K)))))) (m,n) =
                   if m = &0 /\ n = &0 then ring_1 r0 else ring_0 r0) /\
            (!m n. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group R))) (h p) r0
                ((hecke_indicator (general_linear_group K) (IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
                ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)))))) (m,n) =
                   if m = &1 /\ n = &0 then ring_of_num r0
                       (CARD(ring_carrier(quotient_ring R (ideal_generated R
                       {p}))))
                   else if m = &0 /\ n = &1 then ring_1 r0 else ring_0 r0) /\
            (!m n. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group R))) (h p) r0
                ((hecke_indicator (general_linear_group K) (IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
                ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (h p)))))) (m,n) =
                   if m = &1 /\ n = &1 then ring_1 r0 else ring_0 r0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    GL2_EXISTS_HECKE_SATAKE_ALGHOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sat:(A^2^2->X)->int#int->X`
   (CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "s2")
   (CONJUNCTS_THEN2 (LABEL_TAC "s3") (CONJUNCTS_THEN2 (LABEL_TAC "s4")
   (CONJUNCTS_THEN2 (LABEL_TAC "s5") (CONJUNCTS_THEN2 (LABEL_TAC "s6")
   (LABEL_TAC "s7")))))))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!f:A^2^2->X. f IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring))
                 ==> (sat:(A^2^2->X)->int#int->X) f = (gl2_hecke_constant_term
                     (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
                     (group_carrier(general_linear_group (R:B
                     ring):(B^2^2)group))) ((h:B->A) (p:B)) (r0:X ring) (f))`
  (LABEL_TAC "S") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; gl2_hecke_constant_term] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "s1" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) (r0:X ring) ((group_id (general_linear_group (K:A
       ring):(A^2^2)group)))) IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring)) /\ (hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring) ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A
       ring)) (ring_1 (K:A ring))))) IN (hecke_functions (general_linear_group
       (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring)) /\ (hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring) ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A
       ring)) ((h:B->A) (p:B))))) IN (hecke_functions (general_linear_group
       (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:A^2^2->X` THEN DISCH_TAC THEN
    REMOVE_THEN "s2" (MP_TAC o SPEC `f:A^2^2->X`) THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\z. ring_add r0 ((f:A^2^2->X) z) (g z)) IN (hecke_functions
        (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_FUNCTIONS_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "s3" (MP_TAC o SPECL [`f:A^2^2->X`; `g:A^2^2->X`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\z. ring_mul r0 c ((f:A^2^2->X) z)) IN (hecke_functions
        (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "s4" (MP_TAC o SPECL [`c:X`; `f:A^2^2->X`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(hecke_convolution (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
        ring)) (f:A^2^2->X) g IN (hecke_functions (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
        ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "s3" (MP_TAC o SPECL [`f:A^2^2->X`; `g:A^2^2->X`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[];
    REPEAT GEN_TAC THEN REMOVE_THEN "s5" MP_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ];
    REPEAT GEN_TAC THEN REMOVE_THEN "s6" MP_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ];
    REPEAT GEN_TAC THEN REMOVE_THEN "s7" MP_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ]]);;

(* Convolution with a function whose constant term is a monomial.            *)
let CBDH_CONSTANT_TERM_CONVOLUTION_DELTA = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) (f:A^2^2->X) g i j.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\ f
            IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0) /\
            g IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0) /\
        (!a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 (f)) (a,b) =
               if a = i /\ b = j then ring_1 r0 else ring_0 r0)
        ==> !a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0
            ((hecke_convolution (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0) f
            g)) (a,b) = (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 (g)) (a - i,b -
            j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_CONSTANT_TERM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`f:A^2^2->X`; `g:A^2^2->X`; `a:int`; `b:int`] o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!ij. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) ((h:B->A)
       (p:B)) (r0:X ring) (f:A^2^2->X)) ij =
         if ij = (i,j) then ring_1 r0 else ring_0 r0`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r0:X ring`; `(i:int,j:int)`; `ring_1 r0:X`;
    `\ij:int#int. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) ((h:B->A) (p:B)) (r0:X ring) (g:A^2^2->X)) (a -
        FST ij,b - SND ij)`]
   CBDH_RING_SUM_DELTA_MUL) THEN
  REWRITE_TAC[RING_1; CBDH_CONSTANT_TERM_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
  REWRITE_TAC[CBDH_CONSTANT_TERM_IN_CARRIER]);;

(* Convolution with the indicator T of diag(p,1).                            *)
let CBDH_CONSTANT_TERM_CONVOLUTION_TP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) (g:A^2^2->X).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\ g
            IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
        ==> !a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0
            ((hecke_convolution (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
            (hecke_indicator (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0 ((ring_mat2 (h p)
            (ring_0 K) (ring_0 K) (ring_1 K)))) g)) (a,b) =
                  ring_add r0
                   (ring_mul r0 (ring_of_num r0
                       (CARD(ring_carrier(quotient_ring R (ideal_generated R
                       {p}))))) ((gl2_hecke_constant_term K (IMAGE
                       (ring_matrix_map h) (group_carrier(general_linear_group
                       R))) (h p) r0 (g)) (a - &1,b)))
                   ((gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group R))) (h p) r0 (g))
                       (a,b - &1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
      (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
      (R:B ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B))
      (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring))))) IN
      (hecke_functions (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
      (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
      ring):(B^2^2)group))) (r0:X ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN EXISTS_TAC `p:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_CONSTANT_TERM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 5 (CONJUNCTS th)) THEN
    MP_TAC(SPECL [`(hecke_indicator (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
        ring) ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A
        ring)) (ring_1 (K:A ring)))))`; `g:A^2^2->X`; `a:int`; `b:int`]
                 (el 3 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!ij. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) ((h:B->A)
       (p:B)) (r0:X ring) ((hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring) ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A
       ring)) (ring_1 (K:A ring))))))) ij =
         ring_add r0
          (if ij = (&1,&0) then ring_of_num r0 (CARD(ring_carrier(quotient_ring
              (R:B ring) (ideal_generated (R:B ring) {(p:B)})))) else ring_0
              r0)
          (if ij = (&0,&1) then ring_1 r0 else ring_0 r0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
    ASM_CASES_TAC `m:int = &1` THEN ASM_CASES_TAC `n:int = &0` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN
    TRY COND_CASES_TAC THEN
    SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r0:X ring`; `(&1:int,&0:int)`; `(&0:int,&1:int)`;
    `ring_of_num r0 (CARD(ring_carrier(quotient_ring (R:B ring)
        (ideal_generated (R:B ring) {(p:B)})))):X`; `ring_1 r0:X`;
    `\ij:int#int. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) ((h:B->A) (p:B)) (r0:X ring) (g:A^2^2->X)) (a -
        FST ij,b - SND ij)`]
   CBDH_RING_SUM_DELTA2_MUL) THEN
  REWRITE_TAC[RING_1; RING_OF_NUM; CBDH_CONSTANT_TERM_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_SUB_RZERO] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
  REWRITE_TAC[CBDH_CONSTANT_TERM_IN_CARRIER]);;

(* The constant terms along a one parameter group of Hecke functions.        *)
let CBDH_CONSTANT_TERM_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring)
    (ff:int->A^2^2->X) i j.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        (!m. ff m IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0))
            /\
        (!m n. ff (m + n) = (hecke_convolution (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
            (ff m) (ff n)) /\
        (!a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 (ff (&0))) (a,b)
            =
               if a = &0 /\ b = &0 then ring_1 r0 else ring_0 r0) /\
        (!a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 (ff (&1))) (a,b)
            =
               if a = i /\ b = j then ring_1 r0 else ring_0 r0)
        ==> !m a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 (ff m)) (a,b) =
                    if a = m * i /\ b = m * j then ring_1 r0 else ring_0 r0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "o")))))))) THEN
  SUBGOAL_THEN
   `!N a b. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       ((h:B->A) (p:B)) (r0:X ring) ((ff:int->A^2^2->X) (&N))) (a,b) =
            if a = &N * i /\ b = &N * j then ring_1 r0 else ring_0 r0`
  (LABEL_TAC "pos") THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[INT_MUL_LZERO]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `&(SUC N):int = &1 + &N` SUBST1_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
      `(ff:int->A^2^2->X) (&1)`; `(ff:int->A^2^2->X) (&N)`;
      `i:int`; `j:int`]
     CBDH_CONSTANT_TERM_CONVOLUTION_DELTA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_ARITH `(a:int) - i = n * i <=> a = (&1 + n) * i`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N a b. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       ((h:B->A) (p:B)) (r0:X ring) ((ff:int->A^2^2->X) (-- &N))) (a,b) =
            if a = -- &N * i /\ b = -- &N * j
            then ring_1 r0 else ring_0 r0`
  (LABEL_TAC "neg") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
      `(ff:int->A^2^2->X) (&N)`; `(ff:int->A^2^2->X) (-- &N)`;
      `&N * i:int`; `&N * j:int`]
     CBDH_CONSTANT_TERM_CONVOLUTION_DELTA) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hom" (fun th ->
      REWRITE_TAC[GSYM(SPECL [`&N:int`; `-- &N:int`] th)]) THEN
    REWRITE_TAC[INT_ADD_RINV] THEN
    DISCH_THEN(MP_TAC o SPECL [`a + &N * i:int`; `b + &N * j:int`]) THEN
    ASM_REWRITE_TAC[INT_ARITH `((a:int) + x) - x = a`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_ARITH `(a:int) + n * i = &0 <=> a = --n * i`];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_INT_CASES] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Diagonal matrices: products with powers of the scalar matrix p.           *)
(* ------------------------------------------------------------------------- *)

let CBDH_GL2_DIAG_ZPOW_SHIFT = prove
 (`!(K:A ring) x k m n.
        field K /\ x IN ring_carrier K /\ ~(x = ring_0 K)
        ==> group_mul (general_linear_group K)
             (group_zpow (general_linear_group K)
               (ring_mat2 x (ring_0 K) (ring_0 K) x) k)
             (group_mul (general_linear_group K)
               (group_zpow (general_linear_group K)
                 (ring_mat2 x (ring_0 K) (ring_0 K) (ring_1 K)) m)
               (group_zpow (general_linear_group K)
                 (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) x) n)) =
            group_mul (general_linear_group K)
             (group_zpow (general_linear_group K)
               (ring_mat2 x (ring_0 K) (ring_0 K) (ring_1 K)) (m + k))
             (group_zpow (general_linear_group K)
               (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) x) (n + k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`] GL2_SATAKE_DIAG_POW_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nat" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`] GL2_SATAKE_DIAG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 3 (CONJUNCTS th)))) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `N:num` SUBST1_TAC)
   (SPEC `k:int` INT_IMAGE) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "nat" (MP_TAC o SPECL
   [`m + -- &N:int`; `n + -- &N:int`; `N:num`]) THEN
  REWRITE_TAC[INT_ARITH `((m:int) + --n) + n = m`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
               GROUP_MUL_LID; GROUP_ZPOW; GROUP_MUL; GROUP_INV]);;

let CBDH_GL2_DIAG_ZPOW_NAT = prove
 (`!(K:A ring) x m i.
        field K /\ x IN ring_carrier K /\ ~(x = ring_0 K)
        ==> group_mul (general_linear_group K)
             (group_zpow (general_linear_group K)
               (ring_mat2 x (ring_0 K) (ring_0 K) (ring_1 K)) m)
             (group_zpow (general_linear_group K)
               (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) x) (m + &i)) =
            group_mul (general_linear_group K)
             (group_zpow (general_linear_group K)
               (ring_mat2 x (ring_0 K) (ring_0 K) x) m)
             (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (ring_pow K x i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`; `m:int`; `&0:int`; `&i:int`]
    CBDH_GL2_DIAG_ZPOW_SHIFT) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN
  SUBST1_TAC(INT_ARITH `&i + m:int = m + &i`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`] GL2_SATAKE_DIAG_POW_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[ring_pow]);;

let CBDH_GL2_SCALAR_ZPOW_NAT = prove
 (`!(K:A ring) x n.
        field K /\ x IN ring_carrier K /\ ~(x = ring_0 K)
        ==> group_zpow (general_linear_group K)
              (ring_mat2 x (ring_0 K) (ring_0 K) x) (&n) =
            ring_mat2 (ring_pow K x n) (ring_0 K) (ring_0 K)
                      (ring_pow K x n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`] GL2_SATAKE_DIAG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`; `&n:int`; `&0:int`; `&0:int`]
    CBDH_GL2_DIAG_ZPOW_SHIFT) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`] GL2_SATAKE_DIAG_POW_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[ring_pow; GSYM RING_MATRIX_1_MAT2;
              GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ZPOW]);;

let CBDH_GL2_SCALAR_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> (!m. (group_zpow (general_linear_group K) (ring_mat2 (h p) (ring_0
            K) (ring_0 K) (h p)) (m)) IN group_carrier (general_linear_group
            K)) /\
            (!m x. x IN group_carrier (general_linear_group K)
                   ==> group_mul (general_linear_group K) (group_zpow
                       (general_linear_group K) (ring_mat2 (h p) (ring_0 K)
                       (ring_0 K) (h p)) (m)) x = group_mul
                       (general_linear_group K) x (group_zpow
                       (general_linear_group K) (ring_mat2 (h p) (ring_0 K)
                       (ring_0 K) (h p)) (m))) /\
            (!m. (hecke_indicator (general_linear_group K) (IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
                ((group_zpow (general_linear_group K) (ring_mat2 (h p) (ring_0
                K) (ring_0 K) (h p)) (m)))) IN (hecke_functions
                (general_linear_group K) (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group R))) r0)) /\
            (!m (g:A^2^2).
                g IN group_carrier (general_linear_group K)
                ==> (hecke_indicator (general_linear_group K) (IMAGE
                    (ring_matrix_map h) (group_carrier(general_linear_group
                    R))) r0 (group_mul (general_linear_group K) (group_zpow
                    (general_linear_group K) (ring_mat2 (h p) (ring_0 K)
                    (ring_0 K) (h p)) (m)) g)) =
                    (hecke_convolution (general_linear_group K) (IMAGE
                        (ring_matrix_map h) (group_carrier(general_linear_group
                        R))) r0) (hecke_indicator (general_linear_group K)
                        (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R))) r0
                        ((group_zpow (general_linear_group K) (ring_mat2 (h p)
                        (ring_0 K) (ring_0 K) (h p)) (m)))) (hecke_indicator
                        (general_linear_group K) (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R))) r0 (g))) /\
            (!m n. (hecke_indicator (general_linear_group K) (IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
                ((group_zpow (general_linear_group K) (ring_mat2 (h p) (ring_0
                K) (ring_0 K) (h p)) (m + n)))) =
                   (hecke_convolution (general_linear_group K) (IMAGE
                       (ring_matrix_map h) (group_carrier(general_linear_group
                       R))) r0) (hecke_indicator (general_linear_group K)
                       (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group R))) r0 ((group_zpow
                       (general_linear_group K) (ring_mat2 (h p) (ring_0 K)
                       (ring_0 K) (h p)) (m)))) (hecke_indicator
                       (general_linear_group K) (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group R))) r0 ((group_zpow
                       (general_linear_group K) (ring_mat2 (h p) (ring_0 K)
                       (ring_0 K) (h p)) (n)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!m. (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
      (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
      ((h:B->A) (p:B))) (m)) IN group_carrier (general_linear_group (K:A
      ring):(A^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. x IN group_carrier (general_linear_group (K:A ring):(A^2^2)group)
          ==> group_mul (general_linear_group (K:A ring):(A^2^2)group)
              (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
              (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A
              ring)) ((h:B->A) (p:B))) (m)) x = group_mul (general_linear_group
              (K:A ring):(A^2^2)group) x (group_zpow (general_linear_group (K:A
              ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A
              ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B))) (m))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m (g:A^2^2).
        g IN group_carrier (general_linear_group (K:A ring):(A^2^2)group)
        ==> (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
            (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            (r0:X ring) (group_mul (general_linear_group (K:A
            ring):(A^2^2)group) (group_zpow (general_linear_group (K:A
            ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
            (ring_0 (K:A ring)) ((h:B->A) (p:B))) (m)) g)) =
            (hecke_convolution (general_linear_group (K:A ring):(A^2^2)group)
                (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                (r0:X ring)) (hecke_indicator (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                (r0:X ring) ((group_zpow (general_linear_group (K:A
                ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A
                ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B))) (m))))
                (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
                (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                (r0:X ring) (g))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HECKE_INDICATOR_CENTRAL_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group (K:A ring):(A^2^2)group)`;
        `(ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
        ((h:B->A) (p:B)))`; `m:int`; `n:int`] GROUP_ZPOW_ADD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CBDH_CONSTANT_TERM_SCALAR_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> !m a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 ((hecke_indicator
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) r0 ((group_zpow
            (general_linear_group K) (ring_mat2 (h p) (ring_0 K) (ring_0 K) (h
            p)) (m)))))) (a,b) =
                    if a = m /\ b = m then ring_1 r0 else ring_0 r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_GL2_SCALAR_ZPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC [el 2 (CONJUNCTS th); el 4 (CONJUNCTS th)]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_CONSTANT_TERM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC [el 4 (CONJUNCTS th); el 6 (CONJUNCTS th)]) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
    `\m:int. (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
        (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
        (R:B ring):(B^2^2)group))) (r0:X ring) ((group_zpow
        (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2 ((h:B->A)
        (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))
        (m))))`; `&1:int`; `&1:int`]
   CBDH_CONSTANT_TERM_ZPOW) THEN
  ASM_REWRITE_TAC[INT_MUL_RID; GROUP_ZPOW_0] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1]);;

let CBDH_CONSTANT_TERM_CONVOLUTION_SCALAR_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) (g:A^2^2->X) m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\ g
            IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
        ==> !a b. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0
            ((hecke_convolution (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
            (hecke_indicator (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0 ((group_zpow
            (general_linear_group K) (ring_mat2 (h p) (ring_0 K) (ring_0 K) (h
            p)) (m)))) g)) (a,b) = (gl2_hecke_constant_term K (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) (h p)
            r0 (g)) (a - m,b - m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDH_CONSTANT_TERM_CONVOLUTION_DELTA THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
      CBDH_GL2_SCALAR_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
      CBDH_CONSTANT_TERM_SCALAR_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The constant terms of the basis. The indicators E(N) of diag(1,p^N)       *)
(* satisfy T * E(N+1) = E(N+2) + (q + [N = 0]) R * E(N) (localgl2.ml);       *)
(* applying the constant term gives a recursion that the closed formula      *)
(* satisfies.                                                                *)
(* ------------------------------------------------------------------------- *)

let CBDH_HECKE_DIAG_POW_RECURSION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) N.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> (hecke_convolution (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0) (hecke_indicator
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) r0 ((ring_mat2 (h p)
            (ring_0 K) (ring_0 K) (ring_1 K)))) (hecke_indicator
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) r0 ((ring_mat2 (ring_1 K)
            (ring_0 K) (ring_0 K) (ring_pow K (h p) (N + 1))))) =
            (\x. ring_add r0 ((hecke_indicator (general_linear_group K) (IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
                ((ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (ring_pow K (h p)
                (N + 2))))) x)
                   (ring_mul r0
                     (ring_of_num r0 ((CARD(ring_carrier(quotient_ring R
                         (ideal_generated R {p})))) + (if N = 0 then 1 else
                         0)))
                     ((hecke_convolution (general_linear_group K) (IMAGE
                         (ring_matrix_map h)
                         (group_carrier(general_linear_group R))) r0)
                         (hecke_indicator (general_linear_group K) (IMAGE
                         (ring_matrix_map h)
                         (group_carrier(general_linear_group R))) r0
                         ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (h p))))
                         (hecke_indicator (general_linear_group K) (IMAGE
                         (ring_matrix_map h)
                         (group_carrier(general_linear_group R))) r0
                         ((ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (ring_pow
                         K (h p) (N))))) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`; `N + 1`]
    GL2_HECKE_INDICATOR_DIAG_PI_MUL_DIAG_POW) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= N + 1`; ARITH_RULE `N + 1 = 1 <=> N = 0`;
                  ARITH_RULE `(N + 1) + 1 = N + 2`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) (r0:X ring) (ring_mat2 ((h:B->A) p) (ring_0 K)
       (ring_0 K)
                    (ring_pow K (h p) (N + 1)))) =
    (hecke_convolution (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring)) (hecke_indicator
        (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B)) (ring_0
        (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B))))) (hecke_indicator
        (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring))
        (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
        (p:B)) (N)))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`] GL2_SATAKE_DIAG_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(el 6 (CONJUNCTS th))]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_INDICATOR_CENTRAL_MUL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

let CBDH_CONSTANT_TERM_DIAG_POW_RECURSION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) N a b.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> ring_add r0 ((gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 ((hecke_indicator
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) r0 ((ring_mat2 (ring_1 K)
            (ring_0 K) (ring_0 K) (ring_pow K (h p) (N + 2))))))) (a,b))
              (ring_mul r0 (ring_of_num r0 ((CARD(ring_carrier(quotient_ring R
                  (ideal_generated R {p})))) + (if N = 0 then 1 else 0)))
                           ((gl2_hecke_constant_term K (IMAGE (ring_matrix_map
                               h) (group_carrier(general_linear_group R))) (h
                               p) r0 ((hecke_indicator (general_linear_group K)
                               (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group R))) r0
                               ((ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K)
                               (ring_pow K (h p) (N))))))) (a - &1,b - &1))) =
            ring_add r0
              (ring_mul r0 (ring_of_num r0 (CARD(ring_carrier(quotient_ring R
                  (ideal_generated R {p})))))
                           ((gl2_hecke_constant_term K (IMAGE (ring_matrix_map
                               h) (group_carrier(general_linear_group R))) (h
                               p) r0 ((hecke_indicator (general_linear_group K)
                               (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group R))) r0
                               ((ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K)
                               (ring_pow K (h p) (N + 1))))))) (a - &1,b)))
              ((gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R))) (h p) r0
                  ((hecke_indicator (general_linear_group K) (IMAGE
                  (ring_matrix_map h) (group_carrier(general_linear_group R)))
                  r0 ((ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (ring_pow K
                  (h p) (N + 1))))))) (a,b - &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!k. (hecke_indicator (general_linear_group (K:A
      ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
      (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
      ring) ((ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A
      ring)) (ring_pow (K:A ring) ((h:B->A) (p:B)) (k))))) IN (hecke_functions
      (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
      (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
      (r0:X ring))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
      (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
      (R:B ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B))
      (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B))))) IN
      (hecke_functions (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
      (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
      ring):(B^2^2)group))) (r0:X ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN EXISTS_TAC `p:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_CONSTANT_TERM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "add" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "mul" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "sc" (el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
    `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring))
        (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
        (p:B)) (N + 1)))))`] CBDH_CONSTANT_TERM_CONVOLUTION_TP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`; `N:num`]
    CBDH_HECKE_DIAG_POW_RECURSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(hecke_convolution (general_linear_group (K:A
      ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
      (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
      ring)) (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
      (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
      (R:B ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B))
      (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))))
      (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
      (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
      ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring)) (ring_0
      (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A) (p:B))
      (N))))) IN (hecke_functions (general_linear_group (K:A
      ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
      (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
      ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c:X = ring_of_num r0 ((CARD(ring_carrier(quotient_ring (R:B ring)
      (ideal_generated (R:B ring) {(p:B)})))) + (if N = 0 then 1 else 0))` THEN
  SUBGOAL_THEN `(c:X) IN ring_carrier r0` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. ring_mul r0 c ((hecke_convolution (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring)) (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
       (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
       (R:B ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B))
       (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))))
       (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring))
       (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
       (p:B)) (N))))) x)) IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC]
       THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring))
       (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
       (p:B)) (N + 2)))))`;
    `(\x. ring_mul r0 c ((hecke_convolution (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
        ring)) (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
        (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
        (R:B ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B))
        (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))))
        (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring))
        (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
        (p:B)) (N))))) x))`;
    `(a:int,b:int)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "mul" (MP_TAC o SPECL
   [`c:X`; `(hecke_convolution (general_linear_group (K:A ring):(A^2^2)group)
       (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
       (R:B ring):(B^2^2)group))) (r0:X ring)) (hecke_indicator
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       (r0:X ring) ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0
       (K:A ring)) ((h:B->A) (p:B))))) (hecke_indicator (general_linear_group
       (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring) ((ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A
       ring)) (ring_pow (K:A ring) ((h:B->A) (p:B)) (N)))))`; `(a:int,b:int)`])
       THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
    `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B)) (ring_0
        (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))))`; `(hecke_indicator
        (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring))
        (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
        (p:B)) (N)))))`; `&1:int`; `&1:int`]
    CBDH_CONSTANT_TERM_CONVOLUTION_DELTA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The closed formula satisfies the recursion.                               *)
let CBDH_BASIS_COEFF_ARITH = prove
 (`!(r0:X ring) q N a b.
        1 <= q
        ==> ring_add r0 (if (a) + (b) = &(N + 2) /\ &0 <= (a) /\ (a) <= &(N +
            2) then ring_of_num r0 (if (a) = &0 then 1 else if (a) = &(N + 2)
            then q EXP (N + 2) else (q - 1) * q EXP (num_of_int (a) - 1)) else
            ring_0 r0)
              (ring_mul r0 (ring_of_num r0 (q + (if N = 0 then 1 else 0)))
                           (if (a - &1) + (b - &1) = &(N) /\ &0 <= (a - &1) /\
                               (a - &1) <= &(N) then ring_of_num r0 (if (a -
                               &1) = &0 then 1 else if (a - &1) = &(N) then q
                               EXP (N) else (q - 1) * q EXP (num_of_int (a -
                               &1) - 1)) else ring_0 r0)) =
            ring_add r0 (ring_mul r0 (ring_of_num r0 q) (if (a - &1) + (b) =
                &(N + 1) /\ &0 <= (a - &1) /\ (a - &1) <= &(N + 1) then
                ring_of_num r0 (if (a - &1) = &0 then 1 else if (a - &1) = &(N
                + 1) then q EXP (N + 1) else (q - 1) * q EXP (num_of_int (a -
                &1) - 1)) else ring_0 r0))
                        (if (a) + (b - &1) = &(N + 1) /\ &0 <= (a) /\ (a) <=
                            &(N + 1) then ring_of_num r0 (if (a) = &0 then 1
                            else if (a) = &(N + 1) then q EXP (N + 1) else (q -
                            1) * q EXP (num_of_int (a) - 1)) else ring_0 r0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  ASSUME_TAC(SPEC `N:num` INT_POS) THEN
  ASM_CASES_TAC `a + b:int = &N + &2` THENL
   [ALL_TAC;
    REPEAT CBDH_COND_ARITH_TAC THEN
    SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_OF_NUM; RING_0]] THEN
  ASM_CASES_TAC `a:int < &0 \/ &N + &2 < a` THENL
   [REPEAT CBDH_COND_ARITH_TAC THEN
    SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_OF_NUM; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. a:int = &j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN CBDH_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j <= N + 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    CBDH_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `j = 0 \/ j = 1 \/ (2 <= j /\ j <= N) \/ (2 <= j /\ j = N + 1) \/
    (2 <= j /\ j = N + 2)`
  MP_TAC THENL [CBDH_NUM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [(* j = 0 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REPEAT CBDH_COND_ARITH_TAC THEN
    SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_OF_NUM;
             RING_0];
    (* j = 1 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_CASES_TAC `N = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REPEAT CBDH_COND_ARITH_TAC THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM; GSYM RING_OF_NUM_MUL;
                  GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[EXP; EXP_1; MULT_CLAUSES] THEN CBDH_NUM_ARITH_TAC;
      SUBGOAL_THEN `&1:int <= &N` ASSUME_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_LE] THEN CBDH_NUM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CBDH_COND_ARITH_TAC THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM; GSYM RING_OF_NUM_MUL;
                  GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
      MATCH_ACCEPT_TAC ADD_SYM];
    (* 2 <= j <= N *)
    SUBGOAL_THEN `&2:int <= &j /\ &j:int <= &N` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
    REPEAT CBDH_COND_ARITH_TAC THEN
    REWRITE_TAC[GSYM RING_OF_NUM_MUL; GSYM RING_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_ACCEPT_TAC ADD_SYM;
    (* j = N + 1 >= 2 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `?k. N = k + 1` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `N - 1` THEN CBDH_NUM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    ASSUME_TAC(SPEC `k:num` INT_POS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_ADD]) THEN
    REPEAT CBDH_COND_ARITH_TAC THEN
    REWRITE_TAC[INT_ARITH `(((x:int) + &1) + &1) - &1 = x + &1`;
                INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM;
                GSYM RING_OF_NUM_MUL; GSYM RING_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `((k + 1) + 1) - 1 = k + 1 /\ (k + 1) - 1 = k`;
                EXP_ADD; EXP_1; ADD_CLAUSES] THEN
    REWRITE_TAC[ADD_AC; MULT_AC];
    (* j = N + 2 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_ADD]) THEN
    REPEAT CBDH_COND_ARITH_TAC THEN
    SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_OF_NUM; RING_MUL] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `N + 2 = SUC(N + 1)`; EXP]]);;

let CBDH_CONSTANT_TERM_DIAG_POW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> !N a b.
              (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R))) (h p) r0
                  ((hecke_indicator (general_linear_group K) (IMAGE
                  (ring_matrix_map h) (group_carrier(general_linear_group R)))
                  r0 ((ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (ring_pow K
                  (h p) (N))))))) (a,b) =
              if a + b = &N /\ &0 <= a /\ a <= &N
              then ring_of_num r0
                    (if a = &0 then 1
                     else if a = &N then (CARD(ring_carrier(quotient_ring R
                         (ideal_generated R {p})))) EXP N
                     else ((CARD(ring_carrier(quotient_ring R (ideal_generated
                         R {p})))) - 1) * (CARD(ring_carrier(quotient_ring R
                         (ideal_generated R {p})))) EXP (num_of_int a - 1))
              else ring_0 r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_CONSTANT_TERM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC [el 4 (CONJUNCTS th); el 5 (CONJUNCTS th)]) THEN
  SUBGOAL_THEN `1 <= (CARD(ring_carrier(quotient_ring (R:B ring)
      (ideal_generated (R:B ring) {(p:B)}))))` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `q = (CARD(ring_carrier(quotient_ring (R:B ring) (ideal_generated
      (R:B ring) {(p:B)}))))` THEN
  SUBGOAL_THEN
   `!N. (!a b. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       ((h:B->A) (p:B)) (r0:X ring) ((hecke_indicator (general_linear_group
       (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring) ((ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A
       ring)) (ring_pow (K:A ring) ((h:B->A) (p:B)) (N))))))) (a,b) = (if (a) +
       (b) = &(N) /\ &0 <= (a) /\ (a) <= &(N) then ring_of_num r0 (if (a) = &0
       then 1 else if (a) = &(N) then q EXP (N) else (q - 1) * q EXP
       (num_of_int (a) - 1)) else ring_0 r0)) /\
        (!a b. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
            (h:B->A)) (group_carrier(general_linear_group (R:B
            ring):(B^2^2)group))) ((h:B->A) (p:B)) (r0:X ring)
            ((hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
            (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            (r0:X ring) ((ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring))
            (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A) (p:B)) (N +
            1))))))) (a,b) = (if (a) + (b) = &(N + 1) /\ &0 <= (a) /\ (a) <=
            &(N + 1) then ring_of_num r0 (if (a) = &0 then 1 else if (a) = &(N
            + 1) then q EXP (N + 1) else (q - 1) * q EXP (num_of_int (a) - 1))
            else ring_0 r0))`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_pow; GSYM RING_MATRIX_1_MAT2;
                  GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
      SUBGOAL_THEN
       `(a + b = &0 /\ &0 <= a /\ a <= &0) <=> (a:int = &0 /\ b:int = &0)`
      SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_1];
      ASM_SIMP_TAC[RING_POW_1] THEN
      SUBGOAL_THEN `(hecke_indicator (general_linear_group (K:A
          ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
          (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
          ring) ((ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0
          (K:A ring)) ((h:B->A) (p:B))))) = (hecke_indicator
          (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 ((h:B->A) (p:B))
          (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring)))))`
          SUBST1_TAC THENL
       [MATCH_MP_TAC GL2_HECKE_INDICATOR_DIAG_SWAP THEN
        ASM_REWRITE_TAC[RING_1];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
      ASM_CASES_TAC `a:int = &1 /\ b:int = &0` THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
        REWRITE_TAC[EXP_1];
        ALL_TAC] THEN
      ASM_CASES_TAC `a:int = &0 /\ b:int = &1` THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
        REWRITE_TAC[RING_OF_NUM_1];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(a + b:int = &1 /\ &0 <= a /\ a <= &1)` ASSUME_TAC THENL
       [CBDH_INT_ARITH_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[ADD1; ARITH_RULE `(N + 1) + 1 = N + 2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
    `N:num`; `a:int`; `b:int`] CBDH_CONSTANT_TERM_DIAG_POW_RECURSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r0:X ring`; `q:num`; `N:num`; `a:int`; `b:int`]
    CBDH_BASIS_COEFF_ARITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (MESON[RING_ADD_RCANCEL]
   `!r (x:X) y z.
        ring_add r x z = ring_add r y z
        ==> x IN ring_carrier r /\ y IN ring_carrier r /\
            z IN ring_carrier r
            ==> x = y`)) THEN
  SIMP_TAC[CBDH_CONSTANT_TERM_IN_CARRIER; CBDH_RING_OF_NUM_COND; RING_MUL;
           RING_OF_NUM]);;

(* The statement.                                                            *)
let GL2_HECKE_CONSTANT_TERM_BASIS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) m r a b.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\ m
            <= r
        ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) r0 ((hecke_indicator
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) r0 ((group_mul
            (general_linear_group K) (group_zpow (general_linear_group K)
            (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) (m)) (group_zpow
            (general_linear_group K) (ring_mat2 (ring_1 K) (ring_0 K) (ring_0
            K) (h p)) (r))))))) (a,b) =
            if a + b = m + r /\ m <= a /\ a <= r
            then ring_of_num r0
                  (if a = m then 1
                   else if a = r then (CARD(ring_carrier(quotient_ring R
                       (ideal_generated R {p})))) EXP (num_of_int(r - m))
                   else ((CARD(ring_carrier(quotient_ring R (ideal_generated R
                       {p})))) - 1) * (CARD(ring_carrier(quotient_ring R
                       (ideal_generated R {p})))) EXP (num_of_int(a - m) - 1))
            else ring_0 r0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?i. r:int = m + &i` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int(r - m)` THEN
    MP_TAC(SPEC `r - m:int` INT_OF_NUM_OF_INT) THEN
    UNDISCH_TAC `m:int <= r` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_GL2_SCALAR_ZPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "zmul" o el 3 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`; `m:int`; `i:num`]
    CBDH_GL2_DIAG_ZPOW_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "zmul" (MP_TAC o SPECL [`m:int`; `(ring_mat2 (ring_1 (K:A ring))
      (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
      (p:B)) (i)))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
    `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) (r0:X ring) ((ring_mat2 (ring_1 (K:A ring))
        (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
        (p:B)) (i)))))`; `m:int`]
    CBDH_CONSTANT_TERM_CONVOLUTION_SCALAR_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_CONSTANT_TERM_DIAG_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_ARITH `((a:int) - m) + (b - m) = c <=> a + b = m + (m + c)`;
              INT_ARITH `&0:int <= a - m <=> m <= a`;
              INT_ARITH `(a:int) - m <= c <=> a <= m + c`;
              INT_ARITH `(a:int) - m = c <=> a = m + c`;
              INT_ARITH `((m:int) + c) - m = c`;
              INT_ADD_RID; NUM_OF_INT_OF_NUM]);;
(* ------------------------------------------------------------------------- *)
(* The fixed point sum: vanishing off the multiples of n, dilation of the    *)
(* exponents, linearity.                                                     *)
(* ------------------------------------------------------------------------- *)

let GL2_FIXED_POINT_SUM_VANISH = prove
 (`!(r0:X ring) n k N (P':int#int->X).
        (!a b. ~((&n:int) divides a /\ (&n:int) divides b)
               ==> P'(a,b) = ring_0 r0) /\
        ~((&n:int) divides k)
        ==> gl2_fixed_point_sum r0 k N P' = ring_0 r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[gl2_fixed_point_sum] THEN
  SUBGOAL_THEN
   `ring_sum r0 {ab | FST ab < SND ab /\ FST ab + SND ab = k}
             (P':int#int->X) = ring_0 r0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~((&n:int) divides k)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&2:int) divides k ==> (P':int#int->X) (k div &2,k div &2) = ring_0 r0`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~((&n:int) divides k)` THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~(q /\ q)`) THEN
    SUBGOAL_THEN `k:int = &2 * k div &2`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [UNDISCH_TAC `(&2:int) divides k` THEN MESON_TAC[INT_MUL_DIV_EQ];
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_LZERO; RING_0]);;

let GL2_FIXED_POINT_SUM_DILATE = prove
 (`!(r0:X ring) n k N (P:int#int->X) (P':int#int->X).
        0 < n /\
        (!a b. P'(&n * a,&n * b) = P(a,b)) /\
        (!a b. ~((&n:int) divides a /\ (&n:int) divides b)
               ==> P'(a,b) = ring_0 r0)
        ==> gl2_fixed_point_sum r0 (&n * k) N P' =
            gl2_fixed_point_sum r0 k N P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[gl2_fixed_point_sum] THEN
  SUBGOAL_THEN `~(&n:int = &0) /\ &0:int < &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r0 {ab | FST ab < SND ab /\ FST ab + SND ab = &n * k}
             (P':int#int->X) =
    ring_sum r0 {ab | FST ab < SND ab /\ FST ab + SND ab = k}
             (P:int#int->X)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum r0
       (IMAGE (\ab:int#int. (&n * FST ab,&n * SND ab))
              {ab | FST ab < SND ab /\ FST ab + SND ab = k})
       (P':int#int->X)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[INT_LT_LMUL_EQ] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN INT_ARITH_TAC;
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
                    PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
        MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
        SUBGOAL_THEN `(&n:int) divides a /\ (&n:int) divides b` MP_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[int_divides] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a':int`)
                                   (X_CHOOSE_TAC `b':int`)) THEN
        MAP_EVERY EXISTS_TAC [`a':int`; `b':int`] THEN
        UNDISCH_TAC `a:int < b` THEN
        UNDISCH_TAC `a + b:int = &n * k` THEN
        ASM_REWRITE_TAC[GSYM INT_ADD_LDISTRIB; INT_EQ_MUL_LCANCEL] THEN
        ASM_SIMP_TAC[INT_LT_LMUL_EQ]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
      ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; o_THM];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `(&2:int) divides k` THENL
   [SUBGOAL_THEN `(&2:int) divides &n * k` ASSUME_TAC THENL
     [UNDISCH_TAC `(&2:int) divides k` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:int` SUBST1_TAC) THEN
      EXISTS_TAC `&n * x:int` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(&n * k) div &2 = &n * k div &2` SUBST1_TAC THENL
     [MP_TAC(SPECL [`k:int`; `&2:int`] (CONJUNCT1 INT_MUL_DIV_EQ)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
      REWRITE_TAC[INT_ARITH `(n:int) * (&2 * x) = &2 * (n * x)`] THEN
      SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ];
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(P':int#int->X) ((&n * k) div &2,(&n * k) div &2) = ring_0 r0`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `~((&2:int) divides k)` THEN
      MATCH_MP_TAC(TAUT `(a ==> b) ==> ~b ==> ~a`) THEN
      MP_TAC(SPECL [`&n * k:int`; `&2:int`] (CONJUNCT1 INT_MUL_DIV_EQ)) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`(&n * k) div &2`,`m:int`) THEN GEN_TAC THEN
      REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
      X_GEN_TAC `x:int` THEN DISCH_TAC THEN EXISTS_TAC `x:int` THEN
      MAP_EVERY UNDISCH_TAC
       [`m:int = &n * x`; `&2 * m:int = &n * k`; `~(&n:int = &0)`] THEN
      CONV_TAC INT_RING;
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]]]);;

let CBDH_FIXED_POINT_SUM_IN_CARRIER = prove
 (`!(r0:X ring) k N (P:int#int->X).
        (!ab. P ab IN ring_carrier r0)
        ==> gl2_fixed_point_sum r0 k N P IN ring_carrier r0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gl2_fixed_point_sum] THEN
  MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_0];
    SIMP_TAC[RING_MUL; RING_OF_NUM; RING_SUM]]);;

let CBDH_FIXED_POINT_SUM_ADD = prove
 (`!(r0:X ring) k N (P1:int#int->X) (P2:int#int->X).
        (!ab. P1 ab IN ring_carrier r0) /\
        (!ab. P2 ab IN ring_carrier r0) /\
        FINITE {ab | ~(P1 ab = ring_0 r0)} /\
        FINITE {ab | ~(P2 ab = ring_0 r0)}
        ==> gl2_fixed_point_sum r0 k N (\ab. ring_add r0 (P1 ab) (P2 ab)) =
            ring_add r0 (gl2_fixed_point_sum r0 k N P1)
                        (gl2_fixed_point_sum r0 k N P2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gl2_fixed_point_sum] THEN
  MP_TAC(ISPECL
   [`r0:X ring`; `P1:int#int->X`; `P2:int#int->X`;
    `{ab:int#int | FST ab < SND ab /\ FST ab + SND ab = k}`]
   CBDH_RING_SUM_ADD_FINITE_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `{ab | ~((P1:int#int->X) ab = ring_0 r0)}`;
      EXISTS_TAC `{ab | ~((P2:int#int->X) ab = ring_0 r0)}`] THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CBDH_COND_MUL; RING_ADD] THEN
  MATCH_MP_TAC(prove
   (`!(r:X ring) n m x1 x2 s1 s2.
        n IN ring_carrier r /\ m IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        s1 IN ring_carrier r /\ s2 IN ring_carrier r
        ==> ring_add r (ring_mul r n (ring_add r x1 x2))
                       (ring_mul r m (ring_add r s1 s2)) =
            ring_add r (ring_add r (ring_mul r n x1) (ring_mul r m s1))
                       (ring_add r (ring_mul r n x2) (ring_mul r m s2))`,
    REPEAT STRIP_TAC THEN RING_TAC)) THEN
  ASM_REWRITE_TAC[CBDH_RING_OF_NUM_COND; RING_OF_NUM; RING_SUM]);;

let CBDH_FIXED_POINT_SUM_LMUL = prove
 (`!(r0:X ring) k N c (P:int#int->X).
        c IN ring_carrier r0 /\
        (!ab. P ab IN ring_carrier r0) /\
        FINITE {ab | ~(P ab = ring_0 r0)}
        ==> gl2_fixed_point_sum r0 k N (\ab. ring_mul r0 c (P ab)) =
            ring_mul r0 c (gl2_fixed_point_sum r0 k N P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gl2_fixed_point_sum] THEN
  MP_TAC(ISPECL
   [`r0:X ring`; `P:int#int->X`; `c:X`;
    `{ab:int#int | FST ab < SND ab /\ FST ab + SND ab = k}`]
   CBDH_RING_SUM_LMUL_FINITE_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{ab | ~((P:int#int->X) ab = ring_0 r0)}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CBDH_COND_MUL; RING_MUL] THEN
  MATCH_MP_TAC(prove
   (`!(r:X ring) n m c x s.
        n IN ring_carrier r /\ m IN ring_carrier r /\ c IN ring_carrier r /\
        x IN ring_carrier r /\ s IN ring_carrier r
        ==> ring_add r (ring_mul r n (ring_mul r c x))
                       (ring_mul r m (ring_mul r c s)) =
            ring_mul r c (ring_add r (ring_mul r n x) (ring_mul r m s))`,
    REPEAT STRIP_TAC THEN RING_TAC)) THEN
  ASM_REWRITE_TAC[CBDH_RING_OF_NUM_COND; RING_OF_NUM; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The fixed point sum of the constant term of a basis element.              *)
(* ------------------------------------------------------------------------- *)

(* The sum over the half line a < b of a + b = 2 m + i.                      *)
let CBDH_HALF_LINE_SUM = prove
 (`!(r0:X ring) q m i (P:int#int->X).
        1 <= q /\
        (!a b. a < b /\ a + b = m + (m + &i)
               ==> P(a,b) =
                   if m <= a
                   then ring_of_num r0
                         (if a = m then 1
                          else (q - 1) * q EXP (num_of_int(a - m) - 1))
                   else ring_0 r0)
        ==> ring_sum r0 {ab | FST ab < SND ab /\
                              FST ab + SND ab = m + (m + &i)} P =
            ring_of_num r0
             (if (i + 1) DIV 2 = 0 then 0 else q EXP ((i + 1) DIV 2 - 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r0:X ring`; `q:num`; `(i + 1) DIV 2`]
    CBDH_RING_SUM_GEOMETRIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0
     (IMAGE (\j. (m + &j:int,(m + &i) - &j:int)) {j | j < (i + 1) DIV 2})
     (P:int#int->X)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN
      REWRITE_TAC[ARITH_RULE `j < (i + 1) DIV 2 <=> 2 * j < i`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL] THEN
      INT_ARITH_TAC;
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_IMAGE; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `num_of_int(a - m)` THEN
      REWRITE_TAC[ARITH_RULE `j < (i + 1) DIV 2 <=> 2 * j < i`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL] THEN
      MP_TAC(SPEC `a - m:int` INT_OF_NUM_OF_INT) THEN
      CBDH_INT_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PAIR_EQ; INT_ARITH `(m:int) + x = m + y <=> x = y`;
                INT_OF_NUM_EQ] THEN
    SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `j:num` THEN
  REWRITE_TAC[ARITH_RULE `j < (i + 1) DIV 2 <=> 2 * j < i`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `m + &j:int < (m + &i) - &j /\
    (m + &j) + ((m + &i) - &j):int = m + (m + &i)`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[INT_ARITH `(m:int) <= m + x <=> &0 <= x`; INT_POS;
              INT_ARITH `(m:int) + x = m <=> x = &0`; INT_OF_NUM_EQ;
              INT_ARITH `((m:int) + x) - m = x`; NUM_OF_INT_OF_NUM]);;

let CBDH_FIXED_POINT_SUM_COEFF = prove
 (`!(r0:X ring) q k N m i (P:int#int->X).
        1 <= q /\
        (!a b. P(a,b) =
               if a + b = m + (m + &i) /\ m <= a /\ a <= m + &i
               then ring_of_num r0
                     (if a = m then 1
                      else if a = m + &i then q EXP i
                      else (q - 1) * q EXP (num_of_int(a - m) - 1))
               else ring_0 r0)
        ==> gl2_fixed_point_sum r0 k N P =
            if m + (m + &i) = k
            then ring_of_num r0
                  (if i = 0 then N
                   else if EVEN i
                        then (N * (q - 1) + 2) * q EXP (i DIV 2 - 1)
                        else 2 * q EXP (i DIV 2))
            else ring_0 r0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gl2_fixed_point_sum] THEN
  ASSUME_TAC(SPEC `i:num` INT_POS) THEN
  ASM_CASES_TAC `m + (m + &i):int = k` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `ring_sum r0 {ab | FST ab < SND ab /\ FST ab + SND ab = k}
               (P:int#int->X) = ring_0 r0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT CBDH_COND_ARITH_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [MP_TAC(SPECL [`k:int`; `&2:int`] (CONJUNCT1 INT_MUL_DIV_EQ)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REPEAT CBDH_COND_ARITH_TAC THEN
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_LZERO; RING_0];
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_LZERO; RING_0]]] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`r0:X ring`; `q:num`; `m:int`; `i:num`; `P:int#int->X`]
    CBDH_HALF_LINE_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `m:int <= a` THEN
    REPEAT CBDH_COND_ARITH_TAC THEN REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CBDH_INT_2_DIVIDES_DOUBLE_ADD] THEN
  DISJ_CASES_TAC(SPEC `i:num` EVEN_OR_ODD) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [EVEN_EXISTS]) THEN
    REWRITE_TAC[EVEN_MULT; ARITH] THEN
    SUBGOAL_THEN `(m + (m + &(2 * l))) div &2 = m + &l` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_MUL;
                  INT_ARITH `(m:int) + (m + &2 * l) = &2 * (m + l)`] THEN
      SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `l = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN REPEAT CBDH_COND_ARITH_TAC THEN
      REWRITE_TAC[GSYM RING_OF_NUM_MUL; GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN ARITH_TAC;
      SUBGOAL_THEN `&1:int <= &l` ASSUME_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_LE] THEN CBDH_NUM_ARITH_TAC; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_MUL]) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      REPEAT CBDH_COND_ARITH_TAC THEN
      REWRITE_TAC[INT_ARITH `((m:int) + x) - m = x`; NUM_OF_INT_OF_NUM;
                  ARITH_RULE `(2 * l + 1) DIV 2 = l /\ (2 * l) DIV 2 = l`;
                  GSYM RING_OF_NUM_MUL; GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_ASSOC]];
    FIRST_X_ASSUM(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [ODD_EXISTS]) THEN
    REWRITE_TAC[EVEN; EVEN_MULT; ARITH; NOT_SUC;
                ARITH_RULE `(SUC(2 * l) + 1) DIV 2 = l + 1 /\
                            SUC(2 * l) DIV 2 = l`;
                ADD_SUB; ADD_EQ_0; ARITH_EQ] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_MUL; RING_OF_NUM] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_MUL]]);;

let CBDH_FIXED_POINT_SUM_BASIS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) k N m r.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\ m
            <= r
        ==> gl2_fixed_point_sum r0 k N ((gl2_hecke_constant_term K (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) (h p)
            r0 ((hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
            ((group_mul (general_linear_group K) (group_zpow
            (general_linear_group K) (ring_mat2 (h p) (ring_0 K) (ring_0 K)
            (ring_1 K)) (m)) (group_zpow (general_linear_group K) (ring_mat2
            (ring_1 K) (ring_0 K) (ring_0 K) (h p)) (r)))))))) =
            if m + r = k
            then ring_of_num r0
                  (if r = m then N
                   else if EVEN(num_of_int(r - m))
                        then (N * ((CARD(ring_carrier(quotient_ring R
                            (ideal_generated R {p})))) - 1) + 2) *
                             (CARD(ring_carrier(quotient_ring R
                                 (ideal_generated R {p})))) EXP (num_of_int(r -
                                 m) DIV 2 - 1)
                        else 2 * (CARD(ring_carrier(quotient_ring R
                            (ideal_generated R {p})))) EXP (num_of_int(r - m)
                            DIV 2))
            else ring_0 r0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?i. r:int = m + &i` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int(r - m)` THEN
    MP_TAC(SPEC `r - m:int` INT_OF_NUM_OF_INT) THEN
    UNDISCH_TAC `m:int <= r` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `((m:int) + c) - m = c`; NUM_OF_INT_OF_NUM;
              INT_ARITH `(m:int) + c = m <=> c = &0`; INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC CBDH_FIXED_POINT_SUM_COEFF THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
      `m:int`; `m + &i:int`; `a:int`; `b:int`]
     GL2_HECKE_CONSTANT_TERM_BASIS) THEN
    ASM_REWRITE_TAC[INT_ARITH `((m:int) + c) - m = c`; NUM_OF_INT_OF_NUM]]);;
(* ------------------------------------------------------------------------- *)
(* Hecke functions on GL2(K) and the Cartan representatives: evaluation of   *)
(* the basis, finiteness of the support, extension of identities from the    *)
(* basis by linearity.                                                       *)
(* ------------------------------------------------------------------------- *)

let CBDH_GL2_ZPOW_IN_DOUBLE_COSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) m r m' r'.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\ m <= r
            /\ m' <= r'
        ==> ((group_mul (general_linear_group K) (group_zpow
            (general_linear_group K) (ring_mat2 (h p) (ring_0 K) (ring_0 K)
            (ring_1 K)) (m')) (group_zpow (general_linear_group K) (ring_mat2
            (ring_1 K) (ring_0 K) (ring_0 K) (h p)) (r'))) IN
             group_setmul (general_linear_group K) (right_coset
                 (general_linear_group K) (IMAGE (ring_matrix_map h)
                 (group_carrier(general_linear_group R))) (group_mul
                 (general_linear_group K) (group_zpow (general_linear_group K)
                 (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) (m))
                 (group_zpow (general_linear_group K) (ring_mat2 (ring_1 K)
                 (ring_0 K) (ring_0 K) (h p)) (r)))) (IMAGE (ring_matrix_map h)
                 (group_carrier(general_linear_group R))) <=>
             m' = m /\ r' = r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!m r. (group_mul (general_linear_group (K:A ring):(A^2^2)group)
      (group_zpow (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
      ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A
      ring))) (m)) (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
      (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
      ((h:B->A) (p:B))) (r))) IN group_carrier (general_linear_group (K:A
      ring):(A^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m r. (group_mul (general_linear_group (K:A ring):(A^2^2)group) (group_zpow
       (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2 ((h:B->A)
       (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring))) (m))
       (group_zpow (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
       (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A)
       (p:B))) (r))) IN
          group_setmul (general_linear_group (K:A ring):(A^2^2)group)
              (right_coset (general_linear_group (K:A ring):(A^2^2)group)
              (IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
              (group_mul (general_linear_group (K:A ring):(A^2^2)group)
              (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
              (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A
              ring)) (ring_1 (K:A ring))) (m)) (group_zpow
              (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2 (ring_1
              (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A)
              (p:B))) (r)))) (IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
    MAP_EVERY EXISTS_TAC [`(group_id (general_linear_group (K:A
        ring):(A^2^2)group))`; `(group_id (general_linear_group (K:A
        ring):(A^2^2)group))`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  EQ_TAC THENL [DISCH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `(group_mul
      (general_linear_group (K:A ring):(A^2^2)group) (group_zpow
      (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2 ((h:B->A)
      (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring))) (m'))
      (group_zpow (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
      (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A)
      (p:B))) (r')))`]
    GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`(m:int,r:int)`; `(m':int,r':int)`] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let CBDH_GL2_HECKE_INDICATOR_AT_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) m r m' r'.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\ m <= r
            /\ m' <= r'
        ==> (hecke_indicator (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0 ((group_mul
            (general_linear_group K) (group_zpow (general_linear_group K)
            (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) (m)) (group_zpow
            (general_linear_group K) (ring_mat2 (ring_1 K) (ring_0 K) (ring_0
            K) (h p)) (r))))) (group_mul (general_linear_group K) (group_zpow
            (general_linear_group K) (ring_mat2 (h p) (ring_0 K) (ring_0 K)
            (ring_1 K)) (m')) (group_zpow (general_linear_group K) (ring_mat2
            (ring_1 K) (ring_0 K) (ring_0 K) (h p)) (r'))) =
            if m' = m /\ r' = r then ring_1 r0 else ring_0 r0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_indicator] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `m:int`; `r:int`; `m':int`; `r':int`] CBDH_GL2_ZPOW_IN_DOUBLE_COSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

let CBDH_GL2_HECKE_FUNCTION_FINITE_SUPPORT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) (f:A^2^2->X).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\ f IN
            (hecke_functions (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0)
        ==> FINITE {mn | FST mn <= SND mn /\
                         ~(f (group_mul (general_linear_group K) (group_zpow
                             (general_linear_group K) (ring_mat2 (h p) (ring_0
                             K) (ring_0 K) (ring_1 K)) (FST mn)) (group_zpow
                             (general_linear_group K) (ring_mat2 (ring_1 K)
                             (ring_0 K) (ring_0 K) (h p)) (SND mn))) = ring_0
                             r0)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!m r. (group_mul (general_linear_group (K:A ring):(A^2^2)group)
      (group_zpow (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
      ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A
      ring))) (m)) (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
      (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
      ((h:B->A) (p:B))) (r))) IN group_carrier (general_linear_group (K:A
      ring):(A^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  MP_TAC(ISPEC
   `\mn:int#int. left_coset (general_linear_group (K:A ring):(A^2^2)group)
       (group_mul (general_linear_group (K:A ring):(A^2^2)group) (group_zpow
       (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2 ((h:B->A)
       (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring))) (FST
       mn)) (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
       (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
       ((h:B->A) (p:B))) (SND mn))) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))`
   FINITE_IMAGE_INJ_EQ) THEN
  DISCH_THEN(fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) th o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `r:int`; `m':int`; `r':int`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `m:int`; `r:int`; `m':int`; `r':int`]
     CBDH_GL2_ZPOW_IN_DOUBLE_COSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MP_TAC(ISPECL [`(general_linear_group (K:A ring):(A^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group)))`; `(group_mul (general_linear_group (K:A
        ring):(A^2^2)group) (group_zpow (general_linear_group (K:A
        ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
        (ring_0 (K:A ring)) (ring_1 (K:A ring))) (m)) (group_zpow
        (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2 (ring_1 (K:A
        ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))
        (r)))`; `(group_mul (general_linear_group (K:A ring):(A^2^2)group)
        (group_zpow (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
        ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A
        ring))) (m')) (group_zpow (general_linear_group (K:A
        ring):(A^2^2)group) (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring))
        (ring_0 (K:A ring)) ((h:B->A) (p:B))) (r')))`]
      LEFT_COSET_EQ_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_DOUBLE_COSET] THEN
    MAP_EVERY EXISTS_TAC [`(group_id (general_linear_group (K:A
        ring):(A^2^2)group))`; `y:A^2^2`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  UNDISCH_TAC `(f:A^2^2->X) IN (hecke_functions (general_linear_group (K:A
      ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
      (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
      ring))` THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `r:int`] THEN STRIP_TAC THEN
  EXISTS_TAC `(group_mul (general_linear_group (K:A ring):(A^2^2)group)
      (group_zpow (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
      ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A
      ring))) (m)) (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
      (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
      ((h:B->A) (p:B))) (r)))` THEN ASM_REWRITE_TAC[]);;

let CBDH_GL2_HECKE_LINEAR_EQ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring)
    (L1:(A^2^2->X)->X) (L2:(A^2^2->X)->X).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        (!f1 f2. f1 IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0) /\
            f2 IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
                 ==> L1(\x. ring_add r0 (f1 x) (f2 x)) =
                     ring_add r0 (L1 f1) (L1 f2)) /\
        (!a f. a IN ring_carrier r0 /\ f IN (hecke_functions
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) r0)
               ==> L1(\x. ring_mul r0 a (f x)) = ring_mul r0 a (L1 f)) /\
        (!f. f IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
            ==> L1 f IN ring_carrier r0) /\
        (!f1 f2. f1 IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0) /\
            f2 IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
                 ==> L2(\x. ring_add r0 (f1 x) (f2 x)) =
                     ring_add r0 (L2 f1) (L2 f2)) /\
        (!a f. a IN ring_carrier r0 /\ f IN (hecke_functions
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) r0)
               ==> L2(\x. ring_mul r0 a (f x)) = ring_mul r0 a (L2 f)) /\
        (!f. f IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
            ==> L2 f IN ring_carrier r0) /\
        (!m r. m <= r ==> L1 (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0
            ((group_mul (general_linear_group K) (group_zpow
            (general_linear_group K) (ring_mat2 (h p) (ring_0 K) (ring_0 K)
            (ring_1 K)) (m)) (group_zpow (general_linear_group K) (ring_mat2
            (ring_1 K) (ring_0 K) (ring_0 K) (h p)) (r))))) = L2
            (hecke_indicator (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) r0 ((group_mul
            (general_linear_group K) (group_zpow (general_linear_group K)
            (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) (m)) (group_zpow
            (general_linear_group K) (ring_mat2 (ring_1 K) (ring_0 K) (ring_0
            K) (h p)) (r))))))
        ==> !f. f IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
            ==> L1 f = L2 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:A^2^2->X` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    GL2_EXISTS_BASIS_HECKE_INDICATOR_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `f:A^2^2->X`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int#int->X` STRIP_ASSUME_TAC o EXISTENCE) THEN
  MP_TAC(ISPECL
   [`(general_linear_group (K:A ring):(A^2^2)group)`; `(IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group)))`; `r0:X ring`; `L1:(A^2^2->X)->X`;
       `L2:(A^2^2->X)->X`;
    `{mn:int#int | FST mn <= SND mn}`;
    `\mn:int#int. (hecke_indicator (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
        ring) ((group_mul (general_linear_group (K:A ring):(A^2^2)group)
        (group_zpow (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
        ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A
        ring))) (FST mn)) (group_zpow (general_linear_group (K:A
        ring):(A^2^2)group) (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring))
        (ring_0 (K:A ring)) ((h:B->A) (p:B))) (SND mn)))))`;
    `c:int#int->X`; `f:A^2^2->X`] CBDH_HECKE_LINEAR_EQ_SPAN) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fixed point formula.                                                  *)
(* ------------------------------------------------------------------------- *)

let CBDH_FIXED_POINT_FORMULA_GEN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) k N (dc:num->num)
    (psi:A^2^2->X).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        (!m r. m <= r /\ m + r = k
               ==> dc(num_of_int(r - m)) =
                   if r = m then N
                   else if EVEN(num_of_int(r - m))
                        then (N * ((CARD(ring_carrier(quotient_ring R
                            (ideal_generated R {p})))) - 1) + 2) *
                             (CARD(ring_carrier(quotient_ring R
                                 (ideal_generated R {p})))) EXP (num_of_int(r -
                                 m) DIV 2 - 1)
                        else 2 * (CARD(ring_carrier(quotient_ring R
                            (ideal_generated R {p})))) EXP (num_of_int(r - m)
                            DIV 2)) /\
        psi IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
        ==> ring_sum r0 {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
              (\mr. ring_mul r0
                     (ring_of_num r0 (dc(num_of_int(SND mr - FST mr))))
                     (psi (group_mul (general_linear_group K) (group_zpow
                         (general_linear_group K) (ring_mat2 (h p) (ring_0 K)
                         (ring_0 K) (ring_1 K)) (FST mr)) (group_zpow
                         (general_linear_group K) (ring_mat2 (ring_1 K) (ring_0
                         K) (ring_0 K) (h p)) (SND mr))))) =
            gl2_fixed_point_sum r0 k N ((gl2_hecke_constant_term K (IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R))) (h
                p) r0 (psi)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
    `\f:A^2^2->X.
        ring_sum r0 {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
         (\mr. ring_mul r0
                (ring_of_num r0 ((dc:num->num) (num_of_int(SND mr - FST mr))))
                (f (group_mul (general_linear_group (K:A ring):(A^2^2)group)
                    (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
                    (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0
                    (K:A ring)) (ring_1 (K:A ring))) (FST mr)) (group_zpow
                    (general_linear_group (K:A ring):(A^2^2)group) (ring_mat2
                    (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
                    ((h:B->A) (p:B))) (SND mr)))))`;
    `\f:A^2^2->X. gl2_fixed_point_sum r0 k N ((gl2_hecke_constant_term (K:A
        ring) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
        ((h:B->A) (p:B)) (r0:X ring) (f)))`]
   CBDH_GL2_HECKE_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`]
    CBDH_CONSTANT_TERM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "fin" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "add" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "mul" (el 2 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!f:A^2^2->X.
        f IN (hecke_functions (general_linear_group (K:A ring):(A^2^2)group)
            (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            (r0:X ring))
        ==> FINITE {mr | (FST mr <= SND mr /\ FST mr + SND mr = k) /\
                         ~(ring_mul r0
                            (ring_of_num r0
                              ((dc:num->num) (num_of_int(SND mr - FST mr))))
                            (f (group_mul (general_linear_group (K:A
                                ring):(A^2^2)group) (group_zpow
                                (general_linear_group (K:A ring):(A^2^2)group)
                                (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
                                (ring_0 (K:A ring)) (ring_1 (K:A ring))) (FST
                                mr)) (group_zpow (general_linear_group (K:A
                                ring):(A^2^2)group) (ring_mat2 (ring_1 (K:A
                                ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
                                ((h:B->A) (p:B))) (SND mr)))) = ring_0 r0)}`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`; `f:A^2^2->X`]
     CBDH_GL2_HECKE_FUNCTION_FINITE_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT
     `(b ==> a) ==> (p /\ q) /\ ~a ==> p /\ ~b`) THEN
    SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:A^2^2->X) x. f IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) (r0:X
       ring)) ==> f x IN ring_carrier r0`
  (LABEL_TAC "car") THENL
   [MESON_TAC[CBDH_HECKE_FUNCTIONS_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the vertex sum is additive *)
    MAP_EVERY X_GEN_TAC [`f1:A^2^2->X`; `f2:A^2^2->X`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r0:X ring`;
      `\mr:int#int. ring_mul r0
          (ring_of_num r0 ((dc:num->num) (num_of_int(SND mr - FST mr))))
          ((f1:A^2^2->X) (group_mul (general_linear_group (K:A
              ring):(A^2^2)group) (group_zpow (general_linear_group (K:A
              ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A
              ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring))) (FST mr))
              (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
              (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A
              ring)) ((h:B->A) (p:B))) (SND mr))))`;
      `\mr:int#int. ring_mul r0
          (ring_of_num r0 ((dc:num->num) (num_of_int(SND mr - FST mr))))
          ((f2:A^2^2->X) (group_mul (general_linear_group (K:A
              ring):(A^2^2)group) (group_zpow (general_linear_group (K:A
              ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A
              ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring))) (FST mr))
              (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
              (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A
              ring)) ((h:B->A) (p:B))) (SND mr))))`;
      `{mr:int#int | FST mr <= SND mr /\ FST mr + SND mr = k}`]
     CBDH_RING_SUM_ADD_FINITE_SUPPORT) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD_LDISTRIB THEN ASM_SIMP_TAC[RING_OF_NUM];
    (* and homogeneous *)
    MAP_EVERY X_GEN_TAC [`a:X`; `f:A^2^2->X`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r0:X ring`;
      `\mr:int#int. ring_mul r0
          (ring_of_num r0 ((dc:num->num) (num_of_int(SND mr - FST mr))))
          ((f:A^2^2->X) (group_mul (general_linear_group (K:A
              ring):(A^2^2)group) (group_zpow (general_linear_group (K:A
              ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A
              ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring))) (FST mr))
              (group_zpow (general_linear_group (K:A ring):(A^2^2)group)
              (ring_mat2 (ring_1 (K:A ring)) (ring_0 (K:A ring)) (ring_0 (K:A
              ring)) ((h:B->A) (p:B))) (SND mr))))`;
      `a:X`;
      `{mr:int#int | FST mr <= SND mr /\ FST mr + SND mr = k}`]
     CBDH_RING_SUM_LMUL_FINITE_SUPPORT) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(prove
     (`!(r:X ring) n a x.
          n IN ring_carrier r /\ a IN ring_carrier r /\ x IN ring_carrier r
          ==> ring_mul r n (ring_mul r a x) = ring_mul r a (ring_mul r n x)`,
      REPEAT STRIP_TAC THEN RING_TAC)) THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    REWRITE_TAC[RING_SUM];
    (* the fixed point sum of the constant term is additive *)
    MAP_EVERY X_GEN_TAC [`f1:A^2^2->X`; `f2:A^2^2->X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
         (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
         ((h:B->A) (p:B)) (r0:X ring) (\x. ring_add r0 ((f1:A^2^2->X) x) (f2
         x))) =
      (\ab. ring_add r0 ((gl2_hecke_constant_term (K:A ring) (IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) ((h:B->A) (p:B)) (r0:X ring) (f1)) ab)
          ((gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
          (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) ((h:B->A) (p:B)) (r0:X ring) (f2)) ab))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CBDH_FIXED_POINT_SUM_ADD THEN
    ASM_SIMP_TAC[CBDH_CONSTANT_TERM_IN_CARRIER];
    (* and homogeneous *)
    MAP_EVERY X_GEN_TAC [`a:X`; `f:A^2^2->X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
         (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
         ((h:B->A) (p:B)) (r0:X ring) (\x. ring_mul r0 a ((f:A^2^2->X) x))) =
      (\ab. ring_mul r0 a ((gl2_hecke_constant_term (K:A ring) (IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) ((h:B->A) (p:B)) (r0:X ring) (f)) ab))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CBDH_FIXED_POINT_SUM_LMUL THEN
    ASM_SIMP_TAC[CBDH_CONSTANT_TERM_IN_CARRIER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDH_FIXED_POINT_SUM_IN_CARRIER THEN
    REWRITE_TAC[CBDH_CONSTANT_TERM_IN_CARRIER];
    (* the basis *)
    MAP_EVERY X_GEN_TAC [`m:int`; `r:int`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
      `k:int`; `N:num`; `m:int`; `r:int`] CBDH_FIXED_POINT_SUM_BASIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r0:X ring)
       {mr:int#int | FST mr <= SND mr /\ FST mr + SND mr = k}
       (\mr. if mr = (m,r)
             then ring_of_num r0 ((dc:num->num) (num_of_int(r - m)))
             else ring_0 r0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`m':int`; `r':int`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`;
        `m:int`; `r:int`; `m':int`; `r':int`]
       CBDH_GL2_HECKE_INDICATOR_AT_ZPOW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_CASES_TAC `m':int = m /\ r':int = r` THENL
       [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[] THEN
        SIMP_TAC[RING_MUL_RID; RING_OF_NUM];
        ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The vertices displaced by a given distance: the fixed set and the         *)
(* differences of consecutive balls.                                         *)
let CBDH_DISPLACEMENT_SETS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (d:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier (general_linear_group K)
        ==> {x | x IN lattice_vertices (R,K) h /\
                 graph_distance (bruhat_tits_edges (R,K) h) x
                   (lattice_vertex_twisted_action K d f x) = 0} =
            twisted_fixed_vertex_set (R,K) h d f /\
            (!i. {x | x IN lattice_vertices (R,K) h /\
                      graph_distance (bruhat_tits_edges (R,K) h) x
                        (lattice_vertex_twisted_action K d f x) = i + 1} =
                 twisted_orbital_ball (R,K) h (h p) (i + 1) d f DIFF
                 twisted_orbital_ball (R,K) h (h p) i d f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!x n. x IN lattice_vertices (R:B ring,K:A ring) h
          ==> (lattice_vertex_within (R,K) h (h p) n x
                 (lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) x) <=>
               graph_distance (bruhat_tits_edges (R,K) h) x
                 (lattice_vertex_twisted_action K d f x) <= n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_WITHIN_EQ_DISTANCE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_TWISTED_FIXED_VERTEX_SET] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    ASM_CASES_TAC `x IN lattice_vertices (R:B ring,K:A ring) h` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `(h:B->A) p`;
      `x:(A^2->bool)->bool`;
      `lattice_vertex_twisted_action (K:A ring) (d:A^2^2) (f:A->A) x`]
     LATTICE_VERTEX_WITHIN_0) THEN
    ASM_SIMP_TAC[LE];
    X_GEN_TAC `i:num` THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_TWISTED_ORBITAL_BALL] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    ASM_CASES_TAC `x IN lattice_vertices (R:B ring,K:A ring) h` THEN
    ASM_SIMP_TAC[] THEN ARITH_TAC]);;

let GL2_TWISTED_FIXED_POINT_FORMULA = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (r0:X ring)
    (d:A^2^2) u k (psi:A^2^2->X).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
            lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        d IN group_carrier (general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K d =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
        psi IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
        ==> (FINITE(twisted_fixed_vertex_set (R,K) h d f) /\
             ~(twisted_fixed_vertex_set (R,K) h d f = {})
             ==> ring_sum r0 {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
                  (\mr. ring_mul r0
                         (ring_of_num r0
                           (CARD {x | x IN lattice_vertices (R,K) h /\
                                      graph_distance
                                       (bruhat_tits_edges (R,K) h) x
                                       (lattice_vertex_twisted_action K d f x)
                                           =
                                      num_of_int(SND mr - FST mr)}))
                         (psi (group_mul (general_linear_group K) (group_zpow
                             (general_linear_group K) (ring_mat2 (h p) (ring_0
                             K) (ring_0 K) (ring_1 K)) (FST mr)) (group_zpow
                             (general_linear_group K) (ring_mat2 (ring_1 K)
                             (ring_0 K) (ring_0 K) (h p)) (SND mr))))) =
                 gl2_fixed_point_sum r0 k
                  (twisted_unit_orbital_count (R,K) h d f)
                      ((gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) (h p) r0
                      (psi)))) /\
            ((?x0 x1. x0 IN lattice_vertices (R,K) h /\
                      x1 IN lattice_vertices (R,K) h /\
                      lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                      ~(x0 = x1) /\
                      lattice_vertex_twisted_action K d f x0 = x1 /\
                      lattice_vertex_twisted_action K d f x1 = x0)
             ==> ring_sum r0 {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
                  (\mr. ring_mul r0
                         (ring_of_num r0
                           (CARD {x | x IN lattice_vertices (R,K) h /\
                                      graph_distance
                                       (bruhat_tits_edges (R,K) h) x
                                       (lattice_vertex_twisted_action K d f x)
                                           =
                                      num_of_int(SND mr - FST mr)}))
                         (psi (group_mul (general_linear_group K) (group_zpow
                             (general_linear_group K) (ring_mat2 (h p) (ring_0
                             K) (ring_0 K) (ring_1 K)) (FST mr)) (group_zpow
                             (general_linear_group K) (ring_mat2 (ring_1 K)
                             (ring_0 K) (ring_0 K) (h p)) (SND mr))))) =
                 gl2_fixed_point_sum r0 k 0 ((gl2_hecke_constant_term K (IMAGE
                     (ring_matrix_map h) (group_carrier(general_linear_group
                     R))) (h p) r0 (psi))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`; `d:A^2^2`]
   CBDH_DISPLACEMENT_SETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`; `d:A^2^2`;
    `k:int`; `u:B`] LATTICE_VERTEX_TWISTED_ORBITAL_PARITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "par0") (LABEL_TAC "par1")) THEN
  SUBGOAL_THEN
   `!N. (!m r. m <= r /\ m + r = k
               ==> CARD {x | x IN lattice_vertices (R:B ring,K:A ring) h /\
                             graph_distance (bruhat_tits_edges (R,K) h) x
                              (lattice_vertex_twisted_action K (d:A^2^2)
                                 (f:A->A) x) =
                             num_of_int(r - m)} =
                   if r = m then N
                   else if EVEN(num_of_int(r - m))
                        then (N * ((CARD(ring_carrier(quotient_ring (R:B ring)
                            (ideal_generated (R:B ring) {(p:B)})))) - 1) + 2) *
                             (CARD(ring_carrier(quotient_ring (R:B ring)
                                 (ideal_generated (R:B ring) {(p:B)})))) EXP
                                 (num_of_int(r - m) DIV 2 - 1)
                        else 2 * (CARD(ring_carrier(quotient_ring (R:B ring)
                            (ideal_generated (R:B ring) {(p:B)})))) EXP
                            (num_of_int(r - m) DIV 2))
        ==> ring_sum r0 {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
              (\mr. ring_mul r0
                     (ring_of_num r0
                       (CARD {x | x IN lattice_vertices (R,K) h /\
                                  graph_distance
                                   (bruhat_tits_edges (R,K) h) x
                                   (lattice_vertex_twisted_action K d f x) =
                                  num_of_int(SND mr - FST mr)}))
                     ((psi:A^2^2->X) (group_mul (general_linear_group (K:A
                         ring):(A^2^2)group) (group_zpow (general_linear_group
                         (K:A ring):(A^2^2)group) (ring_mat2 ((h:B->A) (p:B))
                         (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A
                         ring))) (FST mr)) (group_zpow (general_linear_group
                         (K:A ring):(A^2^2)group) (ring_mat2 (ring_1 (K:A
                         ring)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
                         ((h:B->A) (p:B))) (SND mr))))) =
            gl2_fixed_point_sum r0 k N ((gl2_hecke_constant_term (K:A ring)
                (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                ((h:B->A) (p:B)) (r0:X ring) (psi)))`
  (LABEL_TAC "gen") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r0:X ring`; `k:int`; `N:num`;
      `\i. CARD {x | x IN lattice_vertices (R:B ring,K:A ring) h /\
                     graph_distance (bruhat_tits_edges (R,K) h) x
                      (lattice_vertex_twisted_action K (d:A^2^2)
                         (f:A->A) x) = i}`;
      `psi:A^2^2->X`] CBDH_FIXED_POINT_FORMULA_GEN) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m r. m <= r /\ m + r = k
          ==> ?i. r:int = m + &i /\ k = m + (m + &i)`
  (LABEL_TAC "ex") THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int(r - m)` THEN
    MP_TAC(SPEC `r - m:int` INT_OF_NUM_OF_INT) THEN
    UNDISCH_TAC `m + r:int = k` THEN UNDISCH_TAC `m:int <= r` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THEN REMOVE_THEN "gen" MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `r:int`] THEN
  DISCH_THEN(fun th -> REMOVE_THEN "ex" (MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[INT_ARITH `((m:int) + c) - m = c`; NUM_OF_INT_OF_NUM;
              INT_ARITH `(m:int) + c = m <=> c = &0`; INT_OF_NUM_EQ] THENL
   [(* a finite nonempty fixed set *)
    SUBGOAL_THEN `EVEN i` MP_TAC THENL
     [MP_TAC(SPECL [`m:int`; `i:num`] CBDH_INT_2_DIVIDES_DOUBLE_ADD) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN USE_THEN "par0" ACCEPT_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`; `d:A^2^2`]
     LATTICE_VERTEX_TWISTED_ORBITAL_FIXED_CARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_CASES_TAC `l = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; twisted_unit_orbital_count];
      ALL_TAC] THEN
    SUBGOAL_THEN `?j. l = j + 1` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `l - 1` THEN CBDH_NUM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `2 * (j + 1) = (2 * j + 1) + 1` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(2 * j + 1) + 1 = 2 * j + 2`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `~(2 * j + 2 = 0)`; EVEN_ADD; EVEN_MULT; ARITH;
                ARITH_RULE `(2 * j + 2) DIV 2 - 1 = j`];
    (* an inverted edge *)
    SUBGOAL_THEN `~EVEN i` MP_TAC THENL
     [MP_TAC(SPECL [`m:int`; `i:num`] CBDH_INT_2_DIVIDES_DOUBLE_ADD) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REMOVE_THEN "par1" (MP_TAC o SPECL [`0`; `x0:(A^2->bool)->bool`]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_DIFF; IN_TWISTED_ORBITAL_BALL; ADD_CLAUSES] THEN
        ASM_SIMP_TAC[LATTICE_VERTEX_WITHIN_0] THEN ASM_MESON_TAC[];
        REWRITE_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_ADD; GSYM num_divides;
                    DIVIDES_2; ARITH] THEN
        REWRITE_TAC[num_divides; GSYM INT_2_DIVIDES_ADD] THEN
        CONV_TAC TAUT];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [NOT_EVEN] THEN
    GEN_REWRITE_TAC LAND_CONV [ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`; `d:A^2^2`;
      `x0:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`]
     LATTICE_VERTEX_TWISTED_ORBITAL_SWAP_CARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[ADD1] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `~(2 * l + 1 = 0)`; EVEN_ADD; EVEN_MULT; ARITH;
                ARITH_RULE `(2 * l + 1) DIV 2 = l`]]);;

let GL2_FIXED_POINT_FORMULA = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (r0:X ring) (c:A^2^2) u k
    (psi:A^2^2->X).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        c IN group_carrier (general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K c =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
        psi IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R))) r0)
        ==> (FINITE(fixed_vertex_set (R,K) h c) /\
             ~(fixed_vertex_set (R,K) h c = {})
             ==> ring_sum r0 {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
                  (\mr. ring_mul r0
                         (ring_of_num r0
                           (CARD {x | x IN lattice_vertices (R,K) h /\
                                      graph_distance
                                       (bruhat_tits_edges (R,K) h) x
                                       (lattice_vertex_action K c x) =
                                      num_of_int(SND mr - FST mr)}))
                         (psi (group_mul (general_linear_group K) (group_zpow
                             (general_linear_group K) (ring_mat2 (h p) (ring_0
                             K) (ring_0 K) (ring_1 K)) (FST mr)) (group_zpow
                             (general_linear_group K) (ring_mat2 (ring_1 K)
                             (ring_0 K) (ring_0 K) (h p)) (SND mr))))) =
                 gl2_fixed_point_sum r0 k
                  (unit_orbital_count (R,K) h c) ((gl2_hecke_constant_term K
                      (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) (h p) r0
                      (psi)))) /\
            ((?x0 x1. x0 IN lattice_vertices (R,K) h /\
                      x1 IN lattice_vertices (R,K) h /\
                      lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                      ~(x0 = x1) /\
                      lattice_vertex_action K c x0 = x1 /\
                      lattice_vertex_action K c x1 = x0)
             ==> ring_sum r0 {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
                  (\mr. ring_mul r0
                         (ring_of_num r0
                           (CARD {x | x IN lattice_vertices (R,K) h /\
                                      graph_distance
                                       (bruhat_tits_edges (R,K) h) x
                                       (lattice_vertex_action K c x) =
                                      num_of_int(SND mr - FST mr)}))
                         (psi (group_mul (general_linear_group K) (group_zpow
                             (general_linear_group K) (ring_mat2 (h p) (ring_0
                             K) (ring_0 K) (ring_1 K)) (FST mr)) (group_zpow
                             (general_linear_group K) (ring_mat2 (ring_1 K)
                             (ring_0 K) (ring_0 K) (h p)) (SND mr))))) =
                 gl2_fixed_point_sum r0 k 0 ((gl2_hecke_constant_term K (IMAGE
                     (ring_matrix_map h) (group_carrier(general_linear_group
                     R))) (h p) r0 (psi))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`;
    `r0:X ring`; `c:A^2^2`; `u:B`; `k:int`; `psi:A^2^2->X`]
   GL2_TWISTED_FIXED_POINT_FORMULA) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; I_THM; TWISTED_FIXED_VERTEX_SET_I;
                  TWISTED_UNIT_ORBITAL_COUNT_I;
                  LATTICE_VERTEX_TWISTED_ACTION_I]);;
(* ------------------------------------------------------------------------- *)
(* Complex coefficients: the lemmas above for the ring complex_ring, in the  *)
(* complex notation.                                                         *)
(* ------------------------------------------------------------------------- *)

let CBDH_CX_RULE =
  REWRITE_RULE[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM; IN_UNIV];;

let CBDH_CX_GL2 th =
  GENL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
   (CBDH_CX_RULE(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `complex_ring`] th));;

let CBDH_CX_PAIR th =
  GENL [`G:A group`; `u:A->bool`]
   (CBDH_CX_RULE(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`] th));;

let CBDH_HECKE_FUNCTIONS_ADD_CX = CBDH_CX_PAIR HECKE_FUNCTIONS_ADD;;
let CBDH_HECKE_FUNCTIONS_MUL_CX = CBDH_CX_PAIR HECKE_FUNCTIONS_MUL;;
let CBDH_HECKE_CONVOLUTION_LMUL_CX = CBDH_CX_PAIR HECKE_CONVOLUTION_LMUL;;
let CBDH_CONSTANT_TERM_CLAUSES_CX = CBDH_CX_GL2 CBDH_CONSTANT_TERM_CLAUSES;;
let CBDH_CONSTANT_TERM_CONVOLUTION_DELTA_CX =
  CBDH_CX_GL2 CBDH_CONSTANT_TERM_CONVOLUTION_DELTA;;
let CBDH_CONSTANT_TERM_CONVOLUTION_TP_CX =
  CBDH_CX_GL2 CBDH_CONSTANT_TERM_CONVOLUTION_TP;;
let CBDH_CONSTANT_TERM_ZPOW_CX = CBDH_CX_GL2 CBDH_CONSTANT_TERM_ZPOW;;
let CBDH_CONSTANT_TERM_SCALAR_ZPOW_CX =
  CBDH_CX_GL2 CBDH_CONSTANT_TERM_SCALAR_ZPOW;;
let CBDH_CONSTANT_TERM_CONVOLUTION_SCALAR_ZPOW_CX =
  CBDH_CX_GL2 CBDH_CONSTANT_TERM_CONVOLUTION_SCALAR_ZPOW;;
let CBDH_HECKE_DIAG_POW_RECURSION_CX =
  CBDH_CX_GL2 CBDH_HECKE_DIAG_POW_RECURSION;;
let CBDH_CONSTANT_TERM_DIAG_POW_RECURSION_CX =
  CBDH_CX_GL2 CBDH_CONSTANT_TERM_DIAG_POW_RECURSION;;
let CBDH_GL2_HECKE_LINEAR_EQ_CX = CBDH_CX_GL2 CBDH_GL2_HECKE_LINEAR_EQ;;
let CBDH_GL2_SCALAR_ZPOW_CX = CBDH_CX_GL2 CBDH_GL2_SCALAR_ZPOW;;
let CBDH_RING_SUM_DELTA2_MUL_CX =
  CBDH_CX_RULE(ISPEC `complex_ring` CBDH_RING_SUM_DELTA2_MUL);;

(* ------------------------------------------------------------------------- *)
(* The sequence pw: pw 0 = 2, pw 1 = T, pw(i+2) = T pw(i+1) - q R pw i.      *)
(* Its members are Hecke functions with constant term q^i X^(i,0) + X^(0,i)  *)
(* (the power sum of the Satake parameters).                                 *)
(* ------------------------------------------------------------------------- *)

let CBDH_PW_IN_HECKE_FUNCTIONS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (pw:num->A^2^2->complex).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        pw 0 = (\x. Cx(&2) * (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((group_id (general_linear_group K)))) x) /\
        pw 1 = (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))))
            /\
        (!i. pw (i + 2) =
             (\x. (hecke_convolution (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring) (hecke_indicator (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1
                 K)))) (pw (i + 1)) x -
                  Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R
                      {p}))))) * (hecke_convolution (general_linear_group K)
                      (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) complex_ring)
                      (hecke_indicator (general_linear_group K) (IMAGE
                      (ring_matrix_map h) (group_carrier(general_linear_group
                      R))) complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K)
                      (h p)))) (pw i) x))
        ==> !i. pw i IN (hecke_functions (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) complex_ring ((group_id (general_linear_group (K:A
       ring):(A^2^2)group)))) IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring) /\ (hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0
       (K:A ring)) (ring_1 (K:A ring))))) IN (hecke_functions
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring) /\ (hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0
       (K:A ring)) ((h:B->A) (p:B))))) IN (hecke_functions
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (pw:num->A^2^2->complex) i IN (hecke_functions (general_linear_group
       (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring) /\ pw (i + 1) IN (hecke_functions (general_linear_group
       (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring)`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_MUL_CX THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[ADD1; ARITH_RULE `(i + 1) + 1 = i + 2`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING `a - c * b:complex = a + (--c) * b`] THEN
  MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_ADD_CX THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_MUL_CX THEN REWRITE_TAC[ETA_AX]] THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN ASM_REWRITE_TAC[]);;

let CBDH_PW_CONSTANT_TERM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (pw:num->A^2^2->complex).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        pw 0 = (\x. Cx(&2) * (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((group_id (general_linear_group K)))) x) /\
        pw 1 = (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))))
            /\
        (!i. pw (i + 2) =
             (\x. (hecke_convolution (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring) (hecke_indicator (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1
                 K)))) (pw (i + 1)) x -
                  Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R
                      {p}))))) * (hecke_convolution (general_linear_group K)
                      (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) complex_ring)
                      (hecke_indicator (general_linear_group K) (IMAGE
                      (ring_matrix_map h) (group_carrier(general_linear_group
                      R))) complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K)
                      (h p)))) (pw i) x))
        ==> !i a c. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) complex_ring (pw i))
            (a,c) =
                    (if a = &i /\ c = &0 then
                        Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated
                        R {p}))))) pow i else Cx(&0)) +
                    (if a = &0 /\ c = &i then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "mem" (MATCH_MP CBDH_PW_IN_HECKE_FUNCTIONS th) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 4 l)) THEN
    LABEL_TAC "pw0" (el 4 l) THEN LABEL_TAC "pw1" (el 5 l) THEN
    LABEL_TAC "rec" (el 6 l)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) complex_ring ((group_id (general_linear_group (K:A
       ring):(A^2^2)group)))) IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring) /\ (hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0
       (K:A ring)) (ring_1 (K:A ring))))) IN (hecke_functions
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring) /\ (hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0
       (K:A ring)) ((h:B->A) (p:B))))) IN (hecke_functions
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDH_CONSTANT_TERM_CLAUSES_CX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "add" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "mul" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "c1" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "cT" (el 5 (CONJUNCTS th)) THEN
    LABEL_TAC "cR" (el 6 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!g:A^2^2->complex.
        g IN (hecke_functions (general_linear_group (K:A ring):(A^2^2)group)
            (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            complex_ring)
        ==> (!a b. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
            (h:B->A)) (group_carrier(general_linear_group (R:B
            ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring
            ((hecke_convolution (general_linear_group (K:A ring):(A^2^2)group)
            (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            complex_ring) (hecke_indicator (general_linear_group (K:A
            ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
            (ring_0 (K:A ring)) (ring_1 (K:A ring))))) g)) (a,b) =
                   Cx(&(CARD(ring_carrier(quotient_ring (R:B ring)
                       (ideal_generated (R:B ring) {(p:B)}))))) *
                       (gl2_hecke_constant_term (K:A ring) (IMAGE
                       (ring_matrix_map (h:B->A))
                       (group_carrier(general_linear_group (R:B
                       ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (g))
                       (a - &1,b) + (gl2_hecke_constant_term (K:A ring) (IMAGE
                       (ring_matrix_map (h:B->A))
                       (group_carrier(general_linear_group (R:B
                       ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (g))
                       (a,b - &1)) /\
            (!a b. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
                (h:B->A)) (group_carrier(general_linear_group (R:B
                ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring
                ((hecke_convolution (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring) (hecke_indicator (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
                (ring_0 (K:A ring)) ((h:B->A) (p:B))))) g)) (a,b) =
                   (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
                       (h:B->A)) (group_carrier(general_linear_group (R:B
                       ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (g))
                       (a - &1,b - &1)) /\
            (hecke_convolution (general_linear_group (K:A ring):(A^2^2)group)
                (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring) (hecke_indicator (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
                (ring_0 (K:A ring)) (ring_1 (K:A ring))))) g IN
                (hecke_functions (general_linear_group (K:A ring):(A^2^2)group)
                (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring) /\
            (hecke_convolution (general_linear_group (K:A ring):(A^2^2)group)
                (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring) (hecke_indicator (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
                (ring_0 (K:A ring)) ((h:B->A) (p:B))))) g IN (hecke_functions
                (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
                (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
                (R:B ring):(B^2^2)group))) complex_ring) /\
            (!c. (\x. c * (hecke_convolution (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring) (hecke_indicator (general_linear_group (K:A
                ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
                (ring_0 (K:A ring)) ((h:B->A) (p:B))))) g x) IN
                (hecke_functions (general_linear_group (K:A ring):(A^2^2)group)
                (IMAGE (ring_matrix_map (h:B->A))
                (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
                complex_ring))`
  (LABEL_TAC "conv") THENL
   [X_GEN_TAC `g:A^2^2->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(hecke_convolution (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
         (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
         ring):(B^2^2)group))) complex_ring) (hecke_indicator
         (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
         (h:B->A)) (group_carrier(general_linear_group (R:B
         ring):(B^2^2)group))) complex_ring ((ring_mat2 ((h:B->A) (p:B))
         (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_1 (K:A ring)))))
         (g:A^2^2->complex) IN (hecke_functions (general_linear_group (K:A
         ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
         (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
         complex_ring) /\
      (hecke_convolution (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) complex_ring) (hecke_indicator
          (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) complex_ring ((ring_mat2 ((h:B->A) (p:B))
          (ring_0 (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))))
          (g:A^2^2->complex) IN (hecke_functions (general_linear_group (K:A
          ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
          (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
          complex_ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDH_CONSTANT_TERM_CONVOLUTION_TP_CX THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDH_CONSTANT_TERM_CONVOLUTION_DELTA_CX THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_MUL_CX THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (!a c. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       ((h:B->A) (p:B)) complex_ring ((pw:num->A^2^2->complex) i)) (a,c) =
               (if a = &i /\ c = &0 then Cx(&(CARD(ring_carrier(quotient_ring
                   (R:B ring) (ideal_generated (R:B ring) {(p:B)}))))) pow i
                   else Cx(&0)) +
               (if a = &0 /\ c = &i then Cx(&1) else Cx(&0))) /\
        (!a c. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
            (h:B->A)) (group_carrier(general_linear_group (R:B
            ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (pw (i + 1)))
            (a,c) =
               (if a = &(i + 1) /\ c = &0
                then Cx(&(CARD(ring_carrier(quotient_ring (R:B ring)
                    (ideal_generated (R:B ring) {(p:B)}))))) pow (i + 1) else
                    Cx(&0)) +
               (if a = &0 /\ c = &(i + 1) then Cx(&1) else Cx(&0)))`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
     [USE_THEN "pw0" SUBST1_TAC THEN
      USE_THEN "mul" (MP_TAC o SPECL
       [`Cx(&2)`; `(hecke_indicator (general_linear_group (K:A
           ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
           (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
           complex_ring ((group_id (general_linear_group (K:A
           ring):(A^2^2)group))))`; `(a:int,c:int)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[complex_pow] THEN
      CONV_TAC COMPLEX_RING;
      USE_THEN "pw1" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `a:int = &1 /\ c:int = &0` THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
        REWRITE_TAC[COMPLEX_POW_1; COMPLEX_ADD_RID];
        ASM_REWRITE_TAC[COMPLEX_ADD_LID]]];
    ALL_TAC] THEN
  POP_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "ih0") (LABEL_TAC "ih1")) THEN
  REWRITE_TAC[ADD1; ARITH_RULE `(i + 1) + 1 = i + 2`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  USE_THEN "rec" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_RING `a - c * b:complex = a + (--c) * b`] THEN
  REMOVE_THEN "conv" (fun th ->
    MP_TAC(SPEC `(pw:num->A^2^2->complex) (i + 1)` th) THEN
    MP_TAC(SPEC `(pw:num->A^2^2->complex) i` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`(hecke_convolution (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) complex_ring) (hecke_indicator
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring)) (ring_0
       (K:A ring)) (ring_1 (K:A ring))))) ((pw:num->A^2^2->complex) (i + 1))`;
    `\x. --Cx(&(CARD(ring_carrier(quotient_ring (R:B ring) (ideal_generated
        (R:B ring) {(p:B)}))))) *
         (hecke_convolution (general_linear_group (K:A ring):(A^2^2)group)
             (IMAGE (ring_matrix_map (h:B->A))
             (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
             complex_ring) (hecke_indicator (general_linear_group (K:A
             ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
             (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
             complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0 (K:A ring))
             (ring_0 (K:A ring)) ((h:B->A) (p:B))))) ((pw:num->A^2^2->complex)
             i) x`;
    `(a:int,c:int)`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "mul" (MP_TAC o SPECL
   [`--Cx(&(CARD(ring_carrier(quotient_ring (R:B ring) (ideal_generated (R:B
       ring) {(p:B)})))))`;
    `(hecke_convolution (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) complex_ring) (hecke_indicator
        (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
        (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) complex_ring ((ring_mat2 ((h:B->A) (p:B)) (ring_0
        (K:A ring)) (ring_0 (K:A ring)) ((h:B->A) (p:B)))))
        ((pw:num->A^2^2->complex) i)`;
    `(a:int,c:int)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CBDH_INT_SUB1_EQ; ADD_CLAUSES;
              ARITH_RULE `(i + 1) + 1 = i + 2`] THEN
  ONCE_REWRITE_TAC[CBDH_COND_CX_MUL] THEN
  REWRITE_TAC[ARITH_RULE `i + 2 = SUC(SUC i) /\ i + 1 = SUC i`;
              complex_pow] THEN
  CBDH_COMPLEX_RING_TAC);;

let CBDH_PW_CONVOLUTION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (pw:num->A^2^2->complex)
    (g:A^2^2->complex).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        pw 0 = (\x. Cx(&2) * (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((group_id (general_linear_group K)))) x) /\
        pw 1 = (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))))
            /\
        (!i. pw (i + 2) =
             (\x. (hecke_convolution (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring) (hecke_indicator (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1
                 K)))) (pw (i + 1)) x -
                  Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R
                      {p}))))) * (hecke_convolution (general_linear_group K)
                      (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) complex_ring)
                      (hecke_indicator (general_linear_group K) (IMAGE
                      (ring_matrix_map h) (group_carrier(general_linear_group
                      R))) complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K)
                      (h p)))) (pw i) x)) /\
        g IN (hecke_functions (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) complex_ring)
        ==> !i a c. (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) (h p) complex_ring
            ((hecke_convolution (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring) (pw i) g)) (a,c) =
                    Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R
                        {p}))))) pow i * (gl2_hecke_constant_term K (IMAGE
                        (ring_matrix_map h) (group_carrier(general_linear_group
                        R))) (h p) complex_ring (g)) (a - &i,c) +
                    (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R))) (h p)
                        complex_ring (g)) (a,c - &i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let th7 = end_itlist CONJ (fst(chop_list 7 l)) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 4 l)) THEN ASSUME_TAC(el 7 l) THEN
    ASSUME_TAC(MATCH_MP CBDH_PW_IN_HECKE_FUNCTIONS th7) THEN
    ASSUME_TAC(MATCH_MP CBDH_PW_CONSTANT_TERM th7)) THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDH_CONSTANT_TERM_CLAUSES_CX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(pw:num->A^2^2->complex) i`; `g:A^2^2->complex`; `a:int`; `c:int`] o
   el 3 o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!ij. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) ((h:B->A)
       (p:B)) complex_ring ((pw:num->A^2^2->complex) i)) ij =
         (if ij = (&i,&0) then Cx(&(CARD(ring_carrier(quotient_ring (R:B ring)
             (ideal_generated (R:B ring) {(p:B)}))))) pow i else Cx(&0)) +
         (if ij = (&0,&i) then Cx(&1) else Cx(&0))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]; ALL_TAC] THEN
  REWRITE_TAC[CBDH_RING_SUM_DELTA2_MUL_CX; INT_SUB_RZERO;
              COMPLEX_MUL_LID]);;
(* ------------------------------------------------------------------------- *)
(* The base change homomorphism. Existence: the universal property of the    *)
(* Hecke algebra of the upper datum (localgl2.ml) with target the ring of    *)
(* Hecke functions of the lower datum.                                       *)
(* ------------------------------------------------------------------------- *)

let CBDH_HECKE_BASE_CHANGE_EXISTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (R':D ring) (K':C ring) (h':D->C)
    (p':D) (n:num) (pw:num->A^2^2->complex).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
            DVR R' /\ field_of_fractions (R',K') h' /\ ring_irreducible R' p'
            /\ FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {p'})))
            /\
        0 < n /\
        (CARD(ring_carrier(quotient_ring R' (ideal_generated R' {p'})))) =
            (CARD(ring_carrier(quotient_ring R (ideal_generated R {p})))) EXP n
            /\
        pw 0 = (\x. Cx(&2) * (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((group_id (general_linear_group K)))) x) /\
        pw 1 = (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))))
            /\
        (!i. pw (i + 2) =
             (\x. (hecke_convolution (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring) (hecke_indicator (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1
                 K)))) (pw (i + 1)) x -
                  Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R
                      {p}))))) * (hecke_convolution (general_linear_group K)
                      (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) complex_ring)
                      (hecke_indicator (general_linear_group K) (IMAGE
                      (ring_matrix_map h) (group_carrier(general_linear_group
                      R))) complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K)
                      (h p)))) (pw i) x))
        ==> ?b:(C^2^2->complex)->(A^2^2->complex).
              (!f. f IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring) ==> b f IN (hecke_functions
                  (general_linear_group K) (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R))) complex_ring)) /\
              (!f1 f2. f1 IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring) /\ f2 IN (hecke_functions
                  (general_linear_group K') (IMAGE (ring_matrix_map h')
                  (group_carrier(general_linear_group R'))) complex_ring)
                       ==> b (\x. f1 x + f2 x) = (\x. b f1 x + b f2 x) /\
                           b ((hecke_convolution (general_linear_group K')
                               (IMAGE (ring_matrix_map h')
                               (group_carrier(general_linear_group R')))
                               complex_ring) f1 f2) = (hecke_convolution
                               (general_linear_group K) (IMAGE (ring_matrix_map
                               h) (group_carrier(general_linear_group R)))
                               complex_ring) (b f1) (b f2)) /\
              (!a f. f IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring) ==> b (\x. a * f x) = (\x. a * b f x)) /\
              b (hecke_indicator (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring ((group_id (general_linear_group K')))) =
                  (hecke_indicator (general_linear_group K) (IMAGE
                  (ring_matrix_map h) (group_carrier(general_linear_group R)))
                  complex_ring ((group_id (general_linear_group K)))) /\
              b (hecke_indicator (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring ((ring_mat2 (h' p') (ring_0 K') (ring_0
                  K') (ring_1 K')))) = pw n /\
              b (hecke_indicator (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring ((ring_mat2 (h' p') (ring_0 K') (ring_0
                  K') (h' p')))) = (hecke_indicator (general_linear_group K)
                  (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R))) complex_ring
                  ((ring_mat2 (ring_pow K (h p) (n)) (ring_0 K) (ring_0 K)
                  (ring_pow K (h p) (n)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let thl = end_itlist CONJ (fst(chop_list 4 l) @ snd(chop_list 10 l)) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 l)) THEN
    ASSUME_TAC(MATCH_MP CBDH_PW_IN_HECKE_FUNCTIONS thl)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDH_GL2_SCALAR_ZPOW_CX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 2 (CONJUNCTS th)))) THEN
  SUBGOAL_THEN `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
      (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
      (R:B ring):(B^2^2)group))) complex_ring ((group_id (general_linear_group
      (K:A ring):(A^2^2)group)))) IN (hecke_functions (general_linear_group
      (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
      (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
      complex_ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN EXISTS_TAC `p:B` THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n)) (ring_0 (K:A ring))
       (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A) (p:B)) (n))) IN
       group_carrier (general_linear_group (K:A ring):(A^2^2)group) /\
    (!x. x IN group_carrier (general_linear_group (K:A ring):(A^2^2)group)
         ==> group_mul (general_linear_group (K:A ring):(A^2^2)group)
             (ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n)) (ring_0 (K:A
             ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A) (p:B))
             (n))) x = group_mul (general_linear_group (K:A ring):(A^2^2)group)
             x (ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n)) (ring_0
             (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
             (p:B)) (n))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`; `n:num`]
      CBDH_GL2_SCALAR_ZPOW_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `complex_ring`]
    CBDH_GL2_HECKE_FUNCTION_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`; `complex_ring`;
    `hecke_function_ring (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) complex_ring`;
    `\(c:complex) (x:A^2^2). c * (hecke_indicator (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
        complex_ring ((group_id (general_linear_group (K:A
        ring):(A^2^2)group)))) x`;
    `(pw:num->A^2^2->complex) n`;
    `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
        (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
        ring):(B^2^2)group))) complex_ring ((ring_mat2 (ring_pow (K:A ring)
        ((h:B->A) (p:B)) (n)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow
        (K:A ring) ((h:B->A) (p:B)) (n)))))`]
   GL2_EXISTS_UNIQUE_ALGHOM_HECKE_INDICATOR_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_homomorphism] THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE;
                      IN_UNIV] THEN
      REPEAT CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_MUL_CX THEN
        ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[COMPLEX_MUL_LZERO];
        REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX];
        REWRITE_TAC[COMPLEX_MUL_LNEG];
        REWRITE_TAC[COMPLEX_ADD_RDISTRIB];
        MAP_EVERY X_GEN_TAC [`c1:complex`; `c2:complex`] THEN
        SUBGOAL_THEN
         `(\x. c2 * (hecke_indicator (general_linear_group (K:A
             ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
             (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
             complex_ring ((group_id (general_linear_group (K:A
             ring):(A^2^2)group)))) x) IN (hecke_functions
             (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
             (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
             (R:B ring):(B^2^2)group))) complex_ring)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_MUL_CX THEN
             ASM_REWRITE_TAC[ETA_AX];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`(general_linear_group (K:A ring):(A^2^2)group)`; `(IMAGE
             (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
             (R:B ring):(B^2^2)group)))`; `c1:complex`; `(hecke_indicator
             (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
             (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
             (R:B ring):(B^2^2)group))) complex_ring ((group_id
             (general_linear_group (K:A ring):(A^2^2)group))))`;
          `\x. c2 * (hecke_indicator (general_linear_group (K:A
              ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
              complex_ring ((group_id (general_linear_group (K:A
              ring):(A^2^2)group)))) x`]
         CBDH_HECKE_CONVOLUTION_LMUL_CX) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL
         [`(general_linear_group (K:A ring):(A^2^2)group)`; `(IMAGE
             (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
             (R:B ring):(B^2^2)group)))`; `complex_ring`; `\x. c2 *
             (hecke_indicator (general_linear_group (K:A ring):(A^2^2)group)
             (IMAGE (ring_matrix_map (h:B->A))
             (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
             complex_ring ((group_id (general_linear_group (K:A
             ring):(A^2^2)group)))) x`]
         HECKE_CONVOLUTION_LID) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[COMPLEX_MUL_ASSOC]];
      REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(general_linear_group (K:A ring):(A^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group)))`; `complex_ring`; `(ring_mat2 (ring_pow (K:A
          ring) ((h:B->A) (p:B)) (n)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
          (ring_pow (K:A ring) ((h:B->A) (p:B)) (n)))`]
        HECKE_INDICATOR_CENTRAL_UNIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `(hecke_indicator (general_linear_group (K:A
          ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
          (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
          complex_ring (group_inv (general_linear_group (K:A
          ring):(A^2^2)group) (ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B))
          (n)) (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring)
          ((h:B->A) (p:B)) (n)))))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
      EXISTS_TAC `p:B` THEN ASM_SIMP_TAC[GROUP_INV]];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:(C^2^2->complex)->(A^2^2->complex)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `f:C^2^2->complex`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(b:(C^2^2->complex)->(A^2^2->complex)) f IN (hecke_functions
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (K:A ring):(A^2^2)group)`; `(IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group)))`; `a:complex`; `(hecke_indicator
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((group_id (general_linear_group (K:A
       ring):(A^2^2)group))))`;
    `(b:(C^2^2->complex)->(A^2^2->complex)) f`]
   CBDH_HECKE_CONVOLUTION_LMUL_CX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (K:A ring):(A^2^2)group)`; `(IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group)))`; `complex_ring`;
    `(b:(C^2^2->complex)->(A^2^2->complex)) f`]
   HECKE_CONVOLUTION_LID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The constant terms of b f: those of f with the exponents multiplied by n. *)
(* On the basis this is an induction along T * E(N+1) = E(N+2) + .. on the   *)
(* upper side and its image under b on the lower side; in general it follows *)
(* by linearity.                                                             *)
(* ------------------------------------------------------------------------- *)

let CBDH_HECKE_BASE_CHANGE_CONSTANT_TERM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (R':D ring) (K':C ring) (h':D->C)
    (p':D) (n:num) (pw:num->A^2^2->complex)
    (b:(C^2^2->complex)->(A^2^2->complex)).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
            DVR R' /\ field_of_fractions (R',K') h' /\ ring_irreducible R' p'
            /\ FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {p'})))
            /\
        0 < n /\
        (CARD(ring_carrier(quotient_ring R' (ideal_generated R' {p'})))) =
            (CARD(ring_carrier(quotient_ring R (ideal_generated R {p})))) EXP n
            /\
        pw 0 = (\x. Cx(&2) * (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((group_id (general_linear_group K)))) x) /\
        pw 1 = (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))))
            /\
        (!i. pw (i + 2) =
             (\x. (hecke_convolution (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring) (hecke_indicator (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1
                 K)))) (pw (i + 1)) x -
                  Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R
                      {p}))))) * (hecke_convolution (general_linear_group K)
                      (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) complex_ring)
                      (hecke_indicator (general_linear_group K) (IMAGE
                      (ring_matrix_map h) (group_carrier(general_linear_group
                      R))) complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K)
                      (h p)))) (pw i) x)) /\
        (!f. f IN (hecke_functions (general_linear_group K') (IMAGE
            (ring_matrix_map h') (group_carrier(general_linear_group R')))
            complex_ring) ==> b f IN (hecke_functions (general_linear_group K)
            (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring)) /\
        (!f1 f2. f1 IN (hecke_functions (general_linear_group K') (IMAGE
            (ring_matrix_map h') (group_carrier(general_linear_group R')))
            complex_ring) /\ f2 IN (hecke_functions (general_linear_group K')
            (IMAGE (ring_matrix_map h') (group_carrier(general_linear_group
            R'))) complex_ring)
                 ==> b (\x. f1 x + f2 x) = (\x. b f1 x + b f2 x) /\
                     b ((hecke_convolution (general_linear_group K') (IMAGE
                         (ring_matrix_map h')
                         (group_carrier(general_linear_group R')))
                         complex_ring) f1 f2) = (hecke_convolution
                         (general_linear_group K) (IMAGE (ring_matrix_map h)
                         (group_carrier(general_linear_group R))) complex_ring)
                         (b f1) (b f2)) /\
        (!a f. f IN (hecke_functions (general_linear_group K') (IMAGE
            (ring_matrix_map h') (group_carrier(general_linear_group R')))
            complex_ring) ==> b (\x. a * f x) = (\x. a * b f x)) /\
        b (hecke_indicator (general_linear_group K') (IMAGE (ring_matrix_map
            h') (group_carrier(general_linear_group R'))) complex_ring
            ((group_id (general_linear_group K')))) = (hecke_indicator
            (general_linear_group K) (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group R))) complex_ring ((group_id
            (general_linear_group K)))) /\
        b (hecke_indicator (general_linear_group K') (IMAGE (ring_matrix_map
            h') (group_carrier(general_linear_group R'))) complex_ring
            ((ring_mat2 (h' p') (ring_0 K') (ring_0 K') (ring_1 K')))) = pw n
            /\
        b (hecke_indicator (general_linear_group K') (IMAGE (ring_matrix_map
            h') (group_carrier(general_linear_group R'))) complex_ring
            ((ring_mat2 (h' p') (ring_0 K') (ring_0 K') (h' p')))) =
            (hecke_indicator (general_linear_group K) (IMAGE (ring_matrix_map
            h) (group_carrier(general_linear_group R))) complex_ring
            ((ring_mat2 (ring_pow K (h p) (n)) (ring_0 K) (ring_0 K) (ring_pow
            K (h p) (n)))))
        ==> (!f a c. f IN (hecke_functions (general_linear_group K') (IMAGE
            (ring_matrix_map h') (group_carrier(general_linear_group R')))
            complex_ring)
                     ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                         (group_carrier(general_linear_group R))) (h p)
                         complex_ring (b f)) (&n * a,&n * c) =
                         (gl2_hecke_constant_term K' (IMAGE (ring_matrix_map
                         h') (group_carrier(general_linear_group R'))) (h' p')
                         complex_ring (f)) (a,c)) /\
            (!f a c. f IN (hecke_functions (general_linear_group K') (IMAGE
                (ring_matrix_map h') (group_carrier(general_linear_group R')))
                complex_ring) /\
                     ~((&n:int) divides a /\ (&n:int) divides c)
                     ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map h)
                         (group_carrier(general_linear_group R))) (h p)
                         complex_ring (b f)) (a,c) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let thl = end_itlist CONJ
     (fst(chop_list 4 l) @ fst(chop_list 3 (snd(chop_list 10 l)))) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 l)) THEN
    LABEL_TAC "npos" (el 8 l) THEN LABEL_TAC "qq" (SYM(el 9 l)) THEN
    LABEL_TAC "bmem" (el 13 l) THEN LABEL_TAC "badd" (el 14 l) THEN
    LABEL_TAC "bmul" (el 15 l) THEN LABEL_TAC "b1" (el 16 l) THEN
    LABEL_TAC "bT" (el 17 l) THEN LABEL_TAC "bR" (el 18 l) THEN
    LABEL_TAC "pwmem" (MATCH_MP CBDH_PW_IN_HECKE_FUNCTIONS thl) THEN
    LABEL_TAC "pwct" (MATCH_MP CBDH_PW_CONSTANT_TERM thl) THEN
    LABEL_TAC "pwconv"
     (GEN `g:A^2^2->complex` (DISCH `(g:A^2^2->complex) IN (hecke_functions
         (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
         (h:B->A)) (group_carrier(general_linear_group (R:B
         ring):(B^2^2)group))) complex_ring)`
       (MATCH_MP CBDH_PW_CONVOLUTION
         (end_itlist CONJ
           (fst(chop_list 4 l) @ fst(chop_list 3 (snd(chop_list 10 l))) @
            [ASSUME `(g:A^2^2->complex) IN (hecke_functions
                (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
                (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
                (R:B ring):(B^2^2)group))) complex_ring)`])))))) THEN
  SUBGOAL_THEN `~(&n:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN CBDH_NUM_ARITH_TAC; ALL_TAC] THEN
  (* the two data *)
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`]
    CBDH_GL2_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDH_CONSTANT_TERM_CLAUSES_CX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "add" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "mul" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "c1" (el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`]
    CBDH_CONSTANT_TERM_CLAUSES_CX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "add'" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "mul'" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "c1'" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "cT'" (el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`]
    CBDH_GL2_SCALAR_ZPOW_CX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "zmem'" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "zmul'" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "zadd'" (el 4 (CONJUNCTS th))) THEN
  (* membership facts *)
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
       (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
       ring):(B^2^2)group))) complex_ring ((group_id (general_linear_group (K:A
       ring):(A^2^2)group)))) IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring) /\ (hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n))
       (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
       (p:B)) (n))))) IN (hecke_functions (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring) /\
    (hecke_indicator (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
        (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring ((group_id (general_linear_group
        (K':C ring):(C^2^2)group)))) IN (hecke_functions (general_linear_group
        (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
        (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
        complex_ring) /\ (hecke_indicator (general_linear_group (K':C
        ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
        (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
        complex_ring ((ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C ring))
        (ring_0 (K':C ring)) (ring_1 (K':C ring))))) IN (hecke_functions
        (general_linear_group (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map
        (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring) /\
    (hecke_indicator (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
        (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring ((ring_mat2 ((h':D->C) (p':D))
        (ring_0 (K':C ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D))))) IN
        (hecke_functions (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
        (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring) /\ (!k. (hecke_indicator
        (general_linear_group (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map
        (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
        (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
        ((h':D->C) (p':D)) (k))))) IN (hecke_functions (general_linear_group
        (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
        (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
        complex_ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY GEN_TAC THEN
    MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THENL
     [EXISTS_TAC `p:B`; EXISTS_TAC `p:B`; EXISTS_TAC `p':D`;
      EXISTS_TAC `p':D`; EXISTS_TAC `p':D`; EXISTS_TAC `p':D`] THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`; `n:num`]
      CBDH_GL2_SCALAR_ZPOW_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k. (b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
       (general_linear_group (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map
       (h':D->C)) (group_carrier(general_linear_group (R':D
       ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
       (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
       ((h':D->C) (p':D)) (k))))) IN (hecke_functions (general_linear_group
       (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring)) /\
    (!k. (hecke_convolution (general_linear_group (K':C ring):(C^2^2)group)
        (IMAGE (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
        (R':D ring):(D^2^2)group))) complex_ring) (hecke_indicator
        (general_linear_group (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map
        (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring ((ring_mat2 ((h':D->C) (p':D))
        (ring_0 (K':C ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D)))))
        (hecke_indicator (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
        (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
        (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
        ((h':D->C) (p':D)) (k))))) IN (hecke_functions (general_linear_group
        (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
        (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
        complex_ring)) /\
    (!k c. (\x. c * (hecke_convolution (general_linear_group (K':C
        ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
        (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
        complex_ring) (hecke_indicator (general_linear_group (K':C
        ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
        (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
        complex_ring ((ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C ring))
        (ring_0 (K':C ring)) ((h':D->C) (p':D))))) (hecke_indicator
        (general_linear_group (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map
        (h':D->C)) (group_carrier(general_linear_group (R':D
        ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
        (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
        ((h':D->C) (p':D)) (k))))) x) IN (hecke_functions (general_linear_group
        (K':C ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
        (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
        complex_ring))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      GEN_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN REPEAT GEN_TAC THEN
      MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_MUL_CX THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k. (hecke_convolution (general_linear_group (K:A ring):(A^2^2)group)
       (IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
       (R:B ring):(B^2^2)group))) complex_ring) (hecke_indicator
       (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n))
       (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
       (p:B)) (n)))))
           ((b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
               (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
               (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
               (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1
               (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow
               (K':C ring) ((h':D->C) (p':D)) (k)))))) IN
         (hecke_functions (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
             (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
             (R:B ring):(B^2^2)group))) complex_ring)) /\
    (!k c. (\x. c * (hecke_convolution (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
        complex_ring) (hecke_indicator (general_linear_group (K:A
        ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
        (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
        complex_ring ((ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n))
        (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
        (p:B)) (n)))))
                  ((b:(C^2^2->complex)->(A^2^2->complex))
                   (hecke_indicator (general_linear_group (K':C
                       ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                       (group_carrier(general_linear_group (R':D
                       ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1
                       (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                       (ring_pow (K':C ring) ((h':D->C) (p':D)) (k)))))) x) IN
                       (hecke_functions (general_linear_group (K:A
                       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
                       (group_carrier(general_linear_group (R:B
                       ring):(B^2^2)group))) complex_ring))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN REPEAT GEN_TAC THEN
      MATCH_MP_TAC CBDH_HECKE_FUNCTIONS_MUL_CX THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  (* the constant term of the indicator of the scalar p^n *)
  SUBGOAL_THEN
   `!a c. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group))) ((h:B->A)
       (p:B)) complex_ring ((hecke_indicator (general_linear_group (K:A
       ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
       (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       complex_ring ((ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n))
       (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring) ((h:B->A)
       (p:B)) (n))))))) (a,c) =
          if a = &n /\ c = &n then Cx(&1) else Cx(&0)`
  (LABEL_TAC "cZ") THENL
   [MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`; `n:num`]
      CBDH_GL2_SCALAR_ZPOW_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
      CBDH_CONSTANT_TERM_SCALAR_ZPOW_CX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the recursion on the lower side *)
  SUBGOAL_THEN
   `!N a c.
        (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            ((h:B->A) (p:B)) complex_ring
            ((b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N + 2)))))))
          (a,c) +
        Cx(&((CARD(ring_carrier(quotient_ring (R':D ring) (ideal_generated
            (R':D ring) {(p':D)})))) + (if N = 0 then 1 else 0))) *
        (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            ((h:B->A) (p:B)) complex_ring (b (hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N))))))) (a - &n,c - &n) =
        Cx(&(CARD(ring_carrier(quotient_ring (R:B ring) (ideal_generated (R:B
            ring) {(p:B)}))))) pow n * (gl2_hecke_constant_term (K:A ring)
            (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            ((h:B->A) (p:B)) complex_ring (b (hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N + 1))))))) (a - &n,c) +
        (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
            ((h:B->A) (p:B)) complex_ring (b (hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N + 1))))))) (a,c - &n)`
  (LABEL_TAC "low") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`; `N:num`]
      CBDH_HECKE_DIAG_POW_RECURSION_CX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `cc = Cx(&((CARD(ring_carrier(quotient_ring (R':D ring)
        (ideal_generated (R':D ring) {(p':D)})))) + (if N = 0 then 1 else 0)))`
        THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `b:(C^2^2->complex)->(A^2^2->complex)`) THEN
    USE_THEN "badd" (MP_TAC o SPECL
     [`(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((ring_mat2 ((h':D->C) (p':D))
         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_1 (K':C ring)))))`;
         `(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group)
         (IMAGE (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
         (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
         ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (N + 1)))))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "bT" SUBST1_TAC THEN
    USE_THEN "badd" (MP_TAC o SPECL
     [`(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (N + 2)))))`;
      `\x. cc * (hecke_convolution (general_linear_group (K':C
          ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
          (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
          complex_ring) (hecke_indicator (general_linear_group (K':C
          ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
          (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
          complex_ring ((ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C ring))
          (ring_0 (K':C ring)) ((h':D->C) (p':D))))) (hecke_indicator
          (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
          (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
          ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
          (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
          ((h':D->C) (p':D)) (N))))) x`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "bmul" (MP_TAC o SPECL
     [`cc:complex`; `(hecke_convolution (general_linear_group (K':C
         ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
         (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
         complex_ring) (hecke_indicator (general_linear_group (K':C
         ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
         (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
         complex_ring ((ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C ring))
         (ring_0 (K':C ring)) ((h':D->C) (p':D))))) (hecke_indicator
         (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (N)))))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "badd" (MP_TAC o SPECL
     [`(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((ring_mat2 ((h':D->C) (p':D))
         (ring_0 (K':C ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D)))))`;
         `(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group)
         (IMAGE (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
         (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
         ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (N)))))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "bR" SUBST1_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\ff:A^2^2->complex. (gl2_hecke_constant_term (K:A ring) (IMAGE
         (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
         ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (ff))
         (a:int,c:int)`) THEN
    REWRITE_TAC[] THEN
    USE_THEN "pwconv" (MP_TAC o SPEC
     `(b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
         (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (N + 1)))))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "add" (MP_TAC o SPECL
     [`(b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
         (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (N + 2)))))`;
      `\x. cc * (hecke_convolution (general_linear_group (K:A
          ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
          (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
          complex_ring) (hecke_indicator (general_linear_group (K:A
          ring):(A^2^2)group) (IMAGE (ring_matrix_map (h:B->A))
          (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
          complex_ring ((ring_mat2 (ring_pow (K:A ring) ((h:B->A) (p:B)) (n))
          (ring_0 (K:A ring)) (ring_0 (K:A ring)) (ring_pow (K:A ring)
          ((h:B->A) (p:B)) (n)))))
                 ((b:(C^2^2->complex)->(A^2^2->complex))
                  (hecke_indicator (general_linear_group (K':C
                      ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                      (group_carrier(general_linear_group (R':D
                      ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1
                      (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                      (ring_pow (K':C ring) ((h':D->C) (p':D)) (N)))))) x`;
      `(a:int,c:int)`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL
     [`cc:complex`;
      `(hecke_convolution (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) complex_ring) (hecke_indicator
          (general_linear_group (K:A ring):(A^2^2)group) (IMAGE
          (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group (R:B
          ring):(B^2^2)group))) complex_ring ((ring_mat2 (ring_pow (K:A ring)
          ((h:B->A) (p:B)) (n)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
          (ring_pow (K:A ring) ((h:B->A) (p:B)) (n)))))
        ((b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N))))))`;
      `(a:int,c:int)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `(hecke_indicator
         (general_linear_group (K:A ring):(A^2^2)group) (IMAGE (ring_matrix_map
         (h:B->A)) (group_carrier(general_linear_group (R:B
         ring):(B^2^2)group))) complex_ring ((ring_mat2 (ring_pow (K:A ring)
         ((h:B->A) (p:B)) (n)) (ring_0 (K:A ring)) (ring_0 (K:A ring))
         (ring_pow (K:A ring) ((h:B->A) (p:B)) (n)))))`;
      `(b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
          (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
          (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
          ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
          (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
          ((h':D->C) (p':D)) (N)))))`;
      `&n:int`; `&n:int`]
      CBDH_CONSTANT_TERM_CONVOLUTION_DELTA_CX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* the recursion on the upper side *)
  SUBGOAL_THEN
   `!N a c.
        (gl2_hecke_constant_term (K':C ring) (IMAGE (ring_matrix_map (h':D->C))
            (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
            ((h':D->C) (p':D)) complex_ring ((hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N + 2))))))) (a,c) +
        Cx(&((CARD(ring_carrier(quotient_ring (R':D ring) (ideal_generated
            (R':D ring) {(p':D)})))) + (if N = 0 then 1 else 0))) *
        (gl2_hecke_constant_term (K':C ring) (IMAGE (ring_matrix_map (h':D->C))
            (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
            ((h':D->C) (p':D)) complex_ring ((hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N))))))) (a - &1,c - &1) =
        Cx(&(CARD(ring_carrier(quotient_ring (R:B ring) (ideal_generated (R:B
            ring) {(p:B)}))))) pow n * (gl2_hecke_constant_term (K':C ring)
            (IMAGE (ring_matrix_map (h':D->C))
            (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
            ((h':D->C) (p':D)) complex_ring ((hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N + 1))))))) (a - &1,c) +
        (gl2_hecke_constant_term (K':C ring) (IMAGE (ring_matrix_map (h':D->C))
            (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
            ((h':D->C) (p':D)) complex_ring ((hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
            ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C
            ring) ((h':D->C) (p':D)) (N + 1))))))) (a,c - &1)`
  (LABEL_TAC "upp") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`; `N:num`; `a:int`; `c:int`]
      CBDH_CONSTANT_TERM_DIAG_POW_RECURSION_CX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "qq" (fun th ->
      REWRITE_TAC[SYM th; GSYM REAL_OF_NUM_POW; CX_POW]);
    ALL_TAC] THEN
  (* the indicators of diag(1,p'^N) *)
  SUBGOAL_THEN
   `!N. ((!a c. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       ((h:B->A) (p:B)) complex_ring ((b:(C^2^2->complex)->(A^2^2->complex))
                       (hecke_indicator (general_linear_group (K':C
                           ring):(C^2^2)group) (IMAGE (ring_matrix_map
                           (h':D->C)) (group_carrier(general_linear_group (R':D
                           ring):(D^2^2)group))) complex_ring ((ring_mat2
                           (ring_1 (K':C ring)) (ring_0 (K':C ring)) (ring_0
                           (K':C ring)) (ring_pow (K':C ring) ((h':D->C)
                           (p':D)) (N))))))) (&n * a,&n * c) =
                (gl2_hecke_constant_term (K':C ring) (IMAGE (ring_matrix_map
                    (h':D->C)) (group_carrier(general_linear_group (R':D
                    ring):(D^2^2)group))) ((h':D->C) (p':D)) complex_ring
                    ((hecke_indicator (general_linear_group (K':C
                    ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                    (group_carrier(general_linear_group (R':D
                    ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1
                    (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                    (ring_pow (K':C ring) ((h':D->C) (p':D)) (N))))))) (a,c))
                    /\
         (!a c. ~((&n:int) divides a /\ (&n:int) divides c)
                ==> (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
                    (h:B->A)) (group_carrier(general_linear_group (R:B
                    ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (b
                    (hecke_indicator (general_linear_group (K':C
                    ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                    (group_carrier(general_linear_group (R':D
                    ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1
                    (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                    (ring_pow (K':C ring) ((h':D->C) (p':D)) (N))))))) (a,c) =
                    Cx(&0))) /\
        ((!a c. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
            (h:B->A)) (group_carrier(general_linear_group (R:B
            ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (b
            (hecke_indicator (general_linear_group (K':C ring):(C^2^2)group)
            (IMAGE (ring_matrix_map (h':D->C))
            (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
            complex_ring ((ring_mat2 (ring_1 (K':C ring)) (ring_0 (K':C ring))
            (ring_0 (K':C ring)) (ring_pow (K':C ring) ((h':D->C) (p':D)) (N +
            1))))))) (&n * a,&n * c) =
                (gl2_hecke_constant_term (K':C ring) (IMAGE (ring_matrix_map
                    (h':D->C)) (group_carrier(general_linear_group (R':D
                    ring):(D^2^2)group))) ((h':D->C) (p':D)) complex_ring
                    ((hecke_indicator (general_linear_group (K':C
                    ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                    (group_carrier(general_linear_group (R':D
                    ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1
                    (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                    (ring_pow (K':C ring) ((h':D->C) (p':D)) (N + 1)))))))
                    (a,c)) /\
         (!a c. ~((&n:int) divides a /\ (&n:int) divides c)
                ==> (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
                    (h:B->A)) (group_carrier(general_linear_group (R:B
                    ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (b
                    (hecke_indicator (general_linear_group (K':C
                    ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                    (group_carrier(general_linear_group (R':D
                    ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1
                    (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                    (ring_pow (K':C ring) ((h':D->C) (p':D)) (N + 1)))))))
                    (a,c) = Cx(&0)))`
  (LABEL_TAC "diag") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_pow; GSYM RING_MATRIX_1_MAT2;
                    GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
        ASM_REWRITE_TAC[INT_ENTIRE] THEN REPEAT GEN_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
        REWRITE_TAC[CBDH_INT_DIVIDES_0_REFL];
        ASM_SIMP_TAC[RING_POW_1] THEN
        SUBGOAL_THEN `(hecke_indicator (general_linear_group (K':C
            ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
            (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
            complex_ring ((ring_mat2 (ring_1 (K':C ring)) (ring_0 (K':C ring))
            (ring_0 (K':C ring)) ((h':D->C) (p':D))))) = (hecke_indicator
            (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
            (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
            (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 ((h':D->C)
            (p':D)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_1 (K':C
            ring)))))` SUBST1_TAC THENL
         [MATCH_MP_TAC GL2_HECKE_INDICATOR_DIAG_SWAP THEN
          ASM_REWRITE_TAC[RING_1];
          ALL_TAC] THEN
        REMOVE_THEN "qq" (fun th ->
          ASM_REWRITE_TAC[SYM th; GSYM REAL_OF_NUM_POW; CX_POW]) THEN
        SUBGOAL_THEN
         `(!x:int. &n * x = &n <=> x = &1) /\
          (!x:int. &n * x = &0 <=> x = &0)`
        (fun th -> REWRITE_TAC[th]) THENL
         [ASM_REWRITE_TAC[INT_ENTIRE] THEN GEN_TAC THEN
          MP_TAC(SPECL [`&n:int`; `x:int`; `&1:int`] INT_EQ_MUL_LCANCEL) THEN
          ASM_REWRITE_TAC[INT_MUL_RID];
          ALL_TAC] THEN
        CONJ_TAC THEN REPEAT GEN_TAC THENL
         [ASM_CASES_TAC `a:int = &1 /\ c:int = &0` THENL
           [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
            REWRITE_TAC[COMPLEX_ADD_RID];
            ASM_REWRITE_TAC[COMPLEX_ADD_LID]];
          ASM_CASES_TAC `a:int = &n /\ c:int = &0` THENL
           [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
            REWRITE_TAC[CBDH_INT_DIVIDES_0_REFL];
            ALL_TAC] THEN
          ASM_CASES_TAC `a:int = &0 /\ c:int = &n` THENL
           [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
            REWRITE_TAC[CBDH_INT_DIVIDES_0_REFL];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[COMPLEX_ADD_LID]]];
      ALL_TAC] THEN
    POP_ASSUM(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "a0") (LABEL_TAC "b0"))
     (CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "b1'"))) THEN
    REWRITE_TAC[ADD1; ARITH_RULE `(N + 1) + 1 = N + 2`] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THENL
     [REMOVE_THEN "low" (MP_TAC o SPECL
       [`N:num`; `&n * a:int`; `&n * c:int`]) THEN
      REMOVE_THEN "upp" (MP_TAC o SPECL [`N:num`; `a:int`; `c:int`]) THEN
      REWRITE_TAC[INT_ARITH `(n:int) * a - n = n * (a - &1)`] THEN
      ASM_REWRITE_TAC[] THEN CBDH_COMPLEX_RING_TAC;
      DISCH_TAC THEN
      REMOVE_THEN "low" (MP_TAC o SPECL [`N:num`; `a:int`; `c:int`]) THEN
      SUBGOAL_THEN
       `~((&n:int) divides a - &n /\ (&n:int) divides c - &n) /\
        ~((&n:int) divides a - &n /\ (&n:int) divides c) /\
        ~((&n:int) divides a /\ (&n:int) divides c - &n)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[INTEGER_RULE
         `(n:int) divides a - n <=> n divides a`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "b0" (MP_TAC o SPECL [`a - &n:int`; `c - &n:int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "b1'" (MP_TAC o SPECL [`a - &n:int`; `c:int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "b1'" (MP_TAC o SPECL [`a:int`; `c - &n:int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CBDH_COMPLEX_RING_TAC];
    ALL_TAC] THEN
  (* the scalars *)
  SUBGOAL_THEN
   `!m a c. (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map
       (h:B->A)) (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
       ((h:B->A) (p:B)) complex_ring ((b:(C^2^2->complex)->(A^2^2->complex))
                   (hecke_indicator (general_linear_group (K':C
                       ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                       (group_carrier(general_linear_group (R':D
                       ring):(D^2^2)group))) complex_ring ((group_zpow
                       (general_linear_group (K':C ring):(C^2^2)group)
                       (ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C ring))
                       (ring_0 (K':C ring)) ((h':D->C) (p':D))) (m)))))) (a,c)
                       =
            if a = m * &n /\ c = m * &n then Cx(&1) else Cx(&0)`
  (LABEL_TAC "sc") THENL
   [MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `\m:int. (b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
          (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
          (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
          ring):(D^2^2)group))) complex_ring ((group_zpow (general_linear_group
          (K':C ring):(C^2^2)group) (ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C
          ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D))) (m))))`;
      `&n:int`; `&n:int`] CBDH_CONSTANT_TERM_ZPOW_CX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "bmem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`m:int`; `k:int`] THEN
      USE_THEN "zadd'" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "badd" (MP_TAC o SPECL
       [`(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group)
           (IMAGE (ring_matrix_map (h':D->C))
           (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
           complex_ring ((group_zpow (general_linear_group (K':C
           ring):(C^2^2)group) (ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C
           ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D))) (m))))`;
           `(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group)
           (IMAGE (ring_matrix_map (h':D->C))
           (group_carrier(general_linear_group (R':D ring):(D^2^2)group)))
           complex_ring ((group_zpow (general_linear_group (K':C
           ring):(C^2^2)group) (ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C
           ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D))) (k))))`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
      REWRITE_TAC[GROUP_ZPOW_0] THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_ZPOW_1] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the basis *)
  SUBGOAL_THEN
   `!m r. m <= r
          ==> (!a c. (gl2_hecke_constant_term (K:A ring) (IMAGE
              (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group
              (R:B ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring
              ((b:(C^2^2->complex)->(A^2^2->complex))
                            (hecke_indicator (general_linear_group (K':C
                                ring):(C^2^2)group) (IMAGE (ring_matrix_map
                                (h':D->C)) (group_carrier(general_linear_group
                                (R':D ring):(D^2^2)group))) complex_ring
                                ((group_mul (general_linear_group (K':C
                                ring):(C^2^2)group) (group_zpow
                                (general_linear_group (K':C ring):(C^2^2)group)
                                (ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C
                                ring)) (ring_0 (K':C ring)) (ring_1 (K':C
                                ring))) (m)) (group_zpow (general_linear_group
                                (K':C ring):(C^2^2)group) (ring_mat2 (ring_1
                                (K':C ring)) (ring_0 (K':C ring)) (ring_0 (K':C
                                ring)) ((h':D->C) (p':D))) (r))))))) (&n * a,&n
                                * c) =
                     (gl2_hecke_constant_term (K':C ring) (IMAGE
                         (ring_matrix_map (h':D->C))
                         (group_carrier(general_linear_group (R':D
                         ring):(D^2^2)group))) ((h':D->C) (p':D)) complex_ring
                         ((hecke_indicator (general_linear_group (K':C
                         ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                         (group_carrier(general_linear_group (R':D
                         ring):(D^2^2)group))) complex_ring ((group_mul
                         (general_linear_group (K':C ring):(C^2^2)group)
                         (group_zpow (general_linear_group (K':C
                         ring):(C^2^2)group) (ring_mat2 ((h':D->C) (p':D))
                         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_1
                         (K':C ring))) (m)) (group_zpow (general_linear_group
                         (K':C ring):(C^2^2)group) (ring_mat2 (ring_1 (K':C
                         ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                         ((h':D->C) (p':D))) (r))))))) (a,c)) /\
              (!a c. ~((&n:int) divides a /\ (&n:int) divides c)
                     ==> (gl2_hecke_constant_term (K:A ring) (IMAGE
                         (ring_matrix_map (h:B->A))
                         (group_carrier(general_linear_group (R:B
                         ring):(B^2^2)group))) ((h:B->A) (p:B)) complex_ring (b
                         (hecke_indicator (general_linear_group (K':C
                         ring):(C^2^2)group) (IMAGE (ring_matrix_map (h':D->C))
                         (group_carrier(general_linear_group (R':D
                         ring):(D^2^2)group))) complex_ring ((group_mul
                         (general_linear_group (K':C ring):(C^2^2)group)
                         (group_zpow (general_linear_group (K':C
                         ring):(C^2^2)group) (ring_mat2 ((h':D->C) (p':D))
                         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_1
                         (K':C ring))) (m)) (group_zpow (general_linear_group
                         (K':C ring):(C^2^2)group) (ring_mat2 (ring_1 (K':C
                         ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring))
                         ((h':D->C) (p':D))) (r))))))) (a,c) = Cx(&0))`
  (LABEL_TAC "basis") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?i. r:int = m + &i`
     (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `num_of_int(r - m)` THEN
      MP_TAC(SPEC `r - m:int` INT_OF_NUM_OF_INT) THEN
      UNDISCH_TAC `m:int <= r` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K':C ring`; `(h':D->C) p'`; `m:int`; `i:num`]
      CBDH_GL2_DIAG_ZPOW_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "zmul'" (MP_TAC o SPECL [`m:int`; `(ring_mat2 (ring_1 (K':C ring))
        (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
        ((h':D->C) (p':D)) (i)))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "badd" (MP_TAC o SPECL
     [`(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((group_zpow (general_linear_group
         (K':C ring):(C^2^2)group) (ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C
         ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D))) (m))))`;
         `(hecke_indicator (general_linear_group (K':C ring):(C^2^2)group)
         (IMAGE (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group
         (R':D ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C
         ring)) (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (i)))))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `(b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
          (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
          (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
          ring):(D^2^2)group))) complex_ring ((group_zpow (general_linear_group
          (K':C ring):(C^2^2)group) (ring_mat2 ((h':D->C) (p':D)) (ring_0 (K':C
          ring)) (ring_0 (K':C ring)) ((h':D->C) (p':D))) (m))))`;
      `(b:(C^2^2->complex)->(A^2^2->complex)) (hecke_indicator
          (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
          (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
          ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
          (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
          ((h':D->C) (p':D)) (i)))))`;
      `m * &n:int`; `m * &n:int`]
      CBDH_CONSTANT_TERM_CONVOLUTION_DELTA_CX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "bmem" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`; `(hecke_indicator
         (general_linear_group (K':C ring):(C^2^2)group) (IMAGE
         (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
         ring):(D^2^2)group))) complex_ring ((ring_mat2 (ring_1 (K':C ring))
         (ring_0 (K':C ring)) (ring_0 (K':C ring)) (ring_pow (K':C ring)
         ((h':D->C) (p':D)) (i)))))`;
      `m:int`] CBDH_CONSTANT_TERM_CONVOLUTION_SCALAR_ZPOW_CX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "diag" (STRIP_ASSUME_TAC o CONJUNCT1 o SPEC `i:num`) THEN
    CONJ_TAC THEN REPEAT GEN_TAC THENL
     [REWRITE_TAC[INT_ARITH `(n:int) * a - m * n = n * (a - m)`] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[INTEGER_RULE
       `(n:int) divides a - m * n <=> n divides a`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* linearity *)
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `a:int` THEN
    GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `c:int` THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`;
      `\f:C^2^2->complex.
          (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
              ((h:B->A) (p:B)) complex_ring
              ((b:(C^2^2->complex)->(A^2^2->complex)) f)) (&n * a,&n * c)`;
      `\f:C^2^2->complex. (gl2_hecke_constant_term (K':C ring) (IMAGE
          (ring_matrix_map (h':D->C)) (group_carrier(general_linear_group (R':D
          ring):(D^2^2)group))) ((h':D->C) (p':D)) complex_ring (f))
          (a:int,c:int)`]
      CBDH_GL2_HECKE_LINEAR_EQ_CX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f1:C^2^2->complex`; `f2:C^2^2->complex`] THEN
      STRIP_TAC THEN
      USE_THEN "badd" (MP_TAC o SPECL
       [`f1:C^2^2->complex`; `f2:C^2^2->complex`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "bmem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`z:complex`; `f:C^2^2->complex`] THEN
      DISCH_TAC THEN
      USE_THEN "bmul" (MP_TAC o SPECL [`z:complex`; `f:C^2^2->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "mul" MATCH_MP_TAC THEN
      USE_THEN "bmem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`m:int`; `r:int`] THEN DISCH_TAC THEN
      REMOVE_THEN "basis" (MP_TAC o SPECL [`m:int`; `r:int`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `a:int` THEN
    GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `c:int` THEN
    ASM_CASES_TAC `(&n:int) divides a /\ (&n:int) divides c` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `p':D`;
      `\f:C^2^2->complex.
          (gl2_hecke_constant_term (K:A ring) (IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group (R:B ring):(B^2^2)group)))
              ((h:B->A) (p:B)) complex_ring
              ((b:(C^2^2->complex)->(A^2^2->complex)) f)) (a:int,c:int)`;
      `\f:C^2^2->complex. Cx(&0)`]
      CBDH_GL2_HECKE_LINEAR_EQ_CX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RZERO] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f1:C^2^2->complex`; `f2:C^2^2->complex`] THEN
      STRIP_TAC THEN
      USE_THEN "badd" (MP_TAC o SPECL
       [`f1:C^2^2->complex`; `f2:C^2^2->complex`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "bmem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`z:complex`; `f:C^2^2->complex`] THEN
      DISCH_TAC THEN
      USE_THEN "bmul" (MP_TAC o SPECL [`z:complex`; `f:C^2^2->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "mul" MATCH_MP_TAC THEN
      USE_THEN "bmem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`m:int`; `r:int`] THEN DISCH_TAC THEN
      REMOVE_THEN "basis" (MP_TAC o SPECL [`m:int`; `r:int`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]]]);;

(* The statement.                                                            *)
let GL2_HECKE_BASE_CHANGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (R':D ring) (K':C ring) (h':D->C)
    (p':D) (n:num) (pw:num->A^2^2->complex).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
            DVR R' /\ field_of_fractions (R',K') h' /\ ring_irreducible R' p'
            /\ FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {p'})))
            /\
        0 < n /\
        (CARD(ring_carrier(quotient_ring R' (ideal_generated R' {p'})))) =
            (CARD(ring_carrier(quotient_ring R (ideal_generated R {p})))) EXP n
            /\
        pw 0 = (\x. Cx(&2) * (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((group_id (general_linear_group K)))) x) /\
        pw 1 = (hecke_indicator (general_linear_group K) (IMAGE
            (ring_matrix_map h) (group_carrier(general_linear_group R)))
            complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))))
            /\
        (!i. pw (i + 2) =
             (\x. (hecke_convolution (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring) (hecke_indicator (general_linear_group K) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group R)))
                 complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1
                 K)))) (pw (i + 1)) x -
                  Cx(&(CARD(ring_carrier(quotient_ring R (ideal_generated R
                      {p}))))) * (hecke_convolution (general_linear_group K)
                      (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R))) complex_ring)
                      (hecke_indicator (general_linear_group K) (IMAGE
                      (ring_matrix_map h) (group_carrier(general_linear_group
                      R))) complex_ring ((ring_mat2 (h p) (ring_0 K) (ring_0 K)
                      (h p)))) (pw i) x))
        ==> ?b:(C^2^2->complex)->(A^2^2->complex).
              (!f. f IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring) ==> b f IN (hecke_functions
                  (general_linear_group K) (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R))) complex_ring)) /\
              (!f1 f2. f1 IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring) /\ f2 IN (hecke_functions
                  (general_linear_group K') (IMAGE (ring_matrix_map h')
                  (group_carrier(general_linear_group R'))) complex_ring)
                       ==> b (\x. f1 x + f2 x) = (\x. b f1 x + b f2 x) /\
                           b ((hecke_convolution (general_linear_group K')
                               (IMAGE (ring_matrix_map h')
                               (group_carrier(general_linear_group R')))
                               complex_ring) f1 f2) = (hecke_convolution
                               (general_linear_group K) (IMAGE (ring_matrix_map
                               h) (group_carrier(general_linear_group R)))
                               complex_ring) (b f1) (b f2)) /\
              (!a f. f IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring) ==> b (\x. a * f x) = (\x. a * b f x)) /\
              b (hecke_indicator (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring ((group_id (general_linear_group K')))) =
                  (hecke_indicator (general_linear_group K) (IMAGE
                  (ring_matrix_map h) (group_carrier(general_linear_group R)))
                  complex_ring ((group_id (general_linear_group K)))) /\
              b (hecke_indicator (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring ((ring_mat2 (h' p') (ring_0 K') (ring_0
                  K') (ring_1 K')))) = pw n /\
              b (hecke_indicator (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring ((ring_mat2 (h' p') (ring_0 K') (ring_0
                  K') (h' p')))) = (hecke_indicator (general_linear_group K)
                  (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group R))) complex_ring
                  ((ring_mat2 (ring_pow K (h p) (n)) (ring_0 K) (ring_0 K)
                  (ring_pow K (h p) (n))))) /\
              (!f a c. f IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring)
                       ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map
                           h) (group_carrier(general_linear_group R))) (h p)
                           complex_ring (b f)) (&n * a,&n * c) =
                           (gl2_hecke_constant_term K' (IMAGE (ring_matrix_map
                           h') (group_carrier(general_linear_group R'))) (h'
                           p') complex_ring (f)) (a,c)) /\
              (!f a c. f IN (hecke_functions (general_linear_group K') (IMAGE
                  (ring_matrix_map h') (group_carrier(general_linear_group
                  R'))) complex_ring) /\
                       ~((&n:int) divides a /\ (&n:int) divides c)
                       ==> (gl2_hecke_constant_term K (IMAGE (ring_matrix_map
                           h) (group_carrier(general_linear_group R))) (h p)
                           complex_ring (b f)) (a,c) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:(C^2^2->complex)->(A^2^2->complex)`
    STRIP_ASSUME_TAC o MATCH_MP CBDH_HECKE_BASE_CHANGE_EXISTS) THEN
  EXISTS_TAC `b:(C^2^2->complex)->(A^2^2->complex)` THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `R':D ring`; `K':C ring`;
    `h':D->C`; `p':D`; `n:num`; `pw:num->A^2^2->complex`;
    `b:(C^2^2->complex)->(A^2^2->complex)`]
   CBDH_HECKE_BASE_CHANGE_CONSTANT_TERM) THEN
  ASM_REWRITE_TAC[]);;

the_interface := cbd_inert_hecke_saved_interface;;
type_invention_error := cbd_inert_hecke_saved_tie;;
