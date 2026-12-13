(* ========================================================================= *)
(* The reductions of an irreducible module of GL2 of a prime field that has  *)
(* a line of vectors fixed by the diagonal matrices and rational traces.     *)
(*                                                                           *)
(* Let q be an odd prime, M an irreducible module of GL2(Z/q) over an        *)
(* algebraically closed field k of characteristic 0 on which the scalar      *)
(* matrices act trivially, with a vector v fixed by the diagonal matrices    *)
(* that spans the fixed vectors, a linear form lam invariant under the       *)
(* diagonal matrices with lam(v) = 1, and rational traces                    *)
(* (gl2_spherical_type). Then ONE of the following holds for EVERY local     *)
(* principal ideal domain b inside k, not a field, with residue field kf     *)
(* (gl2_residue_ring), GL2_TYPE_LINE_REDUCTION:                              *)
(*  (1) if kf has characteristic 2 and b a square root of -1: a lattice of   *)
(*      M over b reduces onto a subquotient sa/sb of the functions on the    *)
(*      projective line over Z/q with values in kf (gl2_line_reduction);     *)
(*  (2) the same if kf has characteristic 3 and b a primitive cube root of   *)
(*      unity;                                                               *)
(*  (3) in that case the lattice reduces onto such a subquotient with the    *)
(*      action twisted by the quadratic character of the determinant         *)
(*      (gl2_line_reduction_tw).                                             *)
(* Here sb = 0, or sa is the functions of sum 0 and sb the constants.        *)
(*                                                                           *)
(* If M has no nonzero vector fixed by the matrices (1 t; 0 1), the three    *)
(* cases are those of the values of the traces at the matrices without       *)
(* eigenvalue, and the reduction is the heart (sa/sb with sb the             *)
(* constants). Otherwise M has a vector v0 on which the upper triangular     *)
(* matrices act by a character chm(a/d), of order 2 or 4 (case 1), 3 (case   *)
(* 2) or 6 (case 3), and sb = 0.                                             *)
(*                                                                           *)
(* The file sets the numeral priority to num and type_invention_error on for *)
(* its text, and restores both at the end.                                   *)
(* ========================================================================= *)

needs "FLT/gl2_torus_principal.ml";;

let gl2_torus_types_saved_interface = !the_interface;;
let gl2_torus_types_saved_invention = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Squares in a finite field of odd characteristic: there is a nonsquare,    *)
(* and the product of two units is a square if and only if both or neither   *)
(* of them are.                                                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_NONSQUARE_EXISTS = prove
 (`!(f:A ring).
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2)
        ==> ?dl. dl IN ring_carrier f /\
                 ~(?y. y IN ring_carrier f /\ ring_mul f y y = dl)`,
  let lnn = prove
   (`!(f:A ring).
        ring_mul f (ring_neg f (ring_1 f)) (ring_neg f (ring_1 f)) =
        ring_mul f (ring_1 f) (ring_1 f)`,
    GEN_TAC THEN RING_TAC)
  and l2 = prove
   (`!(f:A ring).
        ring_1 f = ring_neg f (ring_1 f)
        ==> ring_add f (ring_1 f) (ring_1 f) = ring_0 f`,
    RING_TAC) in
  REPEAT STRIP_TAC THEN
  REFUTE_THEN(LABEL_TAC "all" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  MP_TAC(ISPECL [`ring_carrier (f:A ring)`; `\y:A. ring_mul f y y`]
    SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_1 (f:A ring)`; `ring_neg f (ring_1 f):A`]) THEN
  SIMP_TAC[RING_1; RING_NEG; lnn] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_num (f:A ring) 2 = ring_0 f` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    MATCH_MP_TAC l2 THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  MP_TAC PRIME_2 THEN REWRITE_TAC[prime] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_char (f:A ring)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `f:A ring` RING_OF_NUM_CHAR) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_1] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let FINITE_FIELD_SQUARE_MUL = prove
 (`!(f:A ring) u u'.
        field f /\ FINITE(ring_carrier f) /\
        ring_unit f u /\ ring_unit f u'
        ==> ((?y. y IN ring_carrier f /\ ring_mul f y y = ring_mul f u u') <=>
             ((?y. y IN ring_carrier f /\ ring_mul f y y = u) <=>
              (?y. y IN ring_carrier f /\ ring_mul f y y = u')))`,
  let lss = prove
   (`!(f:A ring) y y'.
        y IN ring_carrier f /\ y' IN ring_carrier f
        ==> ring_mul f (ring_mul f y y') (ring_mul f y y') =
            ring_mul f (ring_mul f y y) (ring_mul f y' y')`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lsn = prove
   (`!(f:A ring) y w u'.
        field f /\ y IN ring_carrier f /\ w IN ring_carrier f /\
        u' IN ring_carrier f /\ ~(y = ring_0 f) /\
        ring_mul f w w = ring_mul f (ring_mul f y y) u'
        ==> ring_mul f (ring_div f w y) (ring_div f w y) = u'`,
    FIELD_TAC)
  and lsn2 = prove
   (`!(f:A ring) y w u'.
        field f /\ y IN ring_carrier f /\ w IN ring_carrier f /\
        u' IN ring_carrier f /\ ~(y = ring_0 f) /\
        ring_mul f w w = ring_mul f u' (ring_mul f y y)
        ==> ring_mul f (ring_div f w y) (ring_div f w y) = u'`,
    FIELD_TAC)
  and lnn = prove
   (`!(f:A ring) u' y.
        u' IN ring_carrier f /\ y IN ring_carrier f
        ==> ring_mul f (ring_mul f u' y) (ring_mul f u' y) =
            ring_mul f (ring_mul f u' (ring_mul f y y)) u'`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let nz ut =
    SUBGOAL_THEN `~(y:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC (mk_eq(`ring_mul f (ring_0 f) (ring_0 f):A`,ut)) THEN
      SIMP_TAC[RING_MUL_LZERO; RING_0] THEN ASM_MESON_TAC[];
      ALL_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
  ASM_CASES_TAC `?y. y IN ring_carrier f /\ ring_mul f y y = (u:A)` THEN
  ASM_CASES_TAC `?y. y IN ring_carrier f /\ ring_mul f y y = (u':A)` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `y':A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul f y y':A` THEN ASM_SIMP_TAC[RING_MUL; lss];
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    nz `u:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(?y. y IN ring_carrier f /\ ring_mul f y y = (u':A))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_div f w y:A` THEN
    ASM_SIMP_TAC[RING_DIV] THEN MATCH_MP_TAC lsn THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    nz `u':A` THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(?y. y IN ring_carrier f /\ ring_mul f y y = (u:A))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_div f w y:A` THEN
    ASM_SIMP_TAC[RING_DIV] THEN MATCH_MP_TAC lsn2 THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `u':A`; `u:A`] FIELD_NONSQUARE_RATIO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul f u' y:A` THEN ASM_SIMP_TAC[RING_MUL; lnn]]);;

(* ------------------------------------------------------------------------- *)
(* In a local principal ideal domain that is not a field the nonunits are    *)
(* the multiples of one nonzero element; if they are the kernel of pl, then  *)
(* pl(d) = 0 exactly for the multiples d of that element.                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_PID_KERNEL_GENERATOR = prove
 (`!(b:B ring) (kf:K ring) (pl:B->K).
        PID b /\ local_ring b /\ ~(field b) /\
        ring_kernel (b,kf) pl =
        {x | x IN ring_carrier b /\ ~ring_unit b x}
        ==> ?pu. pu IN ring_carrier b /\ ~(pu = ring_0 b) /\
                 !d. d IN ring_carrier b
                     ==> (pl d = ring_0 kf <=>
                          ?z. z IN ring_carrier b /\ d = ring_mul b pu z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal b {x:B | x IN ring_carrier b /\ ~ring_unit b x}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  UNDISCH_TAC `PID (b:B ring)` THEN REWRITE_TAC[PID; principal_ideal] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{x:B | x IN ring_carrier b /\ ~ring_unit b x}` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `pu:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~field (b:B ring)` THEN REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
    USE_THEN "gen" MP_TAC THEN REWRITE_TAC[IDEAL_GENERATED_0] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_kernel (b,kf) (pl:B->K) =
      {x | x IN ring_carrier b /\ ~ring_unit b x}` THEN
    REMOVE_THEN "gen" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
    REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; ring_divides] THEN
    DISCH_THEN(MP_TAC o SPEC `d:B`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity in a field: the fourth roots are the powers of a square    *)
(* root i of -1, the sixth roots the powers of -w, w a primitive cube root   *)
(* of unity. In characteristic p the map x |-> x^(p^n) is one to one.        *)
(* ------------------------------------------------------------------------- *)

let FIELD_FOURTH_ROOTS = prove
 (`!(k:A ring) x i.
        field k /\ x IN ring_carrier k /\ i IN ring_carrier k /\
        ring_mul k i i = ring_neg k (ring_1 k) /\ ring_pow k x 4 = ring_1 k
        ==> x = ring_1 k \/ x = ring_neg k (ring_1 k) \/ x = i \/
            x = ring_neg k i`,
  let lp = prove
   (`!(k:A ring) x i.
        x IN ring_carrier k /\ i IN ring_carrier k /\
        ring_mul k i i = ring_neg k (ring_1 k) /\ ring_pow k x 4 = ring_1 k
        ==> ring_mul k (ring_sub k x (ring_1 k))
             (ring_mul k (ring_add k x (ring_1 k))
               (ring_mul k (ring_sub k x i) (ring_add k x i))) = ring_0 k`,
    RING_TAC)
  and le1 = prove
   (`!(k:A ring) x y.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_sub k x y = ring_0 k
        ==> x = y`,
    RING_TAC)
  and le2 = prove
   (`!(k:A ring) x y.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k x y = ring_0 k
        ==> x = ring_neg k y`,
    RING_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_sub k x (ring_1 k):A IN ring_carrier k /\
    ring_add k x (ring_1 k) IN ring_carrier k /\
    ring_sub k x i IN ring_carrier k /\
    ring_add k x i IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `i:A`] lp) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` le1);
    DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` le2);
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` le1);
    REPEAT DISJ2_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` le2)] THEN
  ASM_REWRITE_TAC[RING_1]);;

let FIELD_SIXTH_ROOTS = prove
 (`!(k:A ring) x w.
        field k /\ x IN ring_carrier k /\ w IN ring_carrier k /\
        ~(w = ring_1 k) /\ ring_pow k w 3 = ring_1 k /\
        ring_pow k x 6 = ring_1 k
        ==> x = ring_1 k \/ x = w \/ x = ring_mul k w w \/
            x = ring_neg k (ring_1 k) \/ x = ring_neg k w \/
            x = ring_neg k (ring_mul k w w)`,
  let lw = prove
   (`!(k:A ring) w.
        field k /\ w IN ring_carrier k /\ ~(w = ring_1 k) /\
        ring_pow k w 3 = ring_1 k
        ==> ring_add k (ring_mul k w w) (ring_add k w (ring_1 k)) =
            ring_0 k`,
    FIELD_TAC)
  and lp = prove
   (`!(k:A ring) x w.
        x IN ring_carrier k /\ w IN ring_carrier k /\
        ring_add k (ring_mul k w w) (ring_add k w (ring_1 k)) = ring_0 k /\
        ring_pow k x 6 = ring_1 k
        ==> ring_mul k (ring_sub k x (ring_1 k))
             (ring_mul k (ring_sub k x w)
              (ring_mul k (ring_sub k x (ring_mul k w w))
               (ring_mul k (ring_add k x (ring_1 k))
                (ring_mul k (ring_add k x w)
                  (ring_add k x (ring_mul k w w)))))) = ring_0 k`,
    RING_TAC)
  and le1 = prove
   (`!(k:A ring) x y.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_sub k x y = ring_0 k
        ==> x = y`,
    RING_TAC)
  and le2 = prove
   (`!(k:A ring) x y.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k x y = ring_0 k
        ==> x = ring_neg k y`,
    RING_TAC) in
  let fs =
   [`ring_sub k x (ring_1 k):A`; `ring_sub k x w:A`;
    `ring_sub k x (ring_mul k w w):A`; `ring_add k x (ring_1 k):A`;
    `ring_add k x w:A`; `ring_add k x (ring_mul k w w):A`]
  and mulk a b = list_mk_comb(`ring_mul (k:A ring)`,[a;b])
  and ink t = mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,t),
                      `ring_carrier (k:A ring)`) in
  let p5 = mulk (el 4 fs) (el 5 fs) in
  let p4 = mulk (el 3 fs) p5 in
  let p3 = mulk (el 2 fs) p4 in
  let p2 = mulk (el 1 fs) p3 in
  let s1 = MATCH_MP_TAC(ISPEC `k:A ring` le1)
  and s2 = MATCH_MP_TAC(ISPEC `k:A ring` le2) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`] lw) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul k w w:A IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj (map ink fs)) STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_1]; ALL_TAC] THEN
  MAP_EVERY (fun t ->
    SUBGOAL_THEN (ink t) ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC]) [p5; p4; p3; p2] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `w:A`] lp) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN s1;
    DISJ2_TAC THEN DISJ1_TAC THEN s1;
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN s1;
    REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN s2;
    REPLICATE_TAC 4 DISJ2_TAC THEN DISJ1_TAC THEN s2;
    REPEAT DISJ2_TAC THEN s2] THEN
  ASM_REWRITE_TAC[RING_1]);;

let FIELD_FROBENIUS_POW_EQ = prove
 (`!(kf:K ring) p n y e.
        field kf /\ prime p /\ ring_char kf = p /\
        y IN ring_carrier kf /\ e IN ring_carrier kf /\
        ring_pow kf y (p EXP n) = ring_pow kf e (p EXP n)
        ==> y = e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `ring_char (kf:K ring) = p` (SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`kf:K ring`; `n:num`]
    RING_MONOMORPHISM_FROBENIUS_ITERATE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity in a subring b of k and their residues: a fourth root of   *)
(* unity lies in iota(b) if b has a square root of -1, and its residue in    *)
(* characteristic 2 is 1.                                                    *)
(* ------------------------------------------------------------------------- *)

let RING_FOURTH_ROOT_REDUCTION = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) x.
        field k /\ ring_monomorphism (b,k) iota /\ field kf /\
        ring_homomorphism (b,kf) pl /\ ring_char kf = 2 /\
        (?z. z IN ring_carrier b /\
             ring_mul k (iota z) (iota z) = ring_neg k (ring_1 k)) /\
        x IN ring_carrier k /\ ring_pow k x 4 = ring_1 k
        ==> ?z. z IN ring_carrier b /\ iota z = x /\ pl z = ring_1 kf`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths; el 6 ths;
      el 7 ths] THEN
    X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC (el 5 ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(iota:B->A) (ring_1 b) = ring_1 k /\
    (pl:B->K) (ring_1 b) = ring_1 kf /\
    iota (ring_neg b (ring_1 b)) = ring_neg k (ring_1 k) /\
    iota (ring_neg b z0) = ring_neg k (iota z0) /\
    iota z0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG; RING_1;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z. z IN ring_carrier b /\ (iota:B->A) z = x` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `(iota:B->A) z0`]
      FIELD_FOURTH_ROOTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [EXISTS_TAC `ring_1 b:B`; EXISTS_TAC `ring_neg b (ring_1 b):B`;
      EXISTS_TAC `z0:B`; EXISTS_TAC `ring_neg b z0:B`] THEN
    ASM_SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_pow b (z:B) 4 = ring_1 b` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_POW; RING_1; MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism (b:B ring,k:A ring) iota`)];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`kf:K ring`; `2`; `2`] FIELD_FROBENIUS_POW_EQ) THEN
  ASM_REWRITE_TAC[PRIME_2; RING_POW_ONE; RING_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPECL [`z:B`; `4`] (MATCH_MP RING_HOMOMORPHISM_POW
    (ASSUME `ring_homomorphism (b:B ring,kf:K ring) pl`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* A sixth root of unity x lies in iota(b) if b has a primitive cube root of *)
(* unity; in characteristic 3 its residue is 1 if x^3 = 1 and -1 otherwise.  *)

let RING_SIXTH_ROOT_REDUCTION = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) x.
        field k /\ ring_monomorphism (b,k) iota /\ field kf /\
        ring_homomorphism (b,kf) pl /\ ring_char kf = 3 /\
        (?w. w IN ring_carrier b /\ ~(iota w = ring_1 k) /\
             ring_pow k (iota w) 3 = ring_1 k) /\
        x IN ring_carrier k /\ ring_pow k x 6 = ring_1 k
        ==> ?z. z IN ring_carrier b /\ iota z = x /\
                (ring_pow k x 3 = ring_1 k ==> pl z = ring_1 kf) /\
                (~(ring_pow k x 3 = ring_1 k)
                 ==> pl z = ring_neg kf (ring_1 kf))`,
  let l6 = prove
   (`!(k:A ring) x.
        x IN ring_carrier k /\ ring_pow k x 6 = ring_1 k
        ==> ring_mul k (ring_pow k x 3) (ring_pow k x 3) = ring_1 k`,
    RING_TAC)
  and lsq = prove
   (`!(k:A ring) t.
        field k /\ t IN ring_carrier k /\ ring_mul k t t = ring_1 k /\
        ~(t = ring_1 k)
        ==> t = ring_neg k (ring_1 k)`,
    FIELD_TAC)
  and pn3 = prove
   (`!(kf:K ring). ring_pow kf (ring_neg kf (ring_1 kf)) 3 =
                   ring_neg kf (ring_1 kf)`,
    GEN_TAC THEN RING_TAC) in
  let hi = `ring_homomorphism (b:B ring,k:A ring) iota`
  and hp = `ring_homomorphism (b:B ring,kf:K ring) pl` in
  let frob =
    MATCH_MP_TAC(ISPECL [`kf:K ring`; `3`; `1`] FIELD_FROBENIUS_POW_EQ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[PRIME_CONV `prime 3`; RING_POW_ONE; RING_1; RING_NEG;
                 pn3] THEN
    REMOVE_THEN "plp" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths; el 6 ths;
      el 7 ths] THEN
    X_CHOOSE_THEN `w0:B` STRIP_ASSUME_TAC (el 5 ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(iota:B->A) (ring_1 b) = ring_1 k /\
    (pl:B->K) (ring_1 b) = ring_1 kf /\
    iota (ring_neg b (ring_1 b)) = ring_neg k (ring_1 k) /\
    pl (ring_neg b (ring_1 b)) = ring_neg kf (ring_1 kf) /\
    iota w0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG; RING_1;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z. z IN ring_carrier b /\ (iota:B->A) z = x` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `(iota:B->A) w0`]
      FIELD_SIXTH_ROOTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [EXISTS_TAC `ring_1 b:B`; EXISTS_TAC `w0:B`;
      EXISTS_TAC `ring_mul b w0 w0:B`;
      EXISTS_TAC `ring_neg b (ring_1 b):B`; EXISTS_TAC `ring_neg b w0:B`;
      EXISTS_TAC `ring_neg b (ring_mul b w0 w0):B`] THEN
    ASM_SIMP_TAC[RING_1; RING_NEG; RING_MUL;
                 MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME hi);
                 MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME hi)];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow b (z:B) 3 IN ring_carrier b /\
    (iota:B->A) (ring_pow b z 3) = ring_pow k x 3 /\
    (pl:B->K) (ring_pow b z 3) = ring_pow kf (pl z) 3 /\
    pl z IN ring_carrier kf /\ ring_pow k x 3 IN ring_carrier k`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "iop")
    (CONJUNCTS_THEN2 (LABEL_TAC "plp") STRIP_ASSUME_TAC))) THENL
   [ASM_SIMP_TAC[RING_POW; MATCH_MP RING_HOMOMORPHISM_POW (ASSUME hi);
                 MATCH_MP RING_HOMOMORPHISM_POW (ASSUME hp)] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `ring_pow b (z:B) 3 = ring_1 b` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_REWRITE_TAC[RING_1];
      frob];
    SUBGOAL_THEN `ring_pow k (x:A) 3 = ring_neg k (ring_1 k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC lsq THEN ASM_SIMP_TAC[l6]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow b (z:B) 3 = ring_neg b (ring_1 b)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_SIMP_TAC[RING_NEG; RING_1];
      frob]]);;

(* ========================================================================= *)
(* THE DEFINITIONS. The ring b inside k with residue field kf; the module M  *)
(* with its vector v and linear form lam; the reductions of a lattice of M   *)
(* onto a subquotient sa/sb of the functions on the projective line, without *)
(* and with the twist by the quadratic character of the determinant.         *)
(* ========================================================================= *)

let gl2_residue_ring = new_definition
 `gl2_residue_ring (b:B ring) (iota:B->A) (k:A ring) (kf:K ring)
                   (pl:B->K) <=>
        PID b /\ local_ring b /\ ~(field b) /\
        ring_monomorphism (b,k) iota /\ field kf /\
        ring_epimorphism (b,kf) pl /\
        ring_kernel (b,kf) pl =
        {x | x IN ring_carrier b /\ ~ring_unit b x}`;;

let gl2_spherical_type = new_definition
 `gl2_spherical_type q (k:A ring) (M:C group#(A->C->C))
                     (act:int^2^2->C->C) (v:C) (lam:C->A) <=>
        prime q /\ ~(q = 2) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        irreducible_group_module k
          (general_linear_group (integer_mod_ring q)) M act /\
        (?bs. FINITE bs /\ module_basis k M bs) /\
        (!c x. ring_unit (integer_mod_ring q) c /\
               x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 (integer_mod_ring q))
                                    (ring_0 (integer_mod_ring q)) c) x = x) /\
        v IN group_carrier(FST M) /\
        (!a d. ring_unit (integer_mod_ring q) a /\
               ring_unit (integer_mod_ring q) d
               ==> act (ring_mat2 a (ring_0 (integer_mod_ring q))
                                    (ring_0 (integer_mod_ring q)) d) v = v) /\
        (!x. x IN group_carrier(FST M) /\
             (!a d. ring_unit (integer_mod_ring q) a /\
                    ring_unit (integer_mod_ring q) d
                    ==> act (ring_mat2 a (ring_0 (integer_mod_ring q))
                                         (ring_0 (integer_mod_ring q)) d) x =
                        x)
             ==> ?c. c IN ring_carrier k /\ x = SND M c v) /\
        module_homomorphism k (M,ring_module k) lam /\ lam v = ring_1 k /\
        (!a d y. ring_unit (integer_mod_ring q) a /\
                 ring_unit (integer_mod_ring q) d /\
                 y IN group_carrier(FST M)
                 ==> lam(act (ring_mat2 a (ring_0 (integer_mod_ring q))
                                          (ring_0 (integer_mod_ring q)) d)
                             y) =
                     lam y) /\
        (!gm. gm IN group_carrier(general_linear_group (integer_mod_ring q))
              ==> ?ia ib. ~(ib = &0) /\
                          ring_mul k (ring_of_int k ib)
                                     (module_trace k M (act gm)) =
                          ring_of_int k ia) /\
        ~(!s y. s IN group_carrier
                      (general_linear_group (integer_mod_ring q)) /\
                y IN group_carrier(FST M)
                ==> act s y = y)`;;

let gl2_line_reduction = new_definition
 `gl2_line_reduction q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring)
                     (pl:B->K) (M:C group#(A->C->C))
                     (act:int^2^2->C->C) <=>
        ?sa sb.
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sa /\
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sb /\
           sb SUBSET sa /\
           (sb = {group_id(FST(product_module (cuspidal_projline q)
                                 (\L:int^2->bool. ring_module kf)))} \/
            sa = permutation_augmentation (cuspidal_projline q) kf /\
            sb = permutation_constants (cuspidal_projline q) kf) /\
           group_lattice_reduction b iota k kf pl
             (general_linear_group (integer_mod_ring q)) M act
             (quotient_module
               (subgroup_generated
                 (FST(product_module (cuspidal_projline q)
                        (\L:int^2->bool. ring_module kf))) sa,
                SND(product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module kf))) sb)
             (group_quotient_module_action
               (subgroup_generated
                 (FST(product_module (cuspidal_projline q)
                        (\L:int^2->bool. ring_module kf))) sa,
                SND(product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module kf))) sb
               (cuspidal_ind q kf))`;;

let gl2_line_reduction_tw = new_definition
 `gl2_line_reduction_tw q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring)
                        (pl:B->K) (M:C group#(A->C->C))
                        (act:int^2^2->C->C) <=>
        ?sa sb.
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sa /\
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sb /\
           sb SUBSET sa /\
           (sb = {group_id(FST(product_module (cuspidal_projline q)
                                 (\L:int^2->bool. ring_module kf)))} \/
            sa = permutation_augmentation (cuspidal_projline q) kf /\
            sb = permutation_constants (cuspidal_projline q) kf) /\
           group_lattice_reduction b iota k kf pl
             (general_linear_group (integer_mod_ring q)) M act
             (quotient_module
               (subgroup_generated
                 (FST(product_module (cuspidal_projline q)
                        (\L:int^2->bool. ring_module kf))) sa,
                SND(product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module kf))) sb)
             (\s x. SND(quotient_module
                         (subgroup_generated
                           (FST(product_module (cuspidal_projline q)
                                  (\L:int^2->bool. ring_module kf))) sa,
                          SND(product_module (cuspidal_projline q)
                                (\L:int^2->bool. ring_module kf))) sb)
                       (if ?y. y IN ring_carrier (integer_mod_ring q) /\
                               ring_mul (integer_mod_ring q) y y =
                               ring_matrix_det (integer_mod_ring q) s
                        then ring_1 kf else ring_neg kf (ring_1 kf))
                       (group_quotient_module_action
                         (subgroup_generated
                           (FST(product_module (cuspidal_projline q)
                                  (\L:int^2->bool. ring_module kf))) sa,
                          SND(product_module (cuspidal_projline q)
                                (\L:int^2->bool. ring_module kf))) sb
                         (cuspidal_ind q kf) s x))`;;

(* ========================================================================= *)
(* THE CASE WITHOUT A VECTOR FIXED BY THE MATRICES (1 t; 0 1). The module    *)
(* has dimension q - 1; if sgc is a character of GL2(Z/q) with values 1 and  *)
(* -1 in b, trivial on the scalar matrices and on the matrices (1 t; 0 1),   *)
(* with sgc(g) trace(g) + 2 in the maximal ideal of b for the matrices g     *)
(* without eigenvalue, a lattice of M reduces onto the heart, equivariantly  *)
(* for the action twisted by the residue of sgc.                             *)
(* ========================================================================= *)

let GL2_CUSPIDAL_TYPE_HEART = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K)
    (M:C group#(A->C->C)) act v lam sgc.
        gl2_spherical_type q k M act v lam /\
        gl2_residue_ring b iota k kf pl /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier (integer_mod_ring q)
                  ==> act (ring_mat2 (ring_1 (integer_mod_ring q)) t
                                     (ring_0 (integer_mod_ring q))
                                     (ring_1 (integer_mod_ring q))) y = y)
             ==> y = group_id(FST M)) /\
        (!s. s IN group_carrier(general_linear_group (integer_mod_ring q))
             ==> sgc s = ring_1 b \/ sgc s = ring_neg b (ring_1 b)) /\
        (!s s'.
            s IN group_carrier(general_linear_group (integer_mod_ring q)) /\
            s' IN group_carrier(general_linear_group (integer_mod_ring q))
            ==> sgc(group_mul (general_linear_group (integer_mod_ring q))
                             s s') =
                ring_mul b (sgc s) (sgc s')) /\
        (!c. ring_unit (integer_mod_ring q) c
             ==> sgc(ring_mat2 c (ring_0 (integer_mod_ring q))
                              (ring_0 (integer_mod_ring q)) c) = ring_1 b) /\
        (!t. t IN ring_carrier (integer_mod_ring q)
             ==> sgc(ring_mat2 (ring_1 (integer_mod_ring q)) t
                              (ring_0 (integer_mod_ring q))
                              (ring_1 (integer_mod_ring q))) = ring_1 b) /\
        (!gm t. gl2_elliptic (integer_mod_ring q) gm /\
                t IN ring_carrier b /\
                iota t = module_trace k M (act gm)
                ==> ring_add b (ring_mul b (sgc gm) t) (ring_of_num b 2) IN
                    {x | x IN ring_carrier b /\ ~ring_unit b x})
        ==> ring_char kf divides q + 1 /\
            group_lattice_reduction b iota k kf pl
              (general_linear_group (integer_mod_ring q)) M act
              (permutation_heart_module (cuspidal_projline q) kf)
              (\s y. SND(permutation_heart_module (cuspidal_projline q) kf)
                        (pl (sgc s))
                        (group_quotient_module_action
                          (permutation_augmentation_module
                            (cuspidal_projline q) kf)
                          (permutation_constants (cuspidal_projline q) kf)
                          (cuspidal_ind q kf) s y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_spherical_type; gl2_residue_ring] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `bs:C->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field (integer_mod_ring q) /\
    FINITE(ring_carrier(integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal b {x:B | x IN ring_carrier b /\ ~ring_unit b x}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`b:B ring`; `{x:B | x IN ring_carrier b /\ ~ring_unit b x}`]
     LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v:C = group_id(FST(M:C group#(A->C->C))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(lam:C->A) v = ring_1 k` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; ring_module; FST;
                RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPEC `k:A ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q`; `M:C group#(A->C->C)`;
    `act:int^2^2->C->C`; `bs:C->bool`; `v:C`]
   GL2_NO_UNIPOTENT_FIXED_RANK) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `q:num` CARD_INTEGER_MOD_RING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `{x:B | x IN ring_carrier b /\ ~ring_unit b x}`;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `v:C`; `lam:C->A`;
    `bs:C->bool`; `sgc:int^2^2->B`] GL2_CUSPIDAL_SPHERICAL_REDUCTION) THEN
  ASM_REWRITE_TAC[]);;

(* The functions of sum 0 and the constants on the projective line are       *)
(* submodules, and the constants have sum 0 when the characteristic divides  *)
(* q + 1.                                                                    *)

let GL2_PROJLINE_HEART_SUBMODULES = prove
 (`!q (kf:K ring).
        prime q /\ ring_char kf divides q + 1
        ==> group_submodule kf (general_linear_group (integer_mod_ring q))
              (product_module (cuspidal_projline q)
                 (\L:int^2->bool. ring_module kf))
              (cuspidal_ind q kf)
              (permutation_augmentation (cuspidal_projline q) kf) /\
            group_submodule kf (general_linear_group (integer_mod_ring q))
              (product_module (cuspidal_projline q)
                 (\L:int^2->bool. ring_module kf))
              (cuspidal_ind q kf)
              (permutation_constants (cuspidal_projline q) kf) /\
            permutation_constants (cuspidal_projline q) kf SUBSET
            permutation_augmentation (cuspidal_projline q) kf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CUSPIDAL_PROJLINE_FINITE) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`kf:K ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `cuspidal_projline q`;
      `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
      `cuspidal_ind q (kf:K ring)`]
     GROUP_SUBMODULE_PERMUTATION_AUGMENTATION) THEN
    ASM_REWRITE_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE] THEN
    REWRITE_TAC[cuspidal_ind; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    MP_TAC(ISPECL
     [`kf:K ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `cuspidal_projline q`;
      `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
      `cuspidal_ind q (kf:K ring)`]
     GROUP_SUBMODULE_PERMUTATION_CONSTANTS) THEN
    REWRITE_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE] THEN ANTS_TAC THENL
     [REWRITE_TAC[cuspidal_ind; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
      SIMP_TAC[]];
    MATCH_MP_TAC PERMUTATION_CONSTANTS_SUBSET_AUGMENTATION THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]]);;

(* Without twist: trace(g) + 2 lies in the maximal ideal for the matrices g  *)
(* without eigenvalue.                                                       *)

let GL2_CUSPIDAL_LINE_REDUCTION = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K)
    (M:C group#(A->C->C)) act v lam.
        gl2_spherical_type q k M act v lam /\
        gl2_residue_ring b iota k kf pl /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier (integer_mod_ring q)
                  ==> act (ring_mat2 (ring_1 (integer_mod_ring q)) t
                                     (ring_0 (integer_mod_ring q))
                                     (ring_1 (integer_mod_ring q))) y = y)
             ==> y = group_id(FST M)) /\
        (!gm t. gl2_elliptic (integer_mod_ring q) gm /\
                t IN ring_carrier b /\
                iota t = module_trace k M (act gm)
                ==> ring_add b t (ring_of_num b 2) IN
                    {x | x IN ring_carrier b /\ ~ring_unit b x})
        ==> gl2_line_reduction q b iota k kf pl M act`,
  let hm = `permutation_heart_module (cuspidal_projline q) (kf:K ring)`
  and augt = `permutation_augmentation (cuspidal_projline q) (kf:K ring)`
  and cont = `permutation_constants (cuspidal_projline q) (kf:K ring)`
  and gt = `general_linear_group (integer_mod_ring q):(int^2^2)group`
  and qa =
   `group_quotient_module_action
      (permutation_augmentation_module (cuspidal_projline q) (kf:K ring))
      (permutation_constants (cuspidal_projline q) kf) (cuspidal_ind q kf)`
  and twa =
   `\(s:int^2^2) (y:((int^2->bool)->K)->bool).
       SND(permutation_heart_module (cuspidal_projline q) (kf:K ring))
          (ring_1 kf)
          (group_quotient_module_action
            (permutation_augmentation_module (cuspidal_projline q) kf)
            (permutation_constants (cuspidal_projline q) kf)
            (cuspidal_ind q kf) s y)` in
  let gmh = list_mk_comb(`group_module:K ring->(int^2^2)group->
      (((int^2->bool)->K)->bool)group#
      (K->(((int^2->bool)->K)->bool)->(((int^2->bool)->K)->bool))->
      (int^2^2->(((int^2->bool)->K)->bool)->(((int^2->bool)->K)->bool))->
      bool`,[`kf:K ring`; gt; hm; qa])
  and m1 = REWRITE_RULE[PAIR]
    (ISPECL [`kf:K ring`; mk_icomb(`FST:A#B->A`,hm);
             mk_icomb(`SND:A#B->B`,hm)] MODULE_1_SMUL) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix") (LABEL_TAC "ell")))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [gl2_spherical_type]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gl2_residue_ring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `v:C`; `lam:C->A`;
    `\s:int^2^2. ring_1 (b:B ring)`] GL2_CUSPIDAL_TYPE_HEART) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_MUL_LID; RING_1] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN REMOVE_THEN "ell" (K ALL_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] GL2_PROJLINE_HEART_SUBMODULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] GL2_PROJLINE_HEART_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[gl2_line_reduction] THEN
  MAP_EVERY EXISTS_TAC [augt; cont] THEN
  ASM_REWRITE_TAC[GSYM permutation_augmentation_module;
                  GSYM permutation_heart_module] THEN
  MATCH_MP_TAC GROUP_LATTICE_REDUCTION_ACTION_EQ THEN
  EXISTS_TAC twa THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `x:((int^2->bool)->K)->bool`] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(gl2ts_action (ASSUME gmh)) THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP m1 (CONJUNCT1 th)) THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[]);;

(* With the twist: eps(det g) trace(g) + 2 lies in the maximal ideal for the *)
(* matrices g without eigenvalue, eps the quadratic character.               *)

let GL2_CUSPIDAL_LINE_REDUCTION_TW = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K)
    (M:C group#(A->C->C)) act v lam.
        gl2_spherical_type q k M act v lam /\
        gl2_residue_ring b iota k kf pl /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier (integer_mod_ring q)
                  ==> act (ring_mat2 (ring_1 (integer_mod_ring q)) t
                                     (ring_0 (integer_mod_ring q))
                                     (ring_1 (integer_mod_ring q))) y = y)
             ==> y = group_id(FST M)) /\
        (!gm t. gl2_elliptic (integer_mod_ring q) gm /\
                t IN ring_carrier b /\
                iota t = module_trace k M (act gm)
                ==> ring_add b
                     (ring_mul b
                       (if ?y. y IN ring_carrier (integer_mod_ring q) /\
                               ring_mul (integer_mod_ring q) y y =
                               ring_matrix_det (integer_mod_ring q) gm
                        then ring_1 b else ring_neg b (ring_1 b)) t)
                     (ring_of_num b 2) IN
                    {x | x IN ring_carrier b /\ ~ring_unit b x})
        ==> gl2_line_reduction_tw q b iota k kf pl M act`,
  let fq = `integer_mod_ring q` in
  let sgct =
   `\s:int^2^2.
       if ?y. y IN ring_carrier (integer_mod_ring q) /\
              ring_mul (integer_mod_ring q) y y =
              ring_matrix_det (integer_mod_ring q) s
       then ring_1 (b:B ring) else ring_neg b (ring_1 b)`
  and sqt x =
    mk_exists(`y:int`,mk_conj(`y IN ring_carrier (integer_mod_ring q)`,
      mk_eq(`ring_mul (integer_mod_ring q) y y`,x)))
  and dett x = mk_comb(`ring_matrix_det (integer_mod_ring q):int^2^2->int`,x)
  and augt = `permutation_augmentation (cuspidal_projline q) (kf:K ring)`
  and cont = `permutation_constants (cuspidal_projline q) (kf:K ring)`
  and dh = REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET;
                        FORALL_IN_IMAGE; IN_ELIM_THM]
    (INST_TYPE [`:2`,`:N`] (ISPEC fq GROUP_HOMOMORPHISM_RING_MATRIX_DET))
  and lnn = prove
   (`!(b:B ring).
        ring_mul b (ring_neg b (ring_1 b)) (ring_neg b (ring_1 b)) =
        ring_1 b`,
    GEN_TAC THEN RING_TAC)
  and ldc = prove
   (`!(f:D ring) c.
        c IN ring_carrier f
        ==> ring_sub f (ring_mul f c c) (ring_mul f (ring_0 f) (ring_0 f)) =
            ring_mul f c c`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and ldu = prove
   (`!(f:D ring) t.
        t IN ring_carrier f
        ==> ring_sub f (ring_mul f (ring_1 f) (ring_1 f))
                       (ring_mul f t (ring_0 f)) =
            ring_mul f (ring_1 f) (ring_1 f)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix") (LABEL_TAC "ell")))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [gl2_spherical_type]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gl2_residue_ring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field (integer_mod_ring q) /\
    FINITE(ring_carrier(integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `v:C`; `lam:C->A`; sgct]
   GL2_CUSPIDAL_TYPE_HEART) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "nofix" (K ALL_TAC) THEN REMOVE_THEN "ell" (K ALL_TAC) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
      MP_TAC(ISPEC fq FINITE_FIELD_SQUARE_MUL) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun fsm -> SIMP_TAC[dh; fsm]) THEN
      MAP_EVERY X_GEN_TAC [`s:int^2^2`; `s':int^2^2`] THEN
      DISCH_THEN(K ALL_TAC) THEN
      ASM_CASES_TAC (sqt (dett `s:int^2^2`)) THEN
      ASM_CASES_TAC (sqt (dett `s':int^2^2`)) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1; RING_NEG; lnn];
      X_GEN_TAC `c:int` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      SUBGOAL_THEN
       (sqt (dett
         `ring_mat2 c (ring_0 (integer_mod_ring q))
                      (ring_0 (integer_mod_ring q)) c:int^2^2`))
       (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `c:int` THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; ldc];
      X_GEN_TAC `t:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       (sqt (dett
         `ring_mat2 (ring_1 (integer_mod_ring q)) t
                    (ring_0 (integer_mod_ring q))
                    (ring_1 (integer_mod_ring q)):int^2^2`))
       (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `ring_1 (integer_mod_ring q)` THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; ldu]];
    ALL_TAC] THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN REMOVE_THEN "ell" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!c. (pl:B->K) (if c then ring_1 b else ring_neg b (ring_1 b)) =
        if c then ring_1 kf else ring_neg kf (ring_1 kf)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG; RING_1];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] GL2_PROJLINE_HEART_SUBMODULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[gl2_line_reduction_tw] THEN
  MAP_EVERY EXISTS_TAC [augt; cont] THEN
  ASM_REWRITE_TAC[GSYM permutation_augmentation_module;
                  GSYM permutation_heart_module]);;

(* ========================================================================= *)
(* THE CASE WITH A VECTOR FIXED BY THE MATRICES (1 t; 0 1). With a pair      *)
(* (v0, ell) and its character chm: if the values of chm lie in iota(b) and  *)
(* reduce to chq1 with chq1^2 = 1, a lattice of M reduces onto a submodule   *)
(* sa of the functions on the projective line, with the twist chq1(det s).   *)
(* ========================================================================= *)

let GL2_PRINCIPAL_TYPE_SUBMODULE = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K)
    (M:C group#(A->C->C)) act v lam v0 chm ell chq1.
        gl2_spherical_type q k M act v lam /\
        gl2_residue_ring b iota k kf pl /\
        gl2_borel_pair k (integer_mod_ring q) M act v0 chm ell /\
        ~(v0 = group_id(FST M)) /\
        (!u. ring_unit (integer_mod_ring q) u
             ==> ?z. z IN ring_carrier b /\ iota z = chm u /\
                     pl z = chq1 u) /\
        (!u. ring_unit (integer_mod_ring q) u
             ==> ring_mul kf (chq1 u) (chq1 u) = ring_1 kf)
        ==> ?sa. group_submodule kf
                   (general_linear_group (integer_mod_ring q))
                   (product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module kf))
                   (cuspidal_ind q kf) sa /\
                 group_lattice_reduction b iota k kf pl
                   (general_linear_group (integer_mod_ring q)) M act
                   (quotient_module
                     (subgroup_generated
                       (FST(product_module (cuspidal_projline q)
                              (\L:int^2->bool. ring_module kf))) sa,
                      SND(product_module (cuspidal_projline q)
                            (\L:int^2->bool. ring_module kf)))
                     {group_id(FST(product_module (cuspidal_projline q)
                                    (\L:int^2->bool. ring_module kf)))})
                   (\s y. SND(quotient_module
                               (subgroup_generated
                                 (FST(product_module (cuspidal_projline q)
                                        (\L:int^2->bool. ring_module kf)))
                                 sa,
                                SND(product_module (cuspidal_projline q)
                                      (\L:int^2->bool. ring_module kf)))
                               {group_id
                                 (FST(product_module (cuspidal_projline q)
                                       (\L:int^2->bool. ring_module kf)))})
                             (chq1 (ring_matrix_det (integer_mod_ring q) s))
                             (group_quotient_module_action
                               (subgroup_generated
                                 (FST(product_module (cuspidal_projline q)
                                        (\L:int^2->bool. ring_module kf)))
                                 sa,
                                SND(product_module (cuspidal_projline q)
                                      (\L:int^2->bool. ring_module kf)))
                               {group_id
                                 (FST(product_module (cuspidal_projline q)
                                       (\L:int^2->bool. ring_module kf)))}
                               (cuspidal_ind q kf) s y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    LABEL_TAC "val" (el 4 ths) THEN LABEL_TAC "csq" (el 5 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gl2_spherical_type]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gl2_residue_ring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gl2_borel_pair]) THEN
  SUBGOAL_THEN `~(v:C = group_id(FST(M:C group#(A->C->C))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(lam:C->A) v = ring_1 k` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_homomorphism k (M:C group#(A->C->C),ring_module k)
                          (lam:C->A)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; ring_module; FST;
                RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPEC `k:A ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q`; `M:C group#(A->C->C)`;
    `act:int^2^2->C->C`; `v:C`; `v0:C`; `chm:int->A`]
   GL2_BOREL_EIGENVECTOR_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. ring_unit (integer_mod_ring q) a
        ==> (act:int^2^2->C->C)
              (ring_mat2 a (ring_0 (integer_mod_ring q))
                           (ring_0 (integer_mod_ring q))
                           (ring_1 (integer_mod_ring q))) v = v`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:B ring`; `kf:K ring`; `pl:B->K`]
    LOCAL_PID_KERNEL_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pu:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `pu:B`; `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `v0:C`;
    `chm:int->A`; `ell:C->A`; `v:C`; `chq1:int->K`]
   GL2_PRINCIPAL_SPHERICAL_REDUCTION) THEN
  ASM_REWRITE_TAC[]);;

(* Without twist: the values of chm lie in iota(b) and reduce to 1.          *)

let GL2_PRINCIPAL_LINE_REDUCTION = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K)
    (M:C group#(A->C->C)) act v lam v0 chm ell.
        gl2_spherical_type q k M act v lam /\
        gl2_residue_ring b iota k kf pl /\
        gl2_borel_pair k (integer_mod_ring q) M act v0 chm ell /\
        ~(v0 = group_id(FST M)) /\
        (!u. ring_unit (integer_mod_ring q) u
             ==> ?z. z IN ring_carrier b /\ iota z = chm u /\
                     pl z = ring_1 kf)
        ==> gl2_line_reduction q b iota k kf pl M act`,
  let gt = `general_linear_group (integer_mod_ring q):(int^2^2)group`
  and kp =
   `product_module (cuspidal_projline q)
      (\L:int^2->bool. ring_module (kf:K ring))`
  and pa = `cuspidal_ind q (kf:K ring)`
  and sat = `sa:((int^2->bool)->K)->bool`
  and sbt =
   `{group_id(FST(product_module (cuspidal_projline q)
                    (\L:int^2->bool. ring_module (kf:K ring))))}` in
  let nt = mk_pair(mk_comb(mk_comb(
     `subgroup_generated:((int^2->bool)->K)group->
        (((int^2->bool)->K)->bool)->((int^2->bool)->K)group`,
     mk_icomb(`FST:A#B->A`,kp)),sat),mk_icomb(`SND:A#B->B`,kp)) in
  let qt0,qat0 =
    let red = last(conjuncts(snd(strip_exists(rhs(concl
               (SPEC_ALL gl2_line_reduction)))))) in
    let args = snd(strip_comb red) in el 8 args,el 9 args in
  let sbv = `sb:((int^2->bool)->K)->bool` in
  let qt = vsubst [sbt,sbv] qt0 and qat = vsubst [sbt,sbv] qat0 in
  let qmv = mk_var("qm",type_of qt) and qav = mk_var("qact",type_of qat) in
  let twa =
    vsubst [qt,qmv; qat,qav]
     (mk_abs(`s:int^2^2`,mk_abs(`y:((int^2->bool)->K)->bool`,
        mk_comb(mk_comb(mk_icomb(`SND:A#B->B`,qmv),`ring_1 (kf:K ring)`),
                mk_comb(mk_comb(qav,`s:int^2^2`),
                        `y:((int^2->bool)->K)->bool`)))))
  and gmq =
    list_mk_comb(`group_module:K ring->(int^2^2)group->
      (((int^2->bool)->K)->bool)group#
      (K->(((int^2->bool)->K)->bool)->(((int^2->bool)->K)->bool))->
      (int^2^2->(((int^2->bool)->K)->bool)->(((int^2->bool)->K)->bool))->
      bool`,[`kf:K ring`; gt; qt; qat])
  and gmn =
    list_mk_comb(`group_module:K ring->(int^2^2)group->
      ((int^2->bool)->K)group#
      (K->((int^2->bool)->K)->((int^2->bool)->K))->
      (int^2^2->((int^2->bool)->K)->((int^2->bool)->K))->bool`,
      [`kf:K ring`; gt; nt; pa])
  and m1 = REWRITE_RULE[PAIR]
    (ISPECL [`kf:K ring`; mk_icomb(`FST:A#B->A`,qt);
             mk_icomb(`SND:A#B->B`,qt)] MODULE_1_SMUL) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    LABEL_TAC "val" (el 4 ths)) THEN
  MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `v:C`; `lam:C->A`; `v0:C`;
    `chm:int->A`; `ell:C->A`; `\u:int. ring_1 (kf:K ring)`]
   GL2_PRINCIPAL_TYPE_SUBMODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN sat STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[gl2_line_reduction] THEN
  MAP_EVERY EXISTS_TAC [sat; sbt] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kf:K ring`; gt; kp; pa] GROUP_SUBMODULE_TRIVIAL) THEN
  REWRITE_TAC[GROUP_MODULE_CUSPIDAL_IND] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN
    MATCH_MP_TAC(ISPECL [`kf:K ring`; gt; kp; pa; sat]
      GROUP_SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN gmn ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN
    ASM_REWRITE_TAC[GROUP_MODULE_CUSPIDAL_IND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:K ring`; gt; nt; pa; sbt]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`kf:K ring`; gt; nt; pa] GROUP_SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED] THEN SIMP_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC GROUP_LATTICE_REDUCTION_ACTION_EQ THEN
  EXISTS_TAC twa THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `x:((int^2->bool)->K)->bool`] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(gl2ts_action (ASSUME gmq)) THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP m1 (CONJUNCT1 th)) THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[]);;

(* With the twist: the values of chm lie in iota(b) and reduce to the        *)
(* quadratic character.                                                      *)

let GL2_PRINCIPAL_LINE_REDUCTION_TW = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K)
    (M:C group#(A->C->C)) act v lam v0 chm ell.
        gl2_spherical_type q k M act v lam /\
        gl2_residue_ring b iota k kf pl /\
        gl2_borel_pair k (integer_mod_ring q) M act v0 chm ell /\
        ~(v0 = group_id(FST M)) /\
        (!u. ring_unit (integer_mod_ring q) u
             ==> ?z. z IN ring_carrier b /\ iota z = chm u /\
                     pl z =
                     if ?y. y IN ring_carrier (integer_mod_ring q) /\
                            ring_mul (integer_mod_ring q) y y = u
                     then ring_1 kf else ring_neg kf (ring_1 kf))
        ==> gl2_line_reduction_tw q b iota k kf pl M act`,
  let gt = `general_linear_group (integer_mod_ring q):(int^2^2)group`
  and kp =
   `product_module (cuspidal_projline q)
      (\L:int^2->bool. ring_module (kf:K ring))`
  and pa = `cuspidal_ind q (kf:K ring)`
  and sat = `sa:((int^2->bool)->K)->bool`
  and sbt =
   `{group_id(FST(product_module (cuspidal_projline q)
                    (\L:int^2->bool. ring_module (kf:K ring))))}`
  and lnn = prove
   (`!(kf:K ring).
        ring_mul kf (ring_neg kf (ring_1 kf)) (ring_neg kf (ring_1 kf)) =
        ring_1 kf`,
    GEN_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    LABEL_TAC "val" (el 4 ths)) THEN
  MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `v:C`; `lam:C->A`; `v0:C`;
    `chm:int->A`; `ell:C->A`;
    `\u:int. if ?y. y IN ring_carrier (integer_mod_ring q) /\
                    ring_mul (integer_mod_ring q) y y = u
             then ring_1 (kf:K ring) else ring_neg kf (ring_1 kf)`]
   GL2_PRINCIPAL_TYPE_SUBMODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[RING_MUL_LID; RING_1; lnn];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN sat STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[gl2_line_reduction_tw] THEN
  MAP_EVERY EXISTS_TAC [sat; sbt] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kf:K ring`; gt; kp; pa] GROUP_SUBMODULE_TRIVIAL) THEN
  REWRITE_TAC[GROUP_MODULE_CUSPIDAL_IND] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
  MATCH_MP_TAC IN_SUBGROUP_ID THEN
  MATCH_MP_TAC(ISPECL [`kf:K ring`; gt; kp; pa; sat]
    GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two auxiliary facts: the nonunits of b are an ideal that contains the     *)
(* characteristic of kf; and for a character chm with chm^6 = 1 and chm^3    *)
(* not 1, chm(u)^3 = 1 exactly for the squares u.                            *)
(* ------------------------------------------------------------------------- *)

let GL2_RESIDUE_RING_CHAR = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K).
        gl2_residue_ring b iota k kf pl
        ==> ring_ideal b {x | x IN ring_carrier b /\ ~ring_unit b x} /\
            ring_of_num b (ring_char kf) IN
            {x | x IN ring_carrier b /\ ~ring_unit b x}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_residue_ring] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REWRITE_TAC[RING_OF_NUM_CHAR]]);;

let GL2_BOREL_CUBE_SQUARES = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell.
        gl2_borel_pair k f M act v0 chm ell /\
        (!u. ring_unit f u ==> ring_pow k (chm u) 6 = ring_1 k) /\
        (?u. ring_unit f u /\ ~(ring_pow k (chm u) 3 = ring_1 k))
        ==> !u. ring_unit f u
                ==> (ring_pow k (chm u) 3 = ring_1 k <=>
                     ?y. y IN ring_carrier f /\ ring_mul f y y = u)`,
  let lc = prove
   (`!(k:A ring) c.
        c IN ring_carrier k /\ ring_pow k c 6 = ring_1 k
        ==> ring_pow k (ring_mul k c c) 3 = ring_1 k`,
    RING_TAC)
  and lm = prove
   (`!(k:A ring) a c.
        a IN ring_carrier k /\ c IN ring_carrier k /\
        ring_pow k c 3 = ring_1 k
        ==> ring_pow k (ring_mul k a c) 3 = ring_pow k a 3`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c6")
   (X_CHOOSE_THEN `u0:D` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 8 then LABEL_TAC "chmul" th
      else if i = 2 || i = 3 then ASSUME_TAC th
      else ALL_TAC)
     (zip (0--12) (CONJUNCTS(GEN_REWRITE_RULE I [gl2_borel_pair] th)))) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f /\ ring_unit f (ring_mul f y y)
        ==> ring_pow k ((chm:D->A) (ring_mul f y y)) 3 = ring_1 k`
  (LABEL_TAC "sq1") THENL
   [X_GEN_TAC `y:D` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit f (y:D)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit f (ring_mul f y y:D)` THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MUL] THEN
      ASM_CASES_TAC `y:D = ring_0 f` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC lc THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?y. y IN ring_carrier f /\ ring_mul f y y = (u0:D))`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "sq1" (MP_TAC o SPEC `y:D`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:D` THEN DISCH_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:D ring`; `u0:D`; `u:D`] FIELD_NONSQUARE_RATIO) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit f (ring_mul f y y:D)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && rhs(concl th) = `u:D`)) THEN
    ASM_SIMP_TAC[lm];
    DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "sq1" (MP_TAC o SPEC `y:D`) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE THEOREM. One of the three kinds of reductions holds for every ring.   *)
(* ========================================================================= *)

let GL2_TYPE_LINE_REDUCTION = prove
 (`!q (k:A ring) (M:C group#(A->C->C)) act v lam.
        gl2_spherical_type q k M act v lam
        ==> (!(b:B ring) (iota:B->A) (kf:K ring) (pl:B->K).
                gl2_residue_ring b iota k kf pl /\ ring_char kf = 2 /\
                (?z. z IN ring_carrier b /\
                     ring_mul k (iota z) (iota z) = ring_neg k (ring_1 k))
                ==> gl2_line_reduction q b iota k kf pl M act) \/
            (!(b:B ring) (iota:B->A) (kf:K ring) (pl:B->K).
                gl2_residue_ring b iota k kf pl /\ ring_char kf = 3 /\
                (?z. z IN ring_carrier b /\ ~(iota z = ring_1 k) /\
                     ring_pow k (iota z) 3 = ring_1 k)
                ==> gl2_line_reduction q b iota k kf pl M act) \/
            (!(b:B ring) (iota:B->A) (kf:K ring) (pl:B->K).
                gl2_residue_ring b iota k kf pl /\ ring_char kf = 3 /\
                (?z. z IN ring_carrier b /\ ~(iota z = ring_1 k) /\
                     ring_pow k (iota z) 3 = ring_1 k)
                ==> gl2_line_reduction_tw q b iota k kf pl M act)`,
  let fq = `integer_mod_ring q` in
  let nofix =
   `!y. y IN group_carrier(FST(M:C group#(A->C->C))) /\
        (!t. t IN ring_carrier (integer_mod_ring q)
             ==> (act:int^2^2->C->C)
                   (ring_mat2 (ring_1 (integer_mod_ring q)) t
                              (ring_0 (integer_mod_ring q))
                              (ring_1 (integer_mod_ring q))) y = y)
        ==> y = group_id(FST M)`
  and c3all =
   `!u. ring_unit (integer_mod_ring q) u
        ==> ring_pow k ((chm:int->A) u) 3 = ring_1 k`
  and rargs =
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `v:C`; `lam:C->A`]
  and margs = [`k:A ring`; `integer_mod_ring q`; `M:C group#(A->C->C)`;
               `act:int^2^2->C->C`]
  and pargs = [`v0:C`; `chm:int->A`; `ell:C->A`]
  and bargs = [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`] in
  let ring_intro =
    MAP_EVERY X_GEN_TAC [`b:B ring`; `iota:B->A`; `kf:K ring`; `pl:B->K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "rt"))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gl2_residue_ring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL bargs GL2_RESIDUE_RING_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 13 then LABEL_TAC "rat" th else ASSUME_TAC th)
     (zip (0--14) (CONJUNCTS(GEN_REWRITE_RULE I [gl2_spherical_type] th))))
  THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `bs:C->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field (integer_mod_ring q) /\
    FINITE(ring_carrier(integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v:C = group_id(FST(M:C group#(A->C->C))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(lam:C->A) v = ring_1 k` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_homomorphism k (M:C group#(A->C->C),ring_module k)
                          (lam:C->A)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; ring_module; FST;
                RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC nofix THENL
   [MP_TAC(ISPECL (margs @ [`bs:C->bool`; `v:C`])
      GL2_NO_UNIPOTENT_FIXED_RANK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC fq FINITE_FIELD_NONSQUARE_EXISTS) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN
    DISCH_THEN(X_CHOOSE_THEN `dl:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; fq; `dl:int`; `M:C group#(A->C->C)`; `act:int^2^2->C->C`;
      `bs:C->bool`] GL2_CUSPIDAL_RATIONAL_CONGRUENCES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b':int`] THEN STRIP_TAC THEN
      USE_THEN "rat" MATCH_MP_TAC THEN
      MATCH_MP_TAC GL2_NONSPLIT_TORUS_IN_GL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (LABEL_TAC "tr")) THENL
     [DISJ1_TAC THEN ring_intro THEN
      MATCH_MP_TAC(ISPECL rargs GL2_CUSPIDAL_LINE_REDUCTION) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`gm:int^2^2`; `t:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `iota:B->A`]
        GL2_CUSPIDAL_LATTICE_MOD_2) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "tr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ1_TAC THEN ring_intro THEN
      MATCH_MP_TAC(ISPECL rargs GL2_CUSPIDAL_LINE_REDUCTION) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`gm:int^2^2`; `t:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `iota:B->A`]
        GL2_CUSPIDAL_LATTICE_MOD_3) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "tr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ2_TAC THEN ring_intro THEN
      MATCH_MP_TAC(ISPECL rargs GL2_CUSPIDAL_LINE_REDUCTION_TW) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`gm:int^2^2`; `t:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `iota:B->A`]
        GL2_CUSPIDAL_LATTICE_MOD_3_TWIST) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "tr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC (mk_neg nofix) THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (margs @ [`bs:C->bool`; `v:C`; `lam:C->A`])
    GL2_BOREL_PAIR_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `y0:C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:C` (X_CHOOSE_THEN `chm:int->A`
   (X_CHOOSE_THEN `ell:C->A` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(LABEL_TAC "chin" o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [gl2_borel_pair]) THEN
  MP_TAC(ISPECL (margs @ pargs) GL2_BOREL_CHARACTER_ORDERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "ord")) THENL
   [DISJ1_TAC THEN ring_intro THEN
    MATCH_MP_TAC(ISPECL (rargs @ pargs) GL2_PRINCIPAL_LINE_REDUCTION) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL bargs RING_FOURTH_ROOT_REDUCTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC c3all THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN ring_intro THEN
    MATCH_MP_TAC(ISPECL (rargs @ pargs) GL2_PRINCIPAL_LINE_REDUCTION) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (bargs @ [`(chm:int->A) u`])
      RING_SIXTH_ROOT_REDUCTION) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC (mk_neg c3all) THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL (margs @ pargs) GL2_BOREL_CUBE_SQUARES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "csq") THEN
  DISJ2_TAC THEN DISJ2_TAC THEN ring_intro THEN
  MATCH_MP_TAC(ISPECL (rargs @ pargs) GL2_PRINCIPAL_LINE_REDUCTION_TW) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL (bargs @ [`(chm:int->A) u`]) RING_SIXTH_ROOT_REDUCTION) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := gl2_torus_types_saved_interface;;
type_invention_error := gl2_torus_types_saved_invention;;
