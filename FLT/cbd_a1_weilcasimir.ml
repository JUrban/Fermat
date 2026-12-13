(* ========================================================================= *)
(* Langlands-Tunnell: the Casimir operator of the tree on the Gaussian       *)
(* family of the Weil representation at a complex place, in closed form, and *)
(* the torus derivative (no new definition).                                 *)
(*                                                                           *)
(* Interface theorems.                                                       *)
(* WEIL_ARCH_GAUSS_CASIMIR_HOL                                               *)
(*     For s = 1 or -1, al0, be0 > 0, t1, t2 nonzero, det g = t1 t2 and      *)
(*     (b,al,be) = weil_arch_act (g,t) (b0,al0,be0):                         *)
(*     local_casimir_hol of c |-> weil_arch_gauss s (weil_arch_act (g c,t)   *)
(*     (b0,al0,be0)) y at the identity matrix is                             *)
(*     (1/4 + (pi/2) (al |y1|^2 + be |y2|^2)                                 *)
(*          - pi^2 (al |y1|^2 - be |y2|^2)^2) weil_arch_gauss s (b,al,be) y  *)
(*     (a GENERAL start parameter).                                          *)
(* WEIL_ARCH_GAUSS_TORUS_DERIVATIVE                                          *)
(*     The first and the second derivative in r of the family with the       *)
(*     parameters (b,al e^(2r),be e^(-2r)).                                  *)
(* WEIL_ARCH_GAUSS_CASIMIR_HOL_TORUS                                         *)
(*     The first statement in the form: one quarter of the function minus    *)
(*     one sixteenth of its second torus derivative at r = 0.                *)
(*                                                                           *)
(* Further statements.                                                       *)
(* WEIL_ARCH_GAUSS_CASIMIR_BAR, WEIL_ARCH_GAUSS_CASIMIR_BAR_TORUS            *)
(*     The first and the third statement for local_casimir_bar:              *)
(*     local_casimir_bar w x is                                              *)
(*     the conjugate of local_casimir_hol of the conjugate of w              *)
(*     (WCAS_LOCAL_CASIMIR_BAR_CNJ), the conjugate of the family is the      *)
(*     family with -s (WCAS_GAUSS_CNJ), and the closed form is real.         *)
(* WCAS_GAUSS_ACT_CURVE                                                      *)
(*     The derivative of t |-> weil_arch_gauss s (weil_arch_act (x t,tt)     *)
(*     (b0,al0,be0)) y for a differentiable curve x of matrices, at every    *)
(*     point where the second row of x t is not zero (for other users).      *)
(*                                                                           *)
(* Route. For a matrix x = [a b; c d] put l1 = b0 cnj(c b0 + d) + cnj c rr,  *)
(* l2 = cnj(c b0 + d), m1 = b0 cnj(a b0 + b) + cnj a rr, m2 = cnj(a b0 + b)  *)
(* (rr = al0 be0), D = c l1 + d l2 and W = sg (a l1 + b l2) + sg' (c m1 + d  *)
(* m2) - e0. Then weil_arch_gauss s (weil_arch_act (x,t) (b0,al0,be0)) y =   *)
(* kc / D * cexp(W / D) for EVERY x (WCAS_GAUSS_ACT_EXPLICIT; D = 0 gives 0  *)
(* on both sides), with sg, sg' = s 2 pi i y1 y2 and its conjugate partner,  *)
(* e0 = 2 pi (al0 |t1|^2 |y1|^2 + be0 |t2|^2 |y2|^2), kc = sqrt(al0 |t1|^2   *)
(* be0 |t2|^2). The operator del_X = (dd m_X - i dd m_iX) / 2 of the tree is *)
(* the derivative in the entries a, b, c, d alone, the forms l1, l2, m1, m2  *)
(* (which are conjugate linear in the entries) kept fixed: along the two     *)
(* real flows t |-> x fl(t), x fl(i t) of a holomorphic family fl with       *)
(* fl 0 = 1 the derivatives of the entries are (x Z, i x Z) and those of     *)
(* the forms are (n, -i n), and the combination kills n (WCAS_HOL_COMBINE_1, *)
(* _2). So del_X of the function is kc / D * cexp(W / D) times               *)
(* -(DX / D) + (WX D - W DX) / D^2 with DX, WX the values of D, W at the     *)
(* rows of x Z (WCAS_GAUSS_DEL), and the same once more                      *)
(* (WCAS_GAUSS_DEL_DEL).                                                     *)
(* For the flows h, e, f of the tree this gives WCAS_GAUSS_DEL_H, _DEL_F,    *)
(* _DEL_DEL_HH, _DEL_DEL_EF; WCAS_LOCAL_CASIMIR_HOL_CALC unfolds the         *)
(* operator once for a function with such derivatives, and the rest is one   *)
(* identity of rational functions in a, b, c, d, l1, l2, m1, m2, sg, sg',    *)
(* e0 (WCAS_CASIMIR_HOL_EXPLICIT): the value is 1/4 + e0 / (4 D) - e0^2 /    *)
(* (4 D^2) + (a d - b c) (l1 m2 - l2 m1) sg sg' / D^2, and l1 m2 - l2 m1 =   *)
(* -rr cnj(a d - b c), sg sg' = -4 pi^2 s^2 |y1 y2|^2, det g = t1 t2 give    *)
(* the closed form (WCAS_CLOSED_FORM). All derivatives are vector            *)
(* derivatives of complex functions of a real variable, computed by the      *)
(* rules WCAS_VD_* through WCAS_VDIFF_TAC (the scheme of COMPLEX_DIFF_TAC of *)
(* Multivariate/canal.ml).                                                   *)
(*                                                                           *)
(* The first section has one general lemma. Loading: the two needs lines     *)
(* below; the file sets its numeral priorities and restores the interface at *)
(* its end.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 52 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let cbd_a1_weilcasimir_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weilarch.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := cbd_a1_weilcasimir_saved_tie;;

let cbd_a1_weilcasimir_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The vector derivative of the conjugate of a complex function of a         *)
(* real variable.                                                            *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_CNJ = prove
 (`!(f:real^1->complex) f' x.
        (f has_vector_derivative f') (at x)
        ==> ((\t. cnj(f t)) has_vector_derivative cnj f') (at x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:real^1->complex`; `cnj`; `\h:real^1. drop h % (f':complex)`; `cnj`;
    `x:real^1`] DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_CNJ] THEN
  REWRITE_TAC[o_DEF; COMPLEX_CMUL; CNJ_MUL; CNJ_CX]);;

(* ------------------------------------------------------------------------- *)
(* Vector derivatives of complex functions of a real variable: the rules in  *)
(* the form that WCAS_VDIFF_CONV uses (hypotheses on \t. f t, curried).      *)
(* ------------------------------------------------------------------------- *)

let WCAS_VD_CONST = prove
 (`!(c:complex) (u:real^1). ((\t. c) has_vector_derivative Cx(&0)) (at u)`,
  REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]);;

let WCAS_VD_CX_DROP = prove
 (`!u:real^1. ((\t. Cx(drop t)) has_vector_derivative Cx(&1)) (at u)`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP HAS_VECTOR_DERIVATIVE_REAL_COMPLEX
   (SPEC `at(Cx(drop(u:real^1)))` HAS_COMPLEX_DERIVATIVE_ID)) THEN
  REWRITE_TAC[]);;

let WCAS_VD_LMUL = prove
 (`!(f:real^1->complex) f' c u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. c * f t) has_vector_derivative c * f') (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL);;

let WCAS_VD_RMUL = prove
 (`!(f:real^1->complex) f' c u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. f t * c) has_vector_derivative f' * c) (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL);;

let WCAS_VD_NEG = prove
 (`!(f:real^1->complex) f' u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. --(f t)) has_vector_derivative --f') (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_NEG);;

let WCAS_VD_ADD = prove
 (`!(f:real^1->complex) f' h h' u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. h t) has_vector_derivative h') (at u)
            ==> ((\t. f t + h t) has_vector_derivative f' + h') (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX; IMP_IMP] THEN
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_ADD);;

let WCAS_VD_SUB = prove
 (`!(f:real^1->complex) f' h h' u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. h t) has_vector_derivative h') (at u)
            ==> ((\t. f t - h t) has_vector_derivative f' - h') (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX; IMP_IMP] THEN
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_SUB);;

let WCAS_VD_MUL = prove
 (`!(f:real^1->complex) f' h h' u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. h t) has_vector_derivative h') (at u)
            ==> ((\t. f t * h t) has_vector_derivative
                 f u * h' + f' * h u) (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `f:real^1->complex`;
    `h:real^1->complex`; `f':complex`; `h':complex`; `u:real^1`]
   HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL]);;

let WCAS_VD_DIV = prove
 (`!(f:real^1->complex) f' h h' u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. h t) has_vector_derivative h') (at u)
            ==> ~(h u = Cx(&0))
                ==> ((\t. f t / h t) has_vector_derivative
                     (f' * h u - f u * h') / h u pow 2) (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real^1->complex`; `h':complex`; `inv:complex->complex`;
    `--inv((h:real^1->complex) u pow 2)`; `u:real^1`]
   HAS_VECTOR_DERIVATIVE_COMPLEX_CHAIN_AT) THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_INV_BASIC; o_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `f:real^1->complex`;
    `\t:real^1. inv((h:real^1->complex) t)`; `f':complex`;
    `--inv((h:real^1->complex) u pow 2) * h'`; `u:real^1`]
   HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; GSYM complex_div] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~((h:real^1->complex) u = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let WCAS_VD_CNJ = prove
 (`!(f:real^1->complex) f' u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. cnj(f t)) has_vector_derivative cnj f') (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_CNJ);;

let WCAS_VD_CEXP = prove
 (`!(f:real^1->complex) f' u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. cexp(f t)) has_vector_derivative cexp(f u) * f') (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:real^1->complex`; `f':complex`; `cexp`;
    `cexp((f:real^1->complex) u)`; `u:real^1`]
   HAS_VECTOR_DERIVATIVE_COMPLEX_CHAIN_AT) THEN
  ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP; o_DEF]);;

let WCAS_VD_POW = prove
 (`!(f:real^1->complex) f' n u.
        ((\t. f t) has_vector_derivative f') (at u)
        ==> ((\t. f t pow n) has_vector_derivative
             Cx(&n) * f u pow (n - 1) * f') (at u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:real^1->complex`; `f':complex`; `\z:complex. z pow n`;
    `Cx(&n) * (f:real^1->complex) u pow (n - 1)`; `u:real^1`]
   HAS_VECTOR_DERIVATIVE_COMPLEX_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;

let wcas_vd_rules =
  [WCAS_VD_CONST; WCAS_VD_CX_DROP; WCAS_VD_LMUL; WCAS_VD_RMUL; WCAS_VD_NEG;
   WCAS_VD_ADD; WCAS_VD_SUB; WCAS_VD_MUL; WCAS_VD_DIV; WCAS_VD_CNJ;
   WCAS_VD_CEXP; WCAS_VD_POW];;

(* ------------------------------------------------------------------------- *)
(* The conversion and the tactic. WCAS_VDIFF_CONV ths tm proves a term tm    *)
(* of the form (f has_vector_derivative d) (at u) with the derivative that   *)
(* the rules give (the d of tm is not used); the atoms are the theorems      *)
(* ths, in the form of WCAS_VD_ATOM. WCAS_VDIFF_TAC ths takes the            *)
(* assumptions of the goal of this form as further atoms and leaves the      *)
(* hypotheses that were used and "computed derivative = stated derivative"   *)
(* as the new goal (GEN_COMPLEX_DIFF_CONV and GEN_COMPLEX_DIFF_TAC of        *)
(* Multivariate/canal.ml for complex functions of a real variable).          *)
(* ------------------------------------------------------------------------- *)

let WCAS_VD_ATOM =
  let pth = prove
   (`!(f:real^1->complex) f' net.
        (f has_vector_derivative f') net <=>
        ((\x. f x) has_vector_derivative f') net`,
    REWRITE_TAC[ETA_AX])
  and pat = `((f:real^1->complex) has_vector_derivative f') net` in
  fun th ->
    if not(can (term_match [] pat) (concl th)) then failwith "WCAS_VD_ATOM"
    else if is_abs(rand(rator(rator(concl th)))) then th
    else GEN_REWRITE_RULE I [pth] th;;

let WCAS_VDIFF_CONV =
  let partfn tm = let l,r = dest_comb tm in mk_pair(lhand l,r)
  and is_deriv = can (term_match []
    `((f:real^1->complex) has_vector_derivative f') net`) in
  fun ths ->
    let rec diff tm =
      try tryfind (fun th -> PART_MATCH partfn th (partfn tm)) ths
      with Failure _ ->
        let ith = tryfind (fun th ->
          PART_MATCH (partfn o repeat (snd o dest_imp)) th (partfn tm)) ths in
        elim ith
    and elim th =
      let tm = concl th in
      if not(is_imp tm) then th else
      let t = lhand tm in
      if not(is_deriv t) then UNDISCH th
      else elim (MATCH_MP th (diff t)) in
    diff;;

let WCAS_VDIFF_TAC ths =
  let pth = MESON[]
   `((f:real^1->complex) has_vector_derivative f') net
    ==> f' = g'
        ==> (f has_vector_derivative g') net` in
  W(fun (asl,w) ->
     let aths = mapfilter (fun (_,th) -> WCAS_VD_ATOM th) asl in
     let th = MATCH_MP pth
       (WCAS_VDIFF_CONV (aths @ map WCAS_VD_ATOM ths @ wcas_vd_rules) w) in
     MATCH_MP_TAC(repeat (GEN_REWRITE_RULE I [IMP_IMP]) (DISCH_ALL th)));;

(* A holomorphic function at 0 along the real and the imaginary axis.        *)

let WCAS_FLOW_ENTRY = prove
 (`!(f:complex->complex) f'.
        (f has_complex_derivative f') (at (Cx(&0)))
        ==> ((\t:real^1. f(Cx(drop t))) has_vector_derivative f')
            (at (lift(&0))) /\
            ((\t:real^1. f(Cx(drop t) * ii)) has_vector_derivative ii * f')
            (at (lift(&0)))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    SUBGOAL_THEN
     `(\t:real^1. (f:complex->complex)(Cx(drop t) * ii)) =
      (\t. (\z. f(z * ii)) (Cx(drop t)))`
    SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    REWRITE_TAC[LIFT_DROP] THEN
    MP_TAC(ISPECL
     [`\z:complex. z * ii`; `f:complex->complex`; `ii`; `f':complex`;
      `Cx(&0)`] COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; COMPLEX_MUL_LZERO] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Complex 2 x 2 matrices: the components of a product, the neutral element, *)
(* associativity, the determinant, and a nonzero second row under            *)
(* multiplication by an invertible matrix on the right.                      *)
(* ------------------------------------------------------------------------- *)

let WCAS_MATRIX_MUL_COMPONENT = prove
 (`!(x:complex^2^2) (m:complex^2^2).
        (ring_matrix_mul complex_ring x m:complex^2^2)$1$1 =
        x$1$1 * m$1$1 + x$1$2 * m$2$1 /\
        (ring_matrix_mul complex_ring x m:complex^2^2)$1$2 =
        x$1$1 * m$1$2 + x$1$2 * m$2$2 /\
        (ring_matrix_mul complex_ring x m:complex^2^2)$2$1 =
        x$2$1 * m$1$1 + x$2$2 * m$2$1 /\
        (ring_matrix_mul complex_ring x m:complex^2^2)$2$2 =
        x$2$1 * m$1$2 + x$2$2 * m$2$2`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `(x:complex^2^2)$1$1`; `(x:complex^2^2)$1$2`;
    `(x:complex^2^2)$2$1`; `(x:complex^2^2)$2$2`; `(m:complex^2^2)$1$1`;
    `(m:complex^2^2)$1$2`; `(m:complex^2^2)$2$1`; `(m:complex^2^2)$2$2`]
   RING_MATRIX_MUL_MAT2) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT]);;

let WCAS_MATRIX_MUL_RID = prove
 (`!x:complex^2^2.
        ring_matrix_mul complex_ring x (ring_matrix_1 complex_ring) = x`,
  GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
  REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let WCAS_MATRIX_MUL_ASSOC = prove
 (`!(x:complex^2^2) (y:complex^2^2) (z:complex^2^2).
        ring_matrix_mul complex_ring x (ring_matrix_mul complex_ring y z) =
        ring_matrix_mul complex_ring (ring_matrix_mul complex_ring x y) z`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
  REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let WCAS_MATRIX_DET = prove
 (`!x:complex^2^2.
        ring_matrix_det complex_ring x = x$1$1 * x$2$2 - x$1$2 * x$2$1`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MAT2_COMPONENT; COMPLEX_RING_CLAUSES;
           IN_UNIV; ring_sub; GSYM complex_sub]);;

let WCAS_ROW_NZ_MUL = prove
 (`!(x:complex^2^2) m11 m12 m21 m22.
        ~(m11 * m22 - m12 * m21 = Cx(&0)) /\
        ~(x$2$1 = Cx(&0) /\ x$2$2 = Cx(&0))
        ==> ~((ring_matrix_mul complex_ring x
                 (ring_mat2 m11 m12 m21 m22):complex^2^2)$2$1 = Cx(&0) /\
              (ring_matrix_mul complex_ring x
                 (ring_mat2 m11 m12 m21 m22):complex^2^2)$2$2 = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT; RING_MAT2_COMPONENT] THEN
  CONV_TAC COMPLEX_RING);;

let WCAS_FUN_EXISTS = prove
 (`!f:complex^2^2->complex. ?h. !x. h x = f x`,
  GEN_TAC THEN EXISTS_TAC `f:complex^2^2->complex` THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operator of the tree: left translation of the function, and the       *)
(* value for a function whose derivatives along the flows are known.         *)
(* ------------------------------------------------------------------------- *)

let WCAS_LOCAL_CASIMIR_HOL_LEFT_TRANSLATE = prove
 (`!(w:complex^2^2->complex) (m:complex^2^2) (x:complex^2^2).
        local_casimir_hol (\c. w(ring_matrix_mul complex_ring m c)) x =
        local_casimir_hol w (ring_matrix_mul complex_ring m x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[WCAS_MATRIX_MUL_ASSOC]);;

let WCAS_LOCAL_CASIMIR_HOL_CALC = prove
 (`!(w:complex^2^2->complex) (gm:complex^2^2) (ok:complex^2^2->bool)
    h1 f1.
        (!x. ok x
             ==> (\t:real^1. w(ring_matrix_mul complex_ring x (ring_mat2
                 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
                 differentiable (at (lift(&0))) /\
                 (\t:real^1. w(ring_matrix_mul complex_ring x (ring_mat2
                 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t)
                 * ii)))))) differentiable (at (lift(&0))) /\
                 Cx(&1 / &2) * (vector_derivative (\t:real^1. w(ring_matrix_mul
                 complex_ring x (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                 (cexp(--Cx(drop t)))))) (at (lift(&0))) - ii *
                 vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring x
                 (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                 (cexp(--(Cx(drop t) * ii)))))) (at (lift(&0)))) = h1 x) /\
        (!x. ok x
             ==> (\t:real^1. w(ring_matrix_mul complex_ring x (ring_mat2
                 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at
                 (lift(&0))) /\
                 (\t:real^1. w(ring_matrix_mul complex_ring x (ring_mat2
                 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) differentiable
                 (at (lift(&0))) /\
                 Cx(&1 / &2) * (vector_derivative (\t:real^1. w(ring_matrix_mul
                 complex_ring x (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t))
                 (Cx(&1))))) (at (lift(&0))) - ii * vector_derivative
                 (\t:real^1. w(ring_matrix_mul complex_ring x (ring_mat2
                 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at
                 (lift(&0)))) = f1 x) /\
        ok gm /\
        (!u. ok(ring_matrix_mul complex_ring gm (ring_mat2 (cexp(Cx(u)))
        (Cx(&0)) (Cx(&0)) (cexp(--Cx(u)))))) /\
        (!u. ok(ring_matrix_mul complex_ring gm (ring_mat2 (cexp(Cx(u) * ii))
        (Cx(&0)) (Cx(&0)) (cexp(--(Cx(u) * ii)))))) /\
        (!u. ok(ring_matrix_mul complex_ring gm (ring_mat2 (Cx(&1)) (Cx(u))
        (Cx(&0)) (Cx(&1))))) /\
        (!u. ok(ring_matrix_mul complex_ring gm (ring_mat2 (Cx(&1)) (Cx(u) *
        ii) (Cx(&0)) (Cx(&1))))) /\
        (\t:real^1. h1(ring_matrix_mul complex_ring gm (ring_mat2 (cexp(Cx(drop
        t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) differentiable (at
        (lift(&0))) /\
        (\t:real^1. h1(ring_matrix_mul complex_ring gm (ring_mat2 (cexp(Cx(drop
        t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
        differentiable (at (lift(&0))) /\
        (\t:real^1. f1(ring_matrix_mul complex_ring gm (ring_mat2 (Cx(&1))
        (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0))) /\
        (\t:real^1. f1(ring_matrix_mul complex_ring gm (ring_mat2 (Cx(&1))
        (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0)))
        ==> local_casimir_hol w gm = --(Cx(&1 / &4) * Cx(&1 / &2) *
            (vector_derivative (\t:real^1. h1(ring_matrix_mul complex_ring gm
            (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t)))))) (at (lift(&0))) - ii * vector_derivative (\t:real^1.
            h1(ring_matrix_mul complex_ring gm (ring_mat2 (cexp(Cx(drop t) *
            ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii)))))) (at
            (lift(&0)))) - Cx(&1 / &2) * h1 gm + Cx(&1 / &2) *
            (vector_derivative (\t:real^1. f1(ring_matrix_mul complex_ring gm
            (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at
            (lift(&0))) - ii * vector_derivative (\t:real^1. f1(ring_matrix_mul
            complex_ring gm (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0))
            (Cx(&1))))) (at (lift(&0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function kc / D * cexp(W / D) along curves D, W, and its product      *)
(* with -(P / D) + (Q D - W P) / D^2 along curves D, W, P, Q.                *)
(* ------------------------------------------------------------------------- *)

let WCAS_GAUSS_VD_1 = prove
 (`!(dfun:real^1->complex) wfun d1 w1 kc u.
        (dfun has_vector_derivative d1) (at u) /\
        (wfun has_vector_derivative w1) (at u) /\
        ~(dfun u = Cx(&0))
        ==> ((\t. kc / dfun t * cexp(wfun t / dfun t))
             has_vector_derivative
             (kc / dfun u * cexp(wfun u / dfun u)) * (--(d1 / dfun u) + (w1 *
             dfun u - wfun u * d1) / dfun u pow 2)) (at u)`,
  REPEAT STRIP_TAC THEN WCAS_VDIFF_TAC [] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((dfun:real^1->complex) u = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let WCAS_GAUSS_VD_2 = prove
 (`!(dfun:real^1->complex) wfun pfun qfun d1 w1 p1 q1 kc u.
        (dfun has_vector_derivative d1) (at u) /\
        (wfun has_vector_derivative w1) (at u) /\
        (pfun has_vector_derivative p1) (at u) /\
        (qfun has_vector_derivative q1) (at u) /\
        ~(dfun u = Cx(&0))
        ==> ((\t. (kc / dfun t * cexp(wfun t / dfun t)) * (--(pfun t / dfun t)
                 + (qfun t * dfun t - wfun t * pfun t) / dfun t pow 2))
             has_vector_derivative
             (kc / dfun u * cexp(wfun u / dfun u)) * ((--(d1 / dfun u) + (w1 *
             dfun u - wfun u * d1) / dfun u pow 2) * (--(pfun u / dfun u) +
             (qfun u * dfun u - wfun u * pfun u) / dfun u pow 2) + --(p1 / dfun
             u) + pfun u * d1 / dfun u pow 2 + (q1 * dfun u + qfun u * d1 - w1
             * pfun u - wfun u * p1) / dfun u pow 2 - Cx(&2) * (qfun u * dfun u
             - wfun u * pfun u) * d1 / dfun u pow 3)) (at u)`,
  REPEAT STRIP_TAC THEN WCAS_VDIFF_TAC [] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
  UNDISCH_TAC `~((dfun:real^1->complex) u = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The same along eight curves: the entries a, b, c, d of the matrix         *)
(* with derivatives k (a1,b1,c1,d1) and the forms l1, l2, m1, m2 with        *)
(* derivatives k' (n1,n2,r1,r2); D = c l1 + d l2 and                         *)
(* W = sg (a l1 + b l2) + sg' (c m1 + d m2) - e0.                            *)
(* ------------------------------------------------------------------------- *)

let WCAS_GAUSS_CURVE_1 = prove
 (`!(kc:complex) sg sg' e0 (af:real^1->complex) bf cf df l1f l2f m1f m2f
    k k' a1 b1 c1 d1 n1 n2 r1 r2 u.
        (af has_vector_derivative k * a1) (at u) /\
        (bf has_vector_derivative k * b1) (at u) /\
        (cf has_vector_derivative k * c1) (at u) /\
        (df has_vector_derivative k * d1) (at u) /\
        (l1f has_vector_derivative k' * n1) (at u) /\
        (l2f has_vector_derivative k' * n2) (at u) /\
        (m1f has_vector_derivative k' * r1) (at u) /\
        (m2f has_vector_derivative k' * r2) (at u) /\
        ~(cf u * l1f u + df u * l2f u = Cx(&0))
        ==> ((\t. kc / (cf t * l1f t + df t * l2f t) * cexp((sg * (af t * l1f t
                 + bf t * l2f t) + sg' * (cf t * m1f t + df t * m2f t) - e0) /
                 (cf t * l1f t + df t * l2f t)))
             has_vector_derivative
             (kc / (cf u * l1f u + df u * l2f u) * cexp((sg * (af u * l1f u +
             bf u * l2f u) + sg' * (cf u * m1f u + df u * m2f u) - e0) / (cf u
             * l1f u + df u * l2f u))) * (--((k * (c1 * l1f u + d1 * l2f u) +
             k' * (cf u * n1 + df u * n2)) / (cf u * l1f u + df u * l2f u)) +
             ((k * (sg * (a1 * l1f u + b1 * l2f u) + sg' * (c1 * m1f u + d1 *
             m2f u)) + k' * (sg * (af u * n1 + bf u * n2) + sg' * (cf u * r1 +
             df u * r2))) * (cf u * l1f u + df u * l2f u) - (sg * (af u * l1f u
             + bf u * l2f u) + sg' * (cf u * m1f u + df u * m2f u) - e0) * (k *
             (c1 * l1f u + d1 * l2f u) + k' * (cf u * n1 + df u * n2))) / (cf u
             * l1f u + df u * l2f u) pow 2)) (at u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. (cf:real^1->complex) t * (l1f:real^1->complex) t +
     (df:real^1->complex) t * (l2f:real^1->complex) t`;
    `\t:real^1. (sg:complex) * ((af:real^1->complex) t * (l1f:real^1->complex)
     t + (bf:real^1->complex) t * (l2f:real^1->complex) t) + (sg':complex) *
     ((cf:real^1->complex) t * (m1f:real^1->complex) t + (df:real^1->complex) t
     * (m2f:real^1->complex) t) - (e0:complex)`;
    `(k:complex) * ((c1:complex) * (l1f:real^1->complex) (u:real^1) +
     (d1:complex) * (l2f:real^1->complex) u) + (k':complex) *
     ((cf:real^1->complex) u * (n1:complex) + (df:real^1->complex) u *
     (n2:complex))`;
    `(k:complex) * ((sg:complex) * ((a1:complex) * (l1f:real^1->complex)
     (u:real^1) + (b1:complex) * (l2f:real^1->complex) u) + (sg':complex) *
     ((c1:complex) * (m1f:real^1->complex) u + (d1:complex) *
     (m2f:real^1->complex) u)) + (k':complex) * (sg * ((af:real^1->complex) u *
     (n1:complex) + (bf:real^1->complex) u * (n2:complex)) + sg' *
     ((cf:real^1->complex) u * (r1:complex) + (df:real^1->complex) u *
     (r2:complex)))`;
    `kc:complex`; `u:real^1`] WCAS_GAUSS_VD_1) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN WCAS_VDIFF_TAC [] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN ACCEPT_TAC]);;

let WCAS_GAUSS_CURVE_2 = prove
 (`!(kc:complex) sg sg' e0 (af:real^1->complex) bf cf df l1f l2f m1f m2f
    k k' a1 b1 c1 d1 n1 n2 r1 r2 y11 y12 y21 y22 u.
        (af has_vector_derivative k * a1) (at u) /\
        (bf has_vector_derivative k * b1) (at u) /\
        (cf has_vector_derivative k * c1) (at u) /\
        (df has_vector_derivative k * d1) (at u) /\
        (l1f has_vector_derivative k' * n1) (at u) /\
        (l2f has_vector_derivative k' * n2) (at u) /\
        (m1f has_vector_derivative k' * r1) (at u) /\
        (m2f has_vector_derivative k' * r2) (at u) /\
        ~(cf u * l1f u + df u * l2f u = Cx(&0))
        ==> ((\t. (kc / (cf t * l1f t + df t * l2f t) * cexp((sg * (af t * l1f
                 t + bf t * l2f t) + sg' * (cf t * m1f t + df t * m2f t) - e0)
                 / (cf t * l1f t + df t * l2f t))) * (--(((cf t * y11 + df t *
                 y21) * l1f t + (cf t * y12 + df t * y22) * l2f t) / (cf t *
                 l1f t + df t * l2f t)) + ((sg * ((af t * y11 + bf t * y21) *
                 l1f t + (af t * y12 + bf t * y22) * l2f t) + sg' * ((cf t *
                 y11 + df t * y21) * m1f t + (cf t * y12 + df t * y22) * m2f
                 t)) * (cf t * l1f t + df t * l2f t) - (sg * (af t * l1f t + bf
                 t * l2f t) + sg' * (cf t * m1f t + df t * m2f t) - e0) * ((cf
                 t * y11 + df t * y21) * l1f t + (cf t * y12 + df t * y22) *
                 l2f t)) / (cf t * l1f t + df t * l2f t) pow 2))
             has_vector_derivative
             (kc / (cf u * l1f u + df u * l2f u) * cexp((sg * (af u * l1f u +
             bf u * l2f u) + sg' * (cf u * m1f u + df u * m2f u) - e0) / (cf u
             * l1f u + df u * l2f u))) * ((--((k * (c1 * l1f u + d1 * l2f u) +
             k' * (cf u * n1 + df u * n2)) / (cf u * l1f u + df u * l2f u)) +
             ((k * (sg * (a1 * l1f u + b1 * l2f u) + sg' * (c1 * m1f u + d1 *
             m2f u)) + k' * (sg * (af u * n1 + bf u * n2) + sg' * (cf u * r1 +
             df u * r2))) * (cf u * l1f u + df u * l2f u) - (sg * (af u * l1f u
             + bf u * l2f u) + sg' * (cf u * m1f u + df u * m2f u) - e0) * (k *
             (c1 * l1f u + d1 * l2f u) + k' * (cf u * n1 + df u * n2))) / (cf u
             * l1f u + df u * l2f u) pow 2) * (--(((cf u * y11 + df u * y21) *
             l1f u + (cf u * y12 + df u * y22) * l2f u) / (cf u * l1f u + df u
             * l2f u)) + ((sg * ((af u * y11 + bf u * y21) * l1f u + (af u *
             y12 + bf u * y22) * l2f u) + sg' * ((cf u * y11 + df u * y21) *
             m1f u + (cf u * y12 + df u * y22) * m2f u)) * (cf u * l1f u + df u
             * l2f u) - (sg * (af u * l1f u + bf u * l2f u) + sg' * (cf u * m1f
             u + df u * m2f u) - e0) * ((cf u * y11 + df u * y21) * l1f u + (cf
             u * y12 + df u * y22) * l2f u)) / (cf u * l1f u + df u * l2f u)
             pow 2) + --((k * ((c1 * y11 + d1 * y21) * l1f u + (c1 * y12 + d1 *
             y22) * l2f u) + k' * ((cf u * y11 + df u * y21) * n1 + (cf u * y12
             + df u * y22) * n2)) / (cf u * l1f u + df u * l2f u)) + ((cf u *
             y11 + df u * y21) * l1f u + (cf u * y12 + df u * y22) * l2f u) *
             (k * (c1 * l1f u + d1 * l2f u) + k' * (cf u * n1 + df u * n2)) /
             (cf u * l1f u + df u * l2f u) pow 2 + ((k * (sg * ((a1 * y11 + b1
             * y21) * l1f u + (a1 * y12 + b1 * y22) * l2f u) + sg' * ((c1 * y11
             + d1 * y21) * m1f u + (c1 * y12 + d1 * y22) * m2f u)) + k' * (sg *
             ((af u * y11 + bf u * y21) * n1 + (af u * y12 + bf u * y22) * n2)
             + sg' * ((cf u * y11 + df u * y21) * r1 + (cf u * y12 + df u *
             y22) * r2))) * (cf u * l1f u + df u * l2f u) + (sg * ((af u * y11
             + bf u * y21) * l1f u + (af u * y12 + bf u * y22) * l2f u) + sg' *
             ((cf u * y11 + df u * y21) * m1f u + (cf u * y12 + df u * y22) *
             m2f u)) * (k * (c1 * l1f u + d1 * l2f u) + k' * (cf u * n1 + df u
             * n2)) - (k * (sg * (a1 * l1f u + b1 * l2f u) + sg' * (c1 * m1f u
             + d1 * m2f u)) + k' * (sg * (af u * n1 + bf u * n2) + sg' * (cf u
             * r1 + df u * r2))) * ((cf u * y11 + df u * y21) * l1f u + (cf u *
             y12 + df u * y22) * l2f u) - (sg * (af u * l1f u + bf u * l2f u) +
             sg' * (cf u * m1f u + df u * m2f u) - e0) * (k * ((c1 * y11 + d1 *
             y21) * l1f u + (c1 * y12 + d1 * y22) * l2f u) + k' * ((cf u * y11
             + df u * y21) * n1 + (cf u * y12 + df u * y22) * n2))) / (cf u *
             l1f u + df u * l2f u) pow 2 - Cx(&2) * ((sg * ((af u * y11 + bf u
             * y21) * l1f u + (af u * y12 + bf u * y22) * l2f u) + sg' * ((cf u
             * y11 + df u * y21) * m1f u + (cf u * y12 + df u * y22) * m2f u))
             * (cf u * l1f u + df u * l2f u) - (sg * (af u * l1f u + bf u * l2f
             u) + sg' * (cf u * m1f u + df u * m2f u) - e0) * ((cf u * y11 + df
             u * y21) * l1f u + (cf u * y12 + df u * y22) * l2f u)) * (k * (c1
             * l1f u + d1 * l2f u) + k' * (cf u * n1 + df u * n2)) / (cf u *
             l1f u + df u * l2f u) pow 3)) (at u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. (cf:real^1->complex) t * (l1f:real^1->complex) t +
     (df:real^1->complex) t * (l2f:real^1->complex) t`;
    `\t:real^1. (sg:complex) * ((af:real^1->complex) t * (l1f:real^1->complex)
     t + (bf:real^1->complex) t * (l2f:real^1->complex) t) + (sg':complex) *
     ((cf:real^1->complex) t * (m1f:real^1->complex) t + (df:real^1->complex) t
     * (m2f:real^1->complex) t) - (e0:complex)`;
    `\t:real^1. ((cf:real^1->complex) t * (y11:complex) + (df:real^1->complex)
     t * (y21:complex)) * (l1f:real^1->complex) t + (cf t * (y12:complex) + df
     t * (y22:complex)) * (l2f:real^1->complex) t`;
    `\t:real^1. (sg:complex) * (((af:real^1->complex) t * (y11:complex) +
     (bf:real^1->complex) t * (y21:complex)) * (l1f:real^1->complex) t + (af t
     * (y12:complex) + bf t * (y22:complex)) * (l2f:real^1->complex) t) +
     (sg':complex) * (((cf:real^1->complex) t * y11 + (df:real^1->complex) t *
     y21) * (m1f:real^1->complex) t + (cf t * y12 + df t * y22) *
     (m2f:real^1->complex) t)`;
    `(k:complex) * ((c1:complex) * (l1f:real^1->complex) (u:real^1) +
     (d1:complex) * (l2f:real^1->complex) u) + (k':complex) *
     ((cf:real^1->complex) u * (n1:complex) + (df:real^1->complex) u *
     (n2:complex))`;
    `(k:complex) * ((sg:complex) * ((a1:complex) * (l1f:real^1->complex)
     (u:real^1) + (b1:complex) * (l2f:real^1->complex) u) + (sg':complex) *
     ((c1:complex) * (m1f:real^1->complex) u + (d1:complex) *
     (m2f:real^1->complex) u)) + (k':complex) * (sg * ((af:real^1->complex) u *
     (n1:complex) + (bf:real^1->complex) u * (n2:complex)) + sg' *
     ((cf:real^1->complex) u * (r1:complex) + (df:real^1->complex) u *
     (r2:complex)))`;
    `(k:complex) * (((c1:complex) * (y11:complex) + (d1:complex) *
     (y21:complex)) * (l1f:real^1->complex) (u:real^1) + (c1 * (y12:complex) +
     d1 * (y22:complex)) * (l2f:real^1->complex) u) + (k':complex) *
     (((cf:real^1->complex) u * y11 + (df:real^1->complex) u * y21) *
     (n1:complex) + (cf u * y12 + df u * y22) * (n2:complex))`;
    `(k:complex) * ((sg:complex) * (((a1:complex) * (y11:complex) +
     (b1:complex) * (y21:complex)) * (l1f:real^1->complex) (u:real^1) + (a1 *
     (y12:complex) + b1 * (y22:complex)) * (l2f:real^1->complex) u) +
     (sg':complex) * (((c1:complex) * y11 + (d1:complex) * y21) *
     (m1f:real^1->complex) u + (c1 * y12 + d1 * y22) * (m2f:real^1->complex)
     u)) + (k':complex) * (sg * (((af:real^1->complex) u * y11 +
     (bf:real^1->complex) u * y21) * (n1:complex) + (af u * y12 + bf u * y22) *
     (n2:complex)) + sg' * (((cf:real^1->complex) u * y11 +
     (df:real^1->complex) u * y21) * (r1:complex) + (cf u * y12 + df u * y22) *
     (r2:complex)))`;
    `kc:complex`; `u:real^1`] WCAS_GAUSS_VD_2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN WCAS_VDIFF_TAC [] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The combination (X - ii Y) / 2 of the two real derivatives: the data      *)
(* of the entries are (h, ii h), those of the conjugate linear forms         *)
(* (a, -ii a), and the derivative is linear in the data.                     *)
(* ------------------------------------------------------------------------- *)

let WCAS_HOL_COMBINE_1 = prove
 (`!(ev:complex) dv wv hd ad hw aw.
        Cx(&1 / &2) * (ev * (--((Cx(&1) * hd + Cx(&1) * ad) / dv) + ((Cx(&1) *
        hw + Cx(&1) * aw) * dv - wv * (Cx(&1) * hd + Cx(&1) * ad)) / dv pow 2)
        - ii * ev * (--((ii * hd + --ii * ad) / dv) + ((ii * hw + --ii * aw) *
        dv - wv * (ii * hd + --ii * ad)) / dv pow 2)) =
        ev * (--(hd / dv) + (hw * dv - wv * hd) / dv pow 2)`,
  CONV_TAC COMPLEX_FIELD);;

let WCAS_HOL_COMBINE_2 = prove
 (`!(ev:complex) dv wv pv qv hd ad hw aw hp ap hq aq.
        Cx(&1 / &2) * (ev * ((--((Cx(&1) * hd + Cx(&1) * ad) / dv) + ((Cx(&1) *
        hw + Cx(&1) * aw) * dv - wv * (Cx(&1) * hd + Cx(&1) * ad)) / dv pow 2)
        * (--(pv / dv) + (qv * dv - wv * pv) / dv pow 2) + --((Cx(&1) * hp +
        Cx(&1) * ap) / dv) + pv * (Cx(&1) * hd + Cx(&1) * ad) / dv pow 2 +
        ((Cx(&1) * hq + Cx(&1) * aq) * dv + qv * (Cx(&1) * hd + Cx(&1) * ad) -
        (Cx(&1) * hw + Cx(&1) * aw) * pv - wv * (Cx(&1) * hp + Cx(&1) * ap)) /
        dv pow 2 - Cx(&2) * (qv * dv - wv * pv) * (Cx(&1) * hd + Cx(&1) * ad) /
        dv pow 3) - ii * ev * ((--((ii * hd + --ii * ad) / dv) + ((ii * hw +
        --ii * aw) * dv - wv * (ii * hd + --ii * ad)) / dv pow 2) * (--(pv /
        dv) + (qv * dv - wv * pv) / dv pow 2) + --((ii * hp + --ii * ap) / dv)
        + pv * (ii * hd + --ii * ad) / dv pow 2 + ((ii * hq + --ii * aq) * dv +
        qv * (ii * hd + --ii * ad) - (ii * hw + --ii * aw) * pv - wv * (ii * hp
        + --ii * ap)) / dv pow 2 - Cx(&2) * (qv * dv - wv * pv) * (ii * hd +
        --ii * ad) / dv pow 3)) =
        ev * ((--(hd / dv) + (hw * dv - wv * hd) / dv pow 2) * (--(pv / dv) +
        (qv * dv - wv * pv) / dv pow 2) + --(hp / dv) + pv * hd / dv pow 2 +
        (hq * dv + qv * hd - hw * pv - wv * hp) / dv pow 2 - Cx(&2) * (qv * dv
        - wv * pv) * hd / dv pow 3)`,
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The matrix level. The forms lf1, lf2, mf1, mf2 and the function ef are    *)
(* variables with their defining equations as hypotheses. For a              *)
(* holomorphic family fl of matrices with fl 0 = 1 and derivative Z at 0     *)
(* the function is differentiable along t |-> x fl(t) and t |-> x fl(i t),   *)
(* and half of (the first derivative minus ii times the second) is the       *)
(* function times -(P / D) + (Q D - W P) / D^2, P and Q the values of D      *)
(* and W + e0 at the rows of x Z in place of those of x.                     *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses of the two lemmas on curves for a matrix flow.            *)

let WCAS_ENTRY_TAC ld =
  REPEAT CONJ_TAC THEN
  REWRITE_TAC[ld; WCAS_MATRIX_MUL_COMPONENT; RING_MAT2_COMPONENT] THEN
  WCAS_VDIFF_TAC [] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX; CNJ_NEG] THEN
  CONV_TAC COMPLEX_RING;;

let WCAS_GAUSS_DEL = prove
 (`!(b0:complex) rr sg sg' e0 kc
    (lf1:complex^2^2->complex) (lf2:complex^2^2->complex)
    (mf1:complex^2^2->complex) (mf2:complex^2^2->complex)
    (ef:complex^2^2->complex).
        ((!x. lf1 x = b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * rr) /\ (!x.
         lf2 x = cnj(x$2$1 * b0 + x$2$2)) /\ (!x. mf1 x = b0 * cnj(x$1$1 * b0 +
         x$1$2) + cnj(x$1$1) * rr) /\ (!x. mf2 x = cnj(x$1$1 * b0 + x$1$2)))
        ==> (!x. ef x = kc / (x$2$1 * lf1 x + x$2$2 * lf2 x) * cexp((sg *
             (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 *
             mf2 x) - e0) / (x$2$1 * lf1 x + x$2$2 * lf2 x)))
        ==> !(fl:complex->complex^2^2) z11 z12 z21 z22 (x:complex^2^2).
              ((\z. (fl z)$1$1) has_complex_derivative z11) (at (Cx(&0))) /\
              ((\z. (fl z)$1$2) has_complex_derivative z12) (at (Cx(&0))) /\
              ((\z. (fl z)$2$1) has_complex_derivative z21) (at (Cx(&0))) /\
              ((\z. (fl z)$2$2) has_complex_derivative z22) (at (Cx(&0))) /\
              fl(Cx(&0)) = ring_matrix_1 complex_ring /\ ~(x$2$1 * lf1 x +
              x$2$2 * lf2 x = Cx(&0))
              ==> (\t:real^1. ef(ring_matrix_mul complex_ring x (fl(Cx(drop
                  t))))) differentiable (at (lift(&0))) /\ (\t:real^1.
                  ef(ring_matrix_mul complex_ring x (fl(Cx(drop t) * ii))))
                  differentiable (at (lift(&0))) /\ Cx(&1 / &2) *
                  (vector_derivative (\t:real^1. ef(ring_matrix_mul
                  complex_ring x (fl(Cx(drop t))))) (at (lift(&0))) - ii *
                  vector_derivative (\t:real^1. ef(ring_matrix_mul complex_ring
                  x (fl(Cx(drop t) * ii)))) (at (lift(&0)))) = ef x *
                  (--(((x$2$1 * z11 + x$2$2 * z21) * lf1 x + (x$2$1 * z12 +
                  x$2$2 * z22) * lf2 x) / (x$2$1 * lf1 x + x$2$2 * lf2 x)) +
                  ((sg * ((x$1$1 * z11 + x$1$2 * z21) * lf1 x + (x$1$1 * z12 +
                  x$1$2 * z22) * lf2 x) + sg' * ((x$2$1 * z11 + x$2$2 * z21) *
                  mf1 x + (x$2$1 * z12 + x$2$2 * z22) * mf2 x)) * (x$2$1 * lf1
                  x + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) +
                  sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) * ((x$2$1 * z11 +
                  x$2$2 * z21) * lf1 x + (x$2$1 * z12 + x$2$2 * z22) * lf2 x))
                  / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ld -> DISCH_THEN(fun efd ->
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   REPEAT(FIRST_X_ASSUM(fun th ->
     STRIP_ASSUME_TAC(BETA_RULE(MATCH_MP WCAS_FLOW_ENTRY th)))) THEN
   MP_TAC(ISPECL
    [`kc:complex`;
     `sg:complex`;
     `sg':complex`;
     `e0:complex`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$1$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$1$2`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$2$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$2$2`;
     `\t:real^1. (lf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `\t:real^1. (lf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `\t:real^1. (mf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `\t:real^1. (mf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `Cx(&1)`;
     `Cx(&1)`;
     `(x:complex^2^2)$1$1 * (z11:complex) + x$1$2 * (z21:complex)`;
     `(x:complex^2^2)$1$1 * (z12:complex) + x$1$2 * (z22:complex)`;
     `(x:complex^2^2)$2$1 * (z11:complex) + x$2$2 * (z21:complex)`;
     `(x:complex^2^2)$2$1 * (z12:complex) + x$2$2 * (z22:complex)`;
     `(lf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(lf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `lift(&0)`]
    WCAS_GAUSS_CURVE_1) THEN
   ASM_REWRITE_TAC[LIFT_DROP; WCAS_MATRIX_MUL_RID] THEN
   ANTS_TAC THENL [WCAS_ENTRY_TAC ld; DISCH_THEN(LABEL_TAC "F")] THEN
   MP_TAC(ISPECL
    [`kc:complex`;
     `sg:complex`;
     `sg':complex`;
     `e0:complex`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$1$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$1$2`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$2$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$2$2`;
     `\t:real^1. (lf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `\t:real^1. (lf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `\t:real^1. (mf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `\t:real^1. (mf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `ii`;
     `--ii`;
     `(x:complex^2^2)$1$1 * (z11:complex) + x$1$2 * (z21:complex)`;
     `(x:complex^2^2)$1$1 * (z12:complex) + x$1$2 * (z22:complex)`;
     `(x:complex^2^2)$2$1 * (z11:complex) + x$2$2 * (z21:complex)`;
     `(x:complex^2^2)$2$1 * (z12:complex) + x$2$2 * (z22:complex)`;
     `(lf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(lf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `lift(&0)`]
    WCAS_GAUSS_CURVE_1) THEN
   ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_LZERO; WCAS_MATRIX_MUL_RID] THEN
   ANTS_TAC THENL [WCAS_ENTRY_TAC ld; DISCH_THEN(LABEL_TAC "G")] THEN
   REMOVE_THEN "F" (fun thf -> REMOVE_THEN "G" (fun thg ->
     REWRITE_TAC[efd;
       MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE thf;
       MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE thg;
       MATCH_MP VECTOR_DERIVATIVE_AT thf;
       MATCH_MP VECTOR_DERIVATIVE_AT thg])) THEN
   MATCH_ACCEPT_TAC WCAS_HOL_COMBINE_1)));;

let WCAS_GAUSS_DEL_DEL = prove
 (`!(b0:complex) rr sg sg' e0 kc
    (lf1:complex^2^2->complex) (lf2:complex^2^2->complex)
    (mf1:complex^2^2->complex) (mf2:complex^2^2->complex)
    (ef:complex^2^2->complex).
        ((!x. lf1 x = b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * rr) /\ (!x.
         lf2 x = cnj(x$2$1 * b0 + x$2$2)) /\ (!x. mf1 x = b0 * cnj(x$1$1 * b0 +
         x$1$2) + cnj(x$1$1) * rr) /\ (!x. mf2 x = cnj(x$1$1 * b0 + x$1$2)))
        ==> (!x. ef x = kc / (x$2$1 * lf1 x + x$2$2 * lf2 x) * cexp((sg *
             (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 *
             mf2 x) - e0) / (x$2$1 * lf1 x + x$2$2 * lf2 x)))
        ==> !(hf:complex^2^2->complex) (fl:complex->complex^2^2)
             z11 z12 z21 z22 y11 y12 y21 y22 (x:complex^2^2).
              (!x. hf x = ef x * (--(((x$2$1 * y11 + x$2$2 * y21) * lf1 x +
               (x$2$1 * y12 + x$2$2 * y22) * lf2 x) / (x$2$1 * lf1 x + x$2$2 *
               lf2 x)) + ((sg * ((x$1$1 * y11 + x$1$2 * y21) * lf1 x + (x$1$1 *
               y12 + x$1$2 * y22) * lf2 x) + sg' * ((x$2$1 * y11 + x$2$2 * y21)
               * mf1 x + (x$2$1 * y12 + x$2$2 * y22) * mf2 x)) * (x$2$1 * lf1 x
               + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' *
               (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) * ((x$2$1 * y11 + x$2$2 *
               y21) * lf1 x + (x$2$1 * y12 + x$2$2 * y22) * lf2 x)) / (x$2$1 *
               lf1 x + x$2$2 * lf2 x) pow 2)) /\
              ((\z. (fl z)$1$1) has_complex_derivative z11) (at (Cx(&0))) /\
              ((\z. (fl z)$1$2) has_complex_derivative z12) (at (Cx(&0))) /\
              ((\z. (fl z)$2$1) has_complex_derivative z21) (at (Cx(&0))) /\
              ((\z. (fl z)$2$2) has_complex_derivative z22) (at (Cx(&0))) /\
              fl(Cx(&0)) = ring_matrix_1 complex_ring /\ ~(x$2$1 * lf1 x +
              x$2$2 * lf2 x = Cx(&0))
              ==> (\t:real^1. hf(ring_matrix_mul complex_ring x (fl(Cx(drop
                  t))))) differentiable (at (lift(&0))) /\ (\t:real^1.
                  hf(ring_matrix_mul complex_ring x (fl(Cx(drop t) * ii))))
                  differentiable (at (lift(&0))) /\ Cx(&1 / &2) *
                  (vector_derivative (\t:real^1. hf(ring_matrix_mul
                  complex_ring x (fl(Cx(drop t))))) (at (lift(&0))) - ii *
                  vector_derivative (\t:real^1. hf(ring_matrix_mul complex_ring
                  x (fl(Cx(drop t) * ii)))) (at (lift(&0)))) = ef x *
                  ((--(((x$2$1 * z11 + x$2$2 * z21) * lf1 x + (x$2$1 * z12 +
                  x$2$2 * z22) * lf2 x) / (x$2$1 * lf1 x + x$2$2 * lf2 x)) +
                  ((sg * ((x$1$1 * z11 + x$1$2 * z21) * lf1 x + (x$1$1 * z12 +
                  x$1$2 * z22) * lf2 x) + sg' * ((x$2$1 * z11 + x$2$2 * z21) *
                  mf1 x + (x$2$1 * z12 + x$2$2 * z22) * mf2 x)) * (x$2$1 * lf1
                  x + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) +
                  sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) * ((x$2$1 * z11 +
                  x$2$2 * z21) * lf1 x + (x$2$1 * z12 + x$2$2 * z22) * lf2 x))
                  / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2) * (--(((x$2$1 * y11
                  + x$2$2 * y21) * lf1 x + (x$2$1 * y12 + x$2$2 * y22) * lf2 x)
                  / (x$2$1 * lf1 x + x$2$2 * lf2 x)) + ((sg * ((x$1$1 * y11 +
                  x$1$2 * y21) * lf1 x + (x$1$1 * y12 + x$1$2 * y22) * lf2 x) +
                  sg' * ((x$2$1 * y11 + x$2$2 * y21) * mf1 x + (x$2$1 * y12 +
                  x$2$2 * y22) * mf2 x)) * (x$2$1 * lf1 x + x$2$2 * lf2 x) -
                  (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x
                  + x$2$2 * mf2 x) - e0) * ((x$2$1 * y11 + x$2$2 * y21) * lf1 x
                  + (x$2$1 * y12 + x$2$2 * y22) * lf2 x)) / (x$2$1 * lf1 x +
                  x$2$2 * lf2 x) pow 2) + --((((x$2$1 * z11 + x$2$2 * z21) *
                  y11 + (x$2$1 * z12 + x$2$2 * z22) * y21) * lf1 x + ((x$2$1 *
                  z11 + x$2$2 * z21) * y12 + (x$2$1 * z12 + x$2$2 * z22) * y22)
                  * lf2 x) / (x$2$1 * lf1 x + x$2$2 * lf2 x)) + ((x$2$1 * y11 +
                  x$2$2 * y21) * lf1 x + (x$2$1 * y12 + x$2$2 * y22) * lf2 x) *
                  ((x$2$1 * z11 + x$2$2 * z21) * lf1 x + (x$2$1 * z12 + x$2$2 *
                  z22) * lf2 x) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2 + ((sg
                  * (((x$1$1 * z11 + x$1$2 * z21) * y11 + (x$1$1 * z12 + x$1$2
                  * z22) * y21) * lf1 x + ((x$1$1 * z11 + x$1$2 * z21) * y12 +
                  (x$1$1 * z12 + x$1$2 * z22) * y22) * lf2 x) + sg' * (((x$2$1
                  * z11 + x$2$2 * z21) * y11 + (x$2$1 * z12 + x$2$2 * z22) *
                  y21) * mf1 x + ((x$2$1 * z11 + x$2$2 * z21) * y12 + (x$2$1 *
                  z12 + x$2$2 * z22) * y22) * mf2 x)) * (x$2$1 * lf1 x + x$2$2
                  * lf2 x) + (sg * ((x$1$1 * y11 + x$1$2 * y21) * lf1 x +
                  (x$1$1 * y12 + x$1$2 * y22) * lf2 x) + sg' * ((x$2$1 * y11 +
                  x$2$2 * y21) * mf1 x + (x$2$1 * y12 + x$2$2 * y22) * mf2 x))
                  * ((x$2$1 * z11 + x$2$2 * z21) * lf1 x + (x$2$1 * z12 + x$2$2
                  * z22) * lf2 x) - (sg * ((x$1$1 * z11 + x$1$2 * z21) * lf1 x
                  + (x$1$1 * z12 + x$1$2 * z22) * lf2 x) + sg' * ((x$2$1 * z11
                  + x$2$2 * z21) * mf1 x + (x$2$1 * z12 + x$2$2 * z22) * mf2
                  x)) * ((x$2$1 * y11 + x$2$2 * y21) * lf1 x + (x$2$1 * y12 +
                  x$2$2 * y22) * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x)
                  + sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) * (((x$2$1 *
                  z11 + x$2$2 * z21) * y11 + (x$2$1 * z12 + x$2$2 * z22) * y21)
                  * lf1 x + ((x$2$1 * z11 + x$2$2 * z21) * y12 + (x$2$1 * z12 +
                  x$2$2 * z22) * y22) * lf2 x)) / (x$2$1 * lf1 x + x$2$2 * lf2
                  x) pow 2 - Cx(&2) * ((sg * ((x$1$1 * y11 + x$1$2 * y21) * lf1
                  x + (x$1$1 * y12 + x$1$2 * y22) * lf2 x) + sg' * ((x$2$1 *
                  y11 + x$2$2 * y21) * mf1 x + (x$2$1 * y12 + x$2$2 * y22) *
                  mf2 x)) * (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg * (x$1$1 *
                  lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 * mf2
                  x) - e0) * ((x$2$1 * y11 + x$2$2 * y21) * lf1 x + (x$2$1 *
                  y12 + x$2$2 * y22) * lf2 x)) * ((x$2$1 * z11 + x$2$2 * z21) *
                  lf1 x + (x$2$1 * z12 + x$2$2 * z22) * lf2 x) / (x$2$1 * lf1 x
                  + x$2$2 * lf2 x) pow 3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ld -> DISCH_THEN(fun efd ->
   REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
   let hfd = CONJUNCT1 th in
   STRIP_ASSUME_TAC(CONJUNCT2 th) THEN
   REPEAT(FIRST_X_ASSUM(fun th ->
     STRIP_ASSUME_TAC(BETA_RULE(MATCH_MP WCAS_FLOW_ENTRY th)))) THEN
   MP_TAC(ISPECL
    [`kc:complex`;
     `sg:complex`;
     `sg':complex`;
     `e0:complex`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$1$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$1$2`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$2$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t))):complex^2^2)$2$2`;
     `\t:real^1. (lf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `\t:real^1. (lf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `\t:real^1. (mf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `\t:real^1. (mf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t))))`;
     `Cx(&1)`;
     `Cx(&1)`;
     `(x:complex^2^2)$1$1 * (z11:complex) + x$1$2 * (z21:complex)`;
     `(x:complex^2^2)$1$1 * (z12:complex) + x$1$2 * (z22:complex)`;
     `(x:complex^2^2)$2$1 * (z11:complex) + x$2$2 * (z21:complex)`;
     `(x:complex^2^2)$2$1 * (z12:complex) + x$2$2 * (z22:complex)`;
     `(lf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(lf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `y11:complex`;
     `y12:complex`;
     `y21:complex`;
     `y22:complex`;
     `lift(&0)`]
    WCAS_GAUSS_CURVE_2) THEN
   ASM_REWRITE_TAC[LIFT_DROP; WCAS_MATRIX_MUL_RID] THEN
   ANTS_TAC THENL [WCAS_ENTRY_TAC ld; DISCH_THEN(LABEL_TAC "F")] THEN
   MP_TAC(ISPECL
    [`kc:complex`;
     `sg:complex`;
     `sg':complex`;
     `e0:complex`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$1$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$1$2`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$2$1`;
     `\t:real^1. (ring_matrix_mul complex_ring (x:complex^2^2)
     ((fl:complex->complex^2^2)(Cx(drop t) * ii)):complex^2^2)$2$2`;
     `\t:real^1. (lf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `\t:real^1. (lf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `\t:real^1. (mf1:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `\t:real^1. (mf2:complex^2^2->complex)(ring_matrix_mul complex_ring
     (x:complex^2^2) ((fl:complex->complex^2^2)(Cx(drop t) * ii)))`;
     `ii`;
     `--ii`;
     `(x:complex^2^2)$1$1 * (z11:complex) + x$1$2 * (z21:complex)`;
     `(x:complex^2^2)$1$1 * (z12:complex) + x$1$2 * (z22:complex)`;
     `(x:complex^2^2)$2$1 * (z11:complex) + x$2$2 * (z21:complex)`;
     `(x:complex^2^2)$2$1 * (z12:complex) + x$2$2 * (z22:complex)`;
     `(lf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(lf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf1:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `(mf2:complex^2^2->complex)(ring_matrix_mul complex_ring (x:complex^2^2)
     (ring_mat2 (z11:complex) (z12:complex) (z21:complex) (z22:complex)))`;
     `y11:complex`;
     `y12:complex`;
     `y21:complex`;
     `y22:complex`;
     `lift(&0)`]
    WCAS_GAUSS_CURVE_2) THEN
   ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_LZERO; WCAS_MATRIX_MUL_RID] THEN
   ANTS_TAC THENL [WCAS_ENTRY_TAC ld; DISCH_THEN(LABEL_TAC "G")] THEN
   REMOVE_THEN "F" (fun thf -> REMOVE_THEN "G" (fun thg ->
     REWRITE_TAC[hfd; efd;
       MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE thf;
       MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE thg;
       MATCH_MP VECTOR_DERIVATIVE_AT thf;
       MATCH_MP VECTOR_DERIVATIVE_AT thg])) THEN
   MATCH_ACCEPT_TAC WCAS_HOL_COMBINE_2))));;

(* ------------------------------------------------------------------------- *)
(* The flows of the tree: h(z) = diag(cexp z, cexp(-z)), e(z) = [1 z; 0 1],  *)
(* f(z) = [1 0; z 1]. del_h and del_f of the function, del_h of del_h and    *)
(* del_e of del_f, with P, Q in simplified form: c l1 - d l2, d l1, c l2,    *)
(* c l1 for h, f, e, (e,f), and P = D, Q = W + e0 for (h,h).                 *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses on the flow, for the three families of the tree.          *)

let WCAS_FLOW_HYPS_TAC =
  ASM_REWRITE_TAC[CEXP_0; COMPLEX_NEG_0; RING_MATRIX_1_MAT2;
                  COMPLEX_RING_CLAUSES] THEN
  REPEAT CONJ_TAC THEN COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[CEXP_0; COMPLEX_NEG_0] THEN CONV_TAC COMPLEX_RING;;

let WCAS_GAUSS_DEL_H = prove
 (`!(b0:complex) rr sg sg' e0 kc
    (lf1:complex^2^2->complex) (lf2:complex^2^2->complex)
    (mf1:complex^2^2->complex) (mf2:complex^2^2->complex)
    (ef:complex^2^2->complex).
        ((!x. lf1 x = b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * rr) /\ (!x.
         lf2 x = cnj(x$2$1 * b0 + x$2$2)) /\ (!x. mf1 x = b0 * cnj(x$1$1 * b0 +
         x$1$2) + cnj(x$1$1) * rr) /\ (!x. mf2 x = cnj(x$1$1 * b0 + x$1$2)))
        ==> (!x. ef x = kc / (x$2$1 * lf1 x + x$2$2 * lf2 x) * cexp((sg *
             (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 *
             mf2 x) - e0) / (x$2$1 * lf1 x + x$2$2 * lf2 x)))
        ==> !x:complex^2^2.
              ~(x$2$1 * lf1 x + x$2$2 * lf2 x = Cx(&0))
              ==> (\t:real^1. ef(ring_matrix_mul complex_ring x (ring_mat2
                  (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
                  differentiable (at (lift(&0))) /\ (\t:real^1.
                  ef(ring_matrix_mul complex_ring x (ring_mat2 (cexp(Cx(drop t)
                  * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
                  differentiable (at (lift(&0))) /\ Cx(&1 / &2) *
                  (vector_derivative (\t:real^1. ef(ring_matrix_mul
                  complex_ring x (ring_mat2 (cexp(Cx(drop t))) (Cx(&0))
                  (Cx(&0)) (cexp(--Cx(drop t)))))) (at (lift(&0))) - ii *
                  vector_derivative (\t:real^1. ef(ring_matrix_mul complex_ring
                  x (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                  (cexp(--(Cx(drop t) * ii)))))) (at (lift(&0)))) = ef x *
                  (--((x$2$1 * lf1 x - x$2$2 * lf2 x) / (x$2$1 * lf1 x + x$2$2
                  * lf2 x)) + ((sg * (x$1$1 * lf1 x - x$1$2 * lf2 x) + sg' *
                  (x$2$1 * mf1 x - x$2$2 * mf2 x)) * (x$2$1 * lf1 x + x$2$2 *
                  lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1
                  * mf1 x + x$2$2 * mf2 x) - e0) * (x$2$1 * lf1 x - x$2$2 * lf2
                  x)) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ld -> DISCH_THEN(fun efd ->
   GEN_TAC THEN DISCH_TAC THEN
   MP_TAC(ISPECL
    [`\z:complex. ring_mat2 (cexp z) (Cx(&0)) (Cx(&0)) (cexp(--z))`;
     `Cx(&1)`; `Cx(&0)`; `Cx(&0)`; `--Cx(&1)`;
     `x:complex^2^2`]
    (MATCH_MP (MATCH_MP WCAS_GAUSS_DEL ld) efd)) THEN
   REWRITE_TAC[RING_MAT2_COMPONENT] THEN
   ANTS_TAC THENL [WCAS_FLOW_HYPS_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   CONV_TAC COMPLEX_FIELD)));;

let WCAS_GAUSS_DEL_F = prove
 (`!(b0:complex) rr sg sg' e0 kc
    (lf1:complex^2^2->complex) (lf2:complex^2^2->complex)
    (mf1:complex^2^2->complex) (mf2:complex^2^2->complex)
    (ef:complex^2^2->complex).
        ((!x. lf1 x = b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * rr) /\ (!x.
         lf2 x = cnj(x$2$1 * b0 + x$2$2)) /\ (!x. mf1 x = b0 * cnj(x$1$1 * b0 +
         x$1$2) + cnj(x$1$1) * rr) /\ (!x. mf2 x = cnj(x$1$1 * b0 + x$1$2)))
        ==> (!x. ef x = kc / (x$2$1 * lf1 x + x$2$2 * lf2 x) * cexp((sg *
             (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 *
             mf2 x) - e0) / (x$2$1 * lf1 x + x$2$2 * lf2 x)))
        ==> !x:complex^2^2.
              ~(x$2$1 * lf1 x + x$2$2 * lf2 x = Cx(&0))
              ==> (\t:real^1. ef(ring_matrix_mul complex_ring x (ring_mat2
                  (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at
                  (lift(&0))) /\ (\t:real^1. ef(ring_matrix_mul complex_ring x
                  (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
                  differentiable (at (lift(&0))) /\ Cx(&1 / &2) *
                  (vector_derivative (\t:real^1. ef(ring_matrix_mul
                  complex_ring x (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t))
                  (Cx(&1))))) (at (lift(&0))) - ii * vector_derivative
                  (\t:real^1. ef(ring_matrix_mul complex_ring x (ring_mat2
                  (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at
                  (lift(&0)))) = ef x * (--((x$2$2 * lf1 x) / (x$2$1 * lf1 x +
                  x$2$2 * lf2 x)) + ((sg * x$1$2 * lf1 x + sg' * x$2$2 * mf1 x)
                  * (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x +
                  x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0)
                  * x$2$2 * lf1 x) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ld -> DISCH_THEN(fun efd ->
   GEN_TAC THEN DISCH_TAC THEN
   MP_TAC(ISPECL
    [`\z:complex. ring_mat2 (Cx(&1)) (Cx(&0)) z (Cx(&1))`;
     `Cx(&0)`; `Cx(&0)`; `Cx(&1)`; `Cx(&0)`;
     `x:complex^2^2`]
    (MATCH_MP (MATCH_MP WCAS_GAUSS_DEL ld) efd)) THEN
   REWRITE_TAC[RING_MAT2_COMPONENT] THEN
   ANTS_TAC THENL [WCAS_FLOW_HYPS_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   CONV_TAC COMPLEX_FIELD)));;

let WCAS_GAUSS_DEL_DEL_HH = prove
 (`!(b0:complex) rr sg sg' e0 kc
    (lf1:complex^2^2->complex) (lf2:complex^2^2->complex)
    (mf1:complex^2^2->complex) (mf2:complex^2^2->complex)
    (ef:complex^2^2->complex).
        ((!x. lf1 x = b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * rr) /\ (!x.
         lf2 x = cnj(x$2$1 * b0 + x$2$2)) /\ (!x. mf1 x = b0 * cnj(x$1$1 * b0 +
         x$1$2) + cnj(x$1$1) * rr) /\ (!x. mf2 x = cnj(x$1$1 * b0 + x$1$2)))
        ==> (!x. ef x = kc / (x$2$1 * lf1 x + x$2$2 * lf2 x) * cexp((sg *
             (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 *
             mf2 x) - e0) / (x$2$1 * lf1 x + x$2$2 * lf2 x)))
        ==> !hf:complex^2^2->complex.
              (!x. hf x = ef x * (--((x$2$1 * lf1 x - x$2$2 * lf2 x) / (x$2$1 *
               lf1 x + x$2$2 * lf2 x)) + ((sg * (x$1$1 * lf1 x - x$1$2 * lf2 x)
               + sg' * (x$2$1 * mf1 x - x$2$2 * mf2 x)) * (x$2$1 * lf1 x +
               x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' *
               (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) * (x$2$1 * lf1 x - x$2$2 *
               lf2 x)) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2))
              ==> !x:complex^2^2.
                    ~(x$2$1 * lf1 x + x$2$2 * lf2 x = Cx(&0))
                    ==> (\t:real^1. hf(ring_matrix_mul complex_ring x
                        (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                        (cexp(--Cx(drop t)))))) differentiable (at (lift(&0)))
                        /\ (\t:real^1. hf(ring_matrix_mul complex_ring x
                        (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                        (cexp(--(Cx(drop t) * ii)))))) differentiable (at
                        (lift(&0))) /\ Cx(&1 / &2) * (vector_derivative
                        (\t:real^1. hf(ring_matrix_mul complex_ring x
                        (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                        (cexp(--Cx(drop t)))))) (at (lift(&0))) - ii *
                        vector_derivative (\t:real^1. hf(ring_matrix_mul
                        complex_ring x (ring_mat2 (cexp(Cx(drop t) * ii))
                        (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii)))))) (at
                        (lift(&0)))) = ef x * ((--((x$2$1 * lf1 x - x$2$2 * lf2
                        x) / (x$2$1 * lf1 x + x$2$2 * lf2 x)) + ((sg * (x$1$1 *
                        lf1 x - x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x - x$2$2 *
                        mf2 x)) * (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg *
                        (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x
                        + x$2$2 * mf2 x) - e0) * (x$2$1 * lf1 x - x$2$2 * lf2
                        x)) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2) *
                        (--((x$2$1 * lf1 x - x$2$2 * lf2 x) / (x$2$1 * lf1 x +
                        x$2$2 * lf2 x)) + ((sg * (x$1$1 * lf1 x - x$1$2 * lf2
                        x) + sg' * (x$2$1 * mf1 x - x$2$2 * mf2 x)) * (x$2$1 *
                        lf1 x + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 *
                        lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) *
                        (x$2$1 * lf1 x - x$2$2 * lf2 x)) / (x$2$1 * lf1 x +
                        x$2$2 * lf2 x) pow 2) + --((x$2$1 * lf1 x + x$2$2 * lf2
                        x) / (x$2$1 * lf1 x + x$2$2 * lf2 x)) + (x$2$1 * lf1 x
                        - x$2$2 * lf2 x) * (x$2$1 * lf1 x - x$2$2 * lf2 x) /
                        (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2 + (((sg * (x$1$1
                        * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2
                        * mf2 x) - e0) + e0) * (x$2$1 * lf1 x + x$2$2 * lf2 x)
                        + (sg * (x$1$1 * lf1 x - x$1$2 * lf2 x) + sg' * (x$2$1
                        * mf1 x - x$2$2 * mf2 x)) * (x$2$1 * lf1 x - x$2$2 *
                        lf2 x) - (sg * (x$1$1 * lf1 x - x$1$2 * lf2 x) + sg' *
                        (x$2$1 * mf1 x - x$2$2 * mf2 x)) * (x$2$1 * lf1 x -
                        x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x)
                        + sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) * (x$2$1
                        * lf1 x + x$2$2 * lf2 x)) / (x$2$1 * lf1 x + x$2$2 *
                        lf2 x) pow 2 - Cx(&2) * ((sg * (x$1$1 * lf1 x - x$1$2 *
                        lf2 x) + sg' * (x$2$1 * mf1 x - x$2$2 * mf2 x)) *
                        (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x
                        + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 * mf2
                        x) - e0) * (x$2$1 * lf1 x - x$2$2 * lf2 x)) * (x$2$1 *
                        lf1 x - x$2$2 * lf2 x) / (x$2$1 * lf1 x + x$2$2 * lf2
                        x) pow 3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ld -> DISCH_THEN(fun efd ->
   GEN_TAC THEN DISCH_THEN(fun hfd -> GEN_TAC THEN DISCH_TAC THEN
   MP_TAC(ISPECL
    [`hf:complex^2^2->complex`;
     `\z:complex. ring_mat2 (cexp z) (Cx(&0)) (Cx(&0)) (cexp(--z))`;
     `Cx(&1)`; `Cx(&0)`; `Cx(&0)`; `--Cx(&1)`;
     `Cx(&1)`; `Cx(&0)`; `Cx(&0)`; `--Cx(&1)`;
     `x:complex^2^2`]
    (MATCH_MP (MATCH_MP WCAS_GAUSS_DEL_DEL ld) efd)) THEN
   REWRITE_TAC[RING_MAT2_COMPONENT] THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [GEN_TAC THEN REWRITE_TAC[hfd] THEN CONV_TAC COMPLEX_FIELD;
       WCAS_FLOW_HYPS_TAC];
     ALL_TAC] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   CONV_TAC COMPLEX_FIELD))));;

let WCAS_GAUSS_DEL_DEL_EF = prove
 (`!(b0:complex) rr sg sg' e0 kc
    (lf1:complex^2^2->complex) (lf2:complex^2^2->complex)
    (mf1:complex^2^2->complex) (mf2:complex^2^2->complex)
    (ef:complex^2^2->complex).
        ((!x. lf1 x = b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * rr) /\ (!x.
         lf2 x = cnj(x$2$1 * b0 + x$2$2)) /\ (!x. mf1 x = b0 * cnj(x$1$1 * b0 +
         x$1$2) + cnj(x$1$1) * rr) /\ (!x. mf2 x = cnj(x$1$1 * b0 + x$1$2)))
        ==> (!x. ef x = kc / (x$2$1 * lf1 x + x$2$2 * lf2 x) * cexp((sg *
             (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 *
             mf2 x) - e0) / (x$2$1 * lf1 x + x$2$2 * lf2 x)))
        ==> !hf:complex^2^2->complex.
              (!x. hf x = ef x * (--((x$2$2 * lf1 x) / (x$2$1 * lf1 x + x$2$2 *
               lf2 x)) + ((sg * x$1$2 * lf1 x + sg' * x$2$2 * mf1 x) * (x$2$1 *
               lf1 x + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) +
               sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) - e0) * x$2$2 * lf1 x) /
               (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2))
              ==> !x:complex^2^2.
                    ~(x$2$1 * lf1 x + x$2$2 * lf2 x = Cx(&0))
                    ==> (\t:real^1. hf(ring_matrix_mul complex_ring x
                        (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
                        differentiable (at (lift(&0))) /\ (\t:real^1.
                        hf(ring_matrix_mul complex_ring x (ring_mat2 (Cx(&1))
                        (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) differentiable
                        (at (lift(&0))) /\ Cx(&1 / &2) * (vector_derivative
                        (\t:real^1. hf(ring_matrix_mul complex_ring x
                        (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
                        (at (lift(&0))) - ii * vector_derivative (\t:real^1.
                        hf(ring_matrix_mul complex_ring x (ring_mat2 (Cx(&1))
                        (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))))
                        = ef x * ((--((x$2$1 * lf2 x) / (x$2$1 * lf1 x + x$2$2
                        * lf2 x)) + ((sg * x$1$1 * lf2 x + sg' * x$2$1 * mf2 x)
                        * (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg * (x$1$1 * lf1
                        x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 * mf2
                        x) - e0) * x$2$1 * lf2 x) / (x$2$1 * lf1 x + x$2$2 *
                        lf2 x) pow 2) * (--((x$2$2 * lf1 x) / (x$2$1 * lf1 x +
                        x$2$2 * lf2 x)) + ((sg * x$1$2 * lf1 x + sg' * x$2$2 *
                        mf1 x) * (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg * (x$1$1
                        * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2
                        * mf2 x) - e0) * x$2$2 * lf1 x) / (x$2$1 * lf1 x +
                        x$2$2 * lf2 x) pow 2) + --((x$2$1 * lf1 x) / (x$2$1 *
                        lf1 x + x$2$2 * lf2 x)) + (x$2$2 * lf1 x) * (x$2$1 *
                        lf2 x) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2 + ((sg *
                        x$1$1 * lf1 x + sg' * x$2$1 * mf1 x) * (x$2$1 * lf1 x +
                        x$2$2 * lf2 x) + (sg * x$1$2 * lf1 x + sg' * x$2$2 *
                        mf1 x) * x$2$1 * lf2 x - (sg * x$1$1 * lf2 x + sg' *
                        x$2$1 * mf2 x) * x$2$2 * lf1 x - (sg * (x$1$1 * lf1 x +
                        x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x)
                        - e0) * x$2$1 * lf1 x) / (x$2$1 * lf1 x + x$2$2 * lf2
                        x) pow 2 - Cx(&2) * ((sg * x$1$2 * lf1 x + sg' * x$2$2
                        * mf1 x) * (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg *
                        (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x
                        + x$2$2 * mf2 x) - e0) * x$2$2 * lf1 x) * (x$2$1 * lf2
                        x) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ld -> DISCH_THEN(fun efd ->
   GEN_TAC THEN DISCH_THEN(fun hfd -> GEN_TAC THEN DISCH_TAC THEN
   MP_TAC(ISPECL
    [`hf:complex^2^2->complex`;
     `\z:complex. ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))`;
     `Cx(&0)`; `Cx(&1)`; `Cx(&0)`; `Cx(&0)`;
     `Cx(&0)`; `Cx(&0)`; `Cx(&1)`; `Cx(&0)`;
     `x:complex^2^2`]
    (MATCH_MP (MATCH_MP WCAS_GAUSS_DEL_DEL ld) efd)) THEN
   REWRITE_TAC[RING_MAT2_COMPONENT] THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [GEN_TAC THEN REWRITE_TAC[hfd] THEN CONV_TAC COMPLEX_FIELD;
       WCAS_FLOW_HYPS_TAC];
     ALL_TAC] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   CONV_TAC COMPLEX_FIELD))));;

(* ------------------------------------------------------------------------- *)
(* The denominator D = c l1 + d l2 for rr = Cx r is the real number          *)
(* |c b0 + d|^2 + |c|^2 r, nonzero for r > 0 and a nonzero row (c,d).        *)
(* Then the operator on the explicit family: with the four flow lemmas       *)
(* and WCAS_LOCAL_CASIMIR_HOL_CALC what remains is one identity of           *)
(* rational functions in the entries, the forms, sg, sg' and e0.             *)
(* ------------------------------------------------------------------------- *)

let WCAS_DENOM_CX = prove
 (`!(b0:complex) r c d.
        c * (b0 * cnj(c * b0 + d) + cnj c * Cx r) + d * cnj(c * b0 + d) =
        Cx(norm(c * b0 + d) pow 2 + norm c pow 2 * r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL; WARC_CX_NORM_POW_2] THEN
  CONV_TAC COMPLEX_RING);;

let WCAS_DENOM_NZ = prove
 (`!(b0:complex) r c d.
        &0 < r /\ ~(c = Cx(&0) /\ d = Cx(&0))
        ==> ~(c * (b0 * cnj(c * b0 + d) + cnj c * Cx r) +
              d * cnj(c * b0 + d) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[WCAS_DENOM_CX; CX_INJ] THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [UNDISCH_TAC `~(c = Cx(&0) /\ d = Cx(&0))` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_NORM_0] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x /\ y = &0 ==> &0 < x + y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_LZERO]];
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < y ==> &0 < x + y`) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ]]);;

let WCAS_CASIMIR_HOL_EXPLICIT = prove
 (`!(b0:complex) r sg sg' e0 kc
    (lf1:complex^2^2->complex) (lf2:complex^2^2->complex)
    (mf1:complex^2^2->complex) (mf2:complex^2^2->complex)
    (ef:complex^2^2->complex).
        ((!x. lf1 x = b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * Cx r) /\ (!x.
         lf2 x = cnj(x$2$1 * b0 + x$2$2)) /\ (!x. mf1 x = b0 * cnj(x$1$1 * b0 +
         x$1$2) + cnj(x$1$1) * Cx r) /\ (!x. mf2 x = cnj(x$1$1 * b0 + x$1$2)))
        ==> (!x. ef x = kc / (x$2$1 * lf1 x + x$2$2 * lf2 x) * cexp((sg *
             (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 *
             mf2 x) - e0) / (x$2$1 * lf1 x + x$2$2 * lf2 x)))
        ==> !gm:complex^2^2.
              &0 < r /\ ~(gm$2$1 = Cx(&0) /\ gm$2$2 = Cx(&0))
              ==> local_casimir_hol ef gm = ef gm * (Cx(&1 / &4) + e0 / (Cx(&4)
                  * (gm$2$1 * lf1 gm + gm$2$2 * lf2 gm)) - e0 pow 2 / (Cx(&4) *
                  (gm$2$1 * lf1 gm + gm$2$2 * lf2 gm) pow 2) + ((gm$1$1 *
                  gm$2$2 - gm$1$2 * gm$2$1) * (lf1 gm * mf2 gm - lf2 gm * mf1
                  gm) * sg * sg') / (gm$2$1 * lf1 gm + gm$2$2 * lf2 gm) pow
                  2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ld -> DISCH_THEN(fun efd ->
   GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN
    `!(x:complex^2^2). ~(x$2$1 = Cx(&0) /\ x$2$2 = Cx(&0)) ==> ~(x$2$1 *
     (lf1:complex^2^2->complex) x + x$2$2 * (lf2:complex^2^2->complex) x =
     Cx(&0))`
   ASSUME_TAC THENL
    [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ld] THEN
     MATCH_MP_TAC WCAS_DENOM_NZ THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `~((gm:complex^2^2)$2$1 * (lf1:complex^2^2->complex) gm + gm$2$2 *
     (lf2:complex^2^2->complex) gm = Cx(&0))`
   ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPEC
    `\x:complex^2^2. (ef:complex^2^2->complex) x * (--((x$2$1 *
     (lf1:complex^2^2->complex) x - x$2$2 * (lf2:complex^2^2->complex) x) /
     (x$2$1 * lf1 x + x$2$2 * lf2 x)) + (((sg:complex) * (x$1$1 * lf1 x - x$1$2
     * lf2 x) + (sg':complex) * (x$2$1 * (mf1:complex^2^2->complex) x - x$2$2 *
     (mf2:complex^2^2->complex) x)) * (x$2$1 * lf1 x + x$2$2 * lf2 x) - (sg *
     (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 * mf1 x + x$2$2 * mf2 x) -
     (e0:complex)) * (x$2$1 * lf1 x - x$2$2 * lf2 x)) / (x$2$1 * lf1 x + x$2$2
     * lf2 x) pow 2)`
    WCAS_FUN_EXISTS) THEN
   REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `hfh:complex^2^2->complex` (fun hfhd ->
   MP_TAC(ISPEC
    `\x:complex^2^2. (ef:complex^2^2->complex) x * (--((x$2$2 *
     (lf1:complex^2^2->complex) x) / (x$2$1 * lf1 x + x$2$2 *
     (lf2:complex^2^2->complex) x)) + (((sg:complex) * x$1$2 * lf1 x +
     (sg':complex) * x$2$2 * (mf1:complex^2^2->complex) x) * (x$2$1 * lf1 x +
     x$2$2 * lf2 x) - (sg * (x$1$1 * lf1 x + x$1$2 * lf2 x) + sg' * (x$2$1 *
     mf1 x + x$2$2 * (mf2:complex^2^2->complex) x) - (e0:complex)) * x$2$2 *
     lf1 x) / (x$2$1 * lf1 x + x$2$2 * lf2 x) pow 2)`
    WCAS_FUN_EXISTS) THEN
   REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `hff:complex^2^2->complex` (fun hffd ->
   MP_TAC(SPEC `gm:complex^2^2`
    (MATCH_MP (MATCH_MP (MATCH_MP WCAS_GAUSS_DEL_DEL_HH ld) efd) hfhd)) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC(SPEC `gm:complex^2^2`
    (MATCH_MP (MATCH_MP (MATCH_MP WCAS_GAUSS_DEL_DEL_EF ld) efd) hffd)) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC(ISPECL
    [`ef:complex^2^2->complex`; `gm:complex^2^2`;
     `\x:complex^2^2. ~(x$2$1 = Cx(&0) /\ x$2$2 = Cx(&0))`;
     `hfh:complex^2^2->complex`; `hff:complex^2^2->complex`]
    WCAS_LOCAL_CASIMIR_HOL_CALC) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
      [ASM_REWRITE_TAC[] THEN NO_TAC;
       GEN_TAC THEN MATCH_MP_TAC WCAS_ROW_NZ_MUL THEN
       ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LID;
                       COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CEXP_NZ; CX_INJ;
                       REAL_OF_NUM_EQ; ARITH_EQ] THEN
       NO_TAC;
       X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN
       REWRITE_TAC[hfhd; hffd] THEN FIRST
        [MATCH_MP_TAC(MATCH_MP (MATCH_MP WCAS_GAUSS_DEL_H ld) efd);
         MATCH_MP_TAC(MATCH_MP (MATCH_MP WCAS_GAUSS_DEL_F ld) efd)] THEN
       ASM_SIMP_TAC[]];
     DISCH_THEN SUBST1_TAC] THEN
   ASM_REWRITE_TAC[] THEN REWRITE_TAC[hfhd] THEN
   UNDISCH_TAC
    `~((gm:complex^2^2)$2$1 * (lf1:complex^2^2->complex) gm + gm$2$2 *
     (lf2:complex^2^2->complex) gm = Cx(&0))` THEN
   CONV_TAC COMPLEX_FIELD)))))));;

(* ------------------------------------------------------------------------- *)
(* The Gaussian family of the tree: for every matrix x (also when the        *)
(* denominator vanishes: then both sides are 0) the function is              *)
(* kc / D * cexp(W / D) with the constants of the header.                    *)
(* ------------------------------------------------------------------------- *)

let WCAS_GAUSS_ACT_EXPLICIT = prove
 (`!s (tt:complex#complex) b0 al0 be0 (y:complex#complex) (x:complex^2^2).
        &0 < al0 /\ &0 < be0
        ==> weil_arch_gauss s (weil_arch_act (x,tt) (b0,al0,be0)) y =
            Cx(sqrt((al0 * norm(FST tt) pow 2) * (be0 * norm(SND tt) pow 2))) /
            (x$2$1 * (b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * Cx(al0 *
            be0)) + x$2$2 * cnj(x$2$1 * b0 + x$2$2)) * cexp(((Cx(s * &2 * pi) *
            ii * (FST y * SND y)) * (x$1$1 * (b0 * cnj(x$2$1 * b0 + x$2$2) +
            cnj(x$2$1) * Cx(al0 * be0)) + x$1$2 * cnj(x$2$1 * b0 + x$2$2)) +
            (Cx(s * &2 * pi) * ii * cnj(FST y * SND y)) * (x$2$1 * (b0 *
            cnj(x$1$1 * b0 + x$1$2) + cnj(x$1$1) * Cx(al0 * be0)) + x$2$2 *
            cnj(x$1$1 * b0 + x$1$2)) - Cx(&2 * pi * (al0 * norm(FST tt) pow 2 *
            norm(FST y) pow 2 + be0 * norm(SND tt) pow 2 * norm(SND y) pow 2)))
            / (x$2$1 * (b0 * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) * Cx(al0 *
            be0)) + x$2$2 * cnj(x$2$1 * b0 + x$2$2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[weil_arch_act; weil_arch_gauss; weil_arch_psi;
              WCAS_DENOM_CX] THEN
  ABBREV_TAC
   `dr = norm((x:complex^2^2)$2$1 * b0 + x$2$2) pow 2 +
         norm(x$2$1) pow 2 * al0 * be0` THEN
  SUBGOAL_THEN `&0 <= dr` ASSUME_TAC THENL
   [EXPAND_TAC "dr" THEN MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `dr = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_MUL_LZERO;
                    SQRT_0; COMPLEX_MUL_LZERO; complex_div; COMPLEX_INV_0;
                    COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt((al0 * norm(FST(tt:complex#complex)) pow 2 / dr) *
         (be0 * norm(SND tt) pow 2 / dr)) =
    sqrt((al0 * norm(FST tt) pow 2) * (be0 * norm(SND tt) pow 2)) / dr`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(al0 * norm(FST(tt:complex#complex)) pow 2 / dr) *
      (be0 * norm(SND tt) pow 2 / dr) =
      ((al0 * norm(FST tt) pow 2) * (be0 * norm(SND tt) pow 2)) / dr pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(dr = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_DIV; POW_2_SQRT];
    ALL_TAC] THEN
  REWRITE_TAC[CX_DIV; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(Cx dr = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ]; ALL_TAC] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_DIV; CNJ_ADD; CNJ_CX; CNJ_CNJ; CX_NEG; CX_ADD;
              CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The closed form: with l1 m2 - l2 m1 = -rr cnj(a d - b c), a d - b c =     *)
(* t1 t2 and s = 1 or -1 the value of the operator on the explicit           *)
(* family is 1/4 + (pi/2) (al |y1|^2 + be |y2|^2) - pi^2 (al |y1|^2 -        *)
(* be |y2|^2)^2 for al = al0 |t1|^2 / D, be = be0 |t2|^2 / D.                *)
(* ------------------------------------------------------------------------- *)

let WCAS_CLOSED_FORM = prove
 (`!s (y1:complex) y2 (t1:complex) t2 al0 be0 dr (a:complex) b c d b0.
        (s = &1 \/ s = -- &1) /\ ~(dr = &0) /\ a * d - b * c = t1 * t2
        ==> Cx(&1 / &4) + Cx(&2 * pi * (al0 * norm t1 pow 2 * norm y1 pow 2 +
            be0 * norm t2 pow 2 * norm y2 pow 2)) / (Cx(&4) * Cx dr) - Cx(&2 *
            pi * (al0 * norm t1 pow 2 * norm y1 pow 2 + be0 * norm t2 pow 2 *
            norm y2 pow 2)) pow 2 / (Cx(&4) * Cx dr pow 2) + ((a * d - b * c) *
            ((b0 * cnj(c * b0 + d) + cnj c * Cx(al0 * be0)) * cnj(a * b0 + b) -
            cnj(c * b0 + d) * (b0 * cnj(a * b0 + b) + cnj a * Cx(al0 * be0))) *
            (Cx(s * &2 * pi) * ii * (y1 * y2)) * (Cx(s * &2 * pi) * ii * cnj(y1
            * y2))) / Cx dr pow 2 =
            Cx(&1 / &4 + pi / &2 * ((al0 * norm t1 pow 2 / dr) * norm y1 pow 2
            + (be0 * norm t2 pow 2 / dr) * norm y2 pow 2) - pi pow 2 * ((al0 *
            norm t1 pow 2 / dr) * norm y1 pow 2 - (be0 * norm t2 pow 2 / dr) *
            norm y2 pow 2) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(b0 * cnj(c * b0 + d) + cnj c * Cx(al0 * be0)) * cnj(a * b0 + b) - cnj(c *
    b0 + d) * (b0 * cnj(a * b0 + b) + cnj a * Cx(al0 * be0)) = --(Cx(al0 * be0)
    * cnj(a * d - b * c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(t1 * t2) * --(Cx(al0 * be0) * cnj(t1 * t2)) * (Cx(s * &2 * pi) * ii * (y1
    * y2)) * (Cx(s * &2 * pi) * ii * cnj(y1 * y2)) = Cx(norm t1 pow 2 * norm t2
    pow 2 * (al0 * be0) * (s * &2 * pi) pow 2 * norm y1 pow 2 * norm y2 pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CNJ_MUL; CX_MUL; CX_POW; COMPLEX_NORM_POW_2] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_DIV; GSYM CX_ADD;
              GSYM CX_SUB; CX_INJ] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  UNDISCH_TAC `~(dr = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The first statement: left translation moves the matrix g to the           *)
(* second argument of the operator; then the explicit form of the            *)
(* family, the operator on it and the closed form.                           *)
(* ------------------------------------------------------------------------- *)

let WEIL_ARCH_GAUSS_CASIMIR_HOL = prove
 (`!s (g:complex^2^2) (t:complex#complex) b0 al0 be0 b al be
     (y:complex#complex).
   (s = &1 \/ s = -- &1) /\ &0 < al0 /\ &0 < be0 /\
   ~(FST t = Cx(&0)) /\ ~(SND t = Cx(&0)) /\
   ring_matrix_det complex_ring g = FST t * SND t /\
   weil_arch_act (g,t) (b0,al0,be0) = (b,al,be)
   ==> local_casimir_hol
         (\c. weil_arch_gauss s
                (weil_arch_act (ring_matrix_mul complex_ring g c,t)
                               (b0,al0,be0)) y)
         (ring_matrix_1 complex_ring) =
       Cx(&1 / &4 +
          pi / &2 * (al * norm(FST y) pow 2 + be * norm(SND y) pow 2) -
          pi pow 2 * (al * norm(FST y) pow 2 - be * norm(SND y) pow 2) pow 2) *
       weil_arch_gauss s (b,al,be) y`,
  MAP_EVERY X_GEN_TAC
   [`s:real`; `gm:complex^2^2`; `tt:complex#complex`; `b0:complex`;
    `al0:real`; `be0:real`; `b:complex`; `al:real`; `be:real`;
    `y:complex#complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~((gm:complex^2^2)$2$1 = Cx(&0) /\ gm$2$2 = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `gm:complex^2^2` WCAS_MATRIX_DET) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(FST(tt:complex#complex) = Cx(&0))`;
      `~(SND(tt:complex#complex) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:complex^2^2. weil_arch_gauss s (weil_arch_act (x,tt) (b0,al0,be0))
                                      (y:complex#complex)`;
    `gm:complex^2^2`; `ring_matrix_1 complex_ring:complex^2^2`]
   WCAS_LOCAL_CASIMIR_HOL_LEFT_TRANSLATE) THEN
  REWRITE_TAC[WCAS_MATRIX_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`b0:complex`;
    `al0 * be0`;
    `Cx(s * &2 * pi) * ii * (FST(y:complex#complex) * SND y)`;
    `Cx(s * &2 * pi) * ii * cnj(FST(y:complex#complex) * SND y)`;
    `Cx(&2 * pi * (al0 * norm(FST(tt:complex#complex)) pow 2 *
     norm(FST(y:complex#complex)) pow 2 + be0 * norm(SND tt) pow 2 * norm(SND
     y) pow 2))`;
    `Cx(sqrt((al0 * norm(FST(tt:complex#complex)) pow 2) * (be0 * norm(SND tt)
     pow 2)))`;
    `\x:complex^2^2. (b0:complex) * cnj(x$2$1 * b0 + x$2$2) + cnj(x$2$1) *
     Cx(al0 * be0)`;
    `\x:complex^2^2. cnj(x$2$1 * (b0:complex) + x$2$2)`;
    `\x:complex^2^2. (b0:complex) * cnj(x$1$1 * b0 + x$1$2) + cnj(x$1$1) *
     Cx(al0 * be0)`;
    `\x:complex^2^2. cnj(x$1$1 * (b0:complex) + x$1$2)`;
    `\x:complex^2^2. weil_arch_gauss s (weil_arch_act (x,tt)
     ((b0:complex),al0,be0)) (y:complex#complex)`]
   WCAS_CASIMIR_HOL_EXPLICIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:complex^2^2` THEN MATCH_MP_TAC WCAS_GAUSS_ACT_EXPLICIT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `gm:complex^2^2`) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [weil_arch_act]) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[WCAS_DENOM_CX] THEN MATCH_MP_TAC WCAS_CLOSED_FORM THEN
  ASM_REWRITE_TAC[GSYM WCAS_MATRIX_DET] THEN
  MP_TAC(ISPECL
   [`b0:complex`; `al0 * be0`; `(gm:complex^2^2)$2$1`;
    `(gm:complex^2^2)$2$2`] WCAS_DENOM_NZ) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; WCAS_DENOM_CX; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The torus: the parameters (b,al e^(2r),be e^(-2r)). The factor            *)
(* sqrt(al be) psi(b y1 y2) does not depend on r; the rest is an entire      *)
(* function of r.                                                            *)
(* ------------------------------------------------------------------------- *)

let WCAS_TORUS_EXPLICIT = prove
 (`!s b al be (y:complex#complex) x.
        weil_arch_gauss s (b,al * exp(&2 * x),be * exp(--(&2 * x))) y =
        (Cx(sqrt(al * be)) * weil_arch_psi s (b * FST y * SND y)) *
        cexp(--(Cx(&2 * pi) *
                (Cx(al * norm(FST y) pow 2) * cexp(Cx(&2) * Cx x) +
                 Cx(be * norm(SND y) pow 2) * cexp(--(Cx(&2) * Cx x)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_arch_gauss] THEN
  SUBGOAL_THEN `(al * exp(&2 * x)) * (be * exp(--(&2 * x))) = al * be`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN MP_TAC(SPEC `&2 * x` REAL_EXP_NZ) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP; GSYM CX_ADD; CX_INJ] THEN
  CONV_TAC REAL_RING);;

let WCAS_TORUS_CALC = prove
 (`!(c0:complex) k a1 a2 z.
        ((\z. c0 * cexp(--(k * (a1 * cexp(Cx(&2) * z) +
                                a2 * cexp(--(Cx(&2) * z))))))
         has_complex_derivative
         (--(Cx(&2) * k) * (a1 * cexp(Cx(&2) * z) -
                            a2 * cexp(--(Cx(&2) * z)))) *
         c0 * cexp(--(k * (a1 * cexp(Cx(&2) * z) +
                           a2 * cexp(--(Cx(&2) * z)))))) (at z) /\
        ((\z. (--(Cx(&2) * k) * (a1 * cexp(Cx(&2) * z) -
                                 a2 * cexp(--(Cx(&2) * z)))) *
              c0 * cexp(--(k * (a1 * cexp(Cx(&2) * z) +
                                a2 * cexp(--(Cx(&2) * z))))))
         has_complex_derivative
         (Cx(&4) * k pow 2 * (a1 * cexp(Cx(&2) * z) -
                              a2 * cexp(--(Cx(&2) * z))) pow 2 -
          Cx(&4) * k * (a1 * cexp(Cx(&2) * z) +
                        a2 * cexp(--(Cx(&2) * z)))) *
         c0 * cexp(--(k * (a1 * cexp(Cx(&2) * z) +
                           a2 * cexp(--(Cx(&2) * z)))))) (at z)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN COMPLEX_DIFF_TAC THEN
  CONV_TAC COMPLEX_RING);;

let WEIL_ARCH_GAUSS_TORUS_DERIVATIVE = prove
 (`!s b al be (y:complex#complex) r.
   ((\x:real^1. weil_arch_gauss s
                  (b,al * exp(&2 * drop x),be * exp(--(&2 * drop x))) y)
    has_vector_derivative
    Cx(--(&4 * pi) * (al * exp(&2 * r) * norm(FST y) pow 2 -
                      be * exp(--(&2 * r)) * norm(SND y) pow 2)) *
    weil_arch_gauss s (b,al * exp(&2 * r),be * exp(--(&2 * r))) y)
   (at (lift r)) /\
   ((\x:real^1. Cx(--(&4 * pi) *
                   (al * exp(&2 * drop x) * norm(FST y) pow 2 -
                    be * exp(--(&2 * drop x)) * norm(SND y) pow 2)) *
                weil_arch_gauss s
                  (b,al * exp(&2 * drop x),be * exp(--(&2 * drop x))) y)
    has_vector_derivative
    Cx(&16 * pi pow 2 * (al * exp(&2 * r) * norm(FST y) pow 2 -
                         be * exp(--(&2 * r)) * norm(SND y) pow 2) pow 2 -
       &8 * pi * (al * exp(&2 * r) * norm(FST y) pow 2 +
                  be * exp(--(&2 * r)) * norm(SND y) pow 2)) *
    weil_arch_gauss s (b,al * exp(&2 * r),be * exp(--(&2 * r))) y)
   (at (lift r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WCAS_TORUS_EXPLICIT] THEN
  SUBGOAL_THEN
   `!x. Cx(--(&4 * pi) *
           (al * exp(&2 * x) * norm(FST(y:complex#complex)) pow 2 -
            be * exp(--(&2 * x)) * norm(SND y) pow 2)) =
        --(Cx(&2) * Cx(&2 * pi)) *
        (Cx(al * norm(FST y) pow 2) * cexp(Cx(&2) * Cx x) -
         Cx(be * norm(SND y) pow 2) * cexp(--(Cx(&2) * Cx x)))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP; GSYM CX_SUB;
                CX_INJ] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Cx(sqrt(al * be)) *
     weil_arch_psi s (b * FST(y:complex#complex) * SND y)`;
    `Cx(&2 * pi)`; `Cx(al * norm(FST(y:complex#complex)) pow 2)`;
    `Cx(be * norm(SND(y:complex#complex)) pow 2)`; `Cx(drop(lift r))`]
   WCAS_TORUS_CALC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_REAL_COMPLEX)
   (MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_REAL_COMPLEX)) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  DISCH_THEN(LABEL_TAC "d2") THEN DISCH_THEN(LABEL_TAC "d1") THEN
  CONJ_TAC THENL
   [USE_THEN "d1" ACCEPT_TAC;
    USE_THEN "d2" MP_TAC THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP; GSYM CX_ADD;
                GSYM CX_SUB; GSYM CX_POW; CX_INJ] THEN
    CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* For the users of this file: the derivative of the Gaussian family of      *)
(* the tree along any differentiable curve of matrices [a b; c d], at        *)
(* every point u where the second row is not zero; l1, l2, m1, m2 are        *)
(* the forms of the header at the matrix, and their values at the            *)
(* derivative (a1,b1,c1,d1) of the curve give the conjugate part.            *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_a1_weilcasimir_saved_interface;;
