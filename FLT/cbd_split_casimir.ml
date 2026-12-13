(* ========================================================================= *)
(* The antiholomorphic and the holomorphic Casimir operator at a complex     *)
(* place agree on functions that are invariant under SU(2)                   *)
(* (Langlands-Tunnell, the split places).                                    *)
(*                                                                           *)
(* The four statements:                                                      *)
(*   GL2C_CASIMIR_BAR_EQ_HOL   on GL2(C): for f smooth in the eight real     *)
(*     coordinates on the invertible matrices and right invariant under      *)
(*     SU(2), local_casimir_bar f x = local_casimir_hol f x;                 *)
(*   ARCH_CASIMIR_BAR_COMPLEX_EQ   on GL2 of the adeles of a number field k  *)
(*     at a complex place w: for f with is_arch_smooth_at_complex k w f,     *)
(*     right invariant under arch_gl_incl_at k w of SU(2),                   *)
(*     arch_casimir_bar_complex k w f x = arch_casimir_complex k w f x;      *)
(*   ARCH_LEFT_CASIMIR_BAR_EQ   on GL2 of the infinite adeles: for a test    *)
(*     factor fa that is left invariant under SU(2) at w,                    *)
(*     arch_left_casimir_bar k w fa x = arch_left_casimir k w fa x;          *)
(*   ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA   the same for every element of        *)
(*     cbd_arch_algebra k (cbd_ktypes k).                                    *)
(*                                                                           *)
(* Route. For X in sl2(C) let D_X be the derivative along t |-> x exp(tX)    *)
(* (resp. t |-> exp(-tX) x) and del_X = (D_X + c D_iX) / 2 with c = --ii     *)
(* (holomorphic) or c = ii (antiholomorphic). The operators of the tree are  *)
(* --(del_H del_H / 4 - del_H / 2 + del_E del_F) built from the six curves   *)
(* exp(tH), exp(tiH), exp(tE), exp(tiE), exp(tF), exp(tiF), with "the        *)
(* derivative at 0, or 0" for D. (1) In a chart cm from an open set of       *)
(* real^N in which the function is smooth, a flow that the chart carries to  *)
(* a curve with velocity v gives D = the Frechet derivative applied to v     *)
(* (LSKC_DZ_CHART, from CR_ADELIC_DD_CURVE_GENERIC), and for flows with      *)
(* LINEAR velocity fields the second derivatives are derivatives of z |->    *)
(* Df(z)(v z) (LSKC_DEL_DEL_CHART). (2) Invariance under the flows of iH,    *)
(* E - F and i(E + F), which span su(2), gives D_iH f = 0, D_F f = D_E f,    *)
(* D_iF f = --(D_iE f) on the chart (LSKC_K3_FIRST); the fields of H and iH  *)
(* and those of E and iE commute, and the commutator of the derivatives      *)
(* along two linear fields is the derivative along the commutator field      *)
(* (FRECHET_DERIVATIVE_LINEAR_FIELDS_COMMUTATOR, by the symmetry of the      *)
(* second derivative HIGHER_PARTIAL_SWAP); so the terms that are linear in c *)
(* vanish and the Casimir combination for c is the one for --c               *)
(* (LSKC_K3_CHART). (3) The charts: the coordinates mat8 on GL2(C) for the   *)
(* first statement; the second is the first for c |-> f(x * arch_gl_incl_at  *)
(* k w c) at the identity (LSKC_ARCH_CASIMIR_LOCAL: the inclusion is         *)
(* multiplicative); for the left operators the chart z |->                   *)
(* arch_inf_gl_incl_at k w (mat8 z) * x, which is affine in z, so that the   *)
(* family of a test factor composed with it is closed under the partial      *)
(* derivatives and the test factor is smooth in the chart                    *)
(* (LSKC_TEST_FACTOR_LEFT_CHART_SMOOTH, by the C1 criterion                  *)
(* CR_ADELIC_HAS_DERIVATIVE_CONTINUOUS_PARTIALS and                          *)
(* SMOOTH_ON_INVARIANT_FAMILY_OPEN). (4) A factor that is bi-finite of the   *)
(* type of a character of cbd_ktypes k is left invariant under SU(2) at a    *)
(* complex place, and the equality passes to finite sums.                    *)
(*                                                                           *)
(* General lemmas (in the first section of the file):                        *)
(* FRECHET_DERIVATIVE_TRANSFORM_OPEN;                                        *)
(* HAS_DERIVATIVE_FRECHET_DERIVATIVE_LINEAR_FIELD,                           *)
(* FRECHET_DERIVATIVE_LINEAR_FIELDS_COMMUTATOR, SMOOTH_ON_VSUM;              *)
(* COMPLEX_FUNCTION_SPAN_INVARIANT; IN_GENERAL_LINEAR_GROUP_RIGHT_INVERSE;   *)
(* VSUM_BASIS_COMPONENT_MUL; COMPLEX_AFFINE_COORDINATES.                     *)
(*                                                                           *)
(* Names: the theorems other than the four statements begin with LSKC_. No   *)
(* new constant: the long terms are written with abbreviations that          *)
(* lskc_tm expands (list below).                                             *)
(*                                                                           *)
(* Loading: FLT/cbd_defs.ml (for cbd_arch_algebra and cbd_ktypes only),      *)
(* FLT/archsplitorbit.ml (arch_left_casimir_bar), FLT/archcomplex.ml         *)
(* (is_arch_smooth_at_complex) and FLT/cbd_real_adelic.ml (the tools on      *)
(* derivatives). The loads run with type_invention_error off and the text    *)
(* of this file with it on; the interface is saved before the pins of the    *)
(* numeral priorities; both and the implicit types are put back at the end.  *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 53 theorems of this file are kept.  *)

let cbd_split_casimir_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/archsplitorbit.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := true;;

let cbd_split_casimir_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Abbreviations for the long terms of this file (no new constants): in a    *)
(* quotation passed to lskc_tm the free variables below stand for closed     *)
(* terms, which are substituted and beta reduced; lskc_tm fails if an        *)
(* abbreviation is left over.                                                *)
(*   mat8 x    the complex 2 x 2 matrix with the real coordinates x:real^8   *)
(*             (the chart of archgl2.ml and archcomplex.ml);                 *)
(*   gl8       the open set of the x with mat8 x invertible;                 *)
(*   dz p      the derivative at 0 of p:real^1->complex, or 0 where p is not *)
(*             differentiable (the convention of the Casimir operators of    *)
(*             the tree);                                                    *)
(*   mh, mih, me, mie, mf, mif   the six curves exp(tH), exp(tiH), exp(tE),  *)
(*             exp(tiE), exp(tF), exp(tiF) of the Casimir operators;         *)
(*   mr, mk    the curves exp(t(E - F)) and exp(ti(E + F)) in SU(2);         *)
(*   crv cm a v z   the chart cm carries a curve through z with velocity v   *)
(*             to the curve t |-> a t (cm z);                                *)
(*   fd q cm z v    the derivative of q o cm at z in the direction v;        *)
(*   sd q cm v y w  the derivative at y in the direction w of the function   *)
(*             z |-> fd q cm z (v z) (a second derivative along the field    *)
(*             v);                                                           *)
(*   del, cas  the operator del = (D + c D_i) / 2 and the Casimir            *)
(*             combination built from six flows (c = --ii: holomorphic,      *)
(*             c = ii: antiholomorphic);                                     *)
(*   rvh .. rvif, lvh .. lvif   the linear fields on real^8 of the six       *)
(*             directions: the velocities of mat8 z * m t (right) and of     *)
(*             m(--t) * mat8 z (left).                                       *)
(* ------------------------------------------------------------------------- *)

let lskc_macros = ref
 [`mat8:real^8->complex^2^2`,
  `\x:real^8. (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                         (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2)`;
  `gl8:real^8->bool`,
  `{x:real^8 | ~(ring_matrix_det complex_ring
                   (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                              (complex(x$5,x$6)) (complex(x$7,x$8))
                    :complex^2^2) = Cx(&0))}`;
  `dz:(real^1->complex)->complex`,
  `\p:real^1->complex.
      if p differentiable (at (lift(&0)))
      then vector_derivative p (at (lift(&0))) else Cx(&0)`;
  `mh:real->complex^2^2`,
  `\t:real. (ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))
             :complex^2^2)`;
  `mih:real->complex^2^2`,
  `\t:real. (ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                       (cexp(--(Cx t * ii))):complex^2^2)`;
  `me:real->complex^2^2`,
  `\t:real. (ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)):complex^2^2)`;
  `mie:real->complex^2^2`,
  `\t:real. (ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))
             :complex^2^2)`;
  `mf:real->complex^2^2`,
  `\t:real. (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)):complex^2^2)`;
  `mif:real->complex^2^2`,
  `\t:real. (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))
             :complex^2^2)`;
  `mr:real->complex^2^2`,
  `\t:real. (ring_mat2 (Cx(cos t)) (Cx(sin t)) (Cx(--(sin t))) (Cx(cos t))
             :complex^2^2)`;
  `mk:real->complex^2^2`,
  `\t:real. (ring_mat2 (Cx(cos t)) (Cx(sin t) * ii) (Cx(sin t) * ii)
                       (Cx(cos t)):complex^2^2)`;
  `crv:(real^N->A)->(real->A->A)->real^N->real^N->bool`,
  `\(cm:real^N->A) (a:real->A->A) (v:real^N) (z:real^N).
      ?cv:real^1->real^N.
          cv(lift(&0)) = z /\
          (cv has_vector_derivative v) (at (lift(&0))) /\
          (!t:real^1. a (drop t) (cm z) = cm(cv t))`;
  `fd:(A->complex)->(real^N->A)->real^N->real^N->complex`,
  `\(q:A->complex) (cm:real^N->A) (z:real^N) (v:real^N).
      frechet_derivative (\x:real^N. q(cm x)) (at z) v`;
  `sd:(A->complex)->(real^N->A)->(real^N->real^N)->real^N->real^N->
      complex`,
  `\(q:A->complex) (cm:real^N->A) (v:real^N->real^N) (y:real^N)
    (w:real^N).
      frechet_derivative
        (\z:real^N. frechet_derivative (\x:real^N. q(cm x)) (at z) (v z))
        (at y) w`;
  `rvh:real^8->real^8`,
  `\z:real^8. (vector[z$1; z$2; --(z$3); --(z$4);
                      z$5; z$6; --(z$7); --(z$8)]:real^8)`;
  `rvih:real^8->real^8`,
  `\z:real^8. (vector[--(z$2); z$1; z$4; --(z$3);
                      --(z$6); z$5; z$8; --(z$7)]:real^8)`;
  `rve:real^8->real^8`,
  `\z:real^8. (vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]:real^8)`;
  `rvie:real^8->real^8`,
  `\z:real^8. (vector[&0; &0; --(z$2); z$1;
                      &0; &0; --(z$6); z$5]:real^8)`;
  `rvf:real^8->real^8`,
  `\z:real^8. (vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8)`;
  `rvif:real^8->real^8`,
  `\z:real^8. (vector[--(z$4); z$3; &0; &0;
                      --(z$8); z$7; &0; &0]:real^8)`;
  `lvh:real^8->real^8`,
  `\z:real^8. (vector[--(z$1); --(z$2); --(z$3); --(z$4);
                      z$5; z$6; z$7; z$8]:real^8)`;
  `lvih:real^8->real^8`,
  `\z:real^8. (vector[z$2; --(z$1); z$4; --(z$3);
                      --(z$6); z$5; --(z$8); z$7]:real^8)`;
  `lve:real^8->real^8`,
  `\z:real^8. (vector[--(z$5); --(z$6); --(z$7); --(z$8);
                      &0; &0; &0; &0]:real^8)`;
  `lvie:real^8->real^8`,
  `\z:real^8. (vector[z$6; --(z$5); z$8; --(z$7);
                      &0; &0; &0; &0]:real^8)`;
  `lvf:real^8->real^8`,
  `\z:real^8. (vector[&0; &0; &0; &0;
                      --(z$1); --(z$2); --(z$3); --(z$4)]:real^8)`;
  `lvif:real^8->real^8`,
  `\z:real^8. (vector[&0; &0; &0; &0;
                      z$2; --(z$1); z$4; --(z$3)]:real^8)`];;

(* The expansion: a free variable with the name of an abbreviation is        *)
(* replaced by the type instance of its term (the abbreviations crv, fd, sd, *)
(* del, cas are used at several types), then all beta redexes are reduced.   *)

let lskc_tm tm =
  let names = map (fst o dest_var o fst) (!lskc_macros) in
  let inst_macro v =
    let n,ty = dest_var v in
    let mv,body = find (fun (mv,_) -> fst(dest_var mv) = n) (!lskc_macros) in
    let tyin = type_match (type_of mv) ty [] in
    (inst tyin body,v) in
  let tm' = vsubst (mapfilter inst_macro (frees tm)) tm in
  let tm'' = rand(concl(REDEPTH_CONV BETA_CONV tm')) in
  if exists (fun v -> mem (fst(dest_var v)) names) (frees tm'')
  then failwith "lskc_tm: an abbreviation is left (wrong type?)"
  else tm'';;

lskc_macros := !lskc_macros @
  [`del:complex->(real->A->A)->(real->A->A)->(A->complex)->A->complex`,
   lskc_tm
    `\(c:complex) (a:real->A->A) (ai:real->A->A) (q:A->complex) (p:A).
        Cx(&1 / &2) *
        ((dz:(real^1->complex)->complex) (\t:real^1. q(a (drop t) p)) +
         c * (dz:(real^1->complex)->complex) (\t:real^1. q(ai (drop t) p)))`];;

lskc_macros := !lskc_macros @
  [`cas:complex->(real->A->A)->(real->A->A)->(real->A->A)->(real->A->A)->
        (real->A->A)->(real->A->A)->(A->complex)->A->complex`,
   lskc_tm
    `\(c:complex) (ah:real->A->A) (aih:real->A->A) (ae:real->A->A)
      (aie:real->A->A) (af:real->A->A) (aif:real->A->A) (q:A->complex)
      (p:A).
        --((Cx(&1 / &4) *
            (del:complex->(real->A->A)->(real->A->A)->(A->complex)->A->
                 complex) c ah aih
              ((del:complex->(real->A->A)->(real->A->A)->(A->complex)->A->
                    complex) c ah aih q) p -
            Cx(&1 / &2) *
            (del:complex->(real->A->A)->(real->A->A)->(A->complex)->A->
                 complex) c ah aih q p) +
           (del:complex->(real->A->A)->(real->A->A)->(A->complex)->A->
                complex) c ae aie
             ((del:complex->(real->A->A)->(real->A->A)->(A->complex)->A->
                   complex) c af aif q) p)`];;

(* The left chart at a complex place w of k: for a matrix x over the         *)
(* infinite adeles, chl k w x z = arch_inf_gl_incl_at k w (mat8 z) * x; it   *)
(* is affine in z: chl k w x (z + t b) = lin k (chl k w x z) (chu k w x b) t *)
(* with lin k y u t the point y + t u of the line through y (the term of     *)
(* is_arch_test_factor) and the direction chu k w x b = chl k w x b -        *)
(* chl k w x 0 (entrywise).                                                  *)

lskc_macros := !lskc_macros @
  [`chl:(A)ring->(A->real)->((A->complex)->complex)^2^2->real^8->
        ((A->complex)->complex)^2^2`,
   lskc_tm
    `\(k:A ring) (w:A->real) (x:((A->complex)->complex)^2^2) (z:real^8).
        ring_matrix_mul (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w
             ((mat8:real^8->complex^2^2) z)) x`;
   `lin:(A)ring->((A->complex)->complex)^2^2->((A->complex)->complex)^2^2->
        real->((A->complex)->complex)^2^2`,
   `\(k:A ring) (y:((A->complex)->complex)^2^2)
     (u:((A->complex)->complex)^2^2) (t:real).
       ((lambda i j. RESTRICTION (complex_embeddings k)
           (\e. (y$i$j) e + Cx t * (u$i$j) e))
        :((A->complex)->complex)^2^2)`];;

lskc_macros := !lskc_macros @
  [`chu:(A)ring->(A->real)->((A->complex)->complex)^2^2->real^8->
        ((A->complex)->complex)^2^2`,
   lskc_tm
    `\(k:A ring) (w:A->real) (x:((A->complex)->complex)^2^2) (b:real^8).
       ((lambda i j. ring_sub (infinite_adele_ring k)
           (((chl:(A)ring->(A->real)->((A->complex)->complex)^2^2->real^8->
                  ((A->complex)->complex)^2^2) k w x b)$i$j)
           (((chl:(A)ring->(A->real)->((A->complex)->complex)^2^2->real^8->
                  ((A->complex)->complex)^2^2) k w x (vec 0))$i$j))
        :((A->complex)->complex)^2^2)`];;

(* In the quotations of this file the abbreviations have their types         *)
(* without annotations (put back at the end of the file).                    *)

let lskc_saved_implicit_types = !the_implicit_types;;
the_implicit_types :=
  map (dest_var o fst) (!lskc_macros) @ !the_implicit_types;;

(* ========================================================================= *)
(* General lemmas (no notion of this file).                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Functions that agree on an open set have the same Frechet derivative at   *)
(* its points.                                                               *)
(* ------------------------------------------------------------------------- *)

let FRECHET_DERIVATIVE_TRANSFORM_OPEN = prove
 (`!(f:real^M->real^N) (h:real^M->real^N) s x.
     open s /\ x IN s /\ (!y. y IN s ==> f y = h y)
     ==> frechet_derivative f (at x) = frechet_derivative h (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[frechet_derivative] THEN
  AP_TERM_TAC THEN ABS_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THENL
   [EXISTS_TAC `f:real^M->real^N`; EXISTS_TAC `h:real^M->real^N`] THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a function f that is smooth on an open set and a linear vector field  *)
(* l, the derivative of z |-> Df(z)(l z) (the versions for functions smooth  *)
(* on the whole space are CR_ADELIC_FRECHET_DERIVATIVE_LINEAR_FIELD and      *)
(* _SECOND_SYM of FLT/cbd_real_adelic.ml).                                   *)
(* ------------------------------------------------------------------------- *)

let HAS_DERIVATIVE_FRECHET_DERIVATIVE_LINEAR_FIELD = prove
 (`!(f:real^M->real^N) (l:real^M->real^M) s x.
     open s /\ smooth_on s f /\ linear l /\ x IN s
     ==> ((\z. frechet_derivative f (at z) (l z)) has_derivative
          (\h. vsum (1..dimindex(:M))
                 (\j. (l x)$j %
                      frechet_derivative (higher_partial [j] f) (at x) h) +
               frechet_derivative f (at x) (l h))) (at x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:real^M. z IN s ==> (f:real^M->real^N) differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:M)
        ==> higher_partial [j] (f:real^M->real^N) differentiable
            (at (x:real^M))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:real^M) (v:real^M).
      z IN s
      ==> frechet_derivative (f:real^M->real^N) (at z) v =
          vsum(1..dimindex(:M)) (\j. v$j % higher_partial [j] f z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\z:real^M. vsum(1..dimindex(:M))
        (\j. ((l:real^M->real^M) z)$j %
             higher_partial [j] (f:real^M->real^N) z)`;
    `s:real^M->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\h:real^M. vsum (1..dimindex(:M))
                 (\j. ((l:real^M->real^M) x)$j %
                      frechet_derivative
                        (higher_partial [j] (f:real^M->real^N)) (at x) h) +
                frechet_derivative f (at x) (l h)) =
    (\h. vsum (1..dimindex(:M))
           (\j. (l x)$j %
                frechet_derivative (higher_partial [j] f) (at x) h +
                (l h)$j % higher_partial [j] f x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^M` THEN
    ASM_SIMP_TAC[VSUM_ADD; FINITE_NUMSEG];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^M. ((l:real^M->real^M) z)$j`;
                 `\h:real^M. ((l:real^M->real^M) h)$j`;
                 `higher_partial [j] (f:real^M->real^N)`;
                 `frechet_derivative (higher_partial [j]
                    (f:real^M->real^N)) (at x)`;
                 `x:real^M`] HAS_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    MP_TAC(ISPECL [`l:real^M->real^M`; `\x:real^M. lift(x$j)`]
      LINEAR_COMPOSE) THEN
    ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; o_DEF];
    REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The commutator of the derivatives along two linear vector fields l and m  *)
(* is the derivative along the commutator field: with D_l f = Df(z)(l z),    *)
(* D_m(D_l f) - D_l(D_m f) = Df(l(m x)) - Df(m(l x)). The second derivative  *)
(* is symmetric by HIGHER_PARTIAL_SWAP.                                      *)
(* ------------------------------------------------------------------------- *)

let FRECHET_DERIVATIVE_LINEAR_FIELDS_COMMUTATOR = prove
 (`!(f:real^M->real^N) (l:real^M->real^M) (m:real^M->real^M) s x.
     open s /\ smooth_on s f /\ linear l /\ linear m /\ x IN s
     ==> frechet_derivative (\z. frechet_derivative f (at z) (l z)) (at x)
           (m x) -
         frechet_derivative (\z. frechet_derivative f (at z) (m z)) (at x)
           (l x) =
         frechet_derivative f (at x) (l(m x)) -
         frechet_derivative f (at x) (m(l x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `l:real^M->real^M`; `s:real^M->bool`;
                 `x:real^M`] HAS_DERIVATIVE_FRECHET_DERIVATIVE_LINEAR_FIELD)
  THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `m:real^M->real^M`; `s:real^M->bool`;
                 `x:real^M`] HAS_DERIVATIVE_FRECHET_DERIVATIVE_LINEAR_FIELD)
  THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(VECTOR_ARITH
   `a:real^N = b ==> (a + c) - (b + d) = c - d`) THEN
  SUBGOAL_THEN
   `!j (v:real^M).
      1 <= j /\ j <= dimindex(:M)
      ==> frechet_derivative (higher_partial [j] (f:real^M->real^N))
            (at x) v =
          vsum(1..dimindex(:M)) (\i. v$i % higher_partial [i;j] f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. higher_partial [i;j] (f:real^M->real^N) =
          higher_partial [i] (higher_partial [j] f)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM HIGHER_PARTIAL_APPEND; APPEND];
      ALL_TAC] THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum(1..dimindex(:M))
      (\j. vsum(1..dimindex(:M))
             (\i. (((l:real^M->real^M) x)$j * ((m:real^M->real^M) x)$i) %
                  higher_partial [i;j] (f:real^M->real^N) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM VSUM_LMUL; FINITE_NUMSEG; VECTOR_MUL_ASSOC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_LMUL; FINITE_NUMSEG; VECTOR_MUL_ASSOC] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [REAL_MUL_SYM] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC HIGHER_PARTIAL_SWAP THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of smooth functions.                                          *)
(* ------------------------------------------------------------------------- *)

let SMOOTH_ON_VSUM = prove
 (`!(f:A->real^M->real^N) s k.
     open s /\ FINITE k /\ (!a. a IN k ==> smooth_on s (f a))
     ==> smooth_on s (\x. vsum k (\a. f a x))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `open(s:real^M->bool)` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`k:A->bool`,`k:A->bool`) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY] THEN
    MATCH_MP_TAC SMOOTH_ON_CONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `k:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_on s (\x:real^M. vsum k (\a:A. (f:A->real^M->real^N) a x))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `(f:A->real^M->real^N) b`;
                 `\x:real^M. vsum k (\a:A. (f:A->real^M->real^N) a x)`]
           SMOOTH_ON_ADD) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An invariance that holds on a set of functions holds on its complex       *)
(* function span.                                                            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_INVARIANT = prove
 (`!(s:(X->complex)->bool) (a:X->X) (d:X->bool).
     (!f x. f IN s /\ x IN d ==> f(a x) = f x)
     ==> !f x. f IN complex_function_span s /\ x IN d ==> f(a x) = f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  UNDISCH_TAC
   `!(f:X->complex) x. f IN s /\ x IN d ==> f((a:X->X) x) = f x` THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A matrix with a right inverse is in the general linear group.             *)
(* ------------------------------------------------------------------------- *)

let IN_GENERAL_LINEAR_GROUP_RIGHT_INVERSE = prove
 (`!(r:A ring) (m:A^N^N) (m':A^N^N).
     ring_matrix r m /\ ring_matrix r m' /\
     ring_matrix_mul r m m' = ring_matrix_1 r
     ==> m IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_unit;
                  RING_MATRIX_DET] THEN
  EXISTS_TAC `ring_matrix_det r (m':A^N^N)` THEN
  REWRITE_TAC[RING_MATRIX_DET] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`; `m':A^N^N`] RING_MATRIX_DET_MUL) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* A sum weighted by the components of a basis vector.                       *)
(* ------------------------------------------------------------------------- *)

let VSUM_BASIS_COMPONENT_MUL = prove
 (`!(f:num->real^N) i.
     1 <= i /\ i <= dimindex(:M)
     ==> vsum (1..dimindex(:M)) (\j. (basis i:real^M)$j % f j) = f i`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (1..dimindex(:M))
         (\j. if j = i then (f:num->real^N) i else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[BASIS_COMPONENT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LZERO];
    ASM_REWRITE_TAC[VSUM_DELTA; IN_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* The affine form of the real coordinates of a complex number.              *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_AFFINE_COORDINATES = prove
 (`!a b c d t. complex(a + t * b,c + t * d) =
               complex(a,c) + Cx t * complex(b,d)`,
  REWRITE_TAC[COMPLEX_EQ; complex_add; complex_mul; CX_DEF; RE; IM] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The operators in a chart. A function q on a set of points, a chart cm     *)
(* from real^N, flows a t p; if cm carries a curve through z with velocity v *)
(* to t |-> a t (cm z), the derivative of q along the flow at cm z is the    *)
(* Frechet derivative of q o cm at z applied to v.                           *)
(* ========================================================================= *)

let LSKC_DZ_CHART = prove
 (lskc_tm
  `!(q:A->complex) (cm:real^N->A) (a:real->A->A) (v:real^N) (z:real^N).
     crv cm a v z /\ (\x:real^N. q(cm x)) differentiable (at z)
     ==> dz (\t:real^1. q(a (drop t) (cm z))) = fd q cm z v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `cv:real^1->real^N` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`q:A->complex`; `\x:real^N. (q:A->complex)(cm x)`; `cm:real^N->A`;
    `\t:real^1. (a:real->A->A) (drop t) (cm(z:real^N))`; `z:real^N`;
    `cv:real^1->real^N`; `v:real^N`] CR_ADELIC_DD_CURVE_GENERIC) THEN
  ASM_REWRITE_TAC[]);;

(* A function that is constant along the flow has derivative 0 in the        *)
(* direction of the velocity.                                                *)

let LSKC_DZ_CHART_INVARIANT = prove
 (lskc_tm
  `!(q:A->complex) (cm:real^N->A) (a:real->A->A) (v:real^N) (z:real^N).
     crv cm a v z /\ (\x:real^N. q(cm x)) differentiable (at z) /\
     (!t:real. q(a t (cm z)) = q(cm z))
     ==> fd q cm z v = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:A->complex`; `cm:real^N->A`; `a:real->A->A`;
                 `v:real^N`; `z:real^N`] LSKC_DZ_CHART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[DIFFERENTIABLE_CONST; VECTOR_DERIVATIVE_CONST_AT;
              COMPLEX_VEC_0]);;

(* The derivative of a combination (f1 + c f2) / 2.                          *)

let LSKC_HAS_DERIVATIVE_DEL = prove
 (`!(f1:real^N->complex) (f2:real^N->complex) (c:complex) (y:real^N).
     f1 differentiable (at y) /\ f2 differentiable (at y)
     ==> ((\z. Cx(&1 / &2) * (f1 z + c * f2 z)) has_derivative
          (\h. Cx(&1 / &2) *
               (frechet_derivative f1 (at y) h +
                c * frechet_derivative f2 (at y) h))) (at y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(b:complex) (h:real^N->complex) (h':real^N->complex).
      (h has_derivative h') (at y)
      ==> ((\z. b * h z) has_derivative (\v. b * h' v)) (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real^N->complex`; `\z:complex. b * z`;
                   `h':real^N->complex`; `\z:complex. b * z`; `y:real^N`]
      DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF];
    ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS];
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS]]);;

(* The second derivatives: the derivative along a third flow of the          *)
(* combination del c a1 a2 q, for a function q that is smooth in the chart   *)
(* and flows a1, a2 that the chart carries to the linear fields v1, v2.      *)

let LSKC_DEL_DEL_CHART = prove
 (lskc_tm
  `!(q:A->complex) (cm:real^N->A) (u:real^N->bool) (c:complex)
    (a1:real->A->A) (a2:real->A->A) (a3:real->A->A)
    (v1:real^N->real^N) (v2:real^N->real^N) (w:real^N) (y:real^N).
     open u /\ smooth_on u (\x:real^N. q(cm x)) /\ y IN u /\
     linear v1 /\ linear v2 /\
     (!z. z IN u ==> crv cm a1 (v1 z) z) /\
     (!z. z IN u ==> crv cm a2 (v2 z) z) /\
     crv cm a3 w y
     ==> dz (\t:real^1. del c a1 a2 q (a3 (drop t) (cm y))) =
         Cx(&1 / &2) * (sd q cm v1 y w + c * sd q cm v2 y w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z:real^N. z IN u
               ==> (\x:real^N. (q:A->complex)(cm x)) differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `u:real^N->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm
    `!z:real^N. z IN u
       ==> del c (a1:real->A->A) a2 q (cm z) =
           Cx(&1 / &2) * (fd q cm z (v1 z) + c * fd q cm z (v2 z))`)
  (LABEL_TAC "first") THENL
   [X_GEN_TAC `z:real^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`q:A->complex`; `cm:real^N->A`; `a1:real->A->A`;
                   `(v1:real^N->real^N) z`; `z:real^N`] LSKC_DZ_CHART) THEN
    MP_TAC(ISPECL [`q:A->complex`; `cm:real^N->A`; `a2:real->A->A`;
                   `(v2:real^N->real^N) z`; `z:real^N`] LSKC_DZ_CHART) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm
    `!v:real^N->real^N.
       linear v
       ==> (\z:real^N. fd (q:A->complex) cm z (v z)) differentiable (at y)`)
  (LABEL_TAC "fdiff") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[differentiable] THEN
    MP_TAC(ISPECL [`\x:real^N. (q:A->complex)(cm x)`; `v:real^N->real^N`;
                   `u:real^N->bool`; `y:real^N`]
      HAS_DERIVATIVE_FRECHET_DERIVATIVE_LINEAR_FIELD) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm
    `((\x:real^N. del c (a1:real->A->A) a2 q (cm x)) has_derivative
      (\h:real^N. Cx(&1 / &2) * (sd q cm v1 y h + c * sd q cm v2 y h)))
     (at y)`)
  (LABEL_TAC "der") THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [lskc_tm
       `\z:real^N. Cx(&1 / &2) *
                   (fd (q:A->complex) cm z (v1 z) + c * fd q cm z (v2 z))`;
      `u:real^N->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real^N` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "first" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [lskc_tm `\z:real^N. fd (q:A->complex) cm z (v1 z)`;
        lskc_tm `\z:real^N. fd (q:A->complex) cm z (v2 z)`;
        `c:complex`; `y:real^N`] LSKC_HAS_DERIVATIVE_DEL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "der" (ASSUME_TAC o MATCH_MP HAS_DERIVATIVE_IMP_DIFFERENTIABLE) THEN
  MP_TAC(ISPECL
   [lskc_tm `\p:A. del c (a1:real->A->A) a2 q p`; `cm:real^N->A`;
    `a3:real->A->A`; `w:real^N`; `y:real^N`] LSKC_DZ_CHART) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "der" (SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The equality in a chart. Six flows with linear fields vh, vih, ve, vie,   *)
(* vf, vif (the directions H, iH, E, iE, F, iF) and a function q that is     *)
(* smooth in the chart and constant along the flows of iH, E - F and i(E +   *)
(* F) (the Lie algebra of SU(2)). Then the Casimir combination with the      *)
(* constant c is the one with --c. Proof: with del_Z = (D_Z + c D_iZ) / 2    *)
(* the first derivatives satisfy D_iH q = 0, D_F q = D_E q, D_iF q =         *)
(* --(D_iE q); the fields of H and iH, and of E and iE, commute, so that     *)
(* the terms that are linear in c cancel.                                    *)
(* ========================================================================= *)

let LSKC_K3_FIRST = prove
 (lskc_tm
  `!(q:A->complex) (cm:real^N->A) (u:real^N->bool)
    (aih:real->A->A) (ar:real->A->A) (ak:real->A->A)
    (vih:real^N->real^N) (ve:real^N->real^N) (vie:real^N->real^N)
    (vf:real^N->real^N) (vif:real^N->real^N).
     open u /\ smooth_on u (\x:real^N. q(cm x)) /\
     (!z. z IN u ==> crv cm aih (vih z) z) /\
     (!z. z IN u ==> crv cm ar (ve z - vf z) z) /\
     (!z. z IN u ==> crv cm ak (vie z + vif z) z) /\
     (!z t. z IN u ==> q(aih t (cm z)) = q(cm z)) /\
     (!z t. z IN u ==> q(ar t (cm z)) = q(cm z)) /\
     (!z t. z IN u ==> q(ak t (cm z)) = q(cm z))
     ==> (!z. z IN u ==> fd q cm z (vih z) = Cx(&0)) /\
         (!z. z IN u ==> fd q cm z (vf z) = fd q cm z (ve z)) /\
         (!z. z IN u ==> fd q cm z (vif z) = --(fd q cm z (vie z)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z:real^N. z IN u
               ==> (\x:real^N. (q:A->complex)(cm x)) differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `u:real^N->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:real^N. z IN u
               ==> linear(frechet_derivative
                            (\x:real^N. (q:A->complex)(cm x)) (at z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `z:real^N` THEN DISCH_TAC THENL
   [MATCH_MP_TAC LSKC_DZ_CHART_INVARIANT THEN
    EXISTS_TAC `aih:real->A->A` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`q:A->complex`; `cm:real^N->A`; `ar:real->A->A`;
                   `(ve:real^N->real^N) z - vf z`; `z:real^N`]
      LSKC_DZ_CHART_INVARIANT) THEN
    ASM_SIMP_TAC[LINEAR_SUB] THEN CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL [`q:A->complex`; `cm:real^N->A`; `ak:real->A->A`;
                   `(vie:real^N->real^N) z + vif z`; `z:real^N`]
      LSKC_DZ_CHART_INVARIANT) THEN
    ASM_SIMP_TAC[LINEAR_ADD] THEN CONV_TAC COMPLEX_RING]);;

let LSKC_K3_SECOND = prove
 (lskc_tm
  `!(q:A->complex) (cm:real^N->A) (u:real^N->bool)
    (vh:real^N->real^N) (vih:real^N->real^N) (ve:real^N->real^N)
    (vie:real^N->real^N) (vf:real^N->real^N) (vif:real^N->real^N)
    (y:real^N).
     open u /\ smooth_on u (\x:real^N. q(cm x)) /\ y IN u /\
     linear vh /\ linear vih /\ linear ve /\ linear vie /\
     (!z. vh(vih z) = vih(vh z)) /\ (!z. ve(vie z) = vie(ve z)) /\
     (!z. z IN u ==> fd q cm z (vih z) = Cx(&0)) /\
     (!z. z IN u ==> fd q cm z (vf z) = fd q cm z (ve z)) /\
     (!z. z IN u ==> fd q cm z (vif z) = --(fd q cm z (vie z)))
     ==> (!w. sd q cm vih y w = Cx(&0)) /\
         (!w. sd q cm vf y w = sd q cm ve y w) /\
         (!w. sd q cm vif y w = --(sd q cm vie y w)) /\
         sd q cm vh y (vih y) = Cx(&0) /\
         sd q cm ve y (vie y) = sd q cm vie y (ve y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   (lskc_tm `!w:real^N. sd (q:A->complex) cm vih y w = Cx(&0)`)
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [lskc_tm `\z:real^N. fd (q:A->complex) cm z (vih z)`;
      `\z:real^N. Cx(&0)`; `u:real^N->bool`; `y:real^N`]
     FRECHET_DERIVATIVE_TRANSFORM_OPEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FRECHET_DERIVATIVE_CONST_AT; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm `!w:real^N. sd (q:A->complex) cm vf y w = sd q cm ve y w`)
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [lskc_tm `\z:real^N. fd (q:A->complex) cm z (vf z)`;
      lskc_tm `\z:real^N. fd (q:A->complex) cm z (ve z)`;
      `u:real^N->bool`; `y:real^N`]
     FRECHET_DERIVATIVE_TRANSFORM_OPEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm
     `!w:real^N. sd (q:A->complex) cm vif y w = --(sd q cm vie y w)`)
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [lskc_tm `\z:real^N. fd (q:A->complex) cm z (vif z)`;
      lskc_tm `\z:real^N. --(fd (q:A->complex) cm z (vie z))`;
      `u:real^N->bool`; `y:real^N`]
     FRECHET_DERIVATIVE_TRANSFORM_OPEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\x:real^N. (q:A->complex)(cm x)`; `vie:real^N->real^N`;
                   `u:real^N->bool`; `y:real^N`]
      HAS_DERIVATIVE_FRECHET_DERIVATIVE_LINEAR_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP FRECHET_DERIVATIVE_AT th) THEN
      MP_TAC(MATCH_MP FRECHET_DERIVATIVE_AT
              (MATCH_MP HAS_DERIVATIVE_NEG th))) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL [`\x:real^N. (q:A->complex)(cm x)`; `vh:real^N->real^N`;
                   `vih:real^N->real^N`; `u:real^N->bool`; `y:real^N`]
      FRECHET_DERIVATIVE_LINEAR_FIELDS_COMMUTATOR) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_SUB_RZERO];
    MP_TAC(ISPECL [`\x:real^N. (q:A->complex)(cm x)`; `ve:real^N->real^N`;
                   `vie:real^N->real^N`; `u:real^N->bool`; `y:real^N`]
      FRECHET_DERIVATIVE_LINEAR_FIELDS_COMMUTATOR) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_SUB_0]]);;

let LSKC_K3_CHART = prove
 (lskc_tm
  `!(q:A->complex) (cm:real^N->A) (u:real^N->bool) (c:complex)
    (ah:real->A->A) (aih:real->A->A) (ae:real->A->A) (aie:real->A->A)
    (af:real->A->A) (aif:real->A->A) (ar:real->A->A) (ak:real->A->A)
    (vh:real^N->real^N) (vih:real^N->real^N) (ve:real^N->real^N)
    (vie:real^N->real^N) (vf:real^N->real^N) (vif:real^N->real^N)
    (y:real^N).
     open u /\ smooth_on u (\x:real^N. q(cm x)) /\ y IN u /\
     linear vh /\ linear vih /\ linear ve /\ linear vie /\
     linear vf /\ linear vif /\
     (!z. vh(vih z) = vih(vh z)) /\ (!z. ve(vie z) = vie(ve z)) /\
     (!z. z IN u ==> crv cm ah (vh z) z) /\
     (!z. z IN u ==> crv cm aih (vih z) z) /\
     (!z. z IN u ==> crv cm ae (ve z) z) /\
     (!z. z IN u ==> crv cm aie (vie z) z) /\
     (!z. z IN u ==> crv cm af (vf z) z) /\
     (!z. z IN u ==> crv cm aif (vif z) z) /\
     (!z. z IN u ==> crv cm ar (ve z - vf z) z) /\
     (!z. z IN u ==> crv cm ak (vie z + vif z) z) /\
     (!z t. z IN u ==> q(aih t (cm z)) = q(cm z)) /\
     (!z t. z IN u ==> q(ar t (cm z)) = q(cm z)) /\
     (!z t. z IN u ==> q(ak t (cm z)) = q(cm z))
     ==> cas c ah aih ae aie af aif q (cm y) =
         cas (--c) ah aih ae aie af aif q (cm y)`,
  let dd_tac a1 a2 a3 v1 v2 w =
    MP_TAC(ISPECL
     [`q:A->complex`; `cm:real^N->A`; `u:real^N->bool`; `b:complex`;
      a1; a2; a3; v1; v2; w; `y:real^N`] LSKC_DEL_DEL_CHART) THEN
    ASM_SIMP_TAC[] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`q:A->complex`; `cm:real^N->A`; `u:real^N->bool`; `aih:real->A->A`;
    `ar:real->A->A`; `ak:real->A->A`; `vih:real^N->real^N`;
    `ve:real^N->real^N`; `vie:real^N->real^N`; `vf:real^N->real^N`;
    `vif:real^N->real^N`] LSKC_K3_FIRST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:A->complex`; `cm:real^N->A`; `u:real^N->bool`; `vh:real^N->real^N`;
    `vih:real^N->real^N`; `ve:real^N->real^N`; `vie:real^N->real^N`;
    `vf:real^N->real^N`; `vif:real^N->real^N`; `y:real^N`]
   LSKC_K3_SECOND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^N. (q:A->complex)(cm x)) differentiable (at (y:real^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `u:real^N->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm `fd (q:A->complex) cm (y:real^N) (vih y) = Cx(&0)`)
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm
    `(!b. dz (\t:real^1. del b (ah:real->A->A) aih q
                           (ah (drop t) (cm (y:real^N)))) =
          Cx(&1 / &2) *
          (sd q cm vh y (vh y) + b * sd q cm vih y (vh y))) /\
     (!b. dz (\t:real^1. del b (ah:real->A->A) aih q
                           (aih (drop t) (cm y))) =
          Cx(&1 / &2) *
          (sd q cm vh y (vih y) + b * sd q cm vih y (vih y))) /\
     (!b. dz (\t:real^1. del b (af:real->A->A) aif q
                           (ae (drop t) (cm y))) =
          Cx(&1 / &2) *
          (sd q cm vf y (ve y) + b * sd q cm vif y (ve y))) /\
     (!b. dz (\t:real^1. del b (af:real->A->A) aif q
                           (aie (drop t) (cm y))) =
          Cx(&1 / &2) *
          (sd q cm vf y (vie y) + b * sd q cm vif y (vie y))) /\
     (!b. del b (ah:real->A->A) aih q (cm y) =
          Cx(&1 / &2) * (fd q cm y (vh y) + b * fd q cm y (vih y)))`)
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `b:complex` THENL
     [dd_tac `ah:real->A->A` `aih:real->A->A` `ah:real->A->A`
             `vh:real^N->real^N` `vih:real^N->real^N`
             `(vh:real^N->real^N) y`;
      dd_tac `ah:real->A->A` `aih:real->A->A` `aih:real->A->A`
             `vh:real^N->real^N` `vih:real^N->real^N`
             `(vih:real^N->real^N) y`;
      dd_tac `af:real->A->A` `aif:real->A->A` `ae:real->A->A`
             `vf:real^N->real^N` `vif:real^N->real^N`
             `(ve:real^N->real^N) y`;
      dd_tac `af:real->A->A` `aif:real->A->A` `aie:real->A->A`
             `vf:real^N->real^N` `vif:real^N->real^N`
             `(vie:real^N->real^N) y`;
      MP_TAC(ISPECL [`q:A->complex`; `cm:real^N->A`; `ah:real->A->A`;
                     `(vh:real^N->real^N) y`; `y:real^N`] LSKC_DZ_CHART) THEN
      MP_TAC(ISPECL [`q:A->complex`; `cm:real^N->A`; `aih:real->A->A`;
                     `(vih:real^N->real^N) y`; `y:real^N`] LSKC_DZ_CHART) THEN
      ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The curves of GL2(C) in the coordinates real^8. For the six curves of     *)
(* the Casimir operators and the two curves mr, mk in SU(2): the product     *)
(* mat8 z * m t (right) and m(--t) * mat8 z (left) is mat8 of a curve        *)
(* through z whose velocity at 0 is a linear field of z.                     *)
(* ========================================================================= *)

let LSKC_LINEAR_FIELDS = prove
 (lskc_tm
  `linear rvh /\ linear rvih /\ linear rve /\ linear rvie /\
   linear rvf /\ linear rvif /\
   linear lvh /\ linear lvih /\ linear lve /\ linear lvie /\
   linear lvf /\ linear lvif`,
  SIMP_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
           VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let LSKC_FIELDS_COMMUTE = prove
 (lskc_tm
  `(!z:real^8. rvh(rvih z) = rvih(rvh z)) /\
   (!z:real^8. rve(rvie z) = rvie(rve z)) /\
   (!z:real^8. lvh(lvih z) = lvih(lvh z)) /\
   (!z:real^8. lve(lvie z) = lvie(lve z))`,
  SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
  REAL_ARITH_TAC);;

(* The tactic for a curve lemma: the curve, then the value at 0, the         *)
(* velocity (componentwise, by REAL_DIFF_TAC) and the matrix identity (by    *)
(* real and imaginary parts).                                                *)

let LSKC_CURVE_TAC cv : tactic =
  EXISTS_TAC cv THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
             LIFT_DROP] THEN
    REWRITE_TAC[REAL_EXP_0; REAL_NEG_0; SIN_0; COS_0] THEN
    REPEAT CONJ_TAC THEN REAL_ARITH_TAC;
    ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
                VECTOR_SUB_COMPONENT; VECTOR_ADD_COMPONENT] THEN
    REPEAT CONJ_TAC THEN CR_ADELIC_LIFT_VD8_TAC;
    GEN_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             VECTOR_8_LOCAL] THEN
    REWRITE_TAC[CR_ADELIC_CEXP_COMPLEX_FORMS] THEN
    REWRITE_TAC[CX_DEF; ii; complex_mul; complex_add; RE; IM] THEN
    REWRITE_TAC[RING_MAT2_EQ; COMPLEX_EQ; RE; IM] THEN
    REWRITE_TAC[REAL_NEG_NEG; COS_NEG; SIN_NEG] THEN
    REPEAT CONJ_TAC THEN REAL_ARITH_TAC];;

(* The left curves t |-> m(--t) * mat8 z.                                    *)

let LSKC_LEFT_CURVES = prove
 (lskc_tm
  `(!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative lvh z) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (mh(--(drop t))) (mat8 z) =
                   mat8(cv t))) /\
   (!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative lvih z) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (mih(--(drop t))) (mat8 z) =
                   mat8(cv t))) /\
   (!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative lve z) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (me(--(drop t))) (mat8 z) =
                   mat8(cv t))) /\
   (!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative lvie z) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (mie(--(drop t))) (mat8 z) =
                   mat8(cv t))) /\
   (!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative lvf z) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (mf(--(drop t))) (mat8 z) =
                   mat8(cv t))) /\
   (!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative lvif z) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (mif(--(drop t))) (mat8 z) =
                   mat8(cv t))) /\
   (!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative (lve z - lvf z)) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (mr(--(drop t))) (mat8 z) =
                   mat8(cv t))) /\
   (!z:real^8. ?cv:real^1->real^8.
       cv(lift(&0)) = z /\
       (cv has_vector_derivative (lvie z + lvif z)) (at (lift(&0))) /\
       (!t:real^1. ring_matrix_mul complex_ring (mk(--(drop t))) (mat8 z) =
                   mat8(cv t)))`,
  REPEAT CONJ_TAC THEN X_GEN_TAC `z:real^8` THENL
   [LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1 * exp(--(drop t));
                         z$2 * exp(--(drop t));
                         z$3 * exp(--(drop t)); z$4 * exp(--(drop t));
                         z$5 * exp(drop t); z$6 * exp(drop t);
                         z$7 * exp(drop t); z$8 * exp(drop t)]:real^8)`;
    LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1 * cos(drop t) + z$2 * sin(drop t);
                         z$2 * cos(drop t) - z$1 * sin(drop t);
                         z$3 * cos(drop t) + z$4 * sin(drop t);
                         z$4 * cos(drop t) - z$3 * sin(drop t);
                         z$5 * cos(drop t) - z$6 * sin(drop t);
                         z$6 * cos(drop t) + z$5 * sin(drop t);
                         z$7 * cos(drop t) - z$8 * sin(drop t);
                         z$8 * cos(drop t) + z$7 * sin(drop t)]:real^8)`;
    LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1 - z$5 * drop t; z$2 - z$6 * drop t;
                         z$3 - z$7 * drop t; z$4 - z$8 * drop t;
                         z$5; z$6; z$7; z$8]:real^8)`;
    LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1 + z$6 * drop t; z$2 - z$5 * drop t;
                         z$3 + z$8 * drop t; z$4 - z$7 * drop t;
                         z$5; z$6; z$7; z$8]:real^8)`;
    LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1; z$2; z$3; z$4;
                         z$5 - z$1 * drop t; z$6 - z$2 * drop t;
                         z$7 - z$3 * drop t; z$8 - z$4 * drop t]:real^8)`;
    LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1; z$2; z$3; z$4;
                         z$5 + z$2 * drop t; z$6 - z$1 * drop t;
                         z$7 + z$4 * drop t; z$8 - z$3 * drop t]:real^8)`;
    LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1 * cos(drop t) - z$5 * sin(drop t);
                         z$2 * cos(drop t) - z$6 * sin(drop t);
                         z$3 * cos(drop t) - z$7 * sin(drop t);
                         z$4 * cos(drop t) - z$8 * sin(drop t);
                         z$1 * sin(drop t) + z$5 * cos(drop t);
                         z$2 * sin(drop t) + z$6 * cos(drop t);
                         z$3 * sin(drop t) + z$7 * cos(drop t);
                         z$4 * sin(drop t) + z$8 * cos(drop t)]:real^8)`;
    LSKC_CURVE_TAC
     `\t:real^1. (vector[(z:real^8)$1 * cos(drop t) + z$6 * sin(drop t);
                         z$2 * cos(drop t) - z$5 * sin(drop t);
                         z$3 * cos(drop t) + z$8 * sin(drop t);
                         z$4 * cos(drop t) - z$7 * sin(drop t);
                         z$5 * cos(drop t) + z$2 * sin(drop t);
                         z$6 * cos(drop t) - z$1 * sin(drop t);
                         z$7 * cos(drop t) + z$4 * sin(drop t);
                         z$8 * cos(drop t) - z$3 * sin(drop t)]:real^8)`]);;

(* The curves mih, mr and mk lie in SU(2).                                   *)

let LSKC_SU2_CURVES = prove
 (lskc_tm
  `(!t:real. complex_row_isometry (mih t) /\
             ring_matrix_det complex_ring (mih t) = Cx(&1)) /\
   (!t:real. complex_row_isometry (mr t) /\
             ring_matrix_det complex_ring (mr t) = Cx(&1)) /\
   (!t:real. complex_row_isometry (mk t) /\
             ring_matrix_det complex_ring (mk t) = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_OF_ROWS) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[CR_ADELIC_CEXP_COMPLEX_FORMS] THEN
  REWRITE_TAC[COMPLEX_EQ; complex_mul; complex_add; complex_sub;
              complex_neg; cnj; CX_DEF; ii; RE; IM] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

(* ========================================================================= *)
(* The inclusion of complex 2 x 2 matrices at a complex place w of a number  *)
(* field k: arch_gl_incl_at k w into the matrices over the adeles and its    *)
(* infinite part arch_inf_gl_incl_at k w. Both are multiplicative on all     *)
(* matrices and map invertible matrices to invertible ones. (The first       *)
(* three lemmas are local lemmas of ARCH_FLOW_AT_COMPLEX_ADD in              *)
(* FLT/archcomplex.ml, restated; the proofs are copied.)                     *)
(* ========================================================================= *)

let LSKC_COMPLEX_PLACE_EMBEDDING = prove
 (`!(k:A ring) (w:A->real).
     w IN complex_infinite_places k
     ==> infinite_place_embedding k w IN complex_embeddings k /\
         ~(RESTRICTION (ring_carrier k)
             (cnj o infinite_place_embedding k w) =
           infinite_place_embedding k w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `infinite_place_embedding (k:A ring) (w:A->real) IN
                complex_embeddings k` ASSUME_TAC THENL
   [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[real_embeddings; IN_ELIM_THM; REAL_CNJ] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM]);;

let LSKC_ARCH_GL_INCL_AT_RING_MATRIX = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
     w IN complex_infinite_places k
     ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
  let hc = prove
   (`!(k:A ring) (e:A->complex) (s:A->complex) (a:complex) (d:complex).
          e IN complex_embeddings k /\
          ~(RESTRICTION (ring_carrier k) (cnj o e) = e) /\
          s IN complex_embeddings k /\ cnj d = d
          ==> (if RESTRICTION (ring_carrier k) (cnj o s) = e then a
               else if RESTRICTION (ring_carrier k) (cnj o s) =
                       RESTRICTION (ring_carrier k) (cnj o e)
               then cnj a else d) =
              cnj(if s = e then a
                  else if s = RESTRICTION (ring_carrier k) (cnj o e)
                  then cnj a else d)`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `s:A->complex = e` THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
    ASM_CASES_TAC
     `s = RESTRICTION (ring_carrier k) (cnj o (e:A->complex))` THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CNJ] THEN
    SUBGOAL_THEN
     `~(RESTRICTION (ring_carrier k) (cnj o s) = (e:A->complex)) /\
      ~(RESTRICTION (ring_carrier k) (cnj o s) =
        RESTRICTION (ring_carrier k) (cnj o (e:A->complex)))`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKC_COMPLEX_PLACE_EMBEDDING) THEN
  SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
           IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
           RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    MATCH_MP_TAC hc THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]);;

let LSKC_ARCH_GL_INCL_AT_MUL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (c':complex^2^2).
     w IN complex_infinite_places k
     ==> arch_gl_incl_at k w (ring_matrix_mul complex_ring c c') =
         ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w c)
                                        (arch_gl_incl_at k w c')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKC_COMPLEX_PLACE_EMBEDDING) THEN
  SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(infinite_place_embedding (k:A ring) (w:A->real) =
      RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; LSKC_ARCH_GL_INCL_AT_RING_MATRIX] THEN
  REWRITE_TAC[arch_gl_incl_at] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING;
              COMPLEX_RING_CLAUSES;
              PAIR_EQ; RESTRICTION_EXTENSION; ARITH_EQ] THEN
  ASM_SIMP_TAC[RESTRICTION; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1;
               RING_MATRIX_MUL_2; COMPLEX_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL] THEN CONV_TAC COMPLEX_RING);;

let LSKC_ARCH_GL_INCL_AT_1 = prove
 (`!(k:A ring) (w:A->real).
     arch_gl_incl_at k w (ring_matrix_1 complex_ring) =
     ring_matrix_1 (adele_ring k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `ArchDirComplex_H`]
    ARCH_FLOW_AT_COMPLEX_ZERO) THEN
  REWRITE_TAC[arch_flow_at_complex; arch_complex_gl_at;
              ARCH_FLOW_MATRIX_COMPLEX_ZERO]);;

(* The infinite part is the entrywise first projection.                      *)

let LSKC_ARCH_INF_GL_INCL_AT_MAP = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
     arch_inf_gl_incl_at k w c = ring_matrix_map FST (arch_gl_incl_at k w c)`,
  REWRITE_TAC[arch_inf_gl_incl_at; ring_matrix_map]);;

let LSKC_ARCH_INF_GL_INCL_AT_RING_MATRIX = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
     w IN complex_infinite_places k
     ==> ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k w c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LSKC_ARCH_INF_GL_INCL_AT_MAP] THEN
  MATCH_MP_TAC RING_MATRIX_MAP THEN
  EXISTS_TAC `adele_ring (k:A ring)` THEN
  ASM_SIMP_TAC[LSKC_ARCH_GL_INCL_AT_RING_MATRIX] THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]);;

let LSKC_ARCH_INF_GL_INCL_AT_MUL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (c':complex^2^2).
     w IN complex_infinite_places k
     ==> arch_inf_gl_incl_at k w (ring_matrix_mul complex_ring c c') =
         ring_matrix_mul (infinite_adele_ring k)
           (arch_inf_gl_incl_at k w c) (arch_inf_gl_incl_at k w c')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LSKC_ARCH_INF_GL_INCL_AT_MAP] THEN
  ASM_SIMP_TAC[LSKC_ARCH_GL_INCL_AT_MUL] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  ASM_SIMP_TAC[LSKC_ARCH_GL_INCL_AT_RING_MATRIX] THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]);;

let LSKC_ARCH_INF_GL_INCL_AT_1 = prove
 (`!(k:A ring) (w:A->real).
     arch_inf_gl_incl_at k w (ring_matrix_1 complex_ring) =
     ring_matrix_1 (infinite_adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LSKC_ARCH_INF_GL_INCL_AT_MAP; LSKC_ARCH_GL_INCL_AT_1] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]);;

let LSKC_ARCH_INF_GL_INCL_AT_IN_GL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
     w IN complex_infinite_places k /\
     ~(ring_matrix_det complex_ring c = Cx(&0))
     ==> arch_inf_gl_incl_at k w c IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IN_GENERAL_LINEAR_GROUP_RIGHT_INVERSE THEN
  EXISTS_TAC
   `arch_inf_gl_incl_at (k:A ring) w
      (ring_matrix_inv complex_ring (c:complex^2^2))` THEN
  ASM_SIMP_TAC[LSKC_ARCH_INF_GL_INCL_AT_RING_MATRIX;
               GSYM LSKC_ARCH_INF_GL_INCL_AT_MUL] THEN
  SUBGOAL_THEN
   `ring_matrix_mul complex_ring (c:complex^2^2)
      (ring_matrix_inv complex_ring c) = ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_RINV THEN
    ASM_SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                 IN_UNIV; ring_matrix];
    REWRITE_TAC[LSKC_ARCH_INF_GL_INCL_AT_1]]);;

(* ========================================================================= *)
(* The left chart at a complex place: z |-> arch_inf_gl_incl_at k w (mat8 z) *)
(* * x on GL2 of the infinite adeles. It is affine in z, maps the invertible *)
(* coordinates continuously into GL2, and an archimedean test factor is      *)
(* smooth in it (the family of the test factor, composed with the chart, is  *)
(* closed under the partial derivatives; C1 criterion).                      *)
(* ========================================================================= *)

(* The entries at a complex embedding s.                                     *)

let LSKC_ARCH_INF_GL_INCL_AT_ENTRY = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (s:A->complex).
     s IN complex_embeddings k
     ==> ((arch_inf_gl_incl_at k w c)$1$1) s =
         (if s = infinite_place_embedding k w then c$1$1
          else if s = RESTRICTION (ring_carrier k)
                        (cnj o infinite_place_embedding k w)
          then cnj(c$1$1) else Cx(&1)) /\
         ((arch_inf_gl_incl_at k w c)$1$2) s =
         (if s = infinite_place_embedding k w then c$1$2
          else if s = RESTRICTION (ring_carrier k)
                        (cnj o infinite_place_embedding k w)
          then cnj(c$1$2) else Cx(&0)) /\
         ((arch_inf_gl_incl_at k w c)$2$1) s =
         (if s = infinite_place_embedding k w then c$2$1
          else if s = RESTRICTION (ring_carrier k)
                        (cnj o infinite_place_embedding k w)
          then cnj(c$2$1) else Cx(&0)) /\
         ((arch_inf_gl_incl_at k w c)$2$2) s =
         (if s = infinite_place_embedding k w then c$2$2
          else if s = RESTRICTION (ring_carrier k)
                        (cnj o infinite_place_embedding k w)
          then cnj(c$2$2) else Cx(&1))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA;
               DIMINDEX_2; ARITH; FST; RESTRICTION; ARITH_EQ]);;

let LSKC_INFINITE_ADELE_MATRIX_MUL_ENTRY = prove
 (`!(k:A ring) (m:((A->complex)->complex)^2^2)
    (n:((A->complex)->complex)^2^2) (s:A->complex).
     ring_matrix (infinite_adele_ring k) m /\
     ring_matrix (infinite_adele_ring k) n /\
     s IN complex_embeddings k
     ==> ((ring_matrix_mul (infinite_adele_ring k) m n)$1$1) s =
         (m$1$1) s * (n$1$1) s + (m$1$2) s * (n$2$1) s /\
         ((ring_matrix_mul (infinite_adele_ring k) m n)$1$2) s =
         (m$1$1) s * (n$1$2) s + (m$1$2) s * (n$2$2) s /\
         ((ring_matrix_mul (infinite_adele_ring k) m n)$2$1) s =
         (m$2$1) s * (n$1$1) s + (m$2$2) s * (n$2$1) s /\
         ((ring_matrix_mul (infinite_adele_ring k) m n)$2$2) s =
         (m$2$1) s * (n$1$2) s + (m$2$2) s * (n$2$2) s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
  REWRITE_TAC[INFINITE_ADELE_RING] THEN ASM_SIMP_TAC[RESTRICTION]);;

(* An infinite adele is a restriction iff the values agree.                  *)

let LSKC_INFINITE_ADELE_EQ_RESTRICTION = prove
 (`!(k:A ring) a (f:(A->complex)->complex).
     a IN ring_carrier(infinite_adele_ring k)
     ==> (a = RESTRICTION (complex_embeddings k) f <=>
          !s. s IN complex_embeddings k ==> a s = f s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INFINITE_ADELE_EXTENSIONAL) THEN
  SIMP_TAC[IN]);;

(* The chart is affine: the line through z in the direction b goes to the    *)
(* line through the chart value in the direction chu k w x b.                *)

let LSKC_LEFT_CHART_LINE = prove
 (lskc_tm
  `!(k:A ring) (w:A->real) (x:((A->complex)->complex)^2^2)
    (z:real^8) (b:real^8) (t:real).
     w IN complex_infinite_places k /\
     ring_matrix (infinite_adele_ring k) x
     ==> chl k w x (z + t % b) = lin k (chl k w x z) (chu k w x b) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c:complex^2^2. ring_matrix (infinite_adele_ring (k:A ring))
                                (arch_inf_gl_incl_at k w c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LSKC_ARCH_INF_GL_INCL_AT_RING_MATRIX]; ALL_TAC] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH] THEN
  ASM_SIMP_TAC[LSKC_INFINITE_ADELE_EQ_RESTRICTION;
               RING_MATRIX_COMPONENT_IN_CARRIER; RING_MATRIX_MUL] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INFINITE_ADELE_RING_SUB; RESTRICTION;
               LSKC_INFINITE_ADELE_MATRIX_MUL_ENTRY;
               LSKC_ARCH_INF_GL_INCL_AT_ENTRY; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
              COMPLEX_AFFINE_COORDINATES] THEN
  REWRITE_TAC[GSYM CX_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX] THEN CONV_TAC COMPLEX_RING);;

(* The chart maps the invertible coordinates into GL2 of the infinite        *)
(* adeles, continuously.                                                     *)

let LSKC_LEFT_CHART_IN_GL = prove
 (lskc_tm
  `!(k:A ring) (w:A->real) (x:((A->complex)->complex)^2^2) (z:real^8).
     w IN complex_infinite_places k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     z IN gl8
     ==> chl k w x z IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
  ASM_SIMP_TAC[LSKC_ARCH_INF_GL_INCL_AT_IN_GL]);;

let LSKC_LEFT_CHART_CONTINUOUS = prove
 (lskc_tm
  `!(k:A ring) (w:A->real) (x:((A->complex)->complex)^2^2).
     w IN complex_infinite_places k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> continuous_map
          (subtopology euclidean gl8,
           general_linear_topology (infinite_adele_ring k)
                                   (infinite_adele_topology k))
          (\z:real^8. chl k w x z)`,
  let lin_tac =
    REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN; CONTINUOUS_ON_CONST] THEN
    TRY(MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        REWRITE_TAC[linear; cnj; COMPLEX_EQ; RE; IM; VECTOR_ADD_COMPONENT;
                    VECTOR_MUL_COMPONENT; RE_ADD; IM_ADD; COMPLEX_CMUL;
                    RE_MUL_CX; IM_MUL_CX] THEN
        REAL_ARITH_TAC) in
  let entry_tac =
    REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_COMPONENT_IN_CARRIER;
                   LSKC_ARCH_INF_GL_INCL_AT_RING_MATRIX];
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LSKC_ARCH_INF_GL_INCL_AT_ENTRY; RING_MAT2_COMPONENT] THEN
      ASM_CASES_TAC
       `(s:A->complex) = infinite_place_embedding k w` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC
       `(s:A->complex) =
        RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w)` THEN
      ASM_REWRITE_TAC[] THEN lin_tac] in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[K3X_TG; CONTINUOUS_MAP_CONST;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [RING_MAT2_EXPAND] THEN
  MATCH_MP_TAC SPM_CONTINUOUS_MAP_MAT2_IAR_GL THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [entry_tac; entry_tac; entry_tac; entry_tac;
    REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM;
                COMPLEX_RING_MATRIX_DET_MAT2] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LSKC_ARCH_INF_GL_INCL_AT_ENTRY; RING_MAT2_COMPONENT] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_EQ_0; COMPLEX_MUL_LID;
                    COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* A test factor is smooth in the chart.                                     *)

let LSKC_TEST_FACTOR_LEFT_CHART_SMOOTH = prove
 (lskc_tm
  `!(k:A ring) (w:A->real) (fa:((A->complex)->complex)^2^2->complex) x.
     w IN complex_infinite_places k /\ is_arch_test_factor k fa /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> smooth_on gl8 (\z:real^8. fa(chl k w x z))`,
  let qd = `q:((A->complex)->complex)^2^2->complex` in
  let in_tac = ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `d:(((A->complex)->complex)^2^2->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fam")) o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
  SUBGOAL_THEN
   (lskc_tm
    `!(q:((A->complex)->complex)^2^2->complex) (b:real^8).
        q IN d
        ==> continuous_map
              (general_linear_topology (infinite_adele_ring k)
                                       (infinite_adele_topology k),
               euclidean) q /\
            (!y. y IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
                 ==> (\t:real^1. q(lin k y (chu k w x b) (drop t)))
                     differentiable (at (lift(&0)))) /\
            (\y. vector_derivative
                   (\t:real^1. q(lin k y (chu k w x b) (drop t)))
                   (at (lift(&0)))) IN d`)
  (LABEL_TAC "famb") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC qd) THEN in_tac THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC (lskc_tm `chu (k:A ring) w x b`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_COMPONENT_IN_CARRIER THEN
    SIMP_TAC[ring_matrix; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SUB THEN
    SIMP_TAC[RING_MATRIX_COMPONENT_IN_CARRIER; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm
    `!q:((A->complex)->complex)^2^2->complex.
        q IN d
        ==> !z:real^8.
              z IN gl8
              ==> ((\z:real^8. q(chl k w x z)) has_derivative
                   (\h:real^8. vsum (1..dimindex(:8))
                      (\i. h$i %
                           vector_derivative
                             (\t:real^1. q(lin k (chl k w x z)
                                             (chu k w x (basis i)) (drop t)))
                             (at (lift(&0)))))) (at z)`)
  (LABEL_TAC "key") THENL
   [X_GEN_TAC qd THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [lskc_tm
       `\z:real^8. (q:((A->complex)->complex)^2^2->complex)
                   (chl (k:A ring) w x z)`;
      lskc_tm
       `\(i:num) (z:real^8).
           vector_derivative
             (\t:real^1. (q:((A->complex)->complex)^2^2->complex)
                         (lin (k:A ring) (chl k w x z)
                              (chu k w x (basis i)) (drop t)))
             (at (lift(&0)))`;
      lskc_tm `gl8`] CR_ADELIC_HAS_DERIVATIVE_CONTINUOUS_PARTIALS) THEN
    REWRITE_TAC[IS_OPEN_SET_OF_DET_NE_ZERO_COMPLEX] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `z:real^8`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LSKC_LEFT_CHART_LINE] THEN
      REWRITE_TAC[GSYM LIFT_NUM; GSYM VECTOR_DERIVATIVE_WORKS] THEN
      USE_THEN "famb" (MP_TAC o SPECL [qd; `basis i:real^8`]) THEN
      in_tac THEN
      DISCH_THEN(MP_TAC o SPEC (lskc_tm `chl (k:A ring) w x z`) o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[LSKC_LEFT_CHART_IN_GL];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
      SUBGOAL_THEN
       (lskc_tm
        `(\z:real^8.
            vector_derivative
              (\t:real^1. (q:((A->complex)->complex)^2^2->complex)
                          (lin (k:A ring) (chl k w x z)
                               (chu k w x (basis i)) (drop t)))
              (at (lift(&0)))) =
         (\y. vector_derivative
                (\t:real^1. q(lin k y (chu k w x (basis i)) (drop t)))
                (at (lift(&0)))) o
         (\z:real^8. chl k w x z)`)
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology k)
        :(((A->complex)->complex)^2^2)topology` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LSKC_LEFT_CHART_CONTINUOUS THEN ASM_REWRITE_TAC[];
        USE_THEN "famb" (MP_TAC o SPECL [qd; `basis i:real^8`]) THEN
        in_tac THEN
        DISCH_THEN(fun th -> USE_THEN "fam"
          (MP_TAC o C MATCH_MP (CONJUNCT2(CONJUNCT2 th)))) THEN
        SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC
   (lskc_tm
    `\h:real^8->complex.
        ?q:((A->complex)->complex)^2^2->complex.
           q IN d /\ h = (\z:real^8. q(chl (k:A ring) w x z))`) THEN
  REWRITE_TAC[IS_OPEN_SET_OF_DET_NE_ZERO_COMPLEX] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `fa:((A->complex)->complex)^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `h:real^8->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN qd (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON THEN
    X_GEN_TAC `z:real^8` THEN DISCH_TAC THEN REWRITE_TAC[differentiable] THEN
    USE_THEN "key" (MP_TAC o SPEC qd) THEN in_tac THEN
    DISCH_THEN(MP_TAC o SPEC `z:real^8`) THEN in_tac THEN
    DISCH_THEN(fun th ->
      EXISTS_TAC (rand(rator(concl th))) THEN ACCEPT_TAC th);
    MAP_EVERY X_GEN_TAC [`h:real^8->complex`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN qd (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     (lskc_tm
      `\z:real^8.
          vector_derivative
            (\t:real^1. (q:((A->complex)->complex)^2^2->complex)
                        (lin (k:A ring) (chl k w x z)
                             (chu k w x (basis i)) (drop t)))
            (at (lift(&0)))`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       (lskc_tm
        `\y. vector_derivative
               (\t:real^1. (q:((A->complex)->complex)^2^2->complex)
                           (lin (k:A ring) y (chu k w x (basis i))
                                (drop t)))
               (at (lift(&0)))`) THEN
      REWRITE_TAC[] THEN
      USE_THEN "famb" (MP_TAC o SPECL [qd; `basis i:real^8`]) THEN
      in_tac THEN SIMP_TAC[];
      X_GEN_TAC `z:real^8` THEN DISCH_TAC THEN
      USE_THEN "key" (MP_TAC o SPEC qd) THEN in_tac THEN
      DISCH_THEN(MP_TAC o SPEC `z:real^8`) THEN in_tac THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [lskc_tm
         `\j:num.
             vector_derivative
               (\t:real^1. (q:((A->complex)->complex)^2^2->complex)
                           (lin (k:A ring) (chl k w x z)
                                (chu k w x (basis j)) (drop t)))
               (at (lift(&0)))`;
        `i:num`] (INST_TYPE [`:8`,`:M`] VSUM_BASIS_COMPONENT_MUL)) THEN
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The equality for the left operators on GL2 of the infinite adeles at a    *)
(* complex place w: for a function that is smooth in the left charts and     *)
(* left invariant under SU(2) at w (in particular for a test factor with     *)
(* this invariance), arch_left_casimir_bar k w and arch_left_casimir k w     *)
(* agree.                                                                    *)
(* ========================================================================= *)

(* The identity matrix in the coordinates.                                   *)

let LSKC_MAT8_ID = prove
 (lskc_tm
  `mat8 (vector[&1; &0; &0; &0; &0; &0; &1; &0]:real^8) =
   ring_matrix_1 complex_ring /\
   (vector[&1; &0; &0; &0; &0; &0; &1; &0]:real^8) IN gl8`,
  REWRITE_TAC[IN_ELIM_THM; VECTOR_8_LOCAL; GSYM CX_DEF;
              COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_RING_MATRIX_1_MAT2;
              COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
              CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* The two left operators as Casimir combinations of the six left flows.     *)

let LSKC_ARCH_LEFT_CASIMIR_FORMS = prove
 (lskc_tm
  `!(k:A ring) (w:A->real)
    (fa:((A->complex)->complex)^2^2->complex) x.
     ~(w IN real_infinite_places k)
     ==> arch_left_casimir_bar k w fa x =
         cas ii
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mh(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mih(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (me(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mie(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mf(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mif(--t))) p)
           fa x /\
         arch_left_casimir k w fa x =
         cas (--ii)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mh(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mih(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (me(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mie(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mf(--t))) p)
           (\(t:real) p. ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (mif(--t))) p)
           fa x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[arch_left_casimir_bar; arch_left_casimir] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[arch_inf_gl_incl_at;
              COMPLEX_RING `a - ii * b = a + --ii * b`] THEN
  CONV_TAC(REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[]);;

(* A left flow applied to a chart value is a chart value.                    *)

let LSKC_LEFT_FLOW_CHART = prove
 (`!(k:A ring) (w:A->real) (x:((A->complex)->complex)^2^2)
    (m:complex^2^2) (c:complex^2^2).
     w IN complex_infinite_places k /\
     ring_matrix (infinite_adele_ring k) x
     ==> ring_matrix_mul (infinite_adele_ring k) (arch_inf_gl_incl_at k w m)
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w c) x) =
         ring_matrix_mul (infinite_adele_ring k)
           (arch_inf_gl_incl_at k w (ring_matrix_mul complex_ring m c)) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LSKC_ARCH_INF_GL_INCL_AT_MUL; RING_MATRIX_MUL_ASSOC;
               LSKC_ARCH_INF_GL_INCL_AT_RING_MATRIX]);;

let LSKC_ARCH_LEFT_CASIMIR_BAR_EQ_SMOOTH = prove
 (lskc_tm
  `!(k:A ring) (w:A->real)
    (fa:((A->complex)->complex)^2^2->complex) x.
     w IN complex_infinite_places k /\
     smooth_on gl8 (\z:real^8. fa(chl k w x z)) /\
     (!z m. z IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
            complex_row_isometry m /\
            ring_matrix_det complex_ring m = Cx(&1)
            ==> fa(ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w m) z) = fa z) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> arch_left_casimir_bar k w fa x = arch_left_casimir k w fa x`,
  let crv_tac th =
    X_GEN_TAC `z:real^8` THEN DISCH_TAC THEN
    MP_TAC(SPEC `z:real^8` th) THEN MATCH_MP_TAC MONO_EXISTS THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LSKC_LEFT_FLOW_CHART]
  and inv_tac =
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LSKC_SU2_CURVES] THEN
    MATCH_MP_TAC LSKC_LEFT_CHART_IN_GL THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((w:A->real) IN real_infinite_places k)` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:A->real) IN complex_infinite_places k` THEN
    SIMP_TAC[complex_infinite_places; IN_DIFF];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP LSKC_ARCH_LEFT_CASIMIR_FORMS th]) THEN
  MP_TAC(CONV_RULE(REDEPTH_CONV BETA_CONV) (ISPECL
   [`fa:((A->complex)->complex)^2^2->complex`;
    lskc_tm `\z:real^8. chl (k:A ring) w x z`;
    lskc_tm `gl8`;
    `ii`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (mh(--t))) p`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (mih(--t))) p`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (me(--t))) p`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (mie(--t))) p`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (mf(--t))) p`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (mif(--t))) p`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (mr(--t))) p`;
    lskc_tm
     `\(t:real) (p:((A->complex)->complex)^2^2).
         ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k w (mk(--t))) p`;
    lskc_tm `lvh`; lskc_tm `lvih`; lskc_tm `lve`; lskc_tm `lvie`;
    lskc_tm `lvf`; lskc_tm `lvif`;
    `vector[&1; &0; &0; &0; &0; &0; &1; &0]:real^8`] LSKC_K3_CHART)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IS_OPEN_SET_OF_DET_NE_ZERO_COMPLEX; LSKC_LINEAR_FIELDS;
                    LSKC_FIELDS_COMMUTE; LSKC_MAT8_ID] THEN
    REPEAT CONJ_TAC THENL
     [crv_tac (el 0 (CONJUNCTS LSKC_LEFT_CURVES));
      crv_tac (el 1 (CONJUNCTS LSKC_LEFT_CURVES));
      crv_tac (el 2 (CONJUNCTS LSKC_LEFT_CURVES));
      crv_tac (el 3 (CONJUNCTS LSKC_LEFT_CURVES));
      crv_tac (el 4 (CONJUNCTS LSKC_LEFT_CURVES));
      crv_tac (el 5 (CONJUNCTS LSKC_LEFT_CURVES));
      crv_tac (el 6 (CONJUNCTS LSKC_LEFT_CURVES));
      crv_tac (el 7 (CONJUNCTS LSKC_LEFT_CURVES));
      inv_tac; inv_tac; inv_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (lskc_tm
    `chl (k:A ring) w x (vector[&1; &0; &0; &0; &0; &0; &1; &0]:real^8) =
     x`)
  SUBST1_TAC THENL
   [REWRITE_TAC[LSKC_MAT8_ID; LSKC_ARCH_INF_GL_INCL_AT_1] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_LID THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* The archimedean algebra. A factor that is bi-finite of the type of a      *)
(* character of cbd_ktypes k is left invariant under SU(2) at every complex  *)
(* place (the K-types are for the isometries of determinant 1 and trivial at *)
(* the complex places), so the equality holds for every element of           *)
(* cbd_arch_algebra k (cbd_ktypes k).                                        *)
(* ========================================================================= *)

(* A member of a type submodule of a one-dimensional type with value 1 at m  *)
(* is invariant under right translation by m.                                *)

let LSKC_TYPE_SUBMODULE_RIGHT_INVARIANT = prove
 (`!(k:A ring) (w:A->real) (rho:complex^2^2->num->num->complex)
    (m:complex^2^2) (f:((A->complex)->complex)^2^2->complex).
     m IN arch_row_isometry0 k w /\ rho m 1 1 = Cx(&1) /\
     f IN arch_factor_type_submodule_at k w (1,rho)
     ==> !z. z IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> f(ring_matrix_mul (infinite_adele_ring k) z
                     (arch_inf_gl_incl_at k w m)) = f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_factor_type_submodule_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  SPEC_TAC(`f:((A->complex)->complex)^2^2->complex`,
           `f:((A->complex)->complex)^2^2->complex`) THEN
  REWRITE_TAC[RIGHT_IMP_FORALL_THM; IMP_IMP] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_INVARIANT THEN
  MAP_EVERY X_GEN_TAC
   [`h:((A->complex)->complex)^2^2->complex`;
    `y:((A->complex)->complex)^2^2`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:num->((A->complex)->complex)^2^2->complex`
     (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[VSUM_SING_NUMSEG] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`1`; `m:complex^2^2`; `y:((A->complex)->complex)^2^2`]) THEN
  ASM_REWRITE_TAC[IN_NUMSEG; LE_REFL; VSUM_SING_NUMSEG; COMPLEX_MUL_LID]);;

(* The same for a member of the cut submodule of the type of a character of  *)
(* cbd_ktypes k, at a complex place.                                         *)

let LSKC_KTYPE_CUT_RIGHT_INVARIANT = prove
 (`!(k:A ring) (w:A->real) (chi:(A->real)->complex^2^2->complex)
    (q:((A->complex)->complex)^2^2->complex) (m:complex^2^2).
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     chi IN cbd_ktypes k /\
     q IN arch_factor_cut_submodule k (arch_type_of_char chi) /\
     complex_row_isometry m /\ ring_matrix_det complex_ring m = Cx(&1)
     ==> !z. z IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> q(ring_matrix_mul (infinite_adele_ring k) z
                     (arch_inf_gl_incl_at k w m)) = q z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_type_of_char; arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real`) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`q:((A->complex)->complex)^2^2->complex`,
           `q:((A->complex)->complex)^2^2->complex`) THEN
  REWRITE_TAC[RIGHT_IMP_FORALL_THM; IMP_IMP] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_INVARIANT THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`h:((A->complex)->complex)^2^2->complex`;
    `y:((A->complex)->complex)^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `\(m:complex^2^2) (r:num) (s:num).
        (chi:(A->real)->complex^2^2->complex) w m`;
    `m:complex^2^2`; `h:((A->complex)->complex)^2^2->complex`]
   LSKC_TYPE_SUBMODULE_RIGHT_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
    UNDISCH_TAC
     `(chi:(A->real)->complex^2^2->complex) IN cbd_ktypes k` THEN
    REWRITE_TAC[cbd_ktypes; IN_IMAGE; cbd_weight_type] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Left invariance of a bi-finite factor: the factor composed with the       *)
(* inversion is in the cut submodule, hence right invariant.                 *)

let LSKC_KTYPE_LEFT_INVARIANT = prove
 (`!(k:A ring) (w:A->real) (chi:(A->real)->complex^2^2->complex)
    (q:((A->complex)->complex)^2^2->complex).
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     chi IN cbd_ktypes k /\
     is_arch_factor_bi_finite k (arch_type_of_char chi) q
     ==> !z m. z IN group_carrier
                      (general_linear_group(infinite_adele_ring k)) /\
               complex_row_isometry m /\
               ring_matrix_det complex_ring m = Cx(&1)
               ==> q(ring_matrix_mul (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k w m) z) = q z`,
  let lemma = GROUP_RULE
   `!G (a:A) z.
       a IN group_carrier G /\ z IN group_carrier G
       ==> group_mul G (group_inv G (group_mul G a z)) a =
           group_inv G z` in
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_factor_bi_finite] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (k:A ring) w m IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LSKC_ARCH_INF_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `chi:(A->real)->complex^2^2->complex`;
    `\x:((A->complex)->complex)^2^2.
        if x IN group_carrier(general_linear_group(infinite_adele_ring k))
        then (q:((A->complex)->complex)^2^2->complex)
             (group_inv (general_linear_group(infinite_adele_ring k)) x)
        else Cx(&0)`;
    `m:complex^2^2`] LSKC_KTYPE_CUT_RIGHT_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
      (ring_matrix_mul (infinite_adele_ring k)
         (arch_inf_gl_incl_at k w m) z)`) THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; lemma; GROUP_INV_INV] THEN
  MESON_TAC[]);;

let ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA = prove
 (`!(k:A ring) (w:A->real) fa x.
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> arch_left_casimir_bar k w fa x = arch_left_casimir k w fa x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->real) IN complex_infinite_places k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]; ALL_TAC] THEN
  MATCH_MP_TAC LSKC_ARCH_LEFT_CASIMIR_BAR_EQ_SMOOTH THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_VSUM THEN
    REWRITE_TAC[IS_OPEN_SET_OF_DET_NE_ZERO_COMPLEX; FINITE_NUMSEG_LT;
                IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LSKC_TEST_FACTOR_LEFT_CHART_SMOOTH THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`z:((A->complex)->complex)^2^2`; `c:complex^2^2`] THEN
    STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `chi:(A->real)->complex^2^2->complex`;
      `(faj:num->((A->complex)->complex)^2^2->complex) j`]
     LSKC_KTYPE_LEFT_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

the_implicit_types := lskc_saved_implicit_types;;
the_interface := cbd_split_casimir_saved_interface;;
type_invention_error := cbd_split_casimir_saved_tie;;
