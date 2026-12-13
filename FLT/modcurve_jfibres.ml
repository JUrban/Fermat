(* ========================================================================= *)
(* Places of X0(N) at the cusps: the j-poles of x0_function_field_full.      *)
(* Embeddings of the function field into Laurent series by the formal        *)
(* conjugates of the modular polynomial, the norm as their product, and      *)
(* the bound CARD(places with ord j < 0) <= gamma0_cusp_count N.             *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/pocklington.ml";;
needs "100/perfect.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/mf_gamma0funfield.ml";;
needs "FLT/mf_gamma0genus.ml";;
needs "FLT/curvenorm.ml";;
needs "FLT/curvegenus.ml";;
needs "FLT/curveprincipal.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/curvedivisor.ml";;
needs "FLT/complexorders.ml";;
needs "FLT/ratfuncplaces.ml";;
needs "FLT/mf_eisconst.ml";;
needs "FLT/mf_level1.ml";;
needs "FLT/mf_jpoly.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_dedpsi.ml";;

(* ------------------------------------------------------------------------- *)
(* LAURENT_EMBEDDING_CURVE_PLACE.                                            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EMBEDDING_CURVE_PLACE = prove
 (`!(k:A ring) (l:B ring) h (emb:B->((1->num)->A)#((1->num)->A)->bool) x.
        field k /\ field_extension (k,l) h /\
        ring_homomorphism (l,laurent_field k) emb /\
        (!c. c IN ring_carrier k ==> emb(h c) = laurent_const k c) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        laurent_ord k (emb x) < &0
        ==> ?e. 0 < e /\
                curve_place (k,l) h
                 {y | y IN ring_carrier l /\
                      (y = ring_0 l \/ &0 <= laurent_ord k (emb y))} /\
                !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                    ==> laurent_ord k (emb y) =
                        &e * curve_ord l
                              {y | y IN ring_carrier l /\
                                   (y = ring_0 l \/
                                    &0 <= laurent_ord k (emb y))} y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(l,laurent_field k)
      (emb:B->((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l
          ==> (emb:B->((1->num)->A)#((1->num)->A)->bool) y IN
              ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l
          ==> ((emb:B->((1->num)->A)#((1->num)->A)->bool) y =
               ring_0(laurent_field k) <=> y = ring_0 l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier k /\ ~(c = ring_0 k)
          ==> laurent_ord k (laurent_const k c) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_CONST];
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(i:int = &0)` ASSUME_TAC THENL
       [UNDISCH_TAC `i:int < &0` THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[LAURENT_CONST]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord k (ring_1(laurent_field(k:A ring))) = &0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM LAURENT_CONST_1; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `\y:B. laurent_ord (k:A ring) (emb y)`]
         CURVE_PLACE_ORDER_MAP) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC LAURENT_ORD_MUL THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `~((emb:B->((1->num)->A)#((1->num)->A)->bool) (ring_add l x' y) =
          ring_0(laurent_field k))`
      MP_TAC THENL [ASM_MESON_TAC[RING_ADD]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC LAURENT_ORD_ADD THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      EXISTS_TAC `ring_inv l (x:B)` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
      SUBGOAL_THEN
       `laurent_ord k ((emb:B->((1->num)->A)#((1->num)->A)->bool)
                         (ring_mul l x (ring_inv l x))) =
        laurent_ord k (emb x) + laurent_ord (k:A ring) (emb(ring_inv l x))`
      MP_TAC THENL
       [ASM_SIMP_TAC[RING_INV] THEN
        MATCH_MP_TAC LAURENT_ORD_MUL THEN
        ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul l x (ring_inv l x) = ring_1(l:B ring)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `laurent_ord (k:A ring) (emb(x:B)) < &0` THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:B->bool`; `e:num`] THEN STRIP_TAC THEN
  EXISTS_TAC `e:num` THEN
  SUBGOAL_THEN
   `{y:B | y IN ring_carrier l /\
           (y = ring_0 l \/
            &0 <= laurent_ord (k:A ring)
                    ((emb:B->((1->num)->A)#((1->num)->A)->bool) y))} = w`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[MATCH_MP CURVE_PLACE_ORD_SET th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* X0Q_CAR.                                                                  *)
(* ------------------------------------------------------------------------- *)

let X0Q_CAR = prove
 (`!(s:(1->num)->complex). s IN ring_carrier(powser_ring complex_ring (:1))`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; SUBSET_UNIV;
              COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE] THEN
  MESON_TAC[FINITE_SUBSET; FINITE_1; SUBSET_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* x0q_tail_tac.                                                             *)
(* ------------------------------------------------------------------------- *)

let x0q_tail_tac =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `eventually (P:complex->bool) (at (Cx(&0)))`) o concl))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `u:complex` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[complex_div;
    COMPLEX_MUL_ASSOC];;

(* ------------------------------------------------------------------------- *)
(* x0q_pre_tac.                                                              *)
(* ------------------------------------------------------------------------- *)

let x0q_pre_tac th =
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
   (X_CHOOSE_THEN `s':(1->num)->complex` (X_CHOOSE_THEN `m':num`
    (X_CHOOSE_THEN `c':real` (X_CHOOSE_THEN `r':real` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`s:(1->num)->complex`; `s':(1->num)->complex`; `m:num`;
    `m':num`;
    `c:real`; `c':real`; `r:real`; `r':real`] th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(1->num)->complex` (X_CHOOSE_THEN `c2:real`
   (X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`s2:(1->num)->complex`; `m + m':num`; `c2:real`;
    `r2:real`] THEN
  ASM_REWRITE_TAC[] THEN x0q_tail_tac;;

(* ------------------------------------------------------------------------- *)
(* x0q_rep_tm.                                                               *)
(* ------------------------------------------------------------------------- *)

let x0q_rep_tm = `\(x:((1->num)->complex)#((1->num)->complex)->bool)
  (f:complex->complex).
  ?(s:(1->num)->complex) (m:num) (c:real) (r:real).
   s IN ring_carrier(powser_ring complex_ring (:1)) /\ &0 < r /\
   (!n. norm(coeff n s) <= c * r pow n) /\
   x = ring_div (laurent_field complex_ring) (laurent_embed complex_ring s)
        (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m) /\
   eventually (\u. infsum (from 0) (\n. coeff n s * u pow n) / u pow m = f u)
     (at (Cx(&0)))`;;

(* ------------------------------------------------------------------------- *)
(* x0q_r_fn.                                                                 *)
(* ------------------------------------------------------------------------- *)

let x0q_r_fn a b = rhs(concl((RATOR_CONV BETA_CONV THENC BETA_CONV THENC
    DEPTH_CONV BETA_CONV)
  (mk_comb(mk_comb(x0q_rep_tm,a),b))));;

(* ------------------------------------------------------------------------- *)
(* x0q_mk_fn.                                                                *)
(* ------------------------------------------------------------------------- *)

let x0q_mk_fn op fop =
  let x = `x:((1->num)->complex)#((1->num)->complex)->bool`
  and y = `y:((1->num)->complex)#((1->num)->complex)->bool`
  and f = `f:complex->complex` and g = `g:complex->complex` in
  list_mk_forall([x;y;f;g], mk_imp(mk_conj(x0q_r_fn x f, x0q_r_fn y g),
    x0q_r_fn (list_mk_comb(op,[x;y])) (mk_abs(`u:complex`,
       list_mk_comb(fop,[mk_comb(f,`u:complex`); mk_comb(g,`u:complex`)])))));;

(* ------------------------------------------------------------------------- *)
(* X0Q_ADD.                                                                  *)
(* ------------------------------------------------------------------------- *)

let X0Q_ADD = prove
 (x0q_mk_fn `ring_add (laurent_field complex_ring)`
   `(+):complex->complex->complex`,
  x0q_pre_tac COMPLEX_LAURENT_CONVERGENT_ADD);;

(* ------------------------------------------------------------------------- *)
(* X0Q_MUL.                                                                  *)
(* ------------------------------------------------------------------------- *)

let X0Q_MUL = prove
 (x0q_mk_fn `ring_mul (laurent_field complex_ring)` `( *
   ):complex->complex->complex`,
  x0q_pre_tac COMPLEX_LAURENT_CONVERGENT_MUL);;

(* ------------------------------------------------------------------------- *)
(* X0Q_CONST.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0Q_CONST = prove
 (mk_forall(`a:complex`, x0q_r_fn `laurent_const complex_ring a` `\u:complex.
   (a:complex)`),
  GEN_TAC THEN MAP_EVERY EXISTS_TAC
   [`poly_const complex_ring (a:complex):(1->num)->complex`; `0`;
     `norm(a:complex)`; `&1:real`] THEN
  REWRITE_TAC[X0Q_CAR; REAL_LT_01; REAL_POW_ONE; REAL_MUL_RID; COEFF_POLY_CONST;
              complex_pow; COMPLEX_DIV_1] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL; COMPLEX_RING_CLAUSES; COMPLEX_NORM_0;
      NORM_POS_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_pow; laurent_const] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_DIV_1 THEN MESON_TAC[LRF_EMBED; FIELD_COMPLEX_RING;
      X0Q_CAR];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `u:complex` THEN BETA_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  SUBGOAL_THEN `{0} INTER from 0 = {0}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM; LE_0] THEN MESON_TAC[];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. (if n = 0 then a else ring_0 complex_ring) * (u:complex)
    pow n`;
                 `{0}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; BETA_THM; IN_FROM; LE_0] THEN
  SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO; COMPLEX_VEC_0; complex_pow;
    COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* X0Q_IN.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0Q_IN = prove
 (mk_forall(`x:((1->num)->complex)#((1->num)->complex)->bool`,
   mk_forall(`f:complex->complex`,
   mk_imp(x0q_r_fn `x:((1->num)->complex)#((1->num)->complex)->bool`
     `f:complex->complex`,
          `x IN ring_carrier(laurent_field complex_ring)`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING; X0Q_CAR;
    laurent_t]);;

(* ------------------------------------------------------------------------- *)
(* X0Q_POW.                                                                  *)
(* ------------------------------------------------------------------------- *)

let X0Q_POW = prove
 (let x = `x:((1->num)->complex)#((1->num)->complex)->bool` and f =
   `f:complex->complex` in
  list_mk_forall([x; f], mk_imp(x0q_r_fn x f, mk_forall(`k:num`,
    x0q_r_fn `ring_pow (laurent_field complex_ring) x k` `\u:complex.
      (f:complex->complex) u pow k`))),
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `laurent_const complex_ring (Cx(&1)) = ring_1 (laurent_field
     complex_ring)`
     ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(SPEC `Cx(&1)` X0Q_CONST) THEN ASM_REWRITE_TAC[ring_pow; complex_pow];
    MP_TAC(BETA_RULE(ISPECL [`x:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_pow (laurent_field complex_ring) x k`; `f:complex->complex`;
      `\u:complex. (f:complex->complex) u pow k`] X0Q_MUL)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_pow; complex_pow]]);;

(* ------------------------------------------------------------------------- *)
(* x0q_x_tm.                                                                 *)
(* ------------------------------------------------------------------------- *)

let x0q_x_tm = `x:num->((1->num)->complex)#((1->num)->complex)->bool`;;

(* ------------------------------------------------------------------------- *)
(* x0q_f.                                                                    *)
(* ------------------------------------------------------------------------- *)

let x0q_f = `f:num->complex->complex`;;

(* ------------------------------------------------------------------------- *)
(* x0q_sum_goal_tm.                                                          *)
(* ------------------------------------------------------------------------- *)

let x0q_sum_goal_tm = list_mk_forall([x0q_x_tm; x0q_f; `n:num`],
  mk_imp(mk_forall(`i:num`, mk_imp(`(i:num) <= (n:num)`,
     x0q_r_fn `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (i:num)`
           `(f:num->complex->complex) (i:num)`)),
   x0q_r_fn `ring_sum (laurent_field complex_ring) (0..(n:num))
            (x:num->((1->num)->complex)#((1->num)->complex)->bool)`
         `\u:complex. vsum (0..(n:num)) (\i:num. (f:num->complex->complex) i
           u)`));;

(* ------------------------------------------------------------------------- *)
(* X0Q_SUM.                                                                  *)
(* ------------------------------------------------------------------------- *)

let X0Q_SUM = prove(x0q_sum_goal_tm,
((GEN_TAC THEN GEN_TAC THEN INDUCT_TAC)) THENL
[((DISCH_TAC) THEN
(((SUBGOAL_THEN (x0q_r_fn `(x:num->((1->num)->complex)#((1->num)->complex)->
    bool)
  0`
       `(f:num->complex->complex) 0`) ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL]; ALL_TAC])) THEN
(((FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0Q_IN))) THEN
(((ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG] THEN BETA_TAC
  THEN
      ASM_REWRITE_TAC[]))))));
(((DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)))) THEN
(((ANTS_TAC THENL
  [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE];
    DISCH_TAC])) THEN
(((SUBGOAL_THEN (x0q_r_fn `(x:num->((1->num)->complex)#((1->num)->complex)->
    bool)
  (SUC n)`
       `(f:num->complex->complex) (SUC n)`) ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL]; ALL_TAC]))
    THEN
(((SUBGOAL_THEN `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (SUC n)
  IN
        ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
  [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP X0Q_IN); ALL_TAC])) THEN
(((ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC)) THEN
(((MP_TAC(BETA_RULE(ISPECL
   [`ring_sum (laurent_field complex_ring) (0..n)
       (x:num->((1->num)->complex)#((1->num)->complex)->bool)`;
    `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (SUC n)`;
    `\u:complex. vsum (0..n) (\i:num. (f:num->complex->complex) i u)`;
    `(f:num->complex->complex) (SUC n)`] X0Q_ADD)) THEN
      ASM_REWRITE_TAC[]))))))))]);;

(* ------------------------------------------------------------------------- *)
(* x0q_j_tm.                                                                 *)
(* ------------------------------------------------------------------------- *)

let x0q_j_tm = `\u:complex. infsum (from 0)
   (\n:num. coeff n (\m:1->num. Cx(real_of_int(modular_jnum m))) * u pow n) / u
     pow 1`;;

(* ------------------------------------------------------------------------- *)
(* x0q_sd_tm.                                                                *)
(* ------------------------------------------------------------------------- *)

let x0q_sd_tm = `\m:1->num. if (d:num) divides m one
   then Cx(real_of_int(modular_jnum (\v:1. m one DIV d))) else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* X0Q_QEXP.                                                                 *)
(* ------------------------------------------------------------------------- *)

let X0Q_QEXP = prove((mk_forall(`d:num`, mk_imp(`~((d:num) = 0)`,
   x0q_r_fn `laurent_qexpand complex_ring (d:num) (modular_jq complex_ring)`
         (mk_abs(`u:complex`, mk_comb(x0q_j_tm, `(u:complex) pow (d:num)`)))))),
((GEN_TAC THEN DISCH_TAC)) THEN
(((SUBGOAL_THEN `?b:real. &0 < b /\ !n:num.
        norm(Cx(real_of_int(coeff n modular_jnum)) * nome (&1) ii pow n) <= b`
      STRIP_ASSUME_TAC THENL
  [MP_TAC(SPEC `ii` MODULAR_JQ_JINV_SUMS) THEN ANTS_TAC THENL
    [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01]; ALL_TAC]
    THEN
   DISCH_THEN(MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
   DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
   REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN BETA_TAC THEN
   REWRITE_TAC[IN_UNIV] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC])) THEN
(((SUBGOAL_THEN `&0 < norm(nome (&1:real) ii) /\ norm(nome (&1:real) ii) < &1`
      STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[COMPLEX_NORM_NZ; NOME_NZ] THEN
   MP_TAC(ISPECL [`&1:real`; `ii`] QNOME_IN_BALL) THEN
   REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01; IN_BALL; GSYM
               COMPLEX_VEC_0;
     DIST_0];
   ALL_TAC])) THEN
(((SUBGOAL_THEN `!k:num. norm(Cx(real_of_int(modular_jnum (\v:1. k)))) <=
        b * inv(norm(nome (&1:real) ii)) pow k` ASSUME_TAC THENL
  [X_GEN_TAC `k:num` THEN FIRST_ASSUM(MP_TAC o SPEC `k:num`) THEN
   REWRITE_TAC[coeff; COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_INV] THEN
     BETA_TAC THEN
   ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ; REAL_POW_LT]; ALL_TAC])) THEN
(((MAP_EVERY EXISTS_TAC [x0q_sd_tm; `d:num`; `b:real`; `inv(norm(nome (&1:real)
  ii))`])) THEN
(((REWRITE_TAC[X0Q_CAR; REAL_LT_INV_EQ; COMPLEX_NORM_NZ; NOME_NZ])) THEN
((CONJ_TAC) THENL
[(((X_GEN_TAC `n:num` THEN REWRITE_TAC[coeff] THEN BETA_TAC THEN COND_CASES_TAC
  THENL
  [MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `b * inv(norm(nome (&1:real) ii)) pow (n DIV d)` THEN
     ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
   MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[DIV_LE] THEN
   MATCH_MP_TAC REAL_INV_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
   REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
   ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
   REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE]])));
((CONJ_TAC) THENL
[(((MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[FIELD_COMPLEX_RING])) THEN
(((MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
  THEN STRIP_TAC)) THEN
(((MP_TAC(ISPECL [`complex_ring`; `d:num`; `modular_jq complex_ring`]
  LAURENT_QEXPAND) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[])) THEN
(((CONJ_TAC THENL [SMT_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING;
  X0Q_CAR; laurent_t];
      ALL_TAC])) THEN
(((ASM_SIMP_TAC[LAURENT_COEFF_REP; FIELD_COMPLEX_RING; X0Q_CAR;
  COMPLEX_RING_OF_INT;
        COMPLEX_RING_CLAUSES] THEN REWRITE_TAC[coeff] THEN BETA_TAC)) THEN
(((MATCH_MP_TAC(MESON[INT_ARITH `!i d:int. (i + d) - d = i`]
        `!P d:int. (!j. P (j - d)) ==> !i:int. P i`) THEN EXISTS_TAC `&d:int`
          THEN BETA_TAC THEN
      X_GEN_TAC `j:int` THEN REWRITE_TAC[INT_SUB_ADD] THEN
      REWRITE_TAC[INTEGER_RULE `!d j:int. d divides (j - d) <=> d divides j`]))
        THEN
(((ASM_CASES_TAC `&d divides (j:int)` THEN ASM_REWRITE_TAC[])) THENL
[(((FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
  REWRITE_RULE[int_divides]) THEN
      REWRITE_TAC[INT_RING `!d k:int. d * k - d = d * (k - &1)`] THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; INT_SUB_ADD])) THEN
(((ASM_CASES_TAC `&0 <= (k:int)` THEN ASM_REWRITE_TAC[])) THENL
[(((FIRST_ASSUM(fun th -> SUBST1_TAC(SYM(MATCH_MP INT_OF_NUM_OF_INT th))) THEN
      ASM_SIMP_TAC[INT_OF_NUM_MUL; NUM_OF_INT_OF_NUM; INT_POS; DIV_MULT;
                   NUMBER_RULE `!d t:num. d divides d * t`])));
(((SUBGOAL_THEN `~(&0 <= &d * (k:int))` (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(INT_ARITH `&0:int < &(d:num) * --(k:int) ==> ~(&0 <= &d *
        k)`) THEN
      MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
        ASM_INT_ARITH_TAC)))]));
(((ASM_CASES_TAC `&0 <= (j:int)` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((d:num) divides num_of_int j)` (fun th -> REWRITE_TAC[th])
        THEN
      ASM_SIMP_TAC[num_divides; INT_OF_NUM_OF_INT])))])))))));
(((MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `u:complex` THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_POW_1] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[infsum] THEN AP_TERM_TAC THEN ABS_TAC)) THEN
(((MP_TAC(BETA_RULE(ISPECL
   [`\n:num. coeff n (\m:1->num. Cx(real_of_int(modular_jnum m))) * ((u:complex)
     pow d) pow n`;
    `l:complex`; `d:num`] SUMS_DILATE)) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
     THEN
   REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[coeff] THEN
     BETA_TAC)) THEN
(((COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]))
        THEN
(((CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[GSYM
    DIVIDES_DIV_MULT]))))))])])))))));;

(* ------------------------------------------------------------------------- *)
(* x0q_jat_fn.                                                               *)
(* ------------------------------------------------------------------------- *)

let x0q_jat_fn t = rhs(concl(BETA_CONV(mk_comb(x0q_j_tm, t))));;

(* ------------------------------------------------------------------------- *)
(* X0Q_JZ.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0Q_JZ =
prove((mk_forall(`z:complex`, mk_imp(`(z:complex) IN upper_halfplane`,
            mk_eq(x0q_jat_fn `nome (&1) (z:complex)`, `klein_j(z:complex)`)))),
(X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_JQ_JINV_SUMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INFSUM_UNIQUE) THEN REWRITE_TAC[coeff] THEN
    BETA_TAC THEN
  DISCH_THEN SUBST1_TAC) THEN
((MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN CONV_TAC
  COMPLEX_FIELD)));;

(* ------------------------------------------------------------------------- *)
(* X0Q_JZD.                                                                  *)
(* ------------------------------------------------------------------------- *)

let X0Q_JZD = prove((list_mk_forall([`z:complex`; `d:num`],
   mk_imp(`(z:complex) IN upper_halfplane /\ ~((d:num) = 0)`,
          mk_eq(x0q_jat_fn `nome (&1) (z:complex) pow (d:num)`,
              `klein_j(Cx(&(d:num))
            * (z:complex))`)))),
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `Cx(&(d:num)) * (z:complex)` X0Q_JZ) THEN
    REWRITE_TAC[QNOME_1_CMUL_NUM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN DISCH_TAC THEN
  MATCH_MP_TAC
    REAL_LT_MUL THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]));;

(* ------------------------------------------------------------------------- *)
(* IMFQ_DGEN.                                                                *)
(* ------------------------------------------------------------------------- *)

let IMFQ_DGEN =
  let x = `x:((1->num)->complex)#((1->num)->complex)->bool`
  and y = `y:((1->num)->complex)#((1->num)->complex)->bool`
  and f = `f:complex->complex` and g = `g:complex->complex` in
  let gl = list_mk_forall([`c:num->num->complex`; `M:num`; `N:num`; x; y; f; g],
   mk_imp(mk_conj(x0q_r_fn x f, x0q_r_fn y g),
   x0q_r_fn
    `ring_sum (laurent_field complex_ring) (0..N:num)
      (\k:num. ring_mul (laurent_field complex_ring)
            (ring_sum (laurent_field complex_ring) (0..M:num)
              (\i:num. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring ((c:num->num->complex) k i))
                    (ring_pow (laurent_field complex_ring)
                       (x:((1->num)->complex)#((1->num)->complex)->bool) i)))
            (ring_pow (laurent_field complex_ring)
               (y:((1->num)->complex)#((1->num)->complex)->bool) k))`
    `\u:complex. vsum (0..N:num)
       (\k:num. vsum (0..M:num)
              (\i:num. (c:num->num->complex) k i * (f:complex->complex) u pow
                  i) *
            (g:complex->complex) u pow k)`)) in
  prove(gl,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X0Q_SUM THEN BETA_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC X0Q_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC X0Q_SUM THEN BETA_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC
       THEN
    MATCH_MP_TAC X0Q_MUL THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC X0Q_CONST;
      FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `i:num` o MATCH_MP X0Q_POW)];
    FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `k:num` o MATCH_MP X0Q_POW)]);;

(* ------------------------------------------------------------------------- *)
(* IMFQ_ZERO.                                                                *)
(* ------------------------------------------------------------------------- *)

let IMFQ_ZERO =
  let gl = list_mk_forall([`x:((1->num)->complex)#((1->num)->complex)->bool`;
     `f:complex->complex`],
   mk_imp(mk_conj(x0q_r_fn `x:((1->num)->complex)#((1->num)->complex)->bool`
                    `f:complex->complex`,
                  `!z:complex. z IN upper_halfplane
                      ==> f(nome (&1) z) = Cx(&0)`),
          `x:((1->num)->complex)#((1->num)->complex)->bool =
           ring_0 (laurent_field complex_ring)`)) in
  prove(gl,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
   ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN `s:(1->num)->complex = poly_0 complex_ring` SUBST1_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP LRF_EMBED FIELD_COMPLEX_RING));
                ring_div] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_INV THEN
    MESON_TAC[RING_POW; LRF_EMBED; FIELD_COMPLEX_RING; X0Q_CAR; laurent_t]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(1->num)->complex`; `m:num`; `c:real`; `r:real`]
    HAS_MEROMORPHIC_ORDER_COMPLEX_LAURENT_DIV_POW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) =
      `eventually:(complex->bool)->(complex)net->bool`)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND; EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `Cx(min ((e:real) / &2) (&1 / &2))`))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[dist; GSYM CX_SUB; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN REWRITE_TAC[CONJUNCT1 th]) THEN
  SUBGOAL_THEN `?z:complex. z IN upper_halfplane /\
                 Cx(min ((e:real) / &2) (&1 / &2)) = nome (&1) z`
   (X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THENL
   [EXISTS_TAC `mf_qlog (&1) (Cx(min ((e:real) / &2) (&1 / &2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC QLOG_UHP; CONV_TAC SYM_CONV THEN MATCH_MP_TAC QNOME_QLOG]
         THEN
    REWRITE_TAC[IN_BALL; dist; GSYM CX_SUB; COMPLEX_NORM_CX; CX_INJ;
                REAL_LT_01] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_JN_GENERATES.                                                     *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_JN_GENERATES =
  let R1_JD_BOUNDED = prove
 (`!d g. ~(d = 0) /\ g IN group_carrier modular_group
         ==> bounded_at_infinity
              (\z. nome (&1) z pow d *
               klein_j(Cx(&d) * fractional_linear g z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(ring_mat2 (&d) (&0) (&0) (&1):mat2) IN
      hecke_matrices d` ASSUME_TAC THENL
   [REWRITE_TAC[hecke_matrices; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`d:num`; `0`; `1`] THEN
    REWRITE_TAC[MULT_CLAUSES; ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `hact d g (ring_mat2 (&d) (&0) (&0) (&1):mat2)`]
    BOUNDED_AT_INFINITY_JINV_HNF) THEN
  ASM_SIMP_TAC[HACT] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `Cx(&d) * fractional_linear g z =
    fractional_linear (ring_mat2 (&d) (&0) (&0) (&1):mat2)
        (fractional_linear g z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
    REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_DIV_1];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC JINV_MOEBIUS_HACT THEN
  ASM_REWRITE_TAC[]) in
  let x0q_jq = prove((x0q_r_fn `modular_jq complex_ring` x0q_j_tm),
((SUBGOAL_THEN `?b:real. &0 < b /\ !n:num.
        norm(Cx(real_of_int(coeff n modular_jnum)) * nome (&1) ii pow n) <= b`
      STRIP_ASSUME_TAC THENL
  [MP_TAC(SPEC `ii` MODULAR_JQ_JINV_SUMS) THEN ANTS_TAC THENL
    [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01]; ALL_TAC]
    THEN
   DISCH_THEN(MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
   DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
   REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN BETA_TAC THEN
   REWRITE_TAC[IN_UNIV] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC])) THEN
(((MAP_EVERY EXISTS_TAC [`\m:1->num. Cx(real_of_int(modular_jnum m))`; `1`;
  `b:real`;
       `inv(norm(nome (&1) ii))`])) THEN
(((REWRITE_TAC[X0Q_CAR; EVENTUALLY_TRUE; REAL_LT_INV_EQ; COMPLEX_NORM_NZ;
  NOME_NZ])) THEN
((CONJ_TAC) THENL
[(((X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[coeff; COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_INV] THEN
        BETA_TAC)) THEN
(((MP_TAC(SPECL [`&1:real`; `ii`] NOME_NZ) THEN REWRITE_TAC[GSYM
  COMPLEX_NORM_NZ] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ;
        REAL_POW_LT]))));
(((MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[FIELD_COMPLEX_RING])) THEN
(((MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
  THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[])) THEN
(((CONJ_TAC THENL [MESON_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING;
  X0Q_CAR; laurent_t];
      ALL_TAC])) THEN
(((ASM_SIMP_TAC[LAURENT_COEFF_REP; FIELD_COMPLEX_RING; X0Q_CAR;
  COMPLEX_RING_OF_INT] THEN
      REWRITE_TAC[coeff] THEN BETA_TAC THEN REWRITE_TAC[]))))))])))) in
  let imfq_nz =
  let gl = list_mk_forall([`x:((1->num)->complex)#((1->num)->complex)->bool`;
     `f:complex->complex`],
   mk_imp(mk_conj(x0q_r_fn `x:((1->num)->complex)#((1->num)->complex)->bool`
                    `f:complex->complex`,
                  `x:((1->num)->complex)#((1->num)->complex)->bool =
                   ring_0 (laurent_field complex_ring)`),
          `eventually (\u. (f:complex->complex) u = Cx(&0)) (at (Cx(&0)))`)) in
  prove(gl,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
   ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_div (laurent_field complex_ring) (laurent_embed complex_ring s)
     (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m) =
    ring_0 (laurent_field complex_ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. coeff n (s:(1->num)->complex) = Cx(&0)` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`complex_ring`; `s:(1->num)->complex`; `m:num`;
                   `&n - &m:int`] LAURENT_COEFF_REP) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; LRF_COEFF_0; INT_SUB_ADD; INT_POS;
                 NUM_OF_INT_OF_NUM; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) =
      `eventually:(complex->bool)->(complex)net->bool`)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; INFSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; complex_div; COMPLEX_MUL_LZERO] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  GEN_TAC THEN BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM)) in
  let imfq_ne =
  let gl = list_mk_forall([`x:((1->num)->complex)#((1->num)->complex)->bool`;
     `f:complex->complex`; `g:complex->complex`; `z0:complex`],
   mk_imp(mk_conj(x0q_r_fn `x:((1->num)->complex)#((1->num)->complex)->bool`
                    `f:complex->complex`,
                  `(g:complex->complex) holomorphic_on upper_halfplane /\
                   (!z:complex. z IN upper_halfplane ==> f(nome (&1) z) = g z)
                       /\
                   z0 IN upper_halfplane /\ ~(g z0 = Cx(&0))`),
          `~(x:((1->num)->complex)#((1->num)->complex)->bool =
             ring_0 (laurent_field complex_ring))`)) in
  prove(gl,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:((1->num)->complex)#((1->num)->complex)->bool`;
                `f:complex->complex`] imfq_nz) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EVENTUALLY_AT; dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `mf_qlog (&1) (Cx(min (e / &2) (&1 / &2))) IN upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QLOG_UHP THEN
    REWRITE_TAC[IN_BALL; dist; GSYM CX_SUB; COMPLEX_NORM_CX; CX_INJ;
                REAL_LT_01] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nome (&1) (mf_qlog (&1) (Cx(min (e / &2) (&1 / &2)))) =
                Cx(min (e / &2) (&1 / &2))` ASSUME_TAC THENL
   [MATCH_MP_TAC QNOME_QLOG THEN REWRITE_TAC[CX_INJ; REAL_LT_01] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `upper_halfplane`;
    `{z:complex | z IN upper_halfplane /\ nome (&1) z IN ball(Cx(&0),e)}`;
    `mf_qlog (&1) (Cx(min (e / &2) (&1 / &2)))`] ANALYTIC_CONTINUATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[];
      MATCH_MP_TAC LIMPT_OF_OPEN THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
        REWRITE_TAC[OPEN_UPPER_HALFPLANE; OPEN_BALL] THEN
        MP_TAC(SPECL [`&1:real`; `upper_halfplane`] HOLOMORPHIC_ON_QNOME) THEN
        REWRITE_TAC[ETA_AX] THEN
        MESON_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
        ASM_REWRITE_TAC[IN_ELIM_THM; IN_BALL; dist; GSYM CX_SUB;
                        COMPLEX_NORM_CX] THEN
        ASM_REAL_ARITH_TAC];
      X_GEN_TAC `w:complex` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(g:complex->complex) w = f(nome (&1) w)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_NZ; NOME_NZ]];
    DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[]]) in
  let imfq_keygen_gl =
  let jj = `JJ:complex->complex` in
  let h1 = x0q_r_fn `modular_jq complex_ring` jj
  and h2 = mk_forall(`d:num`, mk_imp(`~((d:num) = 0)`,
     x0q_r_fn `laurent_qexpand complex_ring d (modular_jq complex_ring)`
            `\u:complex. (JJ:complex->complex)(u pow d)`))
  and h3 = `!z:complex. z IN upper_halfplane
      ==> (JJ:complex->complex)(nome (&1) z) = klein_j
      z`
  and h4 = `!(z:complex) (d:num). z IN upper_halfplane /\ ~(d = 0)
               ==> (JJ:complex->complex)(nome (&1) z pow d) = klein_j(Cx(&d) *
                   z)` in
  mk_forall(jj, mk_imp(list_mk_conj[h1;h2;h3;h4],
   `!n d. ~(n = 0) /\ d divides n
          ==> laurent_qexpand complex_ring d (modular_jq complex_ring) IN
              ring_carrier(subfield_generated (laurent_field complex_ring)
               (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
                   UNION
                {modular_jq complex_ring,
                 laurent_qexpand complex_ring n (modular_jq complex_ring)}))`))
                     in
  let imfq_gQ = `\z:complex. vsum (0..dedekind_psi n - 1)
   (\k. vsum (0..n * (dedekind_psi n - 1))
          (\i. (dd:num->num->complex) k i * klein_j z pow i) *
        klein_j(Cx(&n) * z) pow k)` in
  let imfq_K = `ring_carrier(subfield_generated (laurent_field complex_ring)
      (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
       {modular_jq complex_ring,
        laurent_qexpand complex_ring n (modular_jq complex_ring)}))` in
  let imfq_KK = `KK:(((1->num)->complex)#((1->num)->complex)->bool)->bool` in
  let imfq_sK t = subst [imfq_K, imfq_KK] t in
  let IMFQ_KEYGEN = prove(imfq_keygen_gl,
(GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r1")
    (CONJUNCTS_THEN2 (LABEL_TAC "r2")
      (CONJUNCTS_THEN2 (LABEL_TAC "h3") (LABEL_TAC "h4")))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC]) THEN
(MP_TAC(SPECL [`n:num`; `\z:complex. klein_j(Cx(&d) * z)`; `d:num`]
    GAMMA0_FUNCTION_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `(\z:complex. klein_j(Cx(&d) * z)) =
                    (\z.
                     klein_j(fractional_linear
                          (ring_mat2 (&d) (&0) (&0) (&1):mat2)
                          z))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
        REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                    COMPLEX_DIV_1];
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_JINV_MOEBIUS THEN
      REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                  INT_SUB_RZERO;
                  INT_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC JINV_MUL_GAMMA0_INVARIANT THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`n:num`; `d:num`] GAMMA0_MONO) THEN ASM SET_TAC[];
      ASM_SIMP_TAC[R1_JD_BOUNDED]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:num->num->complex`
    (X_CHOOSE_THEN `dd:num->num->complex` (CONJUNCTS_THEN2
      (LABEL_TAC "id") (X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC))))) THEN
(REMOVE_THEN "id" (LABEL_TAC "id" o BETA_RULE) THEN
  USE_THEN "r1" (fun t1 -> USE_THEN "r2" (fun t2 ->
    let tN = MP (SPEC `n:num` t2) (ASSUME `~(n = 0)`)
    and tD = MP (SPEC `d:num` t2) (ASSUME `~(d = 0)`) in
    let tP = BETA_RULE(MATCH_MP (ISPECL [`cc:num->num->complex`;
               `d + n * (dedekind_psi n - 1)`; `dedekind_psi n - 1`] IMFQ_DGEN)
               (CONJ t1 tN))
    and tQ = BETA_RULE(MATCH_MP (ISPECL [`dd:num->num->complex`;
               `n * (dedekind_psi n - 1)`; `dedekind_psi n - 1`] IMFQ_DGEN)
               (CONJ t1 tN)) in
    let tX = BETA_RULE(MATCH_MP X0Q_ADD (CONJ (MATCH_MP X0Q_MUL (CONJ tD tQ))
               (MATCH_MP X0Q_MUL (CONJ (SPEC `--Cx(&1)` X0Q_CONST) tP)))) in
    LABEL_TAC "rP" tP THEN LABEL_TAC "rQ" tQ THEN LABEL_TAC "rX" tX))) THEN
(USE_THEN "rX" (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] IMFQ_ZERO)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[] THEN USE_THEN "id" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    DISCH_TAC]) THEN
(USE_THEN "rQ" (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] imfq_ne)) THEN
  DISCH_THEN(MP_TAC o SPECL [imfq_gQ; `z0:complex`]) THEN
  REWRITE_TAC[IMP_IMP] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [(SUBGOAL_THEN `(\z:complex. klein_j(Cx(&n) * z)) holomorphic_on
       upper_halfplane`
         ASSUME_TAC THENL
   [SUBGOAL_THEN `(\z:complex. klein_j(Cx(&n) * z)) =
                  (\z.
                   klein_j(fractional_linear
                           (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                        z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
      REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                  COMPLEX_DIV_1];
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_JINV_MOEBIUS THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN
MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[ETA_AX;
        HOLOMORPHIC_ON_KLEIN_J];
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[]]);
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    DISCH_TAC]) THEN
(SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field complex_ring)
      (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
       {modular_jq complex_ring,
        laurent_qexpand complex_ring n (modular_jq complex_ring)}))
    subfield_of laurent_field complex_ring` (LABEL_TAC "sf") THENL
   [MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. laurent_const complex_ring c IN
         ring_carrier(subfield_generated (laurent_field complex_ring)
          (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
           {modular_jq complex_ring,
            laurent_qexpand complex_ring n (modular_jq complex_ring)}))) /\
    modular_jq complex_ring IN
         ring_carrier(subfield_generated (laurent_field complex_ring)
          (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
           {modular_jq complex_ring,
            laurent_qexpand complex_ring n (modular_jq complex_ring)})) /\
    laurent_qexpand complex_ring n (modular_jq complex_ring) IN
         ring_carrier(subfield_generated (laurent_field complex_ring)
          (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
           {modular_jq complex_ring,
            laurent_qexpand complex_ring n (modular_jq complex_ring)}))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                 IN_UNIV];
        REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
        EXISTS_TAC `c:complex` THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING; IN_UNION; IN_INSERT];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; FIELD_COMPLEX_RING; IN_UNION;
                   IN_INSERT]];
    ALL_TAC]) THEN
(SUBGOAL_THEN (imfq_sK `KK subring_of laurent_field complex_ring`) (LABEL_TAC
    "sr") THENL
   [ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC]) THEN
(SUBGOAL_THEN (imfq_sK `!(e:num->num->complex) M N.
     ring_sum (laurent_field complex_ring) (0..N)
      (\k. ring_mul (laurent_field complex_ring)
            (ring_sum (laurent_field complex_ring) (0..M)
              (\i. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (e k i))
                    (ring_pow (laurent_field complex_ring)
                       (modular_jq complex_ring) i)))
            (ring_pow (laurent_field complex_ring)
               (laurent_qexpand complex_ring n (modular_jq complex_ring)) k))
     IN KK`) (LABEL_TAC "polK") THENL
   [(REPEAT GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ASM_SIMP_TAC[IN_SUBRING_POW]]); ALL_TAC]) THEN
(SUBGOAL_THEN (imfq_sK `!x y. x IN ring_carrier(laurent_field complex_ring) /\
      y IN KK /\
      ring_add (laurent_field complex_ring) x y = ring_0 (laurent_field
          complex_ring)
      ==> x IN KK`) (LABEL_TAC "can") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `y IN ring_carrier(laurent_field complex_ring)` ASSUME_TAC
        THENL
     [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`; `x:((1->num)->complex)#((1->
        num)->complex)->bool`;
                   `y:((1->num)->complex)#((1->num)->complex)->bool`]
                       RING_RNEG_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[IN_SUBRING_NEG];
    ALL_TAC]) THEN
(MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
  EXISTS_TAC `laurent_field complex_ring` THEN
  FIRST_ASSUM(fun th -> let t = dest_neg(concl th) in let q = lhs t in
    if type_of q = `:((1->num)->complex)#((1->num)->complex)->bool`
    then EXISTS_TAC q else failwith "q") THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; FIELD_COMPLEX_RING];
    (USE_THEN "can" MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th -> let l,r = dest_eq(concl th) in
      if r = `ring_0 (laurent_field complex_ring)` then EXISTS_TAC(rand l)
      else failwith "b") THEN
    ASM_REWRITE_TAC[] THEN
CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; FIELD_COMPLEX_RING];
        USE_THEN "rQ" (MATCH_ACCEPT_TAC o MATCH_MP X0Q_IN)];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]])])) in
  let imfq_key = MP (CONV_RULE (DEPTH_CONV BETA_CONV) (ISPEC x0q_j_tm
      IMFQ_KEYGEN))
                  (end_itlist CONJ [x0q_jq; X0Q_QEXP; X0Q_JZ; X0Q_JZD]) in
 prove
 (`!n. ~(n = 0)
       ==> x0_function_field_full complex_ring n =
           subfield_generated (laurent_field complex_ring)
            (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
                UNION
             {modular_jq complex_ring,
              laurent_qexpand complex_ring n (modular_jq complex_ring)})`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[x0_function_field_full; RINGS_EQ; CONJUNCT2 SUBFIELD_GENERATED]
      THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
  REPEAT CONJ_TAC THEN
  TRY(REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:complex` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      CONJ_TAC THENL
       [SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                 IN_UNIV];
        REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
        EXISTS_TAC `c:complex` THEN ASM_REWRITE_TAC[]] THEN
      NO_TAC) THEN
  TRY(REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC imfq_key THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; FIELD_COMPLEX_RING] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
  TRY(EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL] THEN NO_TAC) THEN
  EXISTS_TAC `1` THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; FIELD_COMPLEX_RING; DIVIDES_1;
               ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* X0F_B_SUB.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0F_B_SUB = prove
   (`!n:num. {x:((1->num)->complex)#((1->num)->complex)->bool | ?d:num. ~(d = 0)
     /\ d divides n /\
                      x = laurent_qexpand complex_ring d (modular_jq
                        complex_ring)}
             SUBSET ring_carrier(x0_function_field_full complex_ring n)`,
    GEN_TAC THEN MP_TAC(ISPECL [`complex_ring`; `n:num`] MC_X0_FULL_GENS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC
      `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_UNION]);;

(* ------------------------------------------------------------------------- *)
(* x0f_sgops_thl.                                                            *)
(* ------------------------------------------------------------------------- *)

let x0f_sgops_thl = tl (CONJUNCTS SUBFIELD_GENERATED);;

(* ------------------------------------------------------------------------- *)
(* X0F_LEAD.                                                                 *)
(* ------------------------------------------------------------------------- *)

let X0F_LEAD = prove
   (`!d:num. ~(d = 0)
       ==> ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
            (\s:num. ring_mul (laurent_field complex_ring)
                   (laurent_const complex_ring (modular_polynomial d
                     (CARD(hnf_prim d)) s))
                   (ring_pow (laurent_field complex_ring) (modular_jq
                     complex_ring) s)) =
           ring_1 (laurent_field complex_ring)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP MODULAR_POLYNOMIAL
      th)]) THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
      THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_const complex_ring (Cx(&1)) = ring_1 (laurent_field complex_ring)
       /\
      laurent_const complex_ring (Cx(&0)) = ring_0 (laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_RING_CLAUSES] THEN
      SMT_TAC[LAURENT_CONST_1; LAURENT_CONST; RING_HOMOMORPHISM_0;
        FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
       (\s:num. if s = 0 then ring_1 (laurent_field complex_ring)
                else ring_0 (laurent_field complex_ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
       BETA_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_1; RING_POW];
      REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* X0F_S0_SUB.                                                               *)
(* ------------------------------------------------------------------------- *)

let X0F_S0_SUB = prove
   (`!n:num. (modular_jq complex_ring INSERT
              IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))
             SUBSET ring_carrier(x0_function_field_full complex_ring n)`,
    GEN_TAC THEN REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING];
      MP_TAC(ISPECL [`complex_ring`; `n:num`] MC_X0_FULL_GENS) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN DISCH_TAC
        THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC
        `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_UNION]]);;

(* ------------------------------------------------------------------------- *)
(* X0F_KSUM2.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0F_KSUM2 = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (f:num->A) (m:num).
          (!i. f i IN ring_carrier(subfield_generated (subfield_generated r t)
            u))
          ==> ring_sum r (0..m) f IN
              ring_carrier(subfield_generated (subfield_generated r t) u)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!i:num. (f:num->A) i IN ring_carrier(subfield_generated r t)`
      ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN FIRST_ASSUM(MP_TAC o SPEC `i:num`) THEN
      MP_TAC(ISPECL [`subfield_generated r t:A ring`; `u:A->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sum r (0..m) (f:num->A) =
                  ring_sum (subfield_generated (subfield_generated r t) u)
                    (0..m) f`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_SUBFIELD_GENERATED; FINITE_NUMSEG];
       REWRITE_TAC[RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* X0F_KMUL2.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0F_KMUL2 = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (x:A) (y:A).
          x IN ring_carrier(subfield_generated (subfield_generated r t) u) /\
          y IN ring_carrier(subfield_generated (subfield_generated r t) u)
          ==> ring_mul r x y IN
              ring_carrier(subfield_generated (subfield_generated r t) u)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (subfield_generated r t) u:A ring`;
      `x:A`; `y:A`] RING_MUL) THEN
    REWRITE_TAC x0f_sgops_thl THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0F_KPOW2.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0F_KPOW2 = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (x:A) (k:num).
          x IN ring_carrier(subfield_generated (subfield_generated r t) u)
          ==> ring_pow r x k IN
              ring_carrier(subfield_generated (subfield_generated r t) u)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (subfield_generated r t) u:A ring`;
      `x:A`; `k:num`] RING_POW) THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0F_COEF_K.                                                               *)
(* ------------------------------------------------------------------------- *)

let X0F_COEF_K = prove
   (`!n d i:num.
       ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
        (\s:num. ring_mul (laurent_field complex_ring)
               (laurent_const complex_ring (modular_polynomial d i s))
               (ring_pow (laurent_field complex_ring) (modular_jq complex_ring)
                 s))
       IN ring_carrier
           (subfield_generated (x0_function_field_full complex_ring n)
             (modular_jq complex_ring INSERT
              IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))`,
    REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` X0F_S0_SUB) THEN
    REWRITE_TAC[x0_function_field_full] THEN DISCH_TAC THEN
    MATCH_MP_TAC X0F_KSUM2 THEN X_GEN_TAC `s:num` THEN BETA_TAC THEN
    MATCH_MP_TAC X0F_KMUL2 THEN CONJ_TAC THEN TRY(MATCH_MP_TAC X0F_KPOW2) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0F_P0.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0F_P0 = prove
   (`!(r:A ring) (j:num). coeff j (ring_0(poly_ring r (:1))) = ring_0 r`,
    REWRITE_TAC[POLY_RING; poly_0; COEFF_POLY_CONST; COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* X0F_ALG_CRIT0.                                                            *)
(* ------------------------------------------------------------------------- *)

let X0F_ALG_CRIT0 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (a:num->A) (x:B) (N:num).
       ring_homomorphism(k,l) h /\ x IN ring_carrier l /\
       (!i. a i IN ring_carrier k) /\ ~(a N = ring_0 k) /\
       ring_sum l (0..N) (\i. ring_mul l (h(a i)) (ring_pow l x i)) = ring_0 l
       ==> algebraic_over (k,l) h x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[algebraic_over] THEN
      ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `p = ring_sum (poly_ring k (:1)) {t:num | t < N + 1}
       (\t. ring_mul (poly_ring k (:1)) (poly_const k ((a:num->A) t))
              (ring_pow (poly_ring k (:1)) (poly_var k one) t))` THEN
    SUBGOAL_THEN `!j:num. coeff j (p:(1->num)->A) = if j < N + 1 then a j else
      ring_0 k`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "p" THEN MATCH_MP_TAC COEFF_RING_SUM_MONOMIALS
       THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` ASSUME_TAC
      THENL
     [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg k (p:(1->num)->A) = N` ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN ASM_REWRITE_TAC[ARITH_RULE `(N:num) <
       N + 1`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
        UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM];
        ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `coeff (N:num) :((1->num)->A)->A`) THEN
      ASM_REWRITE_TAC[X0F_P0; ARITH_RULE `(N:num) < N + 1`];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(\v:1. (x:B))`;
        `p:(1->num)->A`]
        POLY_EXTEND_UNIVARIATE) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sum l (0..N) (\i. ring_mul l ((h:A->B)(a i)) (ring_pow l
        (x:B) i))` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN
      STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(i:num) <= N ==> i < N + 1`]]);;

(* ------------------------------------------------------------------------- *)
(* X0F_HOM.                                                                  *)
(* ------------------------------------------------------------------------- *)

let X0F_HOM = prove
   (`!(l:A ring) (s:A->bool). field l ==> ring_homomorphism(subfield_generated l
     s,l) I`,
    REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`l:A ring`; `s:A->bool`]
      FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[field_extension] THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* X0F_DOWN.                                                                 *)
(* ------------------------------------------------------------------------- *)

let X0F_DOWN = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (x:A).
          x IN ring_carrier(subfield_generated (subfield_generated r t) u)
          ==> x IN ring_carrier(subfield_generated r t)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated r t:A ring`; `u:A->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0F_ROOT_L.                                                               *)
(* ------------------------------------------------------------------------- *)

let X0F_ROOT_L = prove
   (`!n d:num. ~(d = 0) /\ d divides n
       ==> ring_sum (x0_function_field_full complex_ring n) (0..CARD(hnf_prim
         d))
            (\i:num. ring_mul (x0_function_field_full complex_ring n)
               (ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
                 (\s:num. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (modular_polynomial d i s))
                    (ring_pow (laurent_field complex_ring) (modular_jq
                      complex_ring) s)))
               (ring_pow (x0_function_field_full complex_ring n)
                 (laurent_qexpand complex_ring d (modular_jq complex_ring)) i))
                   =
           ring_0 (x0_function_field_full complex_ring n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `n:num` X0F_COEF_K) THEN MP_TAC(SPEC `n:num` X0F_B_SUB) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `laurent_qexpand complex_ring d (modular_jq
      complex_ring)`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC(x0_function_field_full :: RING_POW_SUBFIELD_GENERATED ::
      x0f_sgops_thl) THEN
    REPEAT DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUBFIELD_GENERATED o lhand o
      snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       BETA_TAC THEN
      MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP X0F_DOWN o SPECL [`d:num`;
         `i:num`]);
        MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC X0_QEXPAND_MODPOLY_ROOT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0F_ALG_GEN.                                                              *)
(* ------------------------------------------------------------------------- *)

let X0F_ALG_GEN = prove
   (`!n d:num. ~(d = 0) /\ d divides n
       ==> algebraic_over
            (subfield_generated (x0_function_field_full complex_ring n)
              (modular_jq complex_ring INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             x0_function_field_full complex_ring n) I
            (laurent_qexpand complex_ring d (modular_jq complex_ring))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC X0F_ALG_CRIT0 THEN
    EXISTS_TAC `\i:num. ring_sum (laurent_field complex_ring) (0..d *
      CARD(hnf_prim d))
                 (\s:num. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (modular_polynomial d i s))
                    (ring_pow (laurent_field complex_ring) (modular_jq
                      complex_ring) s))` THEN
    EXISTS_TAC `CARD(hnf_prim d)` THEN
    BETA_TAC THEN REWRITE_TAC[I_THM; X0F_COEF_K] THEN ASM_SIMP_TAC[X0F_ROOT_L;
      X0F_LEAD] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X0F_HOM THEN SIMP_TAC[X0_FULL_SUBFIELD; FIELD_COMPLEX_RING];
      MP_TAC(SPEC `n:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_MESON_TAC[];
      REWRITE_TAC(x0_function_field_full :: x0f_sgops_thl) THEN MATCH_MP_TAC
        FIELD_NONTRIVIAL THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* IMFR_GEN_EQ.                                                              *)
(* ------------------------------------------------------------------------- *)

let IMFR_GEN_EQ = prove
 (`!(r:A ring) s t.
     field r /\ t SUBSET s /\ s SUBSET ring_carrier(subfield_generated r t)
     ==> subfield_generated (subfield_generated r t) s = subfield_generated r
         t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN] THEN
  REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_MESON_TAC[SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_DEGREE_EQ.                                                        *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_DEGREE_EQ =
  let imfr_degcrit = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:num->A) (x:B) (N:num).
     field_extension(k,l) h /\ x IN ring_carrier l /\
     (!i. a i IN ring_carrier k) /\ ~(a N = ring_0 k) /\
     ring_sum l (0..N) (\i. ring_mul l (h(a i)) (ring_pow l x i)) = ring_0 l
     ==> poly_deg k (minimal_polynomial (k,l) h x) <= N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `algebraic_over (k:A ring,l:B ring) h x` ASSUME_TAC THENL
   [MATCH_MP_TAC X0F_ALG_CRIT0 THEN
    MAP_EVERY EXISTS_TAC [`a:num->A`; `N:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `p = ring_sum (poly_ring k (:1)) {t:num | t < N + 1}
     (\t. ring_mul (poly_ring k (:1)) (poly_const k ((a:num->A) t))
            (ring_pow (poly_ring k (:1)) (poly_var k one) t))` THEN
  SUBGOAL_THEN `!j:num. coeff j (p:(1->num)->A) = if j < N + 1 then a j else
    ring_0 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "p" THEN MATCH_MP_TAC COEFF_RING_SUM_MONOMIALS THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` ASSUME_TAC
  THENL [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg k (p:(1->num)->A) = N` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
    ASM_REWRITE_TAC[ARITH_RULE `(N:num) < N + 1`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `poly_deg k (p:(1->num)->A)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[LE_REFL]] THEN
  MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `coeff (N:num) :((1->num)->A)->A`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(N:num) < N + 1`] THEN
    ASM_REWRITE_TAC[poly_0; COEFF_POLY_CONST; COND_ID];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(\v:1. (x:B))`;
      `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum l (0..N) (\i. ring_mul l ((h:A->B)(a i))
      (ring_pow l (x:B) i))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) <= N ==> i < N + 1`]]) in
 prove
 (`!n. ~(n = 0)
       ==> extension_degree
            (subfield_generated (x0_function_field_full complex_ring n)
              (modular_jq complex_ring INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             x0_function_field_full complex_ring n) I =
           CARD (group_cosets modular_group (congruence_subgroup_0 n))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN
  ASM_SIMP_TAC[X0_FULL_DEGREE_GE] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0_FULL_FINITE_OVER_JQ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(SPECL [`n:num`; `n:num`] X0F_ALG_GEN) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand complex_ring n (modular_jq complex_ring) IN
    ring_carrier(x0_function_field_full complex_ring n)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (x0_function_field_full complex_ring n)
     (laurent_qexpand complex_ring n (modular_jq complex_ring) INSERT
      IMAGE I (ring_carrier (subfield_generated
       (x0_function_field_full complex_ring n)
       (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))))) =
    x0_function_field_full complex_ring n`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP X0_FULL_JN_GENERATES (ASSUME `~(n = 0)`)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] THEN
      GEN_REWRITE_TAC RAND_CONV [th] THEN ASSUME_TAC(SYM th)) THEN
    MATCH_MP_TAC IMFR_GEN_EQ THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[IMAGE_I] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`x0_function_field_full complex_ring n`;
        `modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      MP_TAC(SPEC `n:num` X0F_S0_SUB) THEN SET_TAC[];
      ASM_REWRITE_TAC[INSERT_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
    `x0_function_field_full complex_ring n`;
    `laurent_qexpand complex_ring n (modular_jq complex_ring)`]
   EXTENSION_DEGREE_SIMPLE) THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
    `x0_function_field_full complex_ring n`;
    `laurent_qexpand complex_ring n (modular_jq complex_ring)`]
   SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM CARD_HNF_PRIM] THEN
  MATCH_MP_TAC imfr_degcrit THEN
  EXISTS_TAC `\i:num. ring_sum (laurent_field complex_ring)
     (0..n * CARD(hnf_prim n))
     (\s:num. ring_mul (laurent_field complex_ring)
        (laurent_const complex_ring (modular_polynomial n i s))
        (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) s))`
            THEN
  BETA_TAC THEN REWRITE_TAC[I_THM; X0F_COEF_K] THEN
  ASM_SIMP_TAC[X0F_ROOT_L; X0F_LEAD; DIVIDES_REFL] THEN
  REWRITE_TAC(x0_function_field_full :: x0f_sgops_thl) THEN
  MATCH_MP_TAC FIELD_NONTRIVIAL THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_CONJ_EMBEDDING.                                                   *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_CONJ_EMBEDDING =
  let imfr_t1_gl = list_mk_forall([`x:((1->num)->complex)#((1->num)->complex)->
      bool`;
     `f:complex->complex`; `w:complex`],
   mk_imp(mk_conj(x0q_r_fn `x:((1->num)->complex)#((1->num)->complex)->bool`
                    `f:complex->complex`, `norm(w:complex) = &1`),
          x0q_r_fn `laurent_qtwist complex_ring (w:complex)
                    (x:((1->num)->complex)#((1->num)->complex)->bool)`
                 `\u:complex. (f:complex->complex)(w * u)`)) in
  let imfr_twist_rep = prove(imfr_t1_gl,
 (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
   ASSUME_TAC) THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_0]) THEN
    ASM_MESON_TAC[REAL_ARITH `~(&0 = (&1:real))`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (c:real)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\v:1->num. inv(w) pow m * w pow (v one) * (s:(1->num)->complex) v`;
    `m:num`; `c:real`; `r:real`] THEN
  ASM_REWRITE_TAC[X0Q_CAR] THEN REPEAT CONJ_TAC) THENL
 [(X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[coeff] THEN BETA_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_INV] THEN
  ASM_REWRITE_TAC[REAL_INV_1; REAL_POW_ONE; REAL_MUL_LID]);
  (SUBGOAL_THEN `!y:(1->num)->complex.
     ring_div (laurent_field complex_ring) (laurent_embed complex_ring y)
      (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m) IN
     ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING; X0Q_CAR;
              laurent_t];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; LAURENT_COEFF_QTWIST; COMPLEX_RING_CLAUSES;
               IN_UNIV; LAURENT_COEFF_REP; X0Q_CAR]) THEN
  (MATCH_MP_TAC(MESON[INT_ARITH `!i d:int. (i + d) - d = i`]
        `!P d:int. (!j. P (j - d)) ==> !i:int. P i`) THEN
  EXISTS_TAC `&m:int` THEN BETA_TAC THEN
  X_GEN_TAC `j:int` THEN REWRITE_TAC[INT_SUB_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]) THEN
  (FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; coeff; INT_SUB] THEN BETA_TAC) THEN
  (ASM_SIMP_TAC[UNIT_GROUP_ZPOW_ADD; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
               IN_UNIV] THEN
  REWRITE_TAC[UNIT_GROUP_ZPOW_POW; COMPLEX_RING_CLAUSES; COMPLEX_POW_INV] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]) THEN
  (REWRITE_TAC[COMPLEX_RING_INV; COMPLEX_RING_POW]);
  (FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[]
   `eventually (p:complex->bool) n ==> eventually p n`)) THEN
  REWRITE_TAC[EVENTUALLY_AT; GSYM COMPLEX_VEC_0] THEN
  REWRITE_TAC[DIST_0] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d (inv r)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_INV_EQ] THEN
  X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w * u:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `r * norm(u:complex) < &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:real`; `norm(u:complex)`; `inv r:real`] REAL_LT_LMUL) THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `summable (from 0) (\n. coeff n s * (w * u:complex) pow n)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
    EXISTS_TAC `\n:num. Cx c * Cx(r * norm(u:complex)) pow n` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN MATCH_MP_TAC SUMMABLE_GP THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_NORM] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`];
      REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; REAL_CX; RE_CX] THEN
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
      EXISTS_TAC `0` THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
      ASM_REWRITE_TAC[REAL_MUL_LID; REAL_ABS_MUL; REAL_ABS_NORM] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`;
                   REAL_ARITH `&0 <= (x:real) ==> abs x = x`;
                   REAL_POW_MUL; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(\n. coeff n (\v:1->num. inv w pow m * w pow v one * s v) *
                     (u:complex) pow n) =
                (\n. inv w pow m * (coeff n s * (w * u) pow n))`
   SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; coeff; COMPLEX_POW_MUL] THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[BETA_RULE(MATCH_MP INFSUM_COMPLEX_LMUL th)]) THEN
  REWRITE_TAC[complex_div; COMPLEX_POW_MUL; COMPLEX_INV_MUL;
              COMPLEX_POW_INV] THEN
  REWRITE_TAC[COMPLEX_MUL_AC])]) in
  let imfr_t2_gl = `!n a b d:num. ~(n = 0) /\
      (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN
      hnf_prim n
  ==> ring_sum (laurent_field complex_ring) (0..CARD(hnf_prim n))
       (\k:num. ring_mul (laurent_field complex_ring)
          (ring_sum (laurent_field complex_ring) (0..n * CARD(hnf_prim n))
            (\i:num. ring_mul (laurent_field complex_ring)
                  (laurent_const complex_ring (modular_polynomial n k i))
                  (ring_pow (laurent_field complex_ring)
                     (laurent_qexpand complex_ring n (modular_jq complex_ring))
                     i)))
          (ring_pow (laurent_field complex_ring)
             (laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &n))))
                (laurent_qexpand complex_ring (a * a)
                   (modular_jq complex_ring))) k)) =
      ring_0 (laurent_field complex_ring)` in
  let imfr_qnome_norm = prove
 (`!t. norm(nome (&1) (Cx t)) = &1`,
  GEN_TAC THEN REWRITE_TAC[nome] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx t / Cx(&1) = ii * Cx(&2 * pi * t)`
   SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; COMPLEX_DIV_1] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[NORM_CEXP_II]]) in
  let imfr_w = `nome (&1) (Cx(&b / (&a * &n)))` in
  let imfr_fq = mk_abs(`u:complex`, x0q_jat_fn `(u:complex) pow n`) in
  let imfr_gq = mk_abs(`u:complex`,
  x0q_jat_fn (mk_comb(mk_comb(`(pow):complex->num->complex`,
     mk_comb(mk_comb(`( * ):complex->complex->complex`, imfr_w), `u:complex`)),
     `a * a:num`))) in
  let imfr_conj_root = prove(imfr_t2_gl,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:num) * d = n` ASSUME_TAC THENL
   [UNDISCH_TAC `(ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim n` THEN
    REWRITE_TAC[hnf_prim; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HECKE_MATRICES_DET o CONJUNCT1) THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_OF_NUM_MUL; MULT_CLAUSES;
                INT_SUB_RZERO;
                INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a:num) = 0) /\ ~((d:num) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC]) THEN
  (MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [`modular_polynomial n`; `n * CARD(hnf_prim n)`; `CARD(hnf_prim n)`;
    `laurent_qexpand complex_ring n (modular_jq complex_ring)`;
    mk_comb(mk_comb(`laurent_qtwist complex_ring`, imfr_w),
      `laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)`);
    imfr_fq; imfr_gq] IMFQ_DGEN)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `n:num` X0Q_QEXP) THEN ASM_REWRITE_TAC[];
      MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
        [`laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)`;
         mk_abs(`u:complex`, x0q_jat_fn `(u:complex) pow (a * a)`); imfr_w]
        imfr_twist_rep)) THEN
      REWRITE_TAC[imfr_qnome_norm] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(SPEC `a * a:num` X0Q_QEXP) THEN ASM_REWRITE_TAC[MULT_EQ_0]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] IMFQ_ZERO)
      th)) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC) THEN
  (REWRITE_TAC[GSYM NOME_ADD] THEN
  SUBGOAL_THEN `Cx(&b / (&a * &n)) + z IN upper_halfplane /\
      Cx(&n) * z IN upper_halfplane`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX; REAL_ADD_LID;
                IM_MUL_CX] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:complex`; `n:num`] X0Q_JZD) THEN
  MP_TAC(SPECL [`Cx(&b / (&a * &n)) + z`; `a * a:num`] X0Q_JZD) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `Cx(&(a * a)) * (Cx(&b / (&a * &n)) + z) =
                fractional_linear (ring_mat2 (&a) (&b) (&0) (&d):mat2)
                    (Cx(&n) * z)`
   SUBST1_TAC THENL
   [REWRITE_TAC[MOEBIUS_HNF] THEN
    UNDISCH_TAC `(a:num) * d = n` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; CX_DIV; CX_ADD] THEN
    SUBGOAL_THEN `~(Cx(&a) = Cx(&0)) /\ ~(Cx(&d) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`;
    `\X Y. vsum (0..CARD(hnf_prim n))
       (\k. vsum (0..n * CARD(hnf_prim n))
          (\i. modular_polynomial n k i * X pow i) * Y pow k)`;
    `(ring_mat2 (&a) (&b) (&0) (&d):mat2)`; `Cx(&n) * z`]
    JINV_HNF_PRIM_RELATION) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULAR_POLYNOMIAL_ROOT])) in
  let imfr_mpdeg = prove
 (`!(h:A->B) k l x q.
        field_extension (k,l) h /\ algebraic_over (k,l) h x /\
        q IN ring_carrier(poly_ring k (:1)) /\ monic k q /\
        poly_deg k q <= poly_deg k (minimal_polynomial (k,l) h x) /\
        poly_extend (k,l) h (\v. x) q = ring_0 l
        ==> minimal_polynomial (k,l) h x = q`,
  (* Library/fieldtheory.ml *)
  ACCEPT_TAC MINIMAL_POLYNOMIAL_UNIQUE_DEG) in
  let imfr_ext_gl = `!(k:A ring) (l:B ring) (l':C ring) (f:A->B) (g:A->C)
      (a:num->A)
    (x:B) (b:C) (N:num).
   field_extension(k,l) f /\ algebraic_over(k,l) f x /\
   N <= poly_deg k (minimal_polynomial(k,l) f x) /\
   (!i. a i IN ring_carrier k) /\ a N = ring_1 k /\
   ring_sum l (0..N) (\i. ring_mul l (f(a i)) (ring_pow l x i)) = ring_0 l /\
   ring_homomorphism(k,l') g /\ b IN ring_carrier l' /\
   ring_sum l' (0..N) (\i. ring_mul l' (g(a i)) (ring_pow l' b i)) = ring_0 l'
   ==> ?h. ring_homomorphism
             (subring_generated l (x INSERT IMAGE f (ring_carrier k)), l') h /\
           (!y. y IN ring_carrier k ==> h(f y) = g y) /\ h x = b` in
  let imfr_ext_root = prove(imfr_ext_gl,
 REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_OVER_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10]; ALL_TAC] THEN
  ABBREV_TAC `p = ring_sum (poly_ring k (:1)) {t:num | t < N + 1}
     (\t. ring_mul (poly_ring k (:1)) (poly_const k ((a:num->A) t))
            (ring_pow (poly_ring k (:1)) (poly_var k one) t))` THEN
  SUBGOAL_THEN `!j:num. coeff j (p:(1->num)->A) =
                 if j < N + 1 then a j else ring_0 k` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "p" THEN MATCH_MP_TAC COEFF_RING_SUM_MONOMIALS THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` ASSUME_TAC
  THENL [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg k (p:(1->num)->A) = N` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
    ASM_REWRITE_TAC[ARITH_RULE `(N:num) < N + 1`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `minimal_polynomial(k,l) (f:A->B) x = p` ASSUME_TAC THENL
   [MATCH_MP_TAC imfr_mpdeg THEN
    ASM_REWRITE_TAC[monic; ARITH_RULE `(N:num) < N + 1`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `f:A->B`; `(\v:1. (x:B))`;
      `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum l (0..N) (\i. ring_mul l ((f:A->B)(a i))
                  (ring_pow l (x:B) i))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) <= N ==> i < N + 1`];
    ALL_TAC] THEN
  MATCH_MP_TAC SIMPLE_ALGEBRAIC_EXTEND_HOMOMORPHISM_ROOT THEN
  ASM_REWRITE_TAC[poly_eval] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `g:A->C`; `(\v:1. (b:C))`;
    `p:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `g:A->C`; `(\v:1. (b:C))`;
    `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum l' (0..N) (\i. ring_mul l' ((g:A->C)(a i))
                (ring_pow l' (b:C) i))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `(i:num) <= N ==> i < N + 1`]) in
  let imfr_r2_gl = `!n a b d:num. ~(n = 0) /\
      (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN
      hnf_prim n
  ==> ?emb. ring_homomorphism(x0_function_field_full complex_ring n,
                              laurent_field complex_ring) emb /\
            (!y. y IN ring_carrier(subfield_generated (x0_function_field_full
                complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
                 ==> emb y = laurent_qexpand complex_ring n y) /\
            emb (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
            laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &n))))
              (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring))`
                  in
 prove(imfr_r2_gl,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0_FULL_FINITE_OVER_JQ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(SPECL [`n:num`; `n:num`] X0F_ALG_GEN) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand complex_ring n (modular_jq complex_ring) IN
    ring_carrier(x0_function_field_full complex_ring n)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (x0_function_field_full complex_ring n)
     (laurent_qexpand complex_ring n (modular_jq complex_ring) INSERT
      IMAGE I (ring_carrier (subfield_generated
       (x0_function_field_full complex_ring n)
       (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))))) =
    x0_function_field_full complex_ring n`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP X0_FULL_JN_GENERATES (ASSUME `~(n = 0)`)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] THEN
      GEN_REWRITE_TAC RAND_CONV [th] THEN ASSUME_TAC(SYM th)) THEN
    MATCH_MP_TAC IMFR_GEN_EQ THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[IMAGE_I] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`x0_function_field_full complex_ring n`;
        `modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      MP_TAC(SPEC `n:num` X0F_S0_SUB) THEN SET_TAC[];
      ASM_REWRITE_TAC[INSERT_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated (x0_function_field_full
      complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
           laurent_field complex_ring)
                 (laurent_qexpand complex_ring n)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
           `x0_function_field_full complex_ring n`;
      `laurent_field complex_ring`; `I:(((1->num)->complex)#((1->num)->
          complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`;
      `laurent_qexpand complex_ring n o (I:(((1->num)->complex)#((1->num)->
          complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`]
      RING_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC X0F_HOM THEN REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
      MP_TAC(ISPECL [`x0_function_field_full complex_ring n`;
        `laurent_field complex_ring`; `laurent_field complex_ring`;
        `I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
            complex)#((1->num)->complex)->bool)`; `laurent_qexpand complex_ring
            n`]
        RING_HOMOMORPHISM_COMPOSE) THEN
      REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[x0_function_field_full] THEN MATCH_MP_TAC X0F_HOM THEN
        SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
        MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QEXPAND THEN
        ASM_REWRITE_TAC[FIELD_COMPLEX_RING]]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~((a:num) = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `(ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim n` THEN
    REWRITE_TAC[hnf_prim; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HECKE_MATRICES_DET o CONJUNCT1) THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_OF_NUM_MUL; MULT_CLAUSES;
                INT_SUB_RZERO;
                INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(hnf_prim n) <= poly_deg (subfield_generated
      (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
     (minimal_polynomial (subfield_generated (x0_function_field_full
         complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
           x0_function_field_full complex_ring n) (I:(((1->num)->complex)#((1->
           num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
           bool)) (laurent_qexpand complex_ring n (modular_jq complex_ring)))`
           ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
       num)->complex)#((1->num)->complex)->bool)`; `subfield_generated
       (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
           `x0_function_field_full complex_ring n`; `laurent_qexpand
           complex_ring n (modular_jq complex_ring)`] EXTENSION_DEGREE_SIMPLE)
           THEN
    MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool)`; `subfield_generated
        (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
           `x0_function_field_full complex_ring n`; `laurent_qexpand
           complex_ring n (modular_jq complex_ring)`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[X0_FULL_DEGREE_EQ; CARD_HNF_PRIM] THEN
    ARITH_TAC;
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
           `x0_function_field_full complex_ring n`; `laurent_field
           complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)->bool)->
           (((1->num)->complex)#((1->num)->complex)->bool)`;
    `laurent_qexpand complex_ring n`; `\i:num. ring_sum (laurent_field
        complex_ring) (0..n * CARD(hnf_prim n))
      (\s:num. ring_mul (laurent_field complex_ring)
         (laurent_const complex_ring (modular_polynomial n i s))
         (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) s))`;
             `laurent_qexpand complex_ring n (modular_jq complex_ring)`;
             `laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &n))))
      (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring))`;
          `CARD(hnf_prim n)`]
    imfr_ext_root) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[I_THM]) THEN
  (ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[X0F_COEF_K];
      REWRITE_TAC(x0_function_field_full :: x0f_sgops_thl) THEN
      ASM_SIMP_TAC[X0F_LEAD];
      ASM_SIMP_TAC[X0F_ROOT_L; DIVIDES_REFL];
      SUBGOAL_THEN `modular_jq complex_ring IN
                    ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
        REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN
        MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:A) IN s ==> x IN t`) THEN
        REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`complex_ring`; `nome (&1) (Cx(&b / (&a * &n)))`;
        `laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)`]
        LAURENT_COEFF_QTWIST) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                   NOME_NZ; LAURENT_QEXPAND; MULT_EQ_0];
      (MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `d:num`] imfr_conj_root) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `modular_jq complex_ring IN
                ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:A) IN s ==> x IN t`) THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. laurent_const complex_ring c IN
                    ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND)
      THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun hom ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM hom; FINITE_NUMSEG; RING_MUL;
                 RING_POW] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL hom;
                 MATCH_MP RING_HOMOMORPHISM_POW hom; RING_POW;
                 LAURENT_QEXPAND_CONST; FIELD_COMPLEX_RING;
                 COMPLEX_RING_CLAUSES; IN_UNIV]))];
    (MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool)`; `subfield_generated
        (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
           `x0_function_field_full complex_ring n`; `laurent_qexpand
           complex_ring n (modular_jq complex_ring)`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[I_THM])]));;

(* ------------------------------------------------------------------------- *)
(* IMFR_HNF_MEM.                                                             *)
(* ------------------------------------------------------------------------- *)

let IMFR_HNF_MEM = prove
 (`!n a b d:num. ~(n = 0) /\ ring_mat2 (&a) (&b) (&0) (&d) IN hnf_prim n
     ==> a * d = n /\ b < d /\ ~(a = 0) /\ ~(d = 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES; MAT2_EQ; INT_OF_NUM_EQ]
  THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* IMFR_W_POW.                                                               *)
(* ------------------------------------------------------------------------- *)

let IMFR_W_POW = prove
 (`!n a b d:num. a * d = n /\ ~(a = 0) /\ ~(d = 0)
     ==> nome (&1) (Cx(&b / (&a * &n))) pow (a * a) =
         cexp(Cx(&2) * Cx pi * ii * Cx(&b / &d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(&a) = Cx(&0)) /\ ~(Cx(&d) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_NORM_CONJ_PRODUCT.                                                *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_NORM_CONJ_PRODUCT =
  let imfr_tw_ord = prove
 (`!(w:complex) (m:num). ~(w = Cx(&0)) /\ ~(m = 0)
    ==> laurent_coeff complex_ring (--(&m))
          (laurent_qtwist complex_ring w
            (laurent_qexpand complex_ring m (modular_jq complex_ring))) =
        inv(w pow m) /\
        !i:int. i < --(&m)
          ==> laurent_coeff complex_ring i
                (laurent_qtwist complex_ring w
                  (laurent_qexpand complex_ring m (modular_jq complex_ring))) =
              Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP MODULAR_JQ FIELD_COMPLEX_RING) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`complex_ring`; `m:num`; `modular_jq complex_ring`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qc")) THEN
  MP_TAC(ISPECL [`complex_ring`; `w:complex`;
    `laurent_qexpand complex_ring m (modular_jq complex_ring)`]
    LAURENT_COEFF_QTWIST) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  REMOVE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&m divides --(&m:int) /\ --(&m:int) div &m = --(&1)`
     (fun th -> REWRITE_TAC[th]) THENL
     [SUBGOAL_THEN `--(&m):int = &m * --(&1)` SUBST1_TAC THENL
       [INT_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ASM_SIMP_TAC[MC_INT_DIV_LMUL]];
      ALL_TAC] THEN
    REWRITE_TAC[REWRITE_RULE[COMPLEX_RING_CLAUSES]
      (MATCH_MP MODULAR_JQ_COEFF_NEG1 FIELD_COMPLEX_RING)] THEN
    REWRITE_TAC[UNIT_GROUP_ZPOW_POW; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID;
                COMPLEX_RING_INV; COMPLEX_RING_POW];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
    REWRITE_TAC[CONJUNCT2(MATCH_MP MODULAR_JQ FIELD_COMPLEX_RING)] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_RZERO]
        THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    SUBGOAL_THEN `&0 <= &m * (q + &1):int` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS];
      ASM_INT_ARITH_TAC]]) in
  let imfr_r4_gl = `!n a b d a' b' d':num.
  ~(n = 0) /\ (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim n /\
  (ring_mat2 (&a') (&b') (&0) (&d'):mat2) IN hnf_prim n /\
  laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &n))))
    (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)) =
  laurent_qtwist complex_ring (nome (&1) (Cx(&b' / (&a' * &n))))
    (laurent_qexpand complex_ring (a' * a') (modular_jq complex_ring))
  ==> a = a' /\ b = b' /\ d = d'` in
  let imfr_conj_distinct = prove(imfr_r4_gl,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `a':num`; `b':num`; `d':num`] IMFR_HNF_MEM) THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `d:num`] IMFR_HNF_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `!x:complex. ~(nome (&1) x = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[nome; CEXP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`nome (&1) (Cx(&b' / (&a' * &n)))`; `a' * a':num`]
    imfr_tw_ord) THEN
  MP_TAC(ISPECL [`nome (&1) (Cx(&b / (&a * &n)))`; `a * a:num`]
    imfr_tw_ord) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "z1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "z2")) THEN
  SUBGOAL_THEN `a * a = a' * a':num` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC(INT_ARITH `~(--x < --y) /\ ~(--y < --x) ==> x:int = y`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [REMOVE_THEN "z2" (MP_TAC o SPEC `--(&(a * a)):int`) THEN
      ASM_REWRITE_TAC[COMPLEX_INV_EQ_0; COMPLEX_POW_EQ_0];
      REMOVE_THEN "z1" (MP_TAC o SPEC `--(&(a' * a')):int`) THEN
      ASM_REWRITE_TAC[COMPLEX_INV_EQ_0; COMPLEX_POW_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `a:num = a'` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `a * a = a' * a':num` THEN
    REWRITE_TAC[GSYM EXP_2; EXP_MONO_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `d:num = d'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[EQ_MULT_LCANCEL]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `nome (&1) (Cx(&b / (&a' * &n))) pow (a' * a') =
    nome (&1) (Cx(&b' / (&a' * &n))) pow (a' * a')`
  MP_TAC THENL [ASM_MESON_TAC[COMPLEX_INV_INV]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `a':num`; `b':num`; `d':num`] IMFR_W_POW) THEN
  MP_TAC(SPECL [`n:num`; `a':num`; `b:num`; `d':num`] IMFR_W_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ] THEN DISCH_TAC THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `d':num` THEN ASM_REWRITE_TAC[]) in
  let imfr_norm_prod = prove
 (`!(h:A->B) (g:A->C) (sig:D->B->C) k l r s.
     finite_extension(k,l) h /\ separable_extension(k,l) h /\ field r /\
     ring_homomorphism(k,r) g /\ FINITE s /\ extension_degree(k,l) h <= CARD s
         /\
     (!c. c IN s ==> ring_homomorphism(l,r) (sig c) /\
                     !y. y IN ring_carrier k ==> sig c (h y) = g y) /\
     (!c c'. c IN s /\ c' IN s /\
             (!x. x IN ring_carrier l ==> sig c x = sig c' x) ==> c = c')
     ==> !x. x IN ring_carrier l
             ==> g(algebra_norm(k,l) h x) = ring_product r s (\c. sig c x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `r:C ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(C#num) ring`
    (X_CHOOSE_THEN `j:C->C#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_homomorphism(k,m) ((j:C->C#num) o (g:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN s ==> !x:B. x IN ring_carrier l
     ==> (sig:D->B->C) c x IN ring_carrier r` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `(c:D) IN s`)) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c c'. c IN s /\ c' IN s /\
     RESTRICTION (ring_carrier l) ((j:C->C#num) o (sig:D->B->C) c) =
     RESTRICTION (ring_carrier l) (j o sig c') ==> c = c'` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `y:B`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `(j:C->C#num) o (g:A->C)`; `k:A ring`; `l:B ring`;
    `m:(C#num) ring`; `x:B`] ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[o_THM]
      THEN
  DISCH_THEN(LABEL_TAC "nm") THEN
  SUBGOAL_THEN
   `FINITE(ring_homomorphism_extensions(k,l,m) (h:A->B,(j:C->C#num) o (g:A->
       C))) /\
    CARD(ring_homomorphism_extensions(k,l,m) (h,j o g)) <= CARD(s:D->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `(j:C->C#num) o (g:A->C)`; `k:A ring`; `l:B ring`;
      `m:(C#num) ring`] SEPARABLE_DEGREE) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    SUBGOAL_THEN `separable_degree(k,l) (h:A->B) = extension_degree(k,l) h`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[SEPARABLE_DEGREE_EQ_EXTENSION_DEGREE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism_extensions(k,l,m) (h:A->B,(j:C->C#num) o (g:A->C)) =
    IMAGE (\c. RESTRICTION (ring_carrier l) (j o (sig:D->B->C) c)) s`
  (fun th -> REMOVE_THEN "nm" MP_TAC THEN REWRITE_TAC[th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[]
       THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:D` THEN DISCH_TAC
         THEN
      MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                      ring_monomorphism];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        ASM_SMT_TAC[ring_monomorphism];
        ASM_SIMP_TAC[o_THM]];
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(s:D->bool)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_product m (IMAGE (\c. RESTRICTION (ring_carrier l)
       ((j:C->C#num) o (sig:D->B->C) c)) s) (\t. t x) =
    j(ring_product r s (\c. sig c x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:(C#num) ring`;
      `\c. RESTRICTION (ring_carrier l) ((j:C->C#num) o (sig:D->B->C) c)`;
      `\t:B->C#num. t x`; `s:D->bool`] RING_PRODUCT_IMAGE) THEN
    ANTS_TAC THENL [BETA_TAC THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(r,m) (j:C->C#num)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\c. (sig:D->B->C) c x`; `s:D->bool`]
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT
        (ASSUME `ring_homomorphism(r,m) (j:C->C#num)`))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[o_THM; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u v. u IN ring_carrier r /\ v IN ring_carrier r /\
      (j:C->C#num) u = j v ==> u = v` MATCH_MP_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  REWRITE_TAC[RING_PRODUCT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
    UNDISCH_TAC `ring_homomorphism(k,r) (g:A->C)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ASM_SMT_TAC[]]) in
  let imfr_r4n_gl = `!n. ~(n = 0)
  ==> ?sg. (!a b d. (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim n
        ==> ring_homomorphism(x0_function_field_full complex_ring n,
                              laurent_field complex_ring)
              (sg (ring_mat2 (&a) (&b) (&0) (&d):mat2)) /\
            (!y. y IN ring_carrier(subfield_generated
                   (x0_function_field_full complex_ring n)
                   (modular_jq complex_ring INSERT
                    IMAGE (laurent_const complex_ring) (ring_carrier
                        complex_ring)))
                 ==> sg (ring_mat2 (&a) (&b) (&0) (&d):mat2) y =
                     laurent_qexpand complex_ring n y) /\
            sg (ring_mat2 (&a) (&b) (&0) (&d):mat2)
              (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
            laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &n))))
              (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)))
                  /\
      (!f. f IN ring_carrier(x0_function_field_full complex_ring n)
           ==> laurent_qexpand complex_ring n
                 (algebra_norm(subfield_generated
                    (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring INSERT
                     IMAGE (laurent_const complex_ring) (ring_carrier
                         complex_ring)),
                   x0_function_field_full complex_ring n) I f) =
               ring_product (laurent_field complex_ring) (hnf_prim n)
                 (\M. sg M f))` in
 prove(imfr_r4n_gl,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
   (REWRITE_RULE[ASSUME `~(n = 0)`] (SPEC `n:num` X0_FULL_CONJ_EMBEDDING))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num->num->(((1->num)->complex)#((1->num)->
      complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`
      (LABEL_TAC "e")) THEN
  ABBREV_TAC `sig = \(M:mat2). @t. ?a b d. M =
      (ring_mat2 (&a) (&b) (&0) (&d):mat2) /\
    t = (e:num->num->num->(((1->num)->complex)#((1->num)->complex)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool)) a b d` THEN
  SUBGOAL_THEN `!a b d. (sig:mat2->(((1->num)->complex)#((1->num)->complex)->
      bool)->(((1->num)->complex)#((1->num)->complex)->bool))
          (ring_mat2 (&a) (&b)
      (&0) (&d):mat2) = e a b d`
  (LABEL_TAC "se") THENL
   [EXPAND_TAC "sig" THEN REPEAT GEN_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[MAT2_EQ; INT_OF_NUM_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `sig:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
      num)->complex)#((1->num)->complex)->bool)` THEN
  CONJ_TAC THENL
   [USE_THEN "se" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "e" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `f:(((1->num)->complex)#((1->num)->complex)->bool)` THEN DISCH_TAC
      THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated (x0_function_field_full
      complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
           laurent_field complex_ring)
                 (laurent_qexpand complex_ring n)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
           `x0_function_field_full complex_ring n`;
      `laurent_field complex_ring`; `I:(((1->num)->complex)#((1->num)->
          complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`;
      `laurent_qexpand complex_ring n o (I:(((1->num)->complex)#((1->num)->
          complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`]
      RING_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC X0F_HOM THEN REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
      MP_TAC(ISPECL [`x0_function_field_full complex_ring n`;
        `laurent_field complex_ring`; `laurent_field complex_ring`;
        `I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
            complex)#((1->num)->complex)->bool)`; `laurent_qexpand complex_ring
            n`]
        RING_HOMOMORPHISM_COMPOSE) THEN
      REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[x0_function_field_full] THEN MATCH_MP_TAC X0F_HOM THEN
        SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
        MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QEXPAND THEN
        ASM_REWRITE_TAC[FIELD_COMPLEX_RING]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(laurent_field complex_ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_const complex_ring`; `complex_ring`;
      `laurent_field complex_ring`] PRIME_SUBFIELD_TOWER_LAW) THEN
    SIMP_TAC[LAURENT_CONST; LAURENT_FIELD; FIELD_COMPLEX_RING;
             RING_CHAR_COMPLEX_RING] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
      num)->complex)#((1->num)->complex)->bool)`; `laurent_qexpand complex_ring
      n`;
    `sig:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool)`; `subfield_generated
        (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
        `x0_function_field_full complex_ring n`;
    `laurent_field complex_ring`; `hnf_prim n`] imfr_norm_prod) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[X0_FULL_FINITE_OVER_JQ];
      MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; X0_FULL_FINITE_OVER_JQ] THEN
      MP_TAC(ISPECL [`laurent_qexpand complex_ring n`; `subfield_generated
          (x0_function_field_full complex_ring n) (modular_jq complex_ring
          INSERT IMAGE (laurent_const complex_ring) (ring_carrier
          complex_ring))`;
        `laurent_field complex_ring`] PRIME_SUBFIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; X0_FULL_SUBFIELD;
          FIELD_COMPLEX_RING;
                   LAURENT_FIELD] THEN TRY(MESON_TAC[]);
      SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FINITE_HNF_PRIM];
      ASM_SIMP_TAC[X0_FULL_DEGREE_EQ; CARD_HNF_PRIM; LE_REFL];
      ALL_TAC;
      ALL_TAC];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THENL
  [X_GEN_TAC `c:mat2` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[hnf_prim; IN_ELIM_THM]) THEN
  REWRITE_TAC[IN_HECKE_MATRICES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  USE_THEN "se" (fun th -> REWRITE_TAC[th; I_THM]) THEN
  USE_THEN "e" (MP_TAC o SPECL [`a:num`; `b:num`; `d:num`]) THEN
  ASM_SIMP_TAC[];
   REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(c':mat2) IN hnf_prim n`) THEN
  MP_TAC(ASSUME `(c:mat2) IN hnf_prim n`) THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `d:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
    o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num` (X_CHOOSE_THEN
      `d':num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
    o CONJUNCT1) THEN
  REWRITE_TAC[MAT2_EQ; INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC imfr_conj_distinct THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "e" (fun th -> MP_TAC(CONJUNCT2(CONJUNCT2(MP
     (SPECL [`a:num`; `b:num`; `d:num`] th)
     (ASSUME `(ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim n`))))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "e" (fun th -> MP_TAC(CONJUNCT2(CONJUNCT2(MP
     (SPECL [`a':num`; `b':num`; `d':num`] th)
     (ASSUME `(ring_mat2 (&a') (&b') (&0) (&d'):mat2) IN hnf_prim n`))))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "se" (fun th -> REWRITE_TAC[GSYM th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPEC `n:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* IMFR_KQEXP_HOM.                                                           *)
(* ------------------------------------------------------------------------- *)

let IMFR_KQEXP_HOM = prove
 (`!n. ~(n = 0)
       ==> ring_homomorphism(subfield_generated (x0_function_field_full
           complex_ring n)
             (modular_jq complex_ring INSERT
              IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             laurent_field complex_ring)
            (laurent_qexpand complex_ring n)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (x0_function_field_full complex_ring n)
  (modular_jq complex_ring INSERT
   IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
       `x0_function_field_full complex_ring n`;
  `laurent_field complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)->
      bool)->(((1->num)->complex)#((1->num)->complex)->bool)`;
  `laurent_qexpand complex_ring n o (I:(((1->num)->complex)#((1->num)->
      complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))`]
  RING_HOMOMORPHISM_COMPOSE) THEN
REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
 [MATCH_MP_TAC X0F_HOM THEN REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
  MP_TAC(ISPECL [`x0_function_field_full complex_ring n`;
    `laurent_field complex_ring`; `laurent_field complex_ring`;
    `I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool)`; `laurent_qexpand complex_ring n`]
    RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN MATCH_MP_TAC X0F_HOM THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QEXPAND THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING]]]);;

(* ------------------------------------------------------------------------- *)
(* X0_CUSP_PLACE_CONJ.                                                       *)
(* ------------------------------------------------------------------------- *)

let X0_CUSP_PLACE_CONJ =
  let imfr_kplace = prove
 (`!(k:A ring) (l:B ring) h x v1 v2.
     field_extension (k,l) h /\ transcendental_over (k,l) h x /\
     curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k))) h
         v1 /\
     curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k))) h
         v2 /\
     ~(x IN v1) /\ ~(x IN v2)
     ==> v1 = v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
          (h:A->B) v /\ ~(x IN v)
        ==> {y | y IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                 (g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v} =
            ratfunc_place_infty k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RATFUNC_PLACE_NOT_X THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
        k))` THEN
    ASM_SIMP_TAC[ALGEBRAIC_EXTENSION_ISOMORPHISM] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `h:A->B`;
      `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
       ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k`]
      CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[o_THM]; ALL_TAC]
        THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v1:B->bool) SUBSET
      ring_carrier(subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
          k))) /\
    (v2:B->bool) SUBSET
      ring_carrier(subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
          k)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (g:(((1->num)->A)#((1->num)->A)->bool)->B)
      (ring_carrier(fraction_ring(poly_ring k (:1)))) =
    ring_carrier(subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
        k)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_ISOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
         (g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v1} =
    {y | y IN ring_carrier(fraction_ring(poly_ring k (:1))) /\ g y IN v2}`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `z:B` THEN EQ_TAC THEN DISCH_TAC THEN
  (SUBGOAL_THEN
    `?y. y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
         (g:(((1->num)->A)#((1->num)->A)->bool)->B) y = z`
   STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
  ASM_SMT_TAC[]) in
  let imfr_prod_ord0 = prove
 (`!(k:A ring) (s:X->bool) (f:X->((1->num)->A)#((1->num)->A)->bool).
     field k /\ FINITE s /\
     (!i. i IN s ==> f i IN ring_carrier(laurent_field k) /\
                     ~(f i = ring_0(laurent_field k)) /\ laurent_ord k (f i) =
                         &0)
     ==> ring_product (laurent_field k) s f IN ring_carrier(laurent_field k) /\
         ~(ring_product (laurent_field k) s f = ring_0(laurent_field k)) /\
         laurent_ord k (ring_product (laurent_field k) s f) = &0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SPEC_TAC(`s:X->bool`,`s:X->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(laurent_field(k:A ring))`;
                   `ring_1(laurent_field(k:A ring))`] LAURENT_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_LID] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:X`; `s:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; LAURENT_ORD_MUL] THEN
  INT_ARITH_TAC) in
  let imfr_ord_one = prove
 (`!k l (h:A->B) w f.
     field_extension (k,l) h /\ curve_place (k,l) h w /\ f IN ring_carrier l /\
     ~(ring_sub l f (ring_1 l) = ring_0 l) /\
     &0 < curve_ord l w (ring_sub l f (ring_1 l))
     ==> ~(f = ring_0 l) /\ curve_ord l w f = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `curve_ord l w (ring_1 l:B) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_1 l:B`] CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_1; RING_INV_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l w (ring_sub l (ring_0 l) (ring_1 l:B))` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_1 l:B`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_1] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `f = ring_add l (ring_1 l) (ring_sub l f (ring_1 l:B))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(f:B) IN ring_carrier l` THEN RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_1 l:B`; `ring_sub l f (ring_1 l:B)`]
    CURVE_ORD_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_1; RING_SUB; FIELD_NONTRIVIAL]) in
  let imfr_hom_nz = prove
 (`!(k:A ring) (l:B ring) f x.
     field k /\ field l /\ ring_homomorphism (k,l) f /\
     x IN ring_carrier k /\ ~(x = ring_0 k) ==> ~(f x = ring_0 l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:A->B)(ring_mul k x (ring_inv k x)) = ring_1 l` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; RING_MUL_LZERO] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]) in
  let imfr_r5_gl = `!n. ~(n = 0)
  ==> ?sg. (!a b d. (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim n
        ==> ring_homomorphism(x0_function_field_full complex_ring n,
                              laurent_field complex_ring)
              (sg (ring_mat2 (&a) (&b) (&0) (&d):mat2)) /\
            (!y. y IN ring_carrier(subfield_generated
                   (x0_function_field_full complex_ring n)
                   (modular_jq complex_ring INSERT
                    IMAGE (laurent_const complex_ring) (ring_carrier
                        complex_ring)))
                 ==> sg (ring_mat2 (&a) (&b) (&0) (&d):mat2) y =
                     laurent_qexpand complex_ring n y) /\
            sg (ring_mat2 (&a) (&b) (&0) (&d):mat2)
              (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
            laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &n))))
              (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)))
                  /\
      (!f. f IN ring_carrier(x0_function_field_full complex_ring n)
           ==> laurent_qexpand complex_ring n
                 (algebra_norm(subfield_generated
                    (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring INSERT
                     IMAGE (laurent_const complex_ring) (ring_carrier
                         complex_ring)),
                   x0_function_field_full complex_ring n) I f) =
               ring_product (laurent_field complex_ring) (hnf_prim n)
                 (\M. sg M f)) /\
      (!w. curve_place (complex_ring,x0_function_field_full complex_ring n)
             (laurent_const complex_ring) w /\
           curve_ord (x0_function_field_full complex_ring n) w
             (modular_jq complex_ring) < &0
           ==> ?a b d. (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim n /\
                 w = {y | y IN ring_carrier(x0_function_field_full complex_ring
                     n) /\
                          (y = ring_0(x0_function_field_full complex_ring n) \/
                           &0 <= laurent_ord complex_ring
                                   (sg (ring_mat2 (&a) (&b) (&0) (&d):mat2)
                                    y))})`
                                   in
 prove(imfr_r5_gl,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` X0_FULL_NORM_CONJ_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:mat2->(((1->num)->complex)#((1->num)->complex)->
      bool)->(((1->num)->complex)#((1->num)->complex)->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "S1") (LABEL_TAC "S2"))) THEN
  EXISTS_TAC `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
      num)->complex)#((1->num)->complex)->bool)` THEN
  CONJ_TAC THENL [USE_THEN "S1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "S2" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `w0:((((1->num)->complex)#((1->num)->complex)->bool))->bool` THEN
      STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "NW" o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_JQ_TRANSCENDENTAL) THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
  MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN
  MP_TAC(SPEC `n:num` X0_FULL_SEPARABLE_OVER_JQ) THEN
  MP_TAC(SPEC `n:num` IMFR_KQEXP_HOM) THEN
  MP_TAC(ISPEC `complex_ring` LAURENT_ORD_MODULAR_JQ) THEN
  MP_TAC(CONJUNCT1(MP (ISPEC `complex_ring` MODULAR_JQ) FIELD_COMPLEX_RING))
      THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`; `modular_jq complex_ring`]
    LAURENT_ORD_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  SUBGOAL_THEN `ring_0(x0_function_field_full complex_ring n) =
                ring_0(laurent_field complex_ring)` ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC `l = x0_function_field_full complex_ring n` THEN
  ABBREV_TAC `K = subfield_generated l (modular_jq complex_ring INSERT
                   IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_0 K = ring_0 (l:(((1->num)->complex)#((1->num)->complex)->
      bool) ring)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(modular_jq complex_ring INSERT
     IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)) SUBSET
     ring_carrier(l:(((1->num)->complex)#((1->num)->complex)->bool) ring)`
         ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o check (fun
        th ->
      concl th = `field_extension (complex_ring,l:(((1->num)->complex)#((1->
          num)->complex)->bool) ring) (laurent_const complex_ring)`)) THEN
    SIMP_TAC[ring_monomorphism; ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier K /\
    (!c. c IN ring_carrier complex_ring
         ==> laurent_const complex_ring c IN ring_carrier K)` STRIP_ASSUME_TAC
             THENL
   [EXPAND_TAC "K" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT;
        IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (complex_ring,K) (laurent_const complex_ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED
       THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord complex_ring
      (laurent_qexpand complex_ring n (modular_jq complex_ring)) < &0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_MUL_RNEG; INT_MUL_RID] THEN
    REWRITE_TAC[INT_ARITH `!x:int. x * -- &1 = --x`; INT_NEG_LT0;
        INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[LE_1] THEN UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. M IN hnf_prim n
        ==> ring_homomorphism(l,laurent_field complex_ring) (sg M) /\
            (!y. y IN ring_carrier K ==> sg M y = laurent_qexpand complex_ring
                n y) /\
            ~(w0 = {y | y IN ring_carrier l /\
                        (y = ring_0 l \/ &0 <= laurent_ord complex_ring (sg M
                            y))})`
  (LABEL_TAC "PM") THENL
   [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[hnf_prim; IN_ELIM_THM]) THEN
    REWRITE_TAC[IN_HECKE_MATRICES] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "S1" (MP_TAC o SPECL [`a:num`; `b:num`; `d:num`]) THEN
    USE_THEN "NW" (MP_TAC o SPECL [`a:num`; `b:num`; `d:num`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. M IN hnf_prim n
        ==> ?e. 0 < e /\
                curve_place (complex_ring,l) (laurent_const complex_ring)
                 {y | y IN ring_carrier l /\
                      (y = ring_0 l \/ &0 <= laurent_ord complex_ring (sg M
                          y))} /\
                ~(modular_jq complex_ring IN
                  {y | y IN ring_carrier l /\
                      (y = ring_0 l \/ &0 <= laurent_ord complex_ring (sg M
                          y))}) /\
                !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                    ==> laurent_ord complex_ring (sg M y) =
                        &e * curve_ord l
                          {y | y IN ring_carrier l /\
                               (y = ring_0 l \/
                                &0 <= laurent_ord complex_ring (sg M y))} y`
  (LABEL_TAC "WM") THENL
   [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    USE_THEN "PM" (STRIP_ASSUME_TAC o C MP (ASSUME `(M:mat2) IN hnf_prim n`) o
                   SPEC `M:mat2`) THEN
    SUBGOAL_THEN `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool)) M (modular_jq
        complex_ring) =
                  laurent_qexpand complex_ring n (modular_jq complex_ring)`
    ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
    SUBGOAL_THEN `!c. c IN ring_carrier complex_ring
                      ==> (sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                          bool)->(((1->num)->complex)#((1->num)->complex)->
                          bool)) M (laurent_const complex_ring c) =
                          laurent_const complex_ring c` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS
       `laurent_qexpand complex_ring n (laurent_const complex_ring c)` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
        ASM_REWRITE_TAC[FIELD_COMPLEX_RING]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->
        complex)->bool) ring`; `laurent_const complex_ring`;
      `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
          complex)#((1->num)->complex)->bool)) M`; `modular_jq complex_ring`]
      LAURENT_EMBEDDING_CURVE_PLACE) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[IN_ELIM_THM; INT_NOT_LE];
    ALL_TAC] THEN
  ABBREV_TAC `S = {w | curve_place (complex_ring,l) (laurent_const
      complex_ring) w /\
                       ~(modular_jq complex_ring IN w)}` THEN
  SUBGOAL_THEN `FINITE(S:((((1->num)->complex)#((1->num)->complex)->bool)->
      bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `modular_jq complex_ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
      S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->
        complex)->bool) ring`; `laurent_const complex_ring`;
      `w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `modular_jq
          complex_ring`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[INT_NOT_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->complex)->
      bool) ring`; `laurent_const complex_ring`;
    `S:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->bool`;
        `\w:(((1->num)->complex)#((1->num)->complex)->bool)->bool. if w = w0
        then ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)
        else ring_1 l`;
    `\w:(((1->num)->complex)#((1->num)->complex)->bool)->bool. --(&1):int`]
        CURVE_PLACES_APPROX_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_0; RING_1] THEN
    UNDISCH_TAC `ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool)
        ring) = ring_0(laurent_field complex_ring)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[INT_NEG_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "AP"))) THEN
  USE_THEN "AP" (MP_TAC o C MP (ASSUME `(w0:(((1->num)->complex)#((1->num)->
      complex)->bool)->bool) IN S`) o
                 SPEC `w0:(((1->num)->complex)#((1->num)->complex)->bool)->
                     bool`) THEN
  REWRITE_TAC[] THEN SIMP_TAC[RING_SUB_RZERO; ASSUME `(f:(((1->num)->
      complex)#((1->num)->complex)->bool)) IN ring_carrier l`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN S /\ ~(w = w0) ==> curve_ord l w (f:(((1->num)->
      complex)#((1->num)->complex)->bool)) = &0`
  (LABEL_TAC "O0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "AP" (MP_TAC o C MP (ASSUME `(w:(((1->num)->complex)#((1->num)->
        complex)->bool)->bool) IN S`) o
                   SPEC `w:(((1->num)->complex)#((1->num)->complex)->bool)->
                       bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->
        complex)->bool) ring`; `laurent_const complex_ring`;
      `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `f:(((1->
          num)->complex)#((1->num)->complex)->bool)`] imfr_ord_one) THEN
    UNDISCH_TAC `(w:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
        S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[INT_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `hnf_prim n`; `\M. (sg:mat2->(((1->num)->
      complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->
      complex)->bool)) M f`]
    imfr_prod_ord0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_COMPLEX_RING; FINITE_HNF_PRIM] THEN
    X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    USE_THEN "PM" (STRIP_ASSUME_TAC o C MP (ASSUME `(M:mat2) IN hnf_prim n`) o
        SPEC `M:mat2`) THEN
    USE_THEN "WM" (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC o
                   C MP (ASSUME `(M:mat2) IN hnf_prim n`) o SPEC `M:mat2`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
      MATCH_MP_TAC imfr_hom_nz THEN EXISTS_TAC `l:(((1->num)->complex)#((1->
          num)->complex)->bool) ring` THEN
      ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
      SUBGOAL_THEN `laurent_ord complex_ring ((sg:mat2->(((1->num)->
          complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->
          complex)->bool)) M f) =
          &e * curve_ord l {y | y IN ring_carrier l /\
             (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                   ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
                       (((1->num)->complex)#((1->num)->complex)->bool)) M y))}
                       (f:(((1->num)->complex)#((1->num)->complex)->bool))`
                       SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `curve_ord l {y | y IN ring_carrier l /\
             (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                   ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
                       (((1->num)->complex)#((1->num)->complex)->bool)) M y))}
                       (f:(((1->num)->complex)#((1->num)->complex)->bool)) = &0`
        (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
      USE_THEN "O0" MATCH_MP_TAC THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[INT_NOT_LE] THEN
      SUBGOAL_THEN `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool)) M (modular_jq
          complex_ring) =
                    laurent_qexpand complex_ring n (modular_jq complex_ring)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  USE_THEN "S2" (MP_TAC o C MP (ASSUME `(f:(((1->num)->complex)#((1->num)->
      complex)->bool)) IN ring_carrier l`) o
                 SPEC `f:(((1->num)->complex)#((1->num)->complex)->bool)`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
  ABBREV_TAC `N = algebra_norm(K,l) I (f:(((1->num)->complex)#((1->num)->
      complex)->bool))` THEN
  SUBGOAL_THEN `(N:(((1->num)->complex)#((1->num)->complex)->bool)) IN
      ring_carrier K` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]
       THEN
  SUBGOAL_THEN `~((N:(((1->num)->complex)#((1->num)->complex)->bool)) = ring_0
      K)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(laurent_qexpand complex_ring n (N:(((1->num)->complex)#((1->num)->
         complex)->bool)) = ring_0 (laurent_field complex_ring))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `K:(((1->num)->complex)#((1->num)->complex)->
      bool) ring`; `laurent_const complex_ring`;
    `laurent_qexpand complex_ring n`; `modular_jq complex_ring`]
    LAURENT_EMBEDDING_CURVE_PLACE) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; LAURENT_QEXPAND_CONST] THEN
  ABBREV_TAC `V = {y | y IN ring_carrier K /\
     (y = ring_0(laurent_field complex_ring) \/ &0 <= laurent_ord complex_ring
                          (laurent_qexpand complex_ring n y))}` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `curve_ord K V (N:(((1->num)->complex)#((1->num)->complex)->
      bool)) = &0` ASSUME_TAC THENL
   [SUBGOAL_THEN `laurent_ord complex_ring (laurent_qexpand complex_ring n
       (N:(((1->num)->complex)#((1->num)->complex)->bool))) =
                  &e * curve_ord K V N` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((N:(((1->num)->complex)#((1->num)->complex)->bool)) =
          ring_0 K)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
    ASM_CASES_TAC `e = 0` THENL
     [UNDISCH_TAC `0 < e` THEN ASM_REWRITE_TAC[LT_REFL]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(modular_jq complex_ring IN V)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN ASM_REWRITE_TAC[IN_ELIM_THM; INT_NOT_LE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (complex_ring,K) (laurent_const complex_ring)
                  {y | y IN ring_carrier K /\ I y IN w0}` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l:(((1->num)->
       complex)#((1->num)->complex)->bool) ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->complex)->
      bool) ring`; `laurent_const complex_ring`;
    `modular_jq complex_ring`; `V:(((1->num)->complex)#((1->num)->complex)->
        bool)->bool`; `{y | y IN ring_carrier (K:(((1->num)->complex)#((1->
        num)->complex)->bool) ring) /\ I y IN (w0:(((1->num)->complex)#((1->
        num)->complex)->bool)->bool)}`]
    imfr_kplace) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> F) ==> ~(p ==> q)`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `curve_place (complex_ring,K) (laurent_const complex_ring)
        {y | y IN ring_carrier K /\ I y IN (w0:(((1->num)->complex)#((1->num)->
            complex)->bool)->bool)}` THEN
      REWRITE_TAC[I_THM];
      UNDISCH_TAC `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool)
          IN S` THEN EXPAND_TAC "S" THEN
      SIMP_TAC[IN_ELIM_THM]];
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  MP_TAC(ISPECL [`complex_ring`; `K:(((1->num)->complex)#((1->num)->complex)->
      bool) ring`; `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
    `laurent_const complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)->
        bool)->(((1->num)->complex)#((1->num)->complex)->bool)`; `V:(((1->
        num)->complex)#((1->num)->complex)->bool)->bool`; `f:(((1->num)->
        complex)#((1->num)->complex)->bool)`]
    CURVE_ORD_NORM) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  ABBREV_TAC `TT = {w | curve_place (complex_ring,l) (laurent_const
      complex_ring) w /\
                       (!y. y IN ring_carrier K ==> (y IN w <=> y IN V))}` THEN
  SUBGOAL_THEN `(TT:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
      bool) SUBSET S /\ w0 IN TT` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["TT"; "S"] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
         STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `modular_jq complex_ring`) THEN
      MP_TAC(ASSUME `~(modular_jq complex_ring IN (V:(((1->num)->complex)#((1->
          num)->complex)->bool)->bool))`) THEN
      MP_TAC(ASSUME `modular_jq complex_ring IN ring_carrier (K:(((1->num)->
          complex)#((1->num)->complex)->bool) ring)`) THEN
      MESON_TAC[];
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
          DISCH_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        aconv (lhs(concl th))
          `{y | y IN ring_carrier (K:(((1->num)->complex)#((1->num)->complex)->
              bool) ring) /\ y IN (w0:(((1->num)->complex)#((1->num)->
              complex)->bool)->bool)}`)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `K:(((1->num)->complex)#((1->num)->complex)->
      bool) ring`; `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
    `laurent_const complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)->
        bool)->(((1->num)->complex)#((1->num)->complex)->bool)`; `V:(((1->
        num)->complex)#((1->num)->complex)->bool)->bool`; `w0:(((1->num)->
        complex)#((1->num)->complex)->bool)->bool`]
    CURVE_INERTIA_DEGREE_POS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
    UNDISCH_TAC `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
        TT` THEN EXPAND_TAC "TT" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  W(MP_TAC o INST [`{w0:(((1->num)->complex)#((1->num)->complex)->bool)->
      bool}`,`u:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->bool`]
      o
    PART_MATCH (lhand o rand) ISUM_SUPERSET o rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN USE_THEN "O0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(TT:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
        bool) SUBSET S` THEN
    UNDISCH_TAC `(x:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
        TT` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ISUM_SING; INT_MUL_RID; INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC(ARITH_RULE `0 < x ==> ~(0 = x)`) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
    `ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool) ring) =
        ring_0(laurent_field complex_ring)`)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* X0_CUSP_PLACES_LE.                                                        *)
(* ------------------------------------------------------------------------- *)

let X0_CUSP_PLACES_LE =
  let imfr_ord_tw = prove
 (`!(u:complex) (z:((1->num)->complex)#((1->num)->complex)->bool).
     ~(u = Cx(&0)) /\ z IN ring_carrier(laurent_field complex_ring)
     ==> laurent_ord complex_ring (laurent_qtwist complex_ring u z) =
         laurent_ord complex_ring z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `u:complex`;
    `z:((1->num)->complex)#((1->num)->complex)->bool`]
    LAURENT_COEFF_QTWIST) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!i:int. ~(group_zpow (unit_group complex_ring) u i = Cx(&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group complex_ring`; `u:complex`; `i:int`]
      GROUP_ZPOW) THEN
    SIMP_TAC[FIELD_UNIT_GROUP; FIELD_COMPLEX_RING; IN_DIFF; IN_SING;
             COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[laurent_ord; COMPLEX_RING_CLAUSES; COMPLEX_ENTIRE]) in
  let imfr_tw_root = prove
 (`!n a b b' d k p q:num.
     a * d = n /\ ~(a = 0) /\ ~(d = 0) /\ k * a + b + p * d = b' + q * d
     ==> nome (&1) (Cx(&k / &n)) pow n = Cx(&1) /\
         (nome (&1) (Cx(&k / &n)) * nome (&1) (Cx(&b / (&a * &n))))
           pow (a * a) =
         nome (&1) (Cx(&b' / (&a * &n))) pow (a * a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(Cx(&a) = Cx(&0)) /\ ~(Cx(&d) = Cx(&0)) /\ Cx(&n) = Cx(&a) * Cx(&d) /\
    Cx(&k) * Cx(&a) + Cx(&b) + Cx(&p) * Cx(&d) = Cx(&b') + Cx(&q) * Cx(&d)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM CX_MUL; GSYM CX_ADD; REAL_OF_NUM_EQ;
                REAL_OF_NUM_MUL; REAL_OF_NUM_ADD] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL] THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b':num`; `d:num`] IMFR_W_POW) THEN
  MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `d:num`] IMFR_W_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `&k:real` CEXP_INTEGER_2PI) THEN REWRITE_TAC[INTEGER_CLOSED]
       THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN AP_TERM_TAC
        THEN
    ASM_REWRITE_TAC[CX_DIV; CX_MUL] THEN
    UNDISCH_TAC `~(Cx(&a) = Cx(&0))` THEN UNDISCH_TAC `~(Cx(&d) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_EQ] THEN EXISTS_TAC `&q - &p:real` THEN
    SIMP_TAC[INTEGER_CLOSED] THEN
    ASM_REWRITE_TAC[CX_DIV; CX_MUL; CX_SUB; GSYM REAL_OF_NUM_MUL] THEN
    UNDISCH_TAC
     `Cx(&k) * Cx(&a) + Cx(&b) + Cx(&p) * Cx(&d) = Cx(&b') + Cx(&q) * Cx(&d)`
         THEN
    UNDISCH_TAC `~(Cx(&a) = Cx(&0))` THEN UNDISCH_TAC `~(Cx(&d) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]) in
  let imfr_tw_hom = prove
 (`!n a b b' (z:complex) (s1:(((1->num)->complex)#((1->num)->complex)->bool)->
     (((1->num)->complex)#((1->num)->complex)->bool)) (s2:(((1->num)->
     complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->
     complex)->bool)).
     ~(n = 0) /\ ~(a = 0) /\ ~(z = Cx(&0)) /\ z pow n = Cx(&1) /\
     (z * nome (&1) (Cx(&b / (&a * &n)))) pow (a * a) =
     nome (&1) (Cx(&b' / (&a * &n))) pow (a * a) /\
     ring_homomorphism(x0_function_field_full complex_ring n,
                       laurent_field complex_ring) s1 /\
     ring_homomorphism(x0_function_field_full complex_ring n,
                       laurent_field complex_ring) s2 /\
     (!y. y IN ring_carrier(subfield_generated
            (x0_function_field_full complex_ring n)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
          ==> s1 y = laurent_qexpand complex_ring n y /\
              s2 y = laurent_qexpand complex_ring n y) /\
     s1 (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
     laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &n))))
       (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)) /\
     s2 (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
     laurent_qtwist complex_ring (nome (&1) (Cx(&b' / (&a * &n))))
       (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring))
     ==> !y. y IN ring_carrier(x0_function_field_full complex_ring n)
             ==> s2 y = laurent_qtwist complex_ring z (s1 y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(MP (ISPEC `complex_ring` MODULAR_JQ) FIELD_COMPLEX_RING))
      THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `field(x0_function_field_full complex_ring n)` ASSUME_TAC THENL
   [SIMP_TAC[X0_FULL_SUBFIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full complex_ring n) SUBSET
    ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; subfield_of; subring_of] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand complex_ring n (modular_jq complex_ring) IN
    ring_carrier(x0_function_field_full complex_ring n)` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (x0_function_field_full complex_ring n)
     (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
      {modular_jq complex_ring,
       laurent_qexpand complex_ring n (modular_jq complex_ring)}) =
    x0_function_field_full complex_ring n` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP X0_FULL_JN_GENERATES (ASSUME `~(n = 0)`)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] THEN
      GEN_REWRITE_TAC RAND_CONV [th] THEN ASSUME_TAC(SYM th)) THEN
    MATCH_MP_TAC IMFR_GEN_EQ THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; SUBSET_REFL] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `n:num` X0F_S0_SUB) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:((1->num)->complex)#((1->num)->complex)->bool. y IN
       ring_carrier(laurent_field complex_ring)
         ==> laurent_qtwist complex_ring z (laurent_qexpand complex_ring n y) =
             laurent_qexpand complex_ring n y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `z:complex`; `n:num`; `y:((1->num)->
        complex)#((1->num)->complex)->bool`]
      LAURENT_QTWIST_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                    COMPLEX_RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(REWRITE_RULE[COMPLEX_RING_CLAUSES]
      (ISPECL [`complex_ring`; `y:((1->num)->complex)#((1->num)->complex)->
          bool`] LAURENT_QTWIST_1)) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s2:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
      num)->complex)#((1->num)->complex)->bool)`; `laurent_qtwist complex_ring
      z o (s1:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool))`;
    `x0_function_field_full complex_ring n`; `laurent_field complex_ring`;
    `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
     {modular_jq complex_ring,
      laurent_qexpand complex_ring n (modular_jq complex_ring)}`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `laurent_field complex_ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QTWIST THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  X_GEN_TAC `x:((1->num)->complex)#((1->num)->complex)->bool` THEN
  REWRITE_TAC[IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[TAUT `(p \/ q) ==> r <=> (p ==> r) /\ (q ==> r)`] THEN
  CONJ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `x IN ring_carrier(subfield_generated
            (x0_function_field_full complex_ring n)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))`
    MP_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `modular_jq complex_ring IN ring_carrier(subfield_generated
            (x0_function_field_full complex_ring n)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))`
    MP_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a * a = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `a * a:num`; `modular_jq complex_ring`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)
      THEN
  MP_TAC(ISPECL [`complex_ring`; `z:complex`;
    `nome (&1) (Cx(&b / (&a * &n)))`;
    `laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)`]
    LAURENT_QTWIST_QTWIST) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                  nome; CEXP_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM nome] THEN
  MP_TAC(ISPECL [`complex_ring`; `z * nome (&1) (Cx(&b / (&a * &n)))`;
    `a * a:num`; `modular_jq complex_ring`] LAURENT_QTWIST_QEXPAND) THEN
  MP_TAC(ISPECL [`complex_ring`; `nome (&1) (Cx(&b' / (&a * &n)))`;
    `a * a:num`; `modular_jq complex_ring`] LAURENT_QTWIST_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                  COMPLEX_RING_POW; COMPLEX_ENTIRE; nome; CEXP_NZ] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[GSYM nome]) in
  let imfr_card_factor = prove
 (`!(f:A->B) (c:A->C) s.
     FINITE s /\ (!x y. x IN s /\ y IN s /\ c x = c y ==> f x = f y)
     ==> CARD(IMAGE f s) <= CARD(IMAGE c s)`,
  (* sets.ml *)
  ACCEPT_TAC CARD_IMAGE_LE2) in
  let imfr_kpq = prove
 (`!a b b' d:num.
     ~(a = 0) /\ ~(d = 0) /\ (b == b') (mod (gcd(a,d)))
     ==> ?k p q. k * a + b + p * d = b' + q * d`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[CONG_CASES]) THEN
  DISCH_THEN(DISJ_CASES_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC)) THENL
   [MP_TAC(ONCE_REWRITE_RULE[GCD_SYM]
      (SPECL [`d:num`; `a:num`] BEZOUT_GCD_STRONG)) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`y * t:num`; `0`; `x * t:num`] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC NUM_RING;
    MP_TAC(SPECL [`a:num`; `d:num`] BEZOUT_GCD_STRONG) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x * t:num`; `0`; `y * t:num`] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC NUM_RING]) in
  let imfr_cls_in = prove
 (`!N a b d:num.
     ~(N = 0) /\ (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim N
     ==> d divides N /\
         0 < (if b MOD gcd(d,N DIV d) = 0 then gcd(d,N DIV d)
              else b MOD gcd(d,N DIV d)) /\
         (if b MOD gcd(d,N DIV d) = 0 then gcd(d,N DIV d)
          else b MOD gcd(d,N DIV d)) <= gcd(d,N DIV d) /\
         coprime((if b MOD gcd(d,N DIV d) = 0 then gcd(d,N DIV d)
                  else b MOD gcd(d,N DIV d)),gcd(d,N DIV d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `a:num`; `b:num`; `d:num`] IMFR_HNF_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `N DIV d = a` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime((b:num),gcd(d,a))` ASSUME_TAC THENL
   [UNDISCH_TAC `(ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim N` THEN
    REWRITE_TAC[hnf_prim; IN_ELIM_THM; mat2_primitive; RING_MAT2_COMPONENT]
    THEN
    DISCH_THEN(MP_TAC o SPEC `&(gcd(b,gcd(d,a))):int` o CONJUNCT2) THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_0; DIVIDES_ONE] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(gcd(d,a) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GCD_ZERO]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(a:num) * d = N` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  ASM_CASES_TAC `b MOD gcd(d,a) = 0` THEN ASM_REWRITE_TAC[LE_REFL; LT_NZ] THENL
   [MP_TAC(SPECL [`gcd((d:num),a)`; `b:num`] DIVIDES_MOD) THEN
       ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime((b:num),gcd(d,a))` THEN CONV_TAC NUMBER_RULE;
    CONJ_TAC THENL
     [MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`b:num`; `gcd((d:num),a)`] DIVISION) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `coprime((b:num),gcd(d,a))` THEN CONV_TAC NUMBER_RULE]) in
  let imfr_cls_eq = prove
 (`!N (sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
     complex)#((1->num)->complex)->bool)) a b a' b' d.
     ~(N = 0) /\
     (!a b d. (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim N
        ==> ring_homomorphism(x0_function_field_full complex_ring N,
                              laurent_field complex_ring)
              (sg (ring_mat2 (&a) (&b) (&0) (&d):mat2)) /\
            (!y. y IN ring_carrier(subfield_generated
                   (x0_function_field_full complex_ring N)
                   (modular_jq complex_ring INSERT
                    IMAGE (laurent_const complex_ring) (ring_carrier
                        complex_ring)))
                 ==> sg (ring_mat2 (&a) (&b) (&0) (&d):mat2) y =
                     laurent_qexpand complex_ring N y) /\
            sg (ring_mat2 (&a) (&b) (&0) (&d):mat2)
              (laurent_qexpand complex_ring N (modular_jq complex_ring)) =
            laurent_qtwist complex_ring (nome (&1) (Cx(&b / (&a * &N))))
              (laurent_qexpand complex_ring (a * a) (modular_jq complex_ring)))
                  /\
     (ring_mat2 (&a) (&b) (&0) (&d):mat2) IN hnf_prim N /\
     (ring_mat2 (&a') (&b') (&0) (&d):mat2) IN hnf_prim N /\
     b MOD gcd(d,N DIV d) = b' MOD gcd(d,N DIV d)
     ==> !y. y IN ring_carrier(x0_function_field_full complex_ring N)
             ==> laurent_ord complex_ring
                 (sg (ring_mat2 (&a') (&b') (&0) (&d):mat2) y) =
                 laurent_ord complex_ring
                     (sg (ring_mat2 (&a) (&b) (&0) (&d):mat2) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `a':num`; `b':num`; `d:num`] IMFR_HNF_MEM) THEN
  MP_TAC(SPECL [`N:num`; `a:num`; `b:num`; `d:num`] IMFR_HNF_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a':num = a` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[EQ_MULT_RCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN `N DIV d = a` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `b':num`; `d:num`] imfr_kpq) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONG] THEN ONCE_REWRITE_TAC[GCD_SYM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `p:num`; `q:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `a:num`; `b:num`; `b':num`; `d:num`; `k:num`;
                `p:num`; `q:num`] imfr_tw_root) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`a:num`; `b':num`; `d:num`] th) THEN
    MP_TAC(SPECL [`a:num`; `b:num`; `d:num`] th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `a:num`; `b:num`; `b':num`;
    `nome (&1) (Cx(&k / &N))`;
    `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool))
            (ring_mat2 (&a) (&b) (&0) (&d):mat2)`;
    `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool))
            (ring_mat2 (&a) (&b') (&0) (&d):mat2)`]
    imfr_tw_hom) THEN
  ASM_SIMP_TAC[NOME_NZ] THEN DISCH_TAC THEN
  X_GEN_TAC `y:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC imfr_ord_tw THEN REWRITE_TAC[NOME_NZ] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `ring_homomorphism(x0_function_field_full complex_ring N,
                  laurent_field complex_ring)
                ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
                    (((1->num)->complex)#((1->num)->complex)->bool))
                        (ring_mat2 (&a)
                    (&b) (&0) (&d):mat2))`)) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]) in
  let imfr_cusp_p = prove
 (`!N. ~(N = 0)
       ==> FINITE {t,e | t IN {d | d divides N} /\
                         e IN {u | 0 < u /\ u <= gcd(t,N DIV t) /\
                                   coprime(u,gcd(t,N DIV t))}} /\
           CARD {t,e | t IN {d | d divides N} /\
                       e IN {u | 0 < u /\ u <= gcd(t,N DIV t) /\
                                 coprime(u,gcd(t,N DIV t))}} =
           gamma0_cusp_count N`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN {d | d divides N}
        ==> FINITE {u | 0 < u /\ u <= gcd(t,N DIV t) /\
                        coprime(u,gcd(t,N DIV t))}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..gcd(t,N DIV t)` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {d | d divides (N:num)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[gamma0_cusp_count] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_DEPENDENT_PAIRS o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[phi; IN_ELIM_THM]) in
  let hf = prove
   (`!N M. M IN hnf_prim N
    ==> ?a b d. M = (ring_mat2 (&a) (&b) (&0) (&d):mat2)`,
    REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN MESON_TAC[]) in
  let mc = prove
   (`!x y g:num. x < g /\ y < g /\
                 (if x = 0 then g else x) = (if y = 0 then g else y) ==> x = y`,
    REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) in
  prove
 (`!N l s.
        ~(N = 0) /\ l = x0_function_field_full complex_ring N /\
        s = {w | curve_place (complex_ring,l) (laurent_const complex_ring) w /\
                 curve_ord l w (modular_jq complex_ring) < &0}
        ==> FINITE s /\ CARD s <= gamma0_cusp_count N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `N:num` X0_CUSP_PLACE_CONJ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:mat2->(((1->num)->complex)#((1->num)->complex)->
      bool)->(((1->num)->complex)#((1->num)->complex)->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "S1") (LABEL_TAC "S3" o CONJUNCT2))) THEN
  ABBREV_TAC
   `wM = \M:mat2. {y | y IN ring_carrier(x0_function_field_full complex_ring N)
       /\
                       (y = ring_0(x0_function_field_full complex_ring N) \/
                        &0 <= laurent_ord complex_ring ((sg:mat2->(((1->num)->
                            complex)#((1->num)->complex)->bool)->(((1->num)->
                            complex)#((1->num)->complex)->bool)) M y))}` THEN
  SUBGOAL_THEN `FINITE(hnf_prim N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_HNF_PRIM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | curve_place (complex_ring,x0_function_field_full complex_ring N)
           (laurent_const complex_ring) w /\
         curve_ord (x0_function_field_full complex_ring N) w
           (modular_jq complex_ring) < &0} SUBSET
    IMAGE (wM:mat2->((((1->num)->complex)#((1->num)->complex)->bool)->bool))
        (hnf_prim N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
        DISCH_TAC THEN
    USE_THEN "S3" (MP_TAC o SPEC `w:(((1->num)->complex)#((1->num)->complex)->
        bool)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC `(ring_mat2 (&a) (&b) (&0) (&d):mat2)` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "wM" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (wM:mat2->((((1->num)->complex)#((1->num)->complex)->
        bool)->bool)) (hnf_prim N)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD(IMAGE (wM:mat2->((((1->num)->complex)#((1->num)->complex)->
      bool)->bool)) (hnf_prim N))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC
   `cls = \M:mat2.
      (num_of_int(M$2$2),
       if num_of_int(M$1$2) MOD
          gcd(num_of_int(M$2$2),N DIV num_of_int(M$2$2)) = 0
       then gcd(num_of_int(M$2$2),N DIV num_of_int(M$2$2))
       else num_of_int(M$1$2) MOD
            gcd(num_of_int(M$2$2),N DIV num_of_int(M$2$2)))` THEN
  SUBGOAL_THEN
   `!a b d. (cls:mat2->num#num) (ring_mat2 (&a) (&b) (&0) (&d):mat2) =
            (d,if b MOD gcd(d,N DIV d) = 0 then gcd(d,N DIV d)
               else b MOD gcd(d,N DIV d))`
  ASSUME_TAC THENL
   [EXPAND_TAC "cls" THEN REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD(IMAGE (cls:mat2->num#num) (hnf_prim N))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC imfr_card_factor THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`M:mat2`; `M':mat2`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `M':mat2`] hf) THEN
    MP_TAC(SPECL [`N:num`; `M:mat2`] hf) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` SUBST_ALL_TAC))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num`
      (X_CHOOSE_THEN `d':num` SUBST_ALL_TAC))) THEN
    UNDISCH_TAC `(cls:mat2->num#num) (ring_mat2 (&a) (&b) (&0) (&d):mat2) =
                 cls (ring_mat2 (&a') (&b') (&0) (&d'):mat2)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `~(gcd(d,N DIV d) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GCD_ZERO] THEN ASM_SMT_TAC[IMFR_HNF_MEM]; ALL_TAC] THEN
    MP_TAC(SPECL [`b:num`; `gcd(d,N DIV d)`] MOD_LT_EQ) THEN
    MP_TAC(SPECL [`b':num`; `gcd(d,N DIV d)`] MOD_LT_EQ) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `b MOD gcd(d,N DIV d) = b' MOD gcd(d,N DIV d)` ASSUME_TAC THENL
     [MATCH_MP_TAC mc THEN EXISTS_TAC `gcd(d,N DIV d)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `sg:mat2->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`;
        `a:num`; `b:num`; `a':num`; `b':num`;
                   `d:num`] imfr_cls_eq) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    EXPAND_TAC "wM" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
    ASM_CASES_TAC `y IN ring_carrier(x0_function_field_full complex_ring N)`
        THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` imfr_cusp_p) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `M:mat2` THEN
  DISCH_TAC THEN MP_TAC(SPECL [`N:num`; `M:mat2`] hf) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `d:num` SUBST_ALL_TAC))) THEN
  MP_TAC(SPECL [`N:num`; `a:num`; `b:num`; `d:num`] imfr_cls_in) THEN
  ASM_REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN MESON_TAC[]);;
