(* ========================================================================= *)
(* The Hecke operator at q on the Kummer residues of good classes of J_1(M), *)
(* q exactly once in M: if gr is a Kummer residue of the class y at the      *)
(* level p^e, p not q, from a function that is trivial at the other vertical *)
(* valuations, then gr(t^q) is a Kummer residue of T_q y (the statement      *)
(* G6_T of the geometry of ML_G6).                                           *)
(*                                                                           *)
(* The class y has the data (d,f) over an unramified extension K_r of Q_q,   *)
(* f a unit of the Gauss ring w0 with residue gr. Then T_q y has the data    *)
(* (T_q d, N), N the norm along the inclusion of f(t^q)                      *)
(* (JONE_LEVEL_DATA_HECKE). The residue of the norm (G6T_NORM_RESIDUE of     *)
(* FLT/mg_g6_tq_norm.ml) gives a unit constant a of K_r and a unit b         *)
(* of w0 such that a b^n N is a unit of w0 with the residue gr(t^q); the     *)
(* class T_q y keeps a datum with this function (JONE_LEVEL_DATA_SCALE).     *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_tq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_tq_norm.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_tq_hecke.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := mg_g6_tq_saved_tie;;

let mg_g6_tq_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* rho(T_q y) = rho(y)(t^q) on good classes.                                 *)
(* ------------------------------------------------------------------------- *)

let G6_T = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
  p e y gr.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
     prime p /\ ~(p = q) /\ hecke_inputs_one_along k h M q /\
     g6_rho_good (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr
     ==> g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e)
           (hecke_operator_one_bar k h M q y)
           (laurent_qexpand kf q gr)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0;2;3;7;8]) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(p EXP e = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  REWRITE_TAC[g6_rho_good; g6_rho; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `d:(g6d_lc->bool)frag`
   (X_CHOOSE_THEN `f:g6d_lc` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`]
    G6D_UNRAMIFIED_ALGEBRAIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(f = ring_0 (x1_function_field_bar
                   (padic_unramified_subfield q (c:C ring) hq r)
                   ((em:B->C) o (h:real->B)) M))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [jone_level_data]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`;
    `p EXP e`; `r:num`; `f:g6d_lc`] G6T_NORM_RESIDUE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:g6d_lc`
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                ASSUME_TAC(CONJUNCT2(REWRITE_RULE[IN_INTER] th)))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (fun th -> ASSUME_TAC th THEN
                    ASSUME_TAC(CONJUNCT1(REWRITE_RULE
                      [laurent_gauss_ring; IN_ELIM_THM] th)))
         STRIP_ASSUME_TAC)))))) THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER
         ring_carrier (kr:C ring)` THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `q:num`;
    `p EXP e`; `kr:C ring`; `y:(g6d_lb->bool)frag->bool`;
    `d:(g6d_lc->bool)frag`; `f:g6d_lc`] JONE_LEVEL_DATA_HECKE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `p EXP e`;
    `kr:C ring`; `hecke_operator_one_bar (k:B ring) h M q y`;
    `hecke_div_one_bar (kr:C ring) ((em:B->C) o (h:real->B)) M q d`;
    `algebra_norm
      (x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M,
       laurent_base_change (rational_field,kr) (em o h)
        (x1x0_function_field_c rational_field M (M * q)))
      I (laurent_qexpand kr q f)`;
    `a:C`; `b:g6d_lc`] JONE_LEVEL_DATA_SCALE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `d':(g6d_lc->bool)frag`) THEN
  MAP_EVERY EXISTS_TAC
   [`r:num`; `d':(g6d_lc->bool)frag`;
    `ring_mul (x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M)
       (laurent_const kr a)
       (ring_mul (x1_function_field_bar kr (em o h) M)
         (ring_pow (x1_function_field_bar kr (em o h) M) b (p EXP e))
         (algebra_norm
           (x1_function_field_bar kr (em o h) M,
            laurent_base_change (rational_field,kr) (em o h)
             (x1x0_function_field_c rational_field M (M * q)))
           I (laurent_qexpand kr q f)))`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_g6_tq_saved_interface;;
type_invention_error := mg_g6_tq_saved_tie;;
