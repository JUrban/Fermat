(* ========================================================================= *)
(* Classes of J_1(M) with data over an unramified extension K_r of Q_q:      *)
(* what the data determine.                                                  *)
(*                                                                           *)
(* G6D_LEVEL_DATA_TORSION: a class y with data (d,f) at the level n          *)
(* (n d = div f over K_r, the lift of d to c equivalent to the lift of a     *)
(* divisor e of y) is killed by n: n times the lift of e is the divisor of   *)
(* f / u^n over c, and principal divisors descend from c to k                *)
(* (G6D_X1_PRINCIPAL_DESCENT, CURVE_PIC0_TORSION_COSET).                     *)
(* G6D_LEVEL_DATA_COMPARE: two data (d1,f1), (d2,f2) of one class over the   *)
(* same K_r at the level n differ by a function t of the field over K_r:     *)
(* div f1 = div f2 + n div t (the lifts of d1 - d2 to c is principal by      *)
(* G6D_X1_CLASS_LIFTS, so d1 - d2 is principal over K_r by G6D_X1_RAT).      *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let mg_g6_dict_class_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_data.ml";;
type_invention_error := mg_g6_dict_class_saved_tie;;

let mg_g6_dict_class_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A unit of the Gauss ring has a nonzero residue.                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GAUSS_RESIDUE_UNIT = prove
 (`!(k:A ring) w (kf:C ring) pr s z.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        z IN laurent_gauss_ring (k,w)
               (subfield_generated (laurent_field k) s) /\
        ~(z = ring_0 (subfield_generated (laurent_field k) s)) /\
        ring_inv (subfield_generated (laurent_field k) s) z IN
        laurent_gauss_ring (k,w) (subfield_generated (laurent_field k) s)
        ==> ~(laurent_gauss_residue (k,w) (kf,pr) z =
              ring_0 (laurent_field kf))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `s:g6d_la->bool`] LAURENT_GAUSS_RING_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:g6d_la` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 2. A class with data at the level n is killed by n.               *)
(* ========================================================================= *)

let G6D_LEVEL_DATA_TORSION = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr y d f.
        algebraically_closed_field k /\ algebraically_closed_field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\
        field kr /\ ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,c) I /\ algebraic_extension (kr,c) I /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f)
        ==> group_pow (jone k h M) y n = group_id (jone k h M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; jone; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcv") o
    GEN_REWRITE_RULE I [curve_divisor_lifts] o
    check (free_in `dc:(g6d_lc->bool)frag` o concl)) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ecv") o
    GEN_REWRITE_RULE I [curve_divisor_lifts] o
    check (free_in `ec:(g6d_lc->bool)frag` o concl)) THEN
  MP_TAC(ISPECL [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_LIFT) THEN
  MP_TAC(ISPECL [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`]
    G6D_X1_EXTENSION) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `jr = laurent_coeffmap (kr:C ring,c:C ring) I` THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `field (f0:g6d_lb ring) /\ field (fc:g6d_lc ring)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC th THEN SIMP_TAC[field_extension]; ALL_TAC]) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `ring_monomorphism (fk,fc) (jr:g6d_lc->g6d_lc)`
    ASSUME_TAC THENL
     [MP_TAC th THEN SIMP_TAC[field_extension]; ALL_TAC]) THEN
  DISCH_THEN(LABEL_TAC "lo1" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(jr:g6d_lc->g6d_lc) f IN ring_carrier fc /\ ~(jr f = ring_0 fc)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fk:g6d_lc ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`fk:g6d_lc ring`; `fc:g6d_lc ring`;
                     `jr:g6d_lc->g6d_lc`; `f:g6d_lc`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y:(g6d_lb->bool)frag->bool`; `e:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `n:num`; `e:(g6d_lb->bool)frag`]
    CURVE_PIC0_TORSION_COSET) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`;
    `frag_cmul (&n) (e:(g6d_lb->bool)frag)`;
    `frag_cmul (&n) (ec:(g6d_lc->bool)frag)`]
   G6D_X1_PRINCIPAL_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL] THEN CONJ_TAC THENL
   [REWRITE_TAC[curve_divisor_lifts; DEST_FRAG_CMUL] THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL] THEN
  EXISTS_TAC
   `ring_mul fc ((jr:g6d_lc->g6d_lc) f)
                (ring_inv fc (ring_pow fc (u:g6d_lc) n))` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_INV_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL] THEN
  REMOVE_THEN "lo1" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sw = {y | y IN ring_carrier (fk:g6d_lc ring) /\
              (jr:g6d_lc->g6d_lc) y IN w}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `f:g6d_lc`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
    `w:g6d_lc->bool`; `(jr:g6d_lc->g6d_lc) f`;
    `ring_inv fc (ring_pow fc (u:g6d_lc) n)`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL
   [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
    `w:g6d_lc->bool`; `ring_pow fc (u:g6d_lc) n`] CURVE_ORD_INV) THEN
  MP_TAC(ISPECL
   [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
    `w:g6d_lc->bool`; `u:g6d_lc`; `n:num`] CURVE_ORD_POW) THEN
  ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_INV_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sw:g6d_lc->bool` o check (fun th ->
    is_forall(concl th) && free_in `f:g6d_lc` (concl th))) THEN
  REMOVE_THEN "dcv" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o check (fun th ->
    is_forall(concl th) && free_in `u:g6d_lc` (concl th))) THEN
  REMOVE_THEN "ecv" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  INT_ARITH_TAC);;

(* ========================================================================= *)
(* Section 3. Two data of one class over the same field.                     *)
(* ========================================================================= *)

let G6D_LEVEL_DATA_COMPARE = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr y d1 f1 d2 f2.
        algebraically_closed_field k /\ field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\
        field kr /\ ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,c) I /\ algebraic_extension (kr,c) I /\
        jone_level_data (k,h) (c,em) M n kr (y,d1,f1) /\
        jone_level_data (k,h) (c,em) M n kr (y,d2,f2)
        ==> ?t. t IN ring_carrier (x1_function_field_bar kr (em o h) M) /\
                ~(t = ring_0 (x1_function_field_bar kr (em o h) M)) /\
                !v. curve_place (kr,x1_function_field_bar kr (em o h) M)
                                (laurent_const kr) v
                    ==> curve_ord (x1_function_field_bar kr (em o h) M) v f1 =
                        curve_ord (x1_function_field_bar kr (em o h) M) v f2 +
                        &n *
                        curve_ord (x1_function_field_bar kr (em o h) M) v t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`;
    `y:(g6d_lb->bool)frag->bool`; `e:(g6d_lb->bool)frag`;
    `e':(g6d_lb->bool)frag`; `ec:(g6d_lc->bool)frag`;
    `ec':(g6d_lc->bool)frag`] G6D_X1_CLASS_LIFTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gu:g6d_lc` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`; `I:C->C`; `M:num`;
    `group_div (free_abelian_group
       {w | curve_place (kr,fk) (laurent_const (kr:C ring)) w})
       (d1:(g6d_lc->bool)frag) d2`;
    `group_div (free_abelian_group
       {w | curve_place (c,fc) (laurent_const (c:C ring)) w})
       (dc:(g6d_lc->bool)frag) dc'`;
    `ring_mul fc (gu:g6d_lc) (ring_mul fc u (ring_inv fc u'))`]
   G6D_X1_RAT) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC G6D_DIVISOR_LIFTS_DIV THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL; RING_INV];
      ASM_SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_INV_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; DEST_FRAG_ADD;
                  DEST_FRAG_NEG] THEN
      MP_TAC(ISPECL
       [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
        `w:g6d_lc->bool`; `gu:g6d_lc`;
        `ring_mul fc (u:g6d_lc) (ring_inv fc u')`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL
       [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
        `w:g6d_lc->bool`; `u:g6d_lc`; `ring_inv fc (u':g6d_lc)`]
       CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL
       [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
        `w:g6d_lc->bool`; `u':g6d_lc`] CURVE_ORD_INV) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o check (fun th ->
        is_forall(concl th) && free_in `gu:g6d_lc` (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o check (fun th ->
        is_forall(concl th) && free_in `u:g6d_lc` (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o check (fun th ->
        is_forall(concl th) && free_in `u':g6d_lc` (concl th))) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_INV_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:g6d_lc` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:g6d_lc` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:g6d_lc->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:g6d_lc->bool` o check (fun th ->
    is_forall(concl th) && free_in `t:g6d_lc` (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:g6d_lc->bool` o check (fun th ->
    is_forall(concl th) && free_in `f1:g6d_lc` (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:g6d_lc->bool` o check (fun th ->
    is_forall(concl th) && free_in `f2:g6d_lc` (concl th))) THEN
  ASM_REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; DEST_FRAG_ADD;
                  DEST_FRAG_NEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN INT_ARITH_TAC);;

the_interface := mg_g6_dict_class_saved_interface;;
type_invention_error := mg_g6_dict_class_saved_tie;;
