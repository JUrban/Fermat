(* ========================================================================= *)
(* The Kummer residue rho at mixed levels: a class with a residue at the     *)
(* level p^(e+j) that is killed by p^e has a residue at the level p^e.       *)
(*                                                                           *)
(* G6D_LEVEL_DATA_DOWN: if the class y has data (d,f) over K_r and is killed *)
(* by n, then n d is the divisor of a function t over K_r (the lift of n d   *)
(* to c is principal: G6D_X1_CLASS_LIFTS at the unit class, then             *)
(* G6D_X1_RAT).                                                              *)
(* G6_RHO_LEVEL_DOWN: f is then a constant times a power of a unit t0 of the *)
(* Gauss ring (G6D_GAUSS_COMPARE against the function 1), and the residue of *)
(* t0 is a Kummer residue of y at the level p^e.                             *)
(*                                                                           *)
(* The last theorem rests on G6_KR of FLT/mg_g6_kr.ml and G6_IG of           *)
(* FLT/mg_g6_gauss_ig.ml through G6D_KR_BASE, as G6_RHO_WELL does.           *)
(* ========================================================================= *)

let mg_g6_dict_down_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_well.ml";;
type_invention_error := mg_g6_dict_down_saved_tie;;

let mg_g6_dict_down_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Data of a class that is killed by n.                           *)
(* ========================================================================= *)

let G6D_LEVEL_DATA_DOWN = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n' n kr y d f.
        algebraically_closed_field k /\ field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\
        field kr /\ ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,c) I /\ algebraic_extension (kr,c) I /\
        jone_level_data (k,h) (c,em) M n' kr (y,d,f) /\
        group_pow (jone k h M) y n = group_id (jone k h M)
        ==> ?t. t IN ring_carrier (x1_function_field_bar kr (em o h) M) /\
                ~(t = ring_0 (x1_function_field_bar kr (em o h) M)) /\
                !v. curve_place (kr,x1_function_field_bar kr (em o h) M)
                                (laurent_const kr) v
                    ==> &n * dest_frag d v =
                        curve_ord (x1_function_field_bar kr (em o h) M) v t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[jone]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcv") o
    GEN_REWRITE_RULE I [curve_divisor_lifts] o
    check (free_in `dc:(g6d_lc->bool)frag` o concl)) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ecv") o
    GEN_REWRITE_RULE I [curve_divisor_lifts] o
    check (free_in `ec:(g6d_lc->bool)frag` o concl)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y:(g6d_lb->bool)frag->bool`; `e:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `e:(g6d_lb->bool)frag`; `n:num`]
    CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:g6d_lb` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (e:(g6d_lb->bool)frag) IN
    group_id (curve_pic0 (k,f0) (laurent_const (k:B ring))) /\
    (frag_0:(g6d_lb->bool)frag) IN
    group_id (curve_pic0 (k,f0) (laurent_const k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0_ID; IN_INTER; IN_ELIM_THM;
                 IN_CURVE_PRINCIPAL_DIVISORS; FREE_ABELIAN_GROUP_CMUL;
                 CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `g0:g6d_lb` THEN ASM_SIMP_TAC[DEST_FRAG_CMUL];
      MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`]
        CURVE_PIC0_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM;
                  IN_CURVE_PRINCIPAL_DIVISORS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_lifts (c,fc) (laurent_const (c:C ring))
      (f0:g6d_lb ring,laurent_coeffmap (k:B ring,c) em)
      (frag_cmul (&n) e) (frag_cmul (&n) ec) /\
    curve_divisor_lifts (c,fc) (laurent_const c)
      (f0,laurent_coeffmap (k,c) em) frag_0 frag_0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[curve_divisor_lifts; DEST_FRAG_CMUL; DEST_FRAG_0] THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                EMPTY_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`;
    `group_id (jone (k:B ring) h M)`;
    `frag_cmul (&n) (e:(g6d_lb->bool)frag)`; `frag_0:(g6d_lb->bool)frag`;
    `frag_cmul (&n) (ec:(g6d_lc->bool)frag)`; `frag_0:(g6d_lc->bool)frag`]
   G6D_X1_CLASS_LIFTS) THEN
  ASM_REWRITE_TAC[jone; GROUP_ID] THEN
  REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_0; INT_ADD_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `gu:g6d_lc`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gu")))) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`; `I:C->C`; `M:num`;
    `frag_cmul (&n) (d:(g6d_lc->bool)frag)`;
    `frag_cmul (&n) (dc:(g6d_lc->bool)frag)`;
    `ring_mul fc (gu:g6d_lc) (ring_pow fc u n)`] G6D_X1_RAT) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[DEST_FRAG_CMUL] THEN MESON_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_CMUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[curve_divisor_lifts; DEST_FRAG_CMUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FREE_ABELIAN_GROUP_CMUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "dcv" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REMOVE_THEN "dcv" (K ALL_TAC) THEN REMOVE_THEN "ecv" (K ALL_TAC) THEN
  REWRITE_TAC[DEST_FRAG_CMUL] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
    `w:g6d_lc->bool`; `gu:g6d_lc`; `ring_pow fc (u:g6d_lc) n`]
   CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL
   [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
    `w:g6d_lc->bool`; `u:g6d_lc`; `n:num`] CURVE_ORD_POW) THEN
  REMOVE_THEN "gu" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o check (fun th ->
    is_forall(concl th) && free_in `u:g6d_lc` (concl th))) THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* Section 2. From the level p^(e+j) down to the level p^e.                  *)
(* ========================================================================= *)

(* The assumption that holds the data of a class.                            *)
let g6d_is_data th =
  can (find_term (fun tm ->
         is_const tm && fst(dest_const tm) = "jone_level_data")) (concl th);;

let G6_RHO_LEVEL_DOWN = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    p e j y gr.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
     prime p /\ ~(p = q) /\
     g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP (e + j)) y gr /\
     group_pow (jone k h M) y (p EXP e) = group_id(jone k h M)
     ==> ?gr'. g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr' /\
               kummer_equiv (p EXP (e + j)) (kf,x1_function_field_c kf M)
                 gr (ring_pow (x1_function_field_c kf M) gr' (p EXP j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  GEN_REWRITE_TAC LAND_CONV [g6_rho] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `d:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `f:g6d_lc` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`;
    `r:num`] G6D_KR_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`]
    G6D_UNRAMIFIED_ALGEBRAIC) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6D_KR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_extension] th)) THEN
  SUBGOAL_THEN
   `ring_1 (fk:g6d_lc ring) = ring_1 (laurent_field (kr:C ring))`
  (LABEL_TAC "one") THENL
   [EXPAND_TAC "fk" THEN
    REWRITE_TAC[x1_function_field_bar; laurent_base_change;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 (fk:g6d_lc ring) IN laurent_gauss_ring (kr:C ring,wr) fk`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM; RING_1] THEN
    USE_THEN "one" SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`poly_1 (kr:C ring):(1->num)->C`;
      `poly_1 (kr:C ring):(1->num)->C`] THEN
    MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "one" (fun th ->
    MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`]
      LAURENT_GAUSS_RESIDUE_1) THEN
    ASM_REWRITE_TAC[GSYM th] THEN DISCH_THEN(LABEL_TAC "r1")) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[jone_level_data; LET_DEF; LET_END_DEF] o
    check g6d_is_data) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "of" (el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`;
    `p EXP (e + j)`; `p EXP e`; `kr:C ring`;
    `y:(g6d_lb->bool)frag->bool`; `d:(g6d_lc->bool)frag`; `f:g6d_lc`]
   G6D_LEVEL_DATA_DOWN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:g6d_lc`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ot")))) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`;
    `ring_of_num (kr:C ring) q`; `kf:D ring`; `pr:C->D`; `M:num`;
    `p EXP j`; `f:g6d_lc`; `ring_1 (fk:g6d_lc ring)`; `t:g6d_lc`]
   G6D_GAUSS_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1] THEN
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
                   `w:g6d_lc->bool`] CURVE_ORD_1) THEN
    REMOVE_THEN "ot" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
    REMOVE_THEN "of" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXP_ADD; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` (X_CHOOSE_THEN `t0:g6d_lc`
    (X_CHOOSE_THEN `a:D` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(t0:g6d_lc) IN ring_carrier fk /\
    laurent_const (kr:C ring) b IN ring_carrier (fk:g6d_lc ring) /\
    ~(laurent_const kr b = ring_0 fk)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(t0:g6d_lc) IN laurent_gauss_ring (kr:C ring,wr) fk` THEN
      SIMP_TAC[laurent_gauss_ring; IN_ELIM_THM];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kr:C ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`;
                     `laurent_const (kr:C ring)`; `b:C`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((t0:g6d_lc) = ring_0 fk)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((t:g6d_lc) = ring_0 fk)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC
   `laurent_gauss_residue (kr:C ring,wr) (kf:D ring,pr:C->D)
      (t0:g6d_lc)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[g6_rho] THEN
    MAP_EVERY EXISTS_TAC
     [`r:num`; `d:(g6d_lc->bool)frag`; `t0:g6d_lc`] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o
      REWRITE_RULE[jone_level_data; LET_DEF; LET_END_DEF] o
      check g6d_is_data) THEN
    REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "ot" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
        `w:g6d_lc->bool`; `laurent_const (kr:C ring) b`; `t0:g6d_lc`]
       CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL
       [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
        `w:g6d_lc->bool`; `b:C`] CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
      MAP_EVERY EXISTS_TAC
       [`e':(g6d_lb->bool)frag`; `dc:(g6d_lc->bool)frag`;
        `ec:(g6d_lc->bool)frag`; `u:g6d_lc`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (laurent_field (kf:D ring)) /\
    laurent_gauss_residue (kr:C ring,wr) (kf,pr:C->D) (t0:g6d_lc) IN
    ring_carrier (laurent_field kf)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [valuation_residue_map]) THEN
      SIMP_TAC[LAURENT_FIELD];
      UNDISCH_TAC `(t0:g6d_lc) IN laurent_gauss_ring (kr:C ring,wr) fk` THEN
      REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->C`
        (X_CHOOSE_THEN `x2:(1->num)->C` ASSUME_TAC) o CONJUNCT2) THEN
      MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`x:(1->num)->C`; `x2:(1->num)->C`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC G6D_X1_SUBSET_LAURENT THEN
      MAP_EVERY EXISTS_TAC [`(em:B->C) o (h:real->B)`; `M:num`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[kummer_equiv] THEN
  MAP_EVERY EXISTS_TAC
   [`a:D`; `ring_1 (x1_function_field_c (kf:D ring) M)`] THEN
  ASM_REWRITE_TAC[RING_1] THEN
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
              RING_POW_ONE] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_MUL_LID; RING_MUL_RID; RING_POW]);;

the_interface := mg_g6_dict_down_saved_interface;;
type_invention_error := mg_g6_dict_down_saved_tie;;
