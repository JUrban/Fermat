(* ========================================================================= *)
(* The Kummer residue rho of torsion classes of J_1(M) at a prime q that     *)
(* divides M exactly once is well defined up to constants and n-th powers.   *)
(*                                                                           *)
(* G6_RHO_WELL: if a class y has a Kummer residue gr at the level n = p^e    *)
(* (data (d,f) over some K_r with f a unit of the Gauss ring, gr the         *)
(* residue of f), then y lies in J_1(M) and is killed by n                   *)
(* (G6D_LEVEL_DATA_TORSION), gr is a nonzero function of the Igusa field,    *)
(* and any second Kummer residue gr' of y at the level n differs from gr by  *)
(* a constant and an n-th power: both data are carried to one field K_R      *)
(* (G6D_RHO_FIELD_UP), there the two divisors differ by div t                *)
(* (G6D_LEVEL_DATA_COMPARE), and the residues are compared by                *)
(* G6D_GAUSS_COMPARE.                                                        *)
(*                                                                           *)
(* The theorems rest on two theorems of other files: (K_r, O_c meet K_r) is  *)
(* a base with uniformizer q (G6_KR of FLT/mg_g6_kr.ml), and the             *)
(* residues of the Gauss ring of the function field over K_r generate the    *)
(* Igusa field (G6_IG of FLT/mg_g6_gauss_ig.ml).                             *)
(* ========================================================================= *)

let mg_g6_dict_well_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_class.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_kr.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_ig.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := mg_g6_dict_well_saved_tie;;

let mg_g6_dict_well_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The base (K_r, O_c meet K_r) and the Igusa field.              *)
(* ========================================================================= *)

let G6D_KR_BASE = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
        ==> gauss_base
             (padic_unramified_subfield q c hq r,
              padic_integral_closure q c hq INTER
              ring_carrier (padic_unramified_subfield q c hq r))
             (ring_of_num (padic_unramified_subfield q c hq r) q) /\
            (!z. z IN laurent_gauss_ring
                       (padic_unramified_subfield q c hq r,
                        padic_integral_closure q c hq INTER
                        ring_carrier (padic_unramified_subfield q c hq r))
                       (x1_function_field_bar
                         (padic_unramified_subfield q c hq r) (em o h) M)
                 ==> laurent_gauss_residue
                      (padic_unramified_subfield q c hq r,
                       padic_integral_closure q c hq INTER
                       ring_carrier (padic_unramified_subfield q c hq r))
                      (kf,pr) z IN
                     ring_carrier (x1_function_field_c kf M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6_KR) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6D_KR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[gauss_q_base] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`;
                 `kf:D ring`; `pr:C->D`; `M:num`; `q:num`] G6_IG) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  X_GEN_TAC `z:g6d_lc` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[LAURENT_GAUSS_RING; IN_ELIM_THM] o
      check (free_in `z:g6d_lc` o concl)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:(1->num)->C`
       (X_CHOOSE_THEN `x2:(1->num)->C` ASSUME_TAC))) THEN
    MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`x:(1->num)->C`; `x2:(1->num)->C`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC G6D_X1_SUBSET_LAURENT THEN
    MAP_EVERY EXISTS_TAC [`(em:B->C) o (h:real->B)`; `M:num`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 2. Two Kummer residues of one class.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two witnesses (d,f) over K_r and (d',f') over K_r' of the class y at the  *)
(* level n: the residue of f is a nonzero constant times an n-th power of a  *)
(* nonzero function of the Igusa field times the residue of f'.              *)
(* ------------------------------------------------------------------------- *)

let G6D_RHO_COMPARE = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    n y r d f r' d' f'.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r /\ 0 < r' /\
        jone_level_data (k,h) (c,em) M n
          (padic_unramified_subfield q c hq r) (y,d,f) /\
        f IN laurent_gauss_ring
              (padic_unramified_subfield q c hq r,
               padic_integral_closure q c hq INTER
               ring_carrier (padic_unramified_subfield q c hq r))
              (x1_function_field_bar
                (padic_unramified_subfield q c hq r) (em o h) M) /\
        ring_inv (x1_function_field_bar
                   (padic_unramified_subfield q c hq r) (em o h) M) f IN
        laurent_gauss_ring
         (padic_unramified_subfield q c hq r,
          padic_integral_closure q c hq INTER
          ring_carrier (padic_unramified_subfield q c hq r))
         (x1_function_field_bar
           (padic_unramified_subfield q c hq r) (em o h) M) /\
        jone_level_data (k,h) (c,em) M n
          (padic_unramified_subfield q c hq r') (y,d',f') /\
        f' IN laurent_gauss_ring
               (padic_unramified_subfield q c hq r',
                padic_integral_closure q c hq INTER
                ring_carrier (padic_unramified_subfield q c hq r'))
               (x1_function_field_bar
                 (padic_unramified_subfield q c hq r') (em o h) M) /\
        ring_inv (x1_function_field_bar
                   (padic_unramified_subfield q c hq r') (em o h) M) f' IN
        laurent_gauss_ring
         (padic_unramified_subfield q c hq r',
          padic_integral_closure q c hq INTER
          ring_carrier (padic_unramified_subfield q c hq r'))
         (x1_function_field_bar
           (padic_unramified_subfield q c hq r') (em o h) M)
        ==> ?a b. a IN ring_carrier kf /\ ~(a = ring_0 kf) /\
                  b IN ring_carrier (x1_function_field_c kf M) /\
                  ~(b = ring_0 (laurent_field kf)) /\
                  laurent_gauss_residue
                   (padic_unramified_subfield q c hq r,
                    padic_integral_closure q c hq INTER
                    ring_carrier (padic_unramified_subfield q c hq r))
                   (kf,pr) f =
                  ring_mul (laurent_field kf) (laurent_const kf a)
                   (ring_mul (laurent_field kf)
                     (ring_pow (laurent_field kf) b n)
                     (laurent_gauss_residue
                       (padic_unramified_subfield q c hq r',
                        padic_integral_closure q c hq INTER
                        ring_carrier (padic_unramified_subfield q c hq r'))
                       (kf,pr) f'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `n:num`;
    `r:num`; `r * r':num`; `y:(g6d_lb->bool)frag->bool`;
    `d:(g6d_lc->bool)frag`; `f:g6d_lc`] G6D_RHO_FIELD_UP) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `n:num`;
    `r':num`; `r * r':num`; `y:(g6d_lb->bool)frag->bool`;
    `d':(g6d_lc->bool)frag`; `f':g6d_lc`] G6D_RHO_FIELD_UP) THEN
  ASM_REWRITE_TAC[NUMBER_RULE
   `(r:num) divides r * r' /\ r' divides r * r'`] THEN
  DISCH_THEN(X_CHOOSE_THEN `dB:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `fB:g6d_lc` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `dA:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `fA:g6d_lc` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `0 < r * r'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_MULT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`;
    `r * r':num`] G6D_KR_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r * r':num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r * r':num`]
    G6D_UNRAMIFIED_ALGEBRAIC) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r * r':num`;
                 `kf:D ring`; `pr:C->D`] G6D_KR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq (r * r')` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp_function_field_c (kr:C ring) (congruence_subgroup_1 M) =
      fk`
  ASSUME_TAC THENL
   [EXPAND_TAC "fk" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC X1_FUNCTION_FIELD_BAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((fA:g6d_lc) = ring_0 fk) /\ ~((fB:g6d_lc) = ring_0 fk)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        REWRITE_RULE[jone_level_data; LET_DEF; LET_END_DEF] o
        check (free_in `dA:(g6d_lc->bool)frag` o concl));
      FIRST_ASSUM(MP_TAC o
        REWRITE_RULE[jone_level_data; LET_DEF; LET_END_DEF] o
        check (free_in `dB:(g6d_lc->bool)frag` o concl))] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `n:num`;
    `kr:C ring`; `y:(g6d_lb->bool)frag->bool`; `dA:(g6d_lc->bool)frag`;
    `fA:g6d_lc`; `dB:(g6d_lc->bool)frag`; `fB:g6d_lc`]
   G6D_LEVEL_DATA_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:g6d_lc` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`;
    `ring_of_num (kr:C ring) q`; `kf:D ring`; `pr:C->D`; `M:num`; `n:num`;
    `fA:g6d_lc`; `fB:g6d_lc`; `t:g6d_lc`] G6D_GAUSS_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` (X_CHOOSE_THEN `t0:g6d_lc`
    (X_CHOOSE_THEN `a:D` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`a:D`;
    `laurent_gauss_residue (kr:C ring,wr) (kf:D ring,pr:C->D)
       (t0:g6d_lc)`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `laurent_const (kr:C ring) b IN ring_carrier (fk:g6d_lc ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kr:C ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((t0:g6d_lc) = ring_0 fk)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((t:g6d_lc) = ring_0 fk)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
    `IMAGE (laurent_const (kr:C ring)) (ring_carrier kr) UNION
     int_form_ratios_c kr (congruence_subgroup_1 M)`; `t0:g6d_lc`]
   LAURENT_GAUSS_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C]);;

(* ========================================================================= *)
(* Section 3. rho is well defined.                                           *)
(* ========================================================================= *)

let G6_RHO_WELL = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    p e y gr gr'.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
     prime p /\ ~(p = q) /\
     g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr
     ==> y IN group_carrier(jone k h M) /\
         group_pow (jone k h M) y (p EXP e) = group_id(jone k h M) /\
         gr IN ring_carrier(x1_function_field_c kf M) /\
         ~(gr = ring_0 (x1_function_field_c kf M)) /\
         (g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr'
          ==> kummer_equiv (p EXP e) (kf,x1_function_field_c kf M) gr gr')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  GEN_REWRITE_TAC LAND_CONV [g6_rho] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `d:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `f:g6d_lc` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 4 o CONJUNCTS o
    REWRITE_RULE[jone_level_data; LET_DEF; LET_END_DEF] o
    check (free_in `d:(g6d_lc->bool)frag` o concl)) THEN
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
  SUBGOAL_THEN `qexp_function_field_c (kr:C ring) (congruence_subgroup_1 M) =
      fk`
  ASSUME_TAC THENL
   [EXPAND_TAC "fk" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC X1_FUNCTION_FIELD_BAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      REWRITE_RULE[jone_level_data; LET_DEF; LET_END_DEF] o
      check (free_in `d:(g6d_lc->bool)frag` o concl)) THEN
    SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `p EXP e`;
      `kr:C ring`; `y:(g6d_lb->bool)frag->bool`; `d:(g6d_lc->bool)frag`;
      `f:g6d_lc`] G6D_LEVEL_DATA_TORSION) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL
     [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
      `IMAGE (laurent_const (kr:C ring)) (ring_carrier kr) UNION
       int_form_ratios_c kr (congruence_subgroup_1 M)`; `f:g6d_lc`]
     LAURENT_GAUSS_RESIDUE_UNIT) THEN
    ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C];
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [g6_rho]) THEN
    CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
    DISCH_THEN(X_CHOOSE_THEN `r2:num`
      (X_CHOOSE_THEN `d2:(g6d_lc->bool)frag`
        (X_CHOOSE_THEN `f2:g6d_lc` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
      `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`;
      `p EXP e`; `y:(g6d_lb->bool)frag->bool`; `r:num`;
      `d:(g6d_lc->bool)frag`; `f:g6d_lc`; `r2:num`;
      `d2:(g6d_lc->bool)frag`; `f2:g6d_lc`] G6D_RHO_COMPARE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[kummer_equiv; x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
    MESON_TAC[]]);;

the_interface := mg_g6_dict_well_saved_interface;;
type_invention_error := mg_g6_dict_well_saved_tie;;
