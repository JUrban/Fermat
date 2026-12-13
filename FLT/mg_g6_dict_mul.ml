(* ========================================================================= *)
(* Data of classes of J_1(M) over the unramified extensions K_r of Q_q form  *)
(* a group, and the Kummer residue rho is multiplicative on it.              *)
(*                                                                           *)
(* G6D_LEVEL_DATA_ID, G6D_LEVEL_DATA_MUL, G6D_LEVEL_DATA_INV: the unit class *)
(* has the data (0,1) at every level over every field; if the classes y1,    *)
(* y2 have the data (d1,f1), (d2,f2) at the level n over one field, then     *)
(* y1 y2 has the data (d1 + d2,f1 f2) and the inverse of y1 has the data     *)
(* (-d1,1/f1): lifts of divisors, degrees and orders are additive, and a     *)
(* product of cosets is the coset of the sum (CURVE_PIC0_MUL,                *)
(* CURVE_PIC0_INV).                                                          *)
(* G6D_RHO_ID, G6D_RHO_MUL, G6D_RHO_INV: 1 is a Kummer residue of the unit   *)
(* class at every level; if gr1, gr2 are Kummer residues of y1, y2 at the    *)
(* level n, then gr1 gr2 is one of y1 y2, and the inverse of gr1 in kf((t))  *)
(* is one of the inverse of y1. The two data are carried to one field K_R    *)
(* (G6D_RHO_FIELD_UP); there the Gauss ring is a subring and the residue is  *)
(* a ring homomorphism on it (G6D_X1_GAUSS_RESIDUE_HOM, from                 *)
(* LAURENT_GAUSS_RING_SUBRING and LAURENT_GAUSS_RESIDUE_HOMOMORPHISM).       *)
(*                                                                           *)
(* The general lemmas stand in Section 1.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 16 theorems of this file are kept.  *)

(* The files that this file needs, in the order of a fresh load.             *)
let mg_g6_dict_mul_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_data.ml";;
type_invention_error := mg_g6_dict_mul_saved_tie;;

let mg_g6_dict_mul_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Closure of the free abelian group on s under 0, sum and negative.         *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_0 = prove
 (`!s:A->bool. frag_0 IN group_carrier(free_abelian_group s)`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
              EMPTY_SUBSET]);;

let FREE_ABELIAN_GROUP_ADD = prove
 (`!s (d:A frag) e.
        d IN group_carrier(free_abelian_group s) /\
        e IN group_carrier(free_abelian_group s)
        ==> frag_add d e IN group_carrier(free_abelian_group s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP GROUP_MUL) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP]);;

let FREE_ABELIAN_GROUP_NEG = prove
 (`!s (d:A frag).
        d IN group_carrier(free_abelian_group s)
        ==> frag_neg d IN group_carrier(free_abelian_group s)`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Lifts of divisors along j : l -> l' are additive: the zero divisor lifts  *)
(* to the zero divisor, and lifts of sums, negatives and multiples are the   *)
(* sums, negatives and multiples of the lifts.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_LIFTS_0 = prove
 (`!(k':C ring) (l':D ring) (h':C->D) (l:B ring) (j:B->D).
        curve_divisor_lifts (k',l') h' (l,j) frag_0 frag_0`,
  REWRITE_TAC[curve_divisor_lifts; DEST_FRAG_0; FREE_ABELIAN_GROUP_0]);;

let CURVE_DIVISOR_LIFTS_ADD = prove
 (`!(k':C ring) (l':D ring) (h':C->D) (l:B ring) (j:B->D) d1 d2 dc1 dc2.
        curve_divisor_lifts (k',l') h' (l,j) d1 dc1 /\
        curve_divisor_lifts (k',l') h' (l,j) d2 dc2
        ==> curve_divisor_lifts (k',l') h' (l,j)
              (frag_add d1 d2) (frag_add dc1 dc2)`,
  REWRITE_TAC[curve_divisor_lifts; DEST_FRAG_ADD] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_ADD]);;

let CURVE_DIVISOR_LIFTS_NEG = prove
 (`!(k':C ring) (l':D ring) (h':C->D) (l:B ring) (j:B->D) d dc.
        curve_divisor_lifts (k',l') h' (l,j) d dc
        ==> curve_divisor_lifts (k',l') h' (l,j) (frag_neg d) (frag_neg dc)`,
  REWRITE_TAC[curve_divisor_lifts; DEST_FRAG_NEG] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the class of a divisor d of degree 0 in Pic0 is the class  *)
(* of -d.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_INV = prove
 (`!k l (h:A->B) d.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> group_inv (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0})
             (frag_neg d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `-- &1:int`] CURVE_PIC0_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `frag_cmul (-- &1) (d:(B->bool)frag) = frag_neg d`
  SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_ZPOW_MINUS1 THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
  EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On its nonzero elements the function field of X_1(M) over k has the       *)
(* inverse of k((t)).                                                        *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_C_INV = prove
 (`!(k:A ring) M x.
        field k /\ x IN ring_carrier (x1_function_field_c k M) /\
        ~(x = ring_0 (x1_function_field_c k M))
        ==> ring_inv (x1_function_field_c k M) x =
            ring_inv (laurent_field k) x`,
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* For a valuation ring w of k with a residue map (kf,pr), the Gauss ring of *)
(* the function field of X_1(M) over k is a subring, and the residue is a    *)
(* ring homomorphism of it into kf((t)): LAURENT_GAUSS_RING_SUBRING and      *)
(* LAURENT_GAUSS_RESIDUE_HOMOMORPHISM in the form that the proofs below use. *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_GAUSS_RESIDUE_HOM = prove
 (`!(k:A ring) (gq:real->A) w (kf:C ring) pr M.
        field k /\ ring_homomorphism (rational_field,k) gq /\
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr)
        ==> laurent_gauss_ring (k,w) (x1_function_field_bar k gq M)
            subring_of x1_function_field_bar k gq M /\
            (!x. x IN laurent_gauss_ring (k,w) (x1_function_field_bar k gq M)
                 ==> x IN ring_carrier (x1_function_field_bar k gq M)) /\
            (!x. x IN laurent_gauss_ring (k,w) (x1_function_field_bar k gq M)
                 ==> laurent_gauss_residue (k,w) (kf,pr) x IN
                     ring_carrier (laurent_field kf)) /\
            laurent_gauss_residue (k,w) (kf,pr)
              (ring_1 (x1_function_field_bar k gq M)) =
            ring_1 (laurent_field kf) /\
            (!x y. x IN laurent_gauss_ring (k,w)
                         (x1_function_field_bar k gq M) /\
                   y IN laurent_gauss_ring (k,w)
                         (x1_function_field_bar k gq M)
                   ==> laurent_gauss_residue (k,w) (kf,pr)
                         (ring_mul (x1_function_field_bar k gq M) x y) =
                       ring_mul (laurent_field kf)
                         (laurent_gauss_residue (k,w) (kf,pr) x)
                         (laurent_gauss_residue (k,w) (kf,pr) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `gq:real->A`; `M:num`] X1_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     int_form_ratios_c k (congruence_subgroup_1 M)`]
   LAURENT_GAUSS_RESIDUE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     int_form_ratios_c k (congruence_subgroup_1 M)`]
   LAURENT_GAUSS_RING_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fn = subfield_generated (laurent_field (k:A ring))
          (IMAGE (laurent_const k) (ring_carrier k) UNION
           int_form_ratios_c k (congruence_subgroup_1 M))` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] th))) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Section 2. The group of data: unit, product, inverse.                     *)
(* ========================================================================= *)

(* The data of a class, with the given names for the divisor of the class,   *)
(* the two lifts and the function over c.                                    *)
let g6d_data_then (ea,dca,eca,ua) =
  REPEAT_TCL CONJUNCTS_THEN (fun th ->
    if is_exists(concl th) then
      X_CHOOSE_THEN ea (X_CHOOSE_THEN dca (X_CHOOSE_THEN eca
        (X_CHOOSE_THEN ua STRIP_ASSUME_TAC))) th
    else ASSUME_TAC th);;

(* The function fields of X_1(M) over k, c and kr under the names f0, fc and *)
(* fk, with the facts that they are fields over their constants.             *)
let g6d_fields_tac =
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The product of two classes with data (d1,f1), (d2,f2) at the level n over *)
(* one field kr has the data (d1 + d2,f1 f2).                                *)
(* ------------------------------------------------------------------------- *)

let G6D_LEVEL_DATA_MUL = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr y1 d1 f1 y2 d2 f2.
        field k /\ field c /\ field kr /\
        jone_level_data (k,h) (c,em) M n kr (y1,d1,f1) /\
        jone_level_data (k,h) (c,em) M n kr (y2,d2,f2)
        ==> jone_level_data (k,h) (c,em) M n kr
              (group_mul (jone k h M) y1 y2,frag_add d1 d2,
               ring_mul (x1_function_field_bar kr (em o h) M) f1 f2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; jone; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (g6d_data_then
        (`ea:(g6d_lb->bool)frag`,`dca:(g6d_lc->bool)frag`,
         `eca:(g6d_lc->bool)frag`,`ua:g6d_lc`))
      (g6d_data_then
        (`eb:(g6d_lb->bool)frag`,`dcb:(g6d_lc->bool)frag`,
         `ecb:(g6d_lc->bool)frag`,`ub:g6d_lc`)))))) THEN
  g6d_fields_tac THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y1:(g6d_lb->bool)frag->bool`; `ea:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y2:(g6d_lb->bool)frag->bool`; `eb:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `ea:(g6d_lb->bool)frag`; `eb:(g6d_lb->bool)frag`]
    CURVE_PIC0_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `frag_add (ea:(g6d_lb->bool)frag) eb IN
    group_carrier (free_abelian_group
      {w | curve_place (k,f0:g6d_lb ring) (laurent_const (k:B ring)) w})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_ADD THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID];
    ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
      `w:g6d_lc->bool`; `f1:g6d_lc`; `f2:g6d_lc`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_ADD; INT_ADD_LDISTRIB] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`frag_add (ea:(g6d_lb->bool)frag) eb`;
    `frag_add (dca:(g6d_lc->bool)frag) dcb`;
    `frag_add (eca:(g6d_lc->bool)frag) ecb`;
    `ring_mul (fc:g6d_lc ring) ua ub`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP];
    MATCH_MP_TAC CURVE_DIVISOR_LIFTS_ADD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_DIVISOR_LIFTS_ADD THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
      `w:g6d_lc->bool`; `ua:g6d_lc`; `ub:g6d_lc`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_ADD] THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a class with data (d,f) at the level n over kr has the     *)
(* data (-d,1/f).                                                            *)
(* ------------------------------------------------------------------------- *)

let G6D_LEVEL_DATA_INV = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr y d f.
        field k /\ field c /\ field kr /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f)
        ==> jone_level_data (k,h) (c,em) M n kr
              (group_inv (jone k h M) y,frag_neg d,
               ring_inv (x1_function_field_bar kr (em o h) M) f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; jone; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (g6d_data_then
        (`ea:(g6d_lb->bool)frag`,`dca:(g6d_lc->bool)frag`,
         `eca:(g6d_lc->bool)frag`,`ua:g6d_lc`))))) THEN
  g6d_fields_tac THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y:(g6d_lb->bool)frag->bool`; `ea:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `ea:(g6d_lb->bool)frag`] CURVE_PIC0_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `frag_neg (ea:(g6d_lb->bool)frag) IN
    group_carrier (free_abelian_group
      {w | curve_place (k,f0:g6d_lb ring) (laurent_const (k:B ring)) w})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_NEG THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_NEG; INT_NEG_0];
    ASM_SIMP_TAC[RING_INV];
    ASM_SIMP_TAC[FIELD_INV_EQ_0];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
      `w:g6d_lc->bool`; `f:g6d_lc`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_NEG; INT_MUL_RNEG] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`frag_neg (ea:(g6d_lb->bool)frag)`; `frag_neg (dca:(g6d_lc->bool)frag)`;
    `frag_neg (eca:(g6d_lc->bool)frag)`; `ring_inv (fc:g6d_lc ring) ua`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP];
    MATCH_MP_TAC CURVE_DIVISOR_LIFTS_NEG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_DIVISOR_LIFTS_NEG THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_INV];
    ASM_SIMP_TAC[FIELD_INV_EQ_0];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`c:C ring`; `fc:g6d_lc ring`; `laurent_const (c:C ring)`;
      `w:g6d_lc->bool`; `ua:g6d_lc`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_NEG] THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The product of Kummer residues of two classes at the level n is a Kummer  *)
(* residue of the product of the classes: witnesses over K_r1 and K_r2 are   *)
(* carried to K_(r1 r2) with their residues, multiplied there, and the       *)
(* residue of the product is the product of the residues.                    *)
(* ------------------------------------------------------------------------- *)

let G6D_RHO_MUL = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    n y1 gr1 y2 gr2.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
        g6_rho (k,h) (M,q) (c,hq) em (kf,pr) n y1 gr1 /\
        g6_rho (k,h) (M,q) (c,hq) em (kf,pr) n y2 gr2
        ==> g6_rho (k,h) (M,q) (c,hq) em (kf,pr) n
              (group_mul (jone k h M) y1 y2)
              (ring_mul (x1_function_field_c kf M) gr1 gr2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[g6_rho; x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `r1:num` (X_CHOOSE_THEN `d1:(g6d_lc->bool)frag`
     (X_CHOOSE_THEN `f1:g6d_lc` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `r2:num` (X_CHOOSE_THEN `d2:(g6d_lc->bool)frag`
     (X_CHOOSE_THEN `f2:g6d_lc` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `n:num`;
    `r1:num`; `r1 * r2:num`; `y1:(g6d_lb->bool)frag->bool`;
    `d1:(g6d_lc->bool)frag`; `f1:g6d_lc`] G6D_RHO_FIELD_UP) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `n:num`;
    `r2:num`; `r1 * r2:num`; `y2:(g6d_lb->bool)frag->bool`;
    `d2:(g6d_lc->bool)frag`; `f2:g6d_lc`] G6D_RHO_FIELD_UP) THEN
  ASM_REWRITE_TAC[NUMBER_RULE
   `(r:num) divides r * r' /\ r' divides r * r'`] THEN
  DISCH_THEN(X_CHOOSE_THEN `dB:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `fB:g6d_lc` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `dA:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `fA:g6d_lc` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`r1 * r2:num`; `frag_add (dA:(g6d_lc->bool)frag) dB`;
    `ring_mul
      (x1_function_field_bar
        (padic_unramified_subfield q (c:C ring) hq (r1 * r2))
        ((em:B->C) o (h:real->B)) M) (fA:g6d_lc) fB`] THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r1 * r2:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r1 * r2:num`;
                 `kf:D ring`; `pr:C->D`] G6D_KR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq (r1 * r2)` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `M:num`] G6D_X1_GAUSS_RESIDUE_HOM) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `n:num`;
    `kr:C ring`; `y1:(g6d_lb->bool)frag->bool`; `dA:(g6d_lc->bool)frag`;
    `fA:g6d_lc`; `y2:(g6d_lb->bool)frag->bool`; `dB:(g6d_lc->bool)frag`;
    `fB:g6d_lc`] G6D_LEVEL_DATA_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LT_MULT; RING_INV_MUL] THEN
  CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inverse in kf((t)) of a Kummer residue of a class at the level n is a *)
(* Kummer residue of the inverse class: the witness (d,f) gives (-d,1/f),    *)
(* and the residue of 1/f times the residue of f is the residue of 1.        *)
(* ------------------------------------------------------------------------- *)

let G6D_RHO_INV = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    n y gr.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
        g6_rho (k,h) (M,q) (c,hq) em (kf,pr) n y gr
        ==> g6_rho (k,h) (M,q) (c,hq) em (kf,pr) n
              (group_inv (jone k h M) y) (ring_inv (laurent_field kf) gr)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[g6_rho] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `d:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `f:g6d_lc` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 4 o CONJUNCTS o
    REWRITE_RULE[jone_level_data; LET_DEF; LET_END_DEF] o
    check (free_in `d:(g6d_lc->bool)frag` o concl)) THEN
  MAP_EVERY EXISTS_TAC
   [`r:num`; `frag_neg (d:(g6d_lc->bool)frag)`;
    `ring_inv
      (x1_function_field_bar (padic_unramified_subfield q (c:C ring) hq r)
        ((em:B->C) o (h:real->B)) M) (f:g6d_lc)`] THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6D_KR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `M:num`] G6D_X1_GAUSS_RESIDUE_HOM) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `n:num`;
    `kr:C ring`; `y:(g6d_lb->bool)frag->bool`; `d:(g6d_lc->bool)frag`;
    `f:g6d_lc`] G6D_LEVEL_DATA_INV) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "resmul"))))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(f:g6d_lc) IN ring_carrier fk` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
  REMOVE_THEN "resmul"
   (MP_TAC o SPECL [`ring_inv fk (f:g6d_lc)`; `f:g6d_lc`]) THEN
  ASM_SIMP_TAC[FIELD_MUL_LINV] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_SIMP_TAC[]);;

the_interface := mg_g6_dict_mul_saved_interface;;
type_invention_error := mg_g6_dict_mul_saved_tie;;
