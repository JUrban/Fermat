(* ========================================================================= *)
(* Data of classes of J_1(M) over the unramified extensions K_r of Q_q:      *)
(* change of the field K_r, change of the divisor of the class, and what     *)
(* the Gauss rings and their residues do under these changes.                *)
(*                                                                           *)
(* G6D_UNRAMIFIED_TOWER: K_r lies in K_r' when r divides r', and K_r' is     *)
(* algebraic over K_r.                                                       *)
(* G6D_X1_CLASS_LIFTS: over algebraically closed constants k inside c, the   *)
(* lifts to c of two divisors of one class of J_1(M) differ by the divisor   *)
(* of a function (CURVE_BASE_CHANGE_CANONICAL_LIFT: a place of the field     *)
(* over c lies over a place of the field over k with the same orders, or     *)
(* over none, and then the functions of the field over k are units there:    *)
(* CURVE_BASE_CHANGE_NEW_PLACE_ORD).                                         *)
(* G6D_LEVEL_DATA_FIELD_UP: data (d,f) of a class over K_r give data over    *)
(* K_r', with the lift of d and the image of f under the coefficient map;    *)
(* G6D_RHO_FIELD_UP: the Gauss ring and the residue of f are kept.           *)
(* G6D_GAUSS_UNIT_FACTOR: over a base with a uniformizer, a nonzero element  *)
(* of the q-expansion function field is a constant times a unit of the       *)
(* Gauss ring.                                                               *)
(* G6D_GAUSS_COMPARE: for units f1, f2 of the Gauss ring of the function     *)
(* field of X_1(M) and a function t with div f1 = div f2 + m div t, the      *)
(* residue of f1 is a nonzero constant times the m-th power of the residue   *)
(* of a unit t0 (a constant multiple of t) times the residue of f2.          *)
(*                                                                           *)
(* The general lemmas (LAURENT_COEFFMAP_I, LAURENT_GAUSS_RING_COEFFMAP,      *)
(* LAURENT_GAUSS_RING_CONST) stand in the sections that use them.            *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let mg_g6_dict_data_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_rat.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_bc.ml";;
type_invention_error := false;;
needs "FLT/curvebcgenus.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := mg_g6_dict_data_saved_tie;;

let mg_g6_dict_data_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The tower of the unramified subfields.                         *)
(* ========================================================================= *)

let G6D_UNRAMIFIED_TOWER = prove
 (`!(c:C ring) hq q r r'.
        field c /\ algebraic_extension (padic_number_field q,c) hq /\
        r divides r'
        ==> ring_carrier (padic_unramified_subfield q c hq r) SUBSET
            ring_carrier (padic_unramified_subfield q c hq r') /\
            ring_homomorphism
             (padic_unramified_subfield q c hq r,
              padic_unramified_subfield q c hq r') I /\
            algebraic_extension
             (padic_unramified_subfield q c hq r,
              padic_unramified_subfield q c hq r') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier (padic_unramified_subfield q (c:C ring) hq r) SUBSET
    ring_carrier (padic_unramified_subfield q c hq r')`
  ASSUME_TAC THENL
   [REWRITE_TAC[padic_unramified_subfield] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `(t:C->bool) SUBSET t' ==> s UNION t SUBSET s UNION t'`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`q:num`; `r:num`; `r':num`] DIVIDES_EXP_SUB_1) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (padic_unramified_subfield q (c:C ring) hq r,
      padic_unramified_subfield q c hq r') I`
  ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[padic_unramified_subfield] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ; IMAGE_I] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`I:C->C`; `I:C->C`; `padic_unramified_subfield q (c:C ring) hq r`;
    `padic_unramified_subfield q (c:C ring) hq r'`; `c:C ring`]
   ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  REWRITE_TAC[I_O_ID] THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`]
    G6D_UNRAMIFIED_ALGEBRAIC) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r':num`]
    G6D_UNRAMIFIED_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[algebraic_extension; field_extension]; STRIP_TAC] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ASM_SMT_TAC[algebraic_extension]];
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* Section 2. Two divisors of one class, lifted from k to c.                 *)
(* ========================================================================= *)

let G6D_X1_CLASS_LIFTS = prove
 (`!(k:B ring) (c:C ring) (h:real->B) (em:B->C) M y e e' ec ec'.
        algebraically_closed_field k /\ field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\
        y IN group_carrier (jone k h M) /\ e IN y /\ e' IN y /\
        curve_divisor_lifts (c,x1_function_field_bar c (em o h) M)
          (laurent_const c)
          (x1_function_field_bar k h M,laurent_coeffmap (k,c) em) e ec /\
        curve_divisor_lifts (c,x1_function_field_bar c (em o h) M)
          (laurent_const c)
          (x1_function_field_bar k h M,laurent_coeffmap (k,c) em) e' ec'
        ==> ?gu. gu IN ring_carrier (x1_function_field_bar c (em o h) M) /\
                 ~(gu = ring_0 (x1_function_field_bar c (em o h) M)) /\
                !w. curve_place (c,x1_function_field_bar c (em o h) M)
                                (laurent_const c) w
                    ==> dest_frag ec w =
                        dest_frag ec' w +
                        curve_ord (x1_function_field_bar c (em o h) M) w gu`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jone] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`; `em:B->C`; `M:num`]
    G6D_X1_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f0 = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `j = laurent_coeffmap (k:B ring,c:C ring) em` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `field (f0:g6d_lb ring) /\ field (fc:g6d_lc ring) /\
    ring_monomorphism (f0,fc) (j:g6d_lb->g6d_lc)`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y:(g6d_lb->bool)frag->bool`; `e':(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `y:(g6d_lb->bool)frag->bool`; `e:(g6d_lb->bool)frag`]
    G6D_PIC0_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL
   [`free_abelian_group
      {w | curve_place (k,f0) (laurent_const (k:B ring)) w}`;
    `curve_principal_divisors (k,f0) (laurent_const (k:B ring)) INTER
     {x | curve_divisor_degree (k,f0) (laurent_const k) x = &0}`;
    `e:(g6d_lb->bool)frag`; `e':(g6d_lb->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_INTER; IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:g6d_lb`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pr"))) o
    CONJUNCT2 o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `f0:g6d_lb ring`; `c:C ring`; `fc:g6d_lc ring`;
    `laurent_const (k:B ring)`; `laurent_const (c:C ring)`; `em:B->C`;
    `j:g6d_lb->g6d_lc`] CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:(g6d_lb->bool)->(g6d_lc->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "lp1") (CONJUNCTS_THEN2 (LABEL_TAC "lp2")
     (CONJUNCTS_THEN2 (LABEL_TAC "lp3") (CONJUNCTS_THEN2 (LABEL_TAC "lp4")
       (LABEL_TAC "lp5")))))) THEN
  EXISTS_TAC `(j:g6d_lb->g6d_lc) g0` THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `f0:g6d_lb ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`f0:g6d_lb ring`; `fc:g6d_lc ring`;
                     `j:g6d_lb->g6d_lc`; `g0:g6d_lb`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_divisor_lifts])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC
   `?v0. curve_place (k,f0) (laurent_const (k:B ring)) v0 /\
         (lp:(g6d_lb->bool)->(g6d_lc->bool)) v0 = w`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:g6d_lb->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    REMOVE_THEN "lp4" (MP_TAC o SPEC `v0:g6d_lb->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "lp2" (MP_TAC o SPECL [`v0:g6d_lb->bool`; `g0:g6d_lb`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "pr" (MP_TAC o SPEC `v0:g6d_lb->bool`) THEN
    ASM_REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; DEST_FRAG_ADD;
                    DEST_FRAG_NEG] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "lp5" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN MESON_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `~curve_place (k,f0) (laurent_const (k:B ring))
      {y | y IN ring_carrier f0 /\ (j:g6d_lb->g6d_lc) y IN w}`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{y | y IN ring_carrier f0 /\ (j:g6d_lb->g6d_lc) y IN w}`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `e':(g6d_lb->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  MP_TAC(ISPECL [`k:B ring`; `f0:g6d_lb ring`; `laurent_const (k:B ring)`;
                 `e:(g6d_lb->bool)frag`] G6D_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{y | y IN ring_carrier f0 /\ (j:g6d_lb->g6d_lc) y IN w}` o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC
   `{y | y IN ring_carrier f0 /\ (j:g6d_lb->g6d_lc) y IN w}` o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `f0:g6d_lb ring`; `c:C ring`; `fc:g6d_lc ring`;
    `laurent_const (k:B ring)`; `laurent_const (c:C ring)`; `em:B->C`;
    `j:g6d_lb->g6d_lc`; `w:g6d_lc->bool`]
   CURVE_BASE_CHANGE_NEW_PLACE_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g0:g6d_lb` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* Section 3. Data of a class over a larger field of constants.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For fields kr inside kr' inside c of characteristic 0, each algebraic     *)
(* over the one before: data (d,f) of the class y over kr give the data      *)
(* (the lift of d, the image of f) over kr'.                                 *)
(* ------------------------------------------------------------------------- *)

let G6D_LEVEL_DATA_FIELD_UP = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr kr' y d f.
        field c /\ ~(M = 0) /\ field kr /\ field kr' /\
        ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,kr') I /\ algebraic_extension (kr,kr') I /\
        ring_homomorphism (kr',c) I /\ algebraic_extension (kr',c) I /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f)
        ==> ?d'. jone_level_data (k,h) (c,em) M n kr'
                   (y,d',laurent_coeffmap (kr,kr') I f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcv") o
    GEN_REWRITE_RULE I [curve_divisor_lifts] o
    check (free_in `dc:(g6d_lc->bool)frag` o concl)) THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,kr':C ring)
                      ((em:B->C) o (h:real->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `kr:C ring`; `kr':C ring`;
                   `(em:B->C) o (h:real->B)`; `I:C->C`]
      RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `kr':C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_LIFT) THEN
  MP_TAC(ISPECL [`kr':C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_LIFT) THEN
  MP_TAC(ISPECL [`kr:C ring`; `kr':C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk' = x1_function_field_bar (kr':C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `jr = laurent_coeffmap (kr:C ring,kr':C ring) I` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism (fk,fk') (jr:g6d_lc->g6d_lc)`
  ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "up1") (LABEL_TAC "up2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lo1") (LABEL_TAC "lo2")) THEN
  REMOVE_THEN "lo2" (MP_TAC o SPEC `d:(g6d_lc->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d' = curve_divisor_pullback (kr:C ring,fk:g6d_lc ring,fk':g6d_lc ring)
           (laurent_const kr) (jr:g6d_lc->g6d_lc) d` THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dv")) ASSUME_TAC o
    REWRITE_RULE[curve_divisor_lifts]) THEN
  EXISTS_TAC `d':(g6d_lc->bool)frag` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fk:g6d_lc ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL [`fk:g6d_lc ring`; `fk':g6d_lc ring`; `jr:g6d_lc->g6d_lc`;
                   `f:g6d_lc`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "lo1" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `f:g6d_lc`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`e:(g6d_lb->bool)frag`; `dc:(g6d_lc->bool)frag`;
    `ec:(g6d_lc->bool)frag`; `u:g6d_lc`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_divisor_lifts] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "up1" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "dcv" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "dv" (MP_TAC o SPEC
   `{y | y IN ring_carrier (fk':g6d_lc ring) /\
         laurent_coeffmap (kr':C ring,c:C ring) I y IN
         (w:g6d_lc->bool)}`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:g6d_lc` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(z:g6d_lc) IN ring_carrier fk` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(jr:g6d_lc->g6d_lc) z IN ring_carrier fk'` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fk:g6d_lc ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:g6d_lc) IN ring_carrier (laurent_field (kr:C ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC G6D_X1_SUBSET_LAURENT THEN
    MAP_EVERY EXISTS_TAC [`(em:B->C) o (h:real->B)`; `M:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `kr':C ring`; `c:C ring`; `I:C->C`; `I:C->C`;
                 `z:g6d_lc`] LAURENT_COEFFMAP_COMPOSE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 4. Gauss rings and residues under an extension of the base.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The coefficient map of the identity is the identity.                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_I = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k) I z = z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap; I_THM] THEN
  MATCH_MP_TAC LAURENT_OF_COEFF THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Let f embed (k1,w1) into (k2,w2) with w1 the preimage of w2, and let the  *)
(* residue maps of both go into one field kf, compatibly. The coefficient    *)
(* map of f carries the Gauss ring of a subfield fn1 of k1((t)) into the     *)
(* Gauss ring of fn2 (when it maps into fn2), with the same residues.        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GAUSS_RING_COEFFMAP = prove
 (`!(k1:A ring) w1 (k2:B ring) w2 (f:A->B) (kf:C ring) pr1 pr2 fn1 fn2 z.
        valuation_subring k1 w1 /\ valuation_subring k2 w2 /\
        ring_monomorphism (k1,k2) f /\
        (!a. a IN ring_carrier k1 ==> (f a IN w2 <=> a IN w1)) /\
        valuation_residue_map (k1,w1) (kf,pr1) /\
        valuation_residue_map (k2,w2) (kf,pr2) /\
        (!a. a IN w1 ==> pr2 (f a) = pr1 a) /\
        ring_carrier fn1 SUBSET ring_carrier (laurent_field k1) /\
        laurent_coeffmap (k1,k2) f z IN ring_carrier fn2 /\
        z IN laurent_gauss_ring (k1,w1) fn1
        ==> laurent_coeffmap (k1,k2) f z IN laurent_gauss_ring (k2,w2) fn2 /\
            laurent_gauss_residue (k2,w2) (kf,pr2)
              (laurent_coeffmap (k1,k2) f z) =
            laurent_gauss_residue (k1,w1) (kf,pr1) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:g6d_la) IN ring_carrier (laurent_field (k1:A ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k1:A ring`; `w1:A->bool`; `k2:B ring`; `w2:B->bool`; `f:A->B`;
    `z:g6d_la`; `x:(1->num)->A`; `y:(1->num)->A`]
   LAURENT_GAUSS_PRESENTATION_COEFFMAP) THEN
  MP_TAC(ISPECL
   [`k1:A ring`; `w1:A->bool`; `k2:B ring`; `w2:B->bool`; `f:A->B`;
    `kf:C ring`; `pr1:A->C`; `kf:C ring`; `pr2:B->C`; `I:C->C`;
    `z:g6d_la`; `x:(1->num)->A`; `y:(1->num)->A`]
   LAURENT_GAUSS_RESIDUE_COEFFMAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID]; DISCH_THEN SUBST1_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`(f:A->B) o (x:(1->num)->A)`; `(f:A->B) o (y:(1->num)->A)`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LAURENT_COEFFMAP_I THEN CONJ_TAC THENL
     [ASM_SMT_TAC[valuation_residue_map];
      MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A witness (d,f) over K_r of a Kummer residue of the class y gives a       *)
(* witness over K_r' with the same residue, when r divides r'.               *)
(* ------------------------------------------------------------------------- *)

let G6D_RHO_FIELD_UP = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    n r r' y d f.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ r divides r' /\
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
           (padic_unramified_subfield q c hq r) (em o h) M)
        ==> ?d' f'.
              jone_level_data (k,h) (c,em) M n
                (padic_unramified_subfield q c hq r') (y,d',f') /\
              f' IN laurent_gauss_ring
                     (padic_unramified_subfield q c hq r',
                      padic_integral_closure q c hq INTER
                      ring_carrier (padic_unramified_subfield q c hq r'))
                     (x1_function_field_bar
                       (padic_unramified_subfield q c hq r') (em o h) M) /\
              ring_inv (x1_function_field_bar
                         (padic_unramified_subfield q c hq r') (em o h) M)
                       f' IN
              laurent_gauss_ring
               (padic_unramified_subfield q c hq r',
                padic_integral_closure q c hq INTER
                ring_carrier (padic_unramified_subfield q c hq r'))
               (x1_function_field_bar
                 (padic_unramified_subfield q c hq r') (em o h) M) /\
              laurent_gauss_residue
               (padic_unramified_subfield q c hq r',
                padic_integral_closure q c hq INTER
                ring_carrier (padic_unramified_subfield q c hq r'))
               (kf,pr) f' =
              laurent_gauss_residue
               (padic_unramified_subfield q c hq r,
                padic_integral_closure q c hq INTER
                ring_carrier (padic_unramified_subfield q c hq r))
               (kf,pr) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `r':num`]
    G6D_UNRAMIFIED_TOWER) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r':num`]
    G6D_UNRAMIFIED_ALGEBRAIC) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r':num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6D_KR_VALUATION) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r':num`; `kf:D ring`;
                 `pr:C->D`] G6D_KR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC `kr' = padic_unramified_subfield q (c:C ring) hq r'` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr` THEN
  ABBREV_TAC
   `wr' = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr'` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fk' = x1_function_field_bar (kr':C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `jr = laurent_coeffmap (kr:C ring,kr':C ring) I` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (fk:g6d_lc ring) /\
    ring_homomorphism (fk,fk') (jr:g6d_lc->g6d_lc) /\
    ring_carrier fk SUBSET ring_carrier (laurent_field (kr:C ring)) /\
    (f:g6d_lc) IN ring_carrier fk`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
        X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
      MP_TAC(ISPECL [`kr:C ring`; `kr':C ring`; `(em:B->C) o (h:real->B)`;
                     `I:C->C`; `M:num`] G6D_X1_COEFFMAP_HOM) THEN
      ASM_REWRITE_TAC[I_O_ID];
      EXPAND_TAC "fk" THEN REWRITE_TAC[SUBSET; G6D_X1_SUBSET_LAURENT];
      UNDISCH_TAC `(f:g6d_lc) IN laurent_gauss_ring (kr:C ring,wr) fk` THEN
      SIMP_TAC[laurent_gauss_ring; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN laurent_gauss_ring (kr:C ring,wr) fk
        ==> (jr:g6d_lc->g6d_lc) z IN laurent_gauss_ring (kr':C ring,wr') fk' /\
            laurent_gauss_residue (kr',wr') (kf:D ring,pr:C->D) (jr z) =
            laurent_gauss_residue (kr,wr) (kf,pr) z`
  (LABEL_TAC "gs") THENL
   [X_GEN_TAC `z:g6d_lc` THEN DISCH_TAC THEN EXPAND_TAC "jr" THEN
    MATCH_MP_TAC LAURENT_GAUSS_RING_COEFFMAP THEN
    EXISTS_TAC `fk:g6d_lc ring` THEN ASM_REWRITE_TAC[I_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      X_GEN_TAC `a:C` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `ring_carrier (kr:C ring) SUBSET ring_carrier (kr':C ring)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `a:C`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["wr"; "wr'"] THEN ASM_REWRITE_TAC[IN_INTER];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fk:g6d_lc ring` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(z:g6d_lc) IN laurent_gauss_ring (kr:C ring,wr) fk` THEN
      SIMP_TAC[laurent_gauss_ring; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `n:num`;
    `kr:C ring`; `kr':C ring`; `y:(g6d_lb->bool)frag->bool`;
    `d:(g6d_lc->bool)frag`; `f:g6d_lc`] G6D_LEVEL_DATA_FIELD_UP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `d':(g6d_lc->bool)frag`) THEN
  MAP_EVERY EXISTS_TAC
   [`d':(g6d_lc->bool)frag`; `(jr:g6d_lc->g6d_lc) f`] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "gs" (fun th ->
    MP_TAC(SPEC `ring_inv fk (f:g6d_lc)` th) THEN
    MP_TAC(SPEC `f:g6d_lc` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`fk:g6d_lc ring`; `fk':g6d_lc ring`; `jr:g6d_lc->g6d_lc`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `f:g6d_lc`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 5. Constants and units of the Gauss ring.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A constant of the Gauss ring of a subfield of k((t)) over (k,w) lies in   *)
(* w.                                                                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GAUSS_RING_CONST = prove
 (`!(k:A ring) w (kf:C ring) pr s a.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        field_extension (k,subfield_generated (laurent_field k) s)
                        (laurent_const k) /\
        a IN ring_carrier k /\
        laurent_const k a IN
        laurent_gauss_ring (k,w) (subfield_generated (laurent_field k) s)
        ==> a IN w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] VALUATION_NONUNITS_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `s:g6d_la->bool`] LAURENT_GAUSS_RING_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fn = subfield_generated (laurent_field (k:A ring)) s` THEN
  DISCH_THEN(LABEL_TAC "nu") THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_CASES_TAC `(a:A) IN w` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `b = ring_inv k (a:A)` THEN
  SUBGOAL_THEN `(b:A) IN w /\ b IN ring_carrier k /\ ~(b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      UNDISCH_TAC `(w:A->bool) subring_of k` THEN
      REWRITE_TAC[subring_of] THEN SET_TAC[];
      EXPAND_TAC "b" THEN ASM_SIMP_TAC[FIELD_INV_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (b:A) IN valuation_nonunits fn
      (laurent_gauss_ring (k,w) (fn:g6d_la ring))`
  MP_TAC THENL
   [USE_THEN "nu" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `b:A`]
      LAURENT_GAUSS_RESIDUE_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(pr:A->C) b = ring_0 kf` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MAP_EVERY EXISTS_TAC
         [`poly_const k (b:A):(1->num)->A`; `poly_1 k:(1->num)->A`] THEN
        MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_CONST THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_SIMP_TAC[LAURENT_CONST]];
    ALL_TAC] THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`;
                 `b:A`] RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv k (b:A) = a` SUBST1_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC RING_INV_INV THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over a base (k,w) with uniformizer u, every nonzero element of the        *)
(* q-expansion function field is a constant times a unit of the Gauss ring   *)
(* (G6_GV: the nonunits of the Gauss ring are its multiples of u;            *)
(* LAURENT_GAUSS_SUBRING_FACTOR: an element of the Gauss ring is a power of  *)
(* u times an element with nonzero residue).                                 *)
(* ------------------------------------------------------------------------- *)

let G6D_GAUSS_UNIT_FACTOR = prove
 (`!(k:A ring) w u (kf:C ring) pr (G:mat2->bool) t.
        gauss_base (k,w) u /\ valuation_residue_map (k,w) (kf,pr) /\
        G SUBSET group_carrier modular_group /\
        t IN ring_carrier (qexp_function_field_c k G) /\
        ~(t = ring_0 (qexp_function_field_c k G))
        ==> ?b t0. b IN ring_carrier k /\ ~(b = ring_0 k) /\
                   t0 IN laurent_gauss_ring (k,w)
                           (qexp_function_field_c k G) /\
                   ring_inv (qexp_function_field_c k G) t0 IN
                   laurent_gauss_ring (k,w) (qexp_function_field_c k G) /\
                   t = ring_mul (qexp_function_field_c k G)
                                (laurent_const k b) t0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ valuation_subring k w /\
    DVR(subring_generated k w) /\ (u:A) IN ring_carrier k /\
    ~(u = ring_0 k) /\ u IN valuation_nonunits k w /\
    (!d. d IN valuation_nonunits k w
         ==> ?e. e IN w /\ d = ring_mul k u e)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GAUSS_BASE_UNIFORMIZER_NONZERO) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [gauss_base]) THEN
    STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] VALUATION_NONUNITS_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [subring_of] o CONJUNCT1) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_1 (k:A ring)` THEN ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `u:A`; `kf:C ring`; `pr:A->C`;
                 `G:mat2->bool`] G6_GV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring)) =
    ring_mul (qexp_function_field_c k G) /\
    ring_0 (laurent_field k) = ring_0 (qexp_function_field_c k G)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `fn = qexp_function_field_c (k:A ring) G` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) (fn:g6d_la ring)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "ru") THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "rz")) THEN
  SUBGOAL_THEN
   `(w0:g6d_la->bool) subring_of fn /\ w0 SUBSET ring_carrier fn`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[subring_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `u:A`;
                 `w0:g6d_la->bool`] LAURENT_GAUSS_SUBRING_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["w0"; "fn"] THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC LAURENT_GAUSS_RING_SUBRING_LAURENT THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "w0" THEN SIMP_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM];
      X_GEN_TAC `b:g6d_la` THEN STRIP_TAC THEN
      REMOVE_THEN "rz" (MP_TAC o SPEC `b:g6d_la`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    DISCH_THEN(LABEL_TAC "fac")] THEN
  SUBGOAL_THEN
   `!z. z IN w0 /\ ~(z = ring_0 (fn:g6d_la ring))
        ==> ?b z0. b IN ring_carrier (k:A ring) /\ ~(b = ring_0 k) /\
                   z0 IN w0 /\ ~(z0 = ring_0 fn) /\ ring_inv fn z0 IN w0 /\
                   z = ring_mul fn (laurent_const k b) z0`
  (LABEL_TAC "fac2") THENL
   [X_GEN_TAC `z:g6d_la` THEN DISCH_TAC THEN
    REMOVE_THEN "fac" (MP_TAC o SPEC `z:g6d_la`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num`
      (X_CHOOSE_THEN `z0:g6d_la` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_pow k (u:A) m`; `z0:g6d_la`] THEN
    REMOVE_THEN "ru" (MP_TAC o SPEC `z0:g6d_la`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      SUBGOAL_THEN
       `laurent_const k (ring_pow k (u:A) m) =
        ring_pow (laurent_field k) (laurent_const k u) m`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
          RING_HOMOMORPHISM_POW) THEN
        ASM_SIMP_TAC[LAURENT_CONST];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(t:g6d_la) IN w0` THENL
   [REMOVE_THEN "fac2" (MP_TAC o SPEC `t:g6d_la`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fn (t:g6d_la) IN w0 /\ ~(ring_inv fn t = ring_0 fn)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:g6d_la` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fac2" (MP_TAC o SPEC `ring_inv fn (t:g6d_la)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
    (X_CHOOSE_THEN `z0:g6d_la` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`ring_inv k (b:A)`; `ring_inv fn (z0:g6d_la)`] THEN
  SUBGOAL_THEN
   `(z0:g6d_la) IN ring_carrier fn /\
    laurent_const k (b:A) IN ring_carrier (fn:g6d_la ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ring_inv fn (ring_inv fn (z0:g6d_la)) = z0`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:g6d_la) = ring_inv fn (ring_inv fn t)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_INV_INV THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Section 6. Comparison of two units of the Gauss ring.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let (k,w) be a base with uniformizer u and residue map pr, in             *)
(* characteristic 0, and f1, f2 units of the Gauss ring of the function      *)
(* field of X_1(M) over k. If div f1 = div f2 + m div t for a function t,    *)
(* then t is a constant times a unit t0 of the Gauss ring, and the residue   *)
(* of f1 is a nonzero constant times the m-th power of the residue of t0     *)
(* times the residue of f2. (The quotient f1 / (f2 t^m) has no zeros and     *)
(* poles, so it is a constant: X1_FUNCTION_FIELD_BAR_CONSTANTS; t is         *)
(* normalized by G6D_GAUSS_UNIT_FACTOR; the constant that is left is a unit  *)
(* of w by LAURENT_GAUSS_RING_CONST.)                                        *)
(* ------------------------------------------------------------------------- *)

let G6D_GAUSS_COMPARE = prove
 (`!(k:A ring) (gq:real->A) w u (kf:C ring) pr M m f1 f2 t.
        ring_homomorphism (rational_field,k) gq /\ ~(M = 0) /\
        gauss_base (k,w) u /\ valuation_residue_map (k,w) (kf,pr) /\
        f1 IN laurent_gauss_ring (k,w) (x1_function_field_bar k gq M) /\
        ~(f1 = ring_0 (x1_function_field_bar k gq M)) /\
        ring_inv (x1_function_field_bar k gq M) f1 IN
        laurent_gauss_ring (k,w) (x1_function_field_bar k gq M) /\
        f2 IN laurent_gauss_ring (k,w) (x1_function_field_bar k gq M) /\
        ~(f2 = ring_0 (x1_function_field_bar k gq M)) /\
        ring_inv (x1_function_field_bar k gq M) f2 IN
        laurent_gauss_ring (k,w) (x1_function_field_bar k gq M) /\
        t IN ring_carrier (x1_function_field_bar k gq M) /\
        ~(t = ring_0 (x1_function_field_bar k gq M)) /\
        (!v. curve_place (k,x1_function_field_bar k gq M) (laurent_const k) v
             ==> curve_ord (x1_function_field_bar k gq M) v f1 =
                 curve_ord (x1_function_field_bar k gq M) v f2 +
                 &m * curve_ord (x1_function_field_bar k gq M) v t)
        ==> ?b t0 a.
              b IN ring_carrier k /\ ~(b = ring_0 k) /\
              t0 IN laurent_gauss_ring (k,w) (x1_function_field_bar k gq M) /\
              ring_inv (x1_function_field_bar k gq M) t0 IN
              laurent_gauss_ring (k,w) (x1_function_field_bar k gq M) /\
              t = ring_mul (x1_function_field_bar k gq M)
                           (laurent_const k b) t0 /\
              a IN ring_carrier kf /\ ~(a = ring_0 kf) /\
              laurent_gauss_residue (k,w) (kf,pr) f1 =
              ring_mul (laurent_field kf) (laurent_const kf a)
               (ring_mul (laurent_field kf)
                 (ring_pow (laurent_field kf)
                   (laurent_gauss_residue (k,w) (kf,pr) t0) m)
                 (laurent_gauss_residue (k,w) (kf,pr) f2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ valuation_subring k w`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [gauss_base]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gq:real->A`; `M:num`]
    X1_FUNCTION_FIELD_BAR_CONSTANTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `gq:real->A`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `gq:real->A`; `M:num`]
    X1_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC `fn =
      qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)` THEN
  ABBREV_TAC `gg = laurent_gauss_ring (k:A ring,w) (fn:g6d_la ring)` THEN
  ABBREV_TAC `res = laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(gg:g6d_la->bool) subring_of fn` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gg"; "fn"] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC LAURENT_GAUSS_RING_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN gg /\ y IN gg
           ==> (res:g6d_la->g6d_lc) (ring_mul fn x y) =
               ring_mul (laurent_field (kf:C ring)) (res x) (res y)) /\
    (!x n. x IN gg
           ==> res (ring_pow fn x n) =
               ring_pow (laurent_field kf) (res x) n) /\
    (!x. x IN gg ==> res x IN ring_carrier (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       int_form_ratios_c k (congruence_subgroup_1 M)`]
     LAURENT_GAUSS_RESIDUE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th) THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_POW_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN
   `(!x:g6d_la. x IN gg ==> x IN ring_carrier fn) /\
    (!a. a IN ring_carrier (k:A ring)
         ==> laurent_const k a IN ring_carrier (fn:g6d_la ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(gg:g6d_la->bool) SUBSET ring_carrier fn` THEN
      REWRITE_TAC[SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((res:g6d_la->g6d_lc) f1 = ring_0 (laurent_field (kf:C ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       int_form_ratios_c k (congruence_subgroup_1 M)`]
       LAURENT_GAUSS_RING_NONUNITS) THEN
    ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
    DISCH_THEN(MP_TAC o SPEC `f1:g6d_la` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f1:g6d_la) IN ring_carrier fn /\ (f2:g6d_la) IN ring_carrier fn`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `tm = ring_pow fn (t:g6d_la) m` THEN
  SUBGOAL_THEN `(tm:g6d_la) IN ring_carrier fn /\ ~(tm = ring_0 fn)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tm" THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `x0 = ring_mul fn (f2:g6d_la) tm` THEN
  SUBGOAL_THEN `(x0:g6d_la) IN ring_carrier fn /\ ~(x0 = ring_0 fn)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a0. a0 IN ring_carrier (k:A ring) /\ ~(a0 = ring_0 k) /\
         (f1:g6d_la) = ring_mul fn (laurent_const k a0) x0`
  (X_CHOOSE_THEN `a0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0")))) THENL
   [SUBGOAL_THEN
     `ring_mul fn (f1:g6d_la) (ring_inv fn x0) IN
      curve_lspace (k,fn) (laurent_const (k:A ring)) frag_0 /\
      ~(ring_mul fn f1 (ring_inv fn x0) = ring_0 fn)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISJ2_TAC THEN
        X_GEN_TAC `v:g6d_la->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`;
          `v:g6d_la->bool`; `f1:g6d_la`; `ring_inv fn (x0:g6d_la)`]
         CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL
         [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`;
          `v:g6d_la->bool`; `x0:g6d_la`] CURVE_ORD_INV) THEN
        MP_TAC(ISPECL
         [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`;
          `v:g6d_la->bool`; `f2:g6d_la`; `tm:g6d_la`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL
         [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`;
          `v:g6d_la->bool`; `t:g6d_la`; `m:num`] CURVE_ORD_POW) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `v:g6d_la->bool` o
          check (is_forall o concl)) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_INV; FIELD_INV_EQ_0]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `fn:g6d_la ring`; `laurent_const (k:A ring)`;
                   `a0:A`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && free_in `a0:A` (concl th))) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `u:A`; `kf:C ring`; `pr:A->C`;
                 `congruence_subgroup_1 M`; `t:g6d_la`] G6D_GAUSS_UNIT_FACTOR)
                 THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
    (X_CHOOSE_THEN `t0:g6d_la` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(t0:g6d_la) IN ring_carrier fn /\ ~(t0 = ring_0 fn)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(t:g6d_la = ring_0 fn)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(tm:g6d_la) =
    ring_mul fn (laurent_const k (ring_pow k (b:A) m)) (ring_pow fn t0 m)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tm" THEN
    UNDISCH_THEN `(t:g6d_la) = ring_mul fn (laurent_const k (b:A)) t0`
      SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `a2 = ring_mul k (a0:A) (ring_pow k b m)` THEN
  ABBREV_TAC `yy = ring_mul fn (ring_pow fn (t0:g6d_la) m) f2` THEN
  SUBGOAL_THEN `(a2:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "a2" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(yy:g6d_la) IN gg /\ ring_inv fn yy IN gg /\ ~(yy = ring_0 fn)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "yy" THEN
    ASM_SIMP_TAC[RING_INV_MUL; RING_INV_POW; RING_POW; IN_SUBRING_MUL;
                 IN_SUBRING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fn (laurent_const k (a0:A)) (x0:g6d_la) =
    ring_mul fn (laurent_const k (a2:A)) yy`
  (fun th -> ASSUME_TAC th THEN
             REMOVE_THEN "e0" (fun e0 -> LABEL_TAC "e2" (TRANS e0 th)))
  THENL
   [SUBGOAL_THEN
     `laurent_const k (a2:A) =
      ring_mul fn (laurent_const k a0)
                  (laurent_const k (ring_pow k (b:A) m))`
    SUBST1_TAC THENL
     [EXPAND_TAC "a2" THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["x0"; "yy"] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `tm:g6d_la`)) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r a (ring_mul r f (ring_mul r c p)) =
      ring_mul r (ring_mul r a c) (ring_mul r p (f:A))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_const k (a2:A) IN gg` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `laurent_const k (a2:A) = ring_mul fn (f1:g6d_la) (ring_inv fn yy)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                   RING_MUL_RID];
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     int_form_ratios_c k (congruence_subgroup_1 M)`; `a2:A`]
   LAURENT_GAUSS_RING_CONST) THEN
  ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `a2:A`]
    LAURENT_GAUSS_RESIDUE_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(SPEC `a2:A`
     (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(res:g6d_la->g6d_lc) (ring_mul fn (laurent_const k (a2:A)) yy) =
    ring_mul (laurent_field (kf:C ring)) (laurent_const kf ((pr:A->C) a2))
     (ring_mul (laurent_field kf)
       (ring_pow (laurent_field kf) (res (t0:g6d_la)) m)
       (res (f2:g6d_la)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    UNDISCH_THEN `ring_mul fn (ring_pow fn (t0:g6d_la) m) f2 = yy`
      (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:A`; `t0:g6d_la`; `(pr:A->C) a2`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~((res:g6d_la->g6d_lc) f1 = ring_0 (laurent_field (kf:C ring)))` THEN
  REMOVE_THEN "e2" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `laurent_const kf (ring_0 (kf:C ring)) = ring_0 (laurent_field kf)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_SIMP_TAC[LAURENT_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_MUL THEN
  ASM_SIMP_TAC[RING_POW]);;

the_interface := mg_g6_dict_data_saved_interface;;
type_invention_error := mg_g6_dict_data_saved_tie;;
