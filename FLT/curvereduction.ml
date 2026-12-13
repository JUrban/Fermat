(* ========================================================================= *)
(* Reduction of a curve at a regular prolongation. Setting as in             *)
(* FLT/curveprolongord.ml: a field extension h: k -> l with k algebraically  *)
(* closed, a valuation subring v of k with residue map s: v -> fb, a regular *)
(* prolongation (w,r) of v to l, and the residue field kb =                  *)
(* subfield_generated fb (IMAGE s v). For x IN w with r x transcendental     *)
(* over kb and l finite over k(x) of the same degree as fb over kb(r x): r   *)
(* maps onto the integral closures                                           *)
(* (REGULAR_PROLONGATION_RESIDUE_INTEGRAL_SURJECTIVE); a place map pm from   *)
(* the places of l to those of the residue curve (kb,fb) pushes the divisor  *)
(* of f forward to the orders of r f (REGULAR_PROLONGATION_PLACE_MAP_ORD);   *)
(* and the same when such an x exists                                        *)
(* (REGULAR_PROLONGATION_GOOD_REDUCTION_PLACE_MAP_ORD). One-use helpers are  *)
(* local.                                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

needs "FLT/curveprolongord.ml";;

let CURVE_LSPACE_DIMENSION_MULTIPLE_LE_SAME_GENUS =
let iag1_a8_g1 = prove
 (`!k l (h:A->B) gn d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = gn - &1 /\
        (!e. e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h e))
             ==> curve_divisor_degree (k,l) h e -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h e))) <= gn - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        &0 < curve_divisor_degree (k,l) h d
        ==> ?m1. !m. m1 <= m
                     ==> curve_divisor_degree (k,l) h (frag_cmul (&m) d) -
                         &(module_dimension k
                            (submodule_generated k (algebra_module (k,l) h)
                              (curve_lspace (k,l) h (frag_cmul (&m) d)))) =
                         gn - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN `?n:num. curve_divisor_degree (k,l) (h:A->B) d0 + gn <= &n`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d0 + gn))` THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_cmul (&m) d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub (frag_cmul (&m) d) d0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub (frag_cmul (&m) d) (d0:(B->bool)frag)`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `frag_sub (frag_cmul (&m) d) (d0:(B->bool)frag)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[CURVE_LSPACE_FINITE]; ALL_TAC] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_CMUL] THEN
    SUBGOAL_THEN
     `&m:int <= &m * curve_divisor_degree (k,l) (h:A->B) d`
    MP_TAC THENL
     [MP_TAC(ISPECL [`&m:int`; `&1:int`;
                     `curve_divisor_degree (k,l) (h:A->B) d`] INT_LE_LMUL) THEN
      REWRITE_TAC[INT_MUL_RID; INT_POS] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `&0:int < curve_divisor_degree (k,l) (h:A->B) d` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B) d0 + gn <= &n` THEN
    UNDISCH_TAC `n:num <= m` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2
    (MP_TAC o REWRITE_RULE[curve_lspace; IN_ELIM_THM]) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_sub d0 p IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k,l) (h:A->B) (frag_sub d0 p) -
    &(module_dimension k
       (submodule_generated k (algebra_module (k,l) h)
         (curve_lspace (k,l) h (frag_sub d0 p)))) = (gn:int) - &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_RZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `frag_sub d0 (p:(B->bool)frag)`; `p:(B->bool)frag`; `z:B`]
      CURVE_LSPACE_DIMENSION_PRINCIPAL) THEN
    ASM_REWRITE_TAC[FRAG_MODULE
     `frag_add (frag_sub d0 p) p:(B->bool)frag = d0`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (frag_sub d0 p) w <=
            dest_frag (frag_cmul (&m) d) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o
      check (free_in `p:(B->bool)frag` o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o
      check (free_in `z:B` o concl)) THEN
    ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `gn:int`;
                 `frag_sub d0 (p:(B->bool)frag)`;
                 `frag_cmul (&m) (d:(B->bool)frag)`]
    CURVE_GENUS_REACHED_GE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CURVE_LSPACE_FINITE]) in
prove
 (`!k l (h:A->B) k' l' (h':C->D) (g:int) d0 d0' b bb.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        field_extension (k',l') h' /\ curve_over (k',l') h' /\
        finitely_generated_module k'
         (submodule_generated k' (algebra_module (k',l') h')
           (curve_lspace (k',l') h' frag_0)) /\
        d0' IN group_carrier
          (free_abelian_group {w | curve_place (k',l') h' w}) /\
        finitely_generated_module k'
         (submodule_generated k' (algebra_module (k',l') h')
           (curve_lspace (k',l') h' d0')) /\
        curve_divisor_degree (k',l') h' d0' -
        &(module_dimension k'
           (submodule_generated k' (algebra_module (k',l') h')
             (curve_lspace (k',l') h' d0'))) = g - &1 /\
        (!d. d IN group_carrier
          (free_abelian_group {w | curve_place (k',l') h' w})
            /\
             finitely_generated_module k'
              (submodule_generated k' (algebra_module (k',l') h')
                (curve_lspace (k',l') h' d))
             ==> curve_divisor_degree (k',l') h' d -
                 &(module_dimension k'
                    (submodule_generated k' (algebra_module (k',l') h')
                      (curve_lspace (k',l') h' d))) <= g - &1) /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        bb IN group_carrier
          (free_abelian_group {w | curve_place (k',l') h' w}) /\
        &0 < curve_divisor_degree (k',l') h' bb /\
        curve_divisor_degree (k,l) h b = curve_divisor_degree (k',l') h' bb
        ==> ?m1. !m. m1 <= m
                ==> finitely_generated_module k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h (frag_cmul (&m) b))) /\
                    finitely_generated_module k'
                     (submodule_generated k' (algebra_module (k',l') h')
                       (curve_lspace (k',l') h' (frag_cmul (&m) bb))) /\
                    module_dimension k'
                     (submodule_generated k' (algebra_module (k',l') h')
                       (curve_lspace (k',l') h' (frag_cmul (&m) bb))) <=
                    module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h (frag_cmul (&m) b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `g:int`;
                 `d0':(D->bool)frag`; `bb:(D->bool)frag`] iag1_a8_g1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m1:num`) THEN EXISTS_TAC `m1:num` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `frag_cmul (&m) b IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_cmul (&m) bb IN
    group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_cmul (&m) b))) /\
    finitely_generated_module k'
     (submodule_generated k' (algebra_module (k',l') (h':C->D))
       (curve_lspace (k',l') h' (frag_cmul (&m) bb)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_LSPACE_FINITE]; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `frag_cmul (&m) b:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; GSYM INT_OF_NUM_LE] THEN
  INT_ARITH_TAC);;

let CURVE_LSPACE_MULTIPLE_INTEGRAL_ADJOIN =
let iag1_a8_g7_arith0 = prove
 (`!(oz:int) (d:int) (m:num). &0 <= oz /\ &0 <= d ==> &0 <= oz + &m * d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_ADD THEN
  ASM_SIMP_TAC[INT_LE_MUL; INT_POS]) in
let iag1_a8_g7_arith = prove
 (`!(oz:int) (d:int) (a:int) (m:num).
        &1 <= d /\ --oz <= a /\ a <= &m ==> &0 <= oz + &m * d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&m:int`; `&1:int`; `d:int`] INT_LE_LMUL) THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  UNDISCH_TAC `--oz <= a:int` THEN UNDISCH_TAC `a <= &m:int` THEN
  INT_ARITH_TAC) in
prove
 (`!k l (h:A->B) x b z.
        field_extension (k,l) h /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x))) /\
        integral_element
         (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I z
        ==> ?m0. !m. m0 <= m
                     ==> z IN curve_lspace (k,l) h (frag_cmul (&m) b)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe xin xnz bdef int" THEN
  USE_THEN "int" (ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ASM_CASES_TAC `z = ring_0 (l:B ring)` THENL
   [EXISTS_TAC `0:num` THEN ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:B->bool. --(curve_ord l w (z:B))`;
                 `frag_support (b:(B->bool)frag)`]
    UPPER_BOUND_FINITE_SET_INT) THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; BETA_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
  EXISTS_TAC `num_of_int(abs a)` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `a <= &m:int` ASSUME_TAC THENL
   [UNDISCH_TAC `num_of_int(abs a) <= m` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL; BETA_THM] THEN
  REMOVE_THEN "bdef" (MP_TAC o SPEC `w:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:B) IN w` THENL
   [MATCH_MP_TAC iag1_a8_g7_arith0 THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                     `z:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    SUBGOAL_THEN `&1 <= dest_frag (b:(B->bool)frag) w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC iag1_a8_g7_arith THEN EXISTS_TAC `a:int` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    UNDISCH_TAC `&1 <= dest_frag (b:(B->bool)frag) w` THEN INT_ARITH_TAC]);;

let REGULAR_PROLONGATION_RESIDUE_INV = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        x IN w /\ ~(r x = ring_0 fb)
        ==> ring_inv l x IN w /\ r(ring_inv l x) = ring_inv fb (r x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  SUBGOAL_THEN `~(x = ring_0 (l:B ring)) /\ ring_inv l x IN w`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `field (l:B ring) /\ (w:B->bool) subring_of l`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN w ==> (r:B->C) y IN ring_carrier fb`
   ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (r:B->C) w = ring_carrier fb` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C)(ring_1 l) = ring_1 fb` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (l:B ring) w`; `fb:C ring`; `r:B->C`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (l:B ring) x (ring_inv l x) = ring_1 l`
   ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
    `ring_inv (l:B ring) x`] REGULAR_PROLONGATION_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[]);;

let TRANSCENDENTAL_OVER_RING_INV = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x
        ==> transcendental_over (k,l) h (ring_inv l x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
    `ring_0 (k:A ring)`] TRANSCENDENTAL_OVER_INV_SUB_IMAGE) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_MESON_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO]);;

let REGULAR_PROLONGATION_RESIDUE_INTEGRAL_SURJECTIVE =
let iag1_a8_g2 = prove
 (`!k l (h:A->B) x b m f.
        field_extension (k,l) h /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x))) /\
        f IN curve_lspace (k,l) h (frag_cmul (&m) b)
        ==> integral_element
             (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`;
    `ring_carrier(subring_generated l
       (x INSERT IMAGE (h:A->B) (ring_carrier k)))`]
    INTEGRAL_CLOSURE_EQ_INTERS_VALUATION_SUBRINGS) THEN
  ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN
  X_GEN_TAC `t:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN t /\ (!c. c IN ring_carrier k ==> (h:A->B) c IN t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; X_GEN_TAC `c:A` THEN DISCH_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  ASM_CASES_TAC `t = ring_carrier (l:B ring)` THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[curve_place] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B->bool`; `x:B`]
      VALUATION_SUBRING_FUNCTION_FIELD_DVR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)` THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  ASM_CASES_TAC `f = ring_0 (l:B ring)` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_0 THEN
    ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B->bool`; `f:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:B->bool` o check (free_in `f:B` o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:B->bool` o
    check (free_in `b:(B->bool)frag` o concl)) THEN
  ASM_REWRITE_TAC[DEST_FRAG_CMUL; BETA_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `max (&0) (--(curve_ord l (t:B->bool) x)) = &0:int`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0:int <= curve_ord l (t:B->bool) x` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID]) in
let iag1_a8_g3a = prove
 (`!k l (h:A->B) x b m f vr.
        field_extension (k,l) h /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x))) /\
        f IN curve_lspace (k,l) h (frag_cmul (&m) b) /\
        valuation_subring l vr /\ (!c. c IN ring_carrier k ==> h c IN vr)
        ==> (x IN vr ==> f IN vr) /\
            (~(x IN vr)
             ==> ring_mul l f (ring_inv l (ring_pow l x m)) IN vr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `vr = ring_carrier (l:B ring)` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) vr` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[curve_place] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `vr:B->bool`; `x:B`]
      VALUATION_SUBRING_FUNCTION_FIELD_DVR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 l IN (vr:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_0 THEN ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (ring_pow l x m) IN ring_carrier l /\
                ~(ring_inv l (ring_pow l x m) = ring_0 (l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_INV_EQ_0; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)` THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  ASM_CASES_TAC `f = ring_0 (l:B ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vr:B->bool`) THEN
  ASM_REWRITE_TAC[DEST_FRAG_CMUL; BETA_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vr:B->bool` o
    check (free_in `b:(B->bool)frag` o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`; `f:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`;
    `ring_mul l f (ring_inv l (ring_pow l x m)):B`] CURVE_PLACE_MEM_ORD) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `curve_ord l vr (ring_mul l f (ring_inv l (ring_pow l x m))) =
    curve_ord l vr f - &m * curve_ord l (vr:B->bool) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`; `f:B`;
      `ring_inv l (ring_pow l x m):B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`;
      `ring_pow l x m:B`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `vr:B->bool`; `x:B`;
      `m:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(n:int) (c:int) (a:int).
      &0 <= c + n * max (&0) (--a)
      ==> (&0 <= a ==> &0 <= c) /\ (~(&0 <= a) ==> &0 <= c - n * a)`
  (fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THENL
   [REPEAT GEN_TAC THEN ASM_CASES_TAC `&0:int <= a` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `max (&0) (--a) = &0:int` SUBST1_TAC THENL
       [UNDISCH_TAC `&0:int <= a` THEN INT_ARITH_TAC; INT_ARITH_TAC];
      SUBGOAL_THEN `max (&0) (--a) = --a:int` SUBST1_TAC THENL
       [UNDISCH_TAC `~(&0:int <= a)` THEN INT_ARITH_TAC;
        REWRITE_TAC[INT_MUL_RNEG] THEN INT_ARITH_TAC]];
    MESON_TAC[]]) in
let iag1_a8_g3 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x b bb m f.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\ ~(x = ring_0 l) /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (!wpl. curve_place (k,l) h wpl
              ==> dest_frag b wpl = max (&0) (--(curve_ord l wpl x))) /\
        (!wb. curve_place (subfield_generated fb (IMAGE s v),fb) I wb
              ==> dest_frag bb wb = max (&0) (--(curve_ord fb wb (r x)))) /\
        f IN w /\ f IN curve_lspace (k,l) h (frag_cmul (&m) b)
        ==> r f IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                                (frag_cmul (&m) bb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (f:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [regular_prolongation]) THEN
    REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!vr. valuation_subring l vr /\
         (!a. a IN ring_carrier k ==> (h:A->B) a IN vr)
         ==> (x IN vr ==> f IN vr) /\
             (~(x IN vr)
              ==> ring_mul l f (ring_inv l (ring_pow l x m)) IN vr)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
      `b:(B->bool)frag`; `m:num`; `f:B`; `vr:B->bool`] iag1_a8_g3a) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!vr. valuation_subring l vr /\
         (!e. e IN
              ring_carrier(subfield_generated l
                            (x INSERT IMAGE (h:A->B) (ring_carrier k)))
              ==> (e IN vr <=> e IN w))
         ==> (f:B) IN vr`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `vr:B->bool`]
      REGULAR_PROLONGATION_EQ_OF_AGREE_ADJOIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`; `m:num`]
    REGULAR_PROLONGATION_EXISTS_MONIC_DEG_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->(1->num)->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `IMAGE (r:B->C) w = ring_carrier fb` (SUBST1_TAC o SYM) THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  DISJ2_TAC THEN X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL; BETA_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `wb:C->bool` o
    check (free_in `bb:(C->bool)frag` o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!(n:int) (c:int) (a:int).
      n * min (&0) a <= c ==> &0 <= c + n * max (&0) (--a)`
  MATCH_MP_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `max (&0) (--a) = --(min (&0) a):int` SUBST1_TAC THENL
     [INT_ARITH_TAC; REWRITE_TAC[INT_MUL_RNEG] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`; `m:num`;
    `p:(1->num)->(1->num)->A`; `wb:C->bool`]
    REGULAR_PROLONGATION_ORD_RESIDUE_MONIC_LE) THEN
  ASM_REWRITE_TAC[]) in
let iag1_a8_g6 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x b bb m.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\ ~(x = ring_0 l) /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (!wpl. curve_place (k,l) h wpl
              ==> dest_frag b wpl = max (&0) (--(curve_ord l wpl x))) /\
        (!wb. curve_place (subfield_generated fb (IMAGE s v),fb) I wb
              ==> dest_frag bb wb = max (&0) (--(curve_ord fb wb (r x)))) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h (frag_cmul (&m) b))) /\
        finitely_generated_module (subfield_generated fb (IMAGE s v))
         (submodule_generated (subfield_generated fb (IMAGE s v))
           (algebra_module (subfield_generated fb (IMAGE s v),fb) I)
           (curve_lspace (subfield_generated fb (IMAGE s v),fb) I
             (frag_cmul (&m) bb))) /\
        module_dimension (subfield_generated fb (IMAGE s v))
         (submodule_generated (subfield_generated fb (IMAGE s v))
           (algebra_module (subfield_generated fb (IMAGE s v),fb) I)
           (curve_lspace (subfield_generated fb (IMAGE s v),fb) I
             (frag_cmul (&m) bb))) <=
        module_dimension k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h (frag_cmul (&m) b)))
        ==> !z. z IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                       (frag_cmul (&m) bb)
                ==> ?y. y IN w /\
                        y IN curve_lspace (k,l) h (frag_cmul (&m) b) /\
                        r y = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME
   `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb) I`) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `{(r:B->C) f |f| f IN w /\
                   f IN curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)} =
    curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     (frag_cmul (&m) bb)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`;
      `algebra_module (subfield_generated fb (IMAGE (s:A->C) v),fb) I`;
      `{(r:B->C) f |f| f IN w /\
                      f IN curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)}`;
      `curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        (frag_cmul (&m) bb)`] SUBMODULE_EQ_BY_DIMENSION_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
        `curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)`]
        REGULAR_PROLONGATION_RESIDUE_SUBMODULE) THEN
      ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE];
      ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:C` THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
        `b:(B->bool)frag`; `bb:(C->bool)frag`; `m:num`; `f:B`]
        iag1_a8_g3) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
        `curve_lspace (k,l) (h:A->B) (frag_cmul (&m) b)`]
        REGULAR_PROLONGATION_RESIDUE_SPAN_DIMENSION) THEN
      ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[]]) in
let iag1_a8_g5 = prove
 (`!k l (h:A->B) x (g:int) d0.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (?w. curve_place (k,l) h w) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1)
        ==> &(curve_speciality_index (k,l) h frag_0) = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_LSPACE_ZERO_DIMENSION_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `frag_0:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_REACHED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN ASM_MESON_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN INT_ARITH_TAC) in
let iag1_a8_ch = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        curve_speciality_index (subfield_generated fb (IMAGE s v),fb) I frag_0 =
        curve_speciality_index (k,l) h frag_0
        ==> (!z. integral_element
                  (subring_generated fb (r x INSERT IMAGE s v),fb) I z
                 ==> ?y. y IN w /\
                         integral_element
                          (subring_generated l
                            (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                         r y = z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier (l:B ring) /\ ~(x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
    REWRITE_TAC[transcendental_over] THEN ASM_SMT_TAC[ALGEBRAIC_OVER_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb /\ ~(r x = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (subfield_generated fb (IMAGE (s:A->C) v),
                                     fb) I ((r:B->C) x)` THEN
    REWRITE_TAC[transcendental_over] THEN
    ASM_SMT_TAC[ALGEBRAIC_OVER_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `fb:C ring`;
                 `x INSERT IMAGE (h:A->B) (ring_carrier k)`;
                 `(r:B->C) x INSERT IMAGE (s:A->C) v`]
    FINITE_EXTENSION_OF_EQ_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`] CURVE_GENUS_EXISTS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `(r:B->C) x` THEN
    ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g':int` (X_CHOOSE_THEN `d0':(C->bool)frag`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `g:int`;
                 `d0:(B->bool)frag`] iag1_a8_g5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `(r:B->C) x`; `g':int`; `d0':(C->bool)frag`]
    iag1_a8_g5) THEN
  ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `g':int = g` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_POLE_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `(r:B->C) x`] CURVE_POLE_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:(C->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:(B->bool)frag`]
    CURVE_POLE_DIVISOR_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `(r:B->C) x`; `bb:(C->bool)frag`]
    CURVE_POLE_DIVISOR_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(extension_degree
       (subfield_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v),fb) I =
      0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `g:int`; `d0:(B->bool)frag`; `d0':(C->bool)frag`;
                 `b:(B->bool)frag`; `bb:(C->bool)frag`]
                   CURVE_LSPACE_DIMENSION_MULTIPLE_LE_SAME_GENUS) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(X_CHOOSE_TAC `m1:num`) THEN
  X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `(r:B->C) x`; `bb:(C->bool)frag`; `z:C`]
    CURVE_LSPACE_MULTIPLE_INTEGRAL_ADJOIN) THEN
  ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (MP_TAC o SPEC `MAX m0 m1`)) THEN
  REWRITE_TAC[ARITH_RULE `m0 <= MAX m0 m1`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `MAX m0 m1`) THEN
  REWRITE_TAC[ARITH_RULE `m1 <= MAX m0 m1`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `b:(B->bool)frag`;
                 `bb:(C->bool)frag`; `MAX m0 m1`] iag1_a8_g6) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC iag1_a8_g2 THEN
  MAP_EVERY EXISTS_TAC [`b:(B->bool)frag`; `MAX m0 m1`] THEN
  ASM_REWRITE_TAC[]) in
prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        curve_speciality_index (subfield_generated fb (IMAGE s v),fb) I frag_0 =
        curve_speciality_index (k,l) h frag_0
        ==> (!z. integral_element
                  (subring_generated fb (r x INSERT IMAGE s v),fb) I z
                 ==> ?y. y IN w /\
                         integral_element
                          (subring_generated l
                            (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                         r y = z) /\
            (!z. integral_element
                  (subring_generated fb
                    (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
                 ==> ?y. y IN w /\
                         integral_element
                          (subring_generated l
                            (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                          I y /\
                         r y = z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP iag1_a8_ch); ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier (l:B ring) /\ ~(x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
    REWRITE_TAC[transcendental_over] THEN ASM_SMT_TAC[ALGEBRAIC_OVER_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb /\ ~(r x = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (subfield_generated fb (IMAGE (s:A->C) v),
                                     fb) I ((r:B->C) x)` THEN
    REWRITE_TAC[transcendental_over] THEN
    ASM_SMT_TAC[ALGEBRAIC_OVER_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
                   REGULAR_PROLONGATION_RESIDUE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `(r:B->C) x`] TRANSCENDENTAL_OVER_RING_INV) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`; `(r:B->C) x`]
    SUBFIELD_GENERATED_INSERT_INV) THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k)`; `x:B`]
    SUBFIELD_GENERATED_INSERT_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `ring_inv (l:B ring) x`]
    iag1_a8_ch) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PLACE_RESIDUE_CONSTANT_VALUATION_CASES = prove
 (`!k l (h:A->B) v pl x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        valuation_subring k v /\ curve_place (k,l) h pl /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> (?a. a IN v /\
                 ring_sub l x (h a) IN
                 {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) \/
            (?a. a IN v /\
                 ring_sub l (ring_inv l x) (h a) IN
                 {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `valuation_subring (l:B ring) pl /\
                (!c. c IN ring_carrier k ==> (h:A->B) c IN pl)`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[curve_place]; ALL_TAC] THEN
  ABBREV_TAC
   `M = {y | y IN pl /\ (y = ring_0 (l:B ring) \/ ~(ring_inv l y IN pl))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated (l:B ring) pl) M`
   ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `pl:B->bool`; `M:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(pl:B->bool) SUBSET ring_carrier l /\ (v:A->bool) subring_of k`
   STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; valuation_subring]; ALL_TAC] THEN
  ASM_CASES_TAC `(x:B) IN pl` THENL
   [ALL_TAC;
    DISJ2_TAC THEN EXISTS_TAC `ring_0 (k:A ring)` THEN
    SUBGOAL_THEN `ring_0 (k:A ring) IN v` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv (l:B ring) x IN M` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv (l:B ring) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[RING_SUB_RZERO]]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`;
                 `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_FINITE_ADJOIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (k:A ring) IN v /\ (h:A->B)(ring_0 k) = ring_0 l`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(c:A) IN v` THENL
   [DISJ1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `pl:B->bool`; `M:B->bool`; `x:B`;
                   `(h:A->B) c`] VALUATION_SUBRING_IDEAL_SUB_SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN EXISTS_TAC `ring_inv (k:A ring) c` THEN
  SUBGOAL_THEN `~(c = ring_0 (k:A ring)) /\ ring_inv k c IN v`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((c:A) IN v)` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:A` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_inv (k:A ring) c IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_inv k c) IN pl` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_inv k c) = ring_inv l (h c)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) c = ring_0 l) /\ ring_inv l (h c) IN pl`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`c:A`; `ring_0 (k:A ring)`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_REWRITE_TAC[RING_0];
      UNDISCH_TAC `(h:A->B)(ring_inv k c) IN pl` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~((x:B) IN M)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN M` MP_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) c`; `x:B`] (RING_RULE
       `!r a b:B. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> a = ring_add r (ring_sub r a b) b`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = ring_0 (l:B ring)) /\ ring_inv l x IN pl`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (l:B ring) x IN ring_carrier l /\
                ring_inv l ((h:A->B) c) IN ring_carrier l`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:B`; `ring_inv (l:B ring) x`; `(h:A->B) c`;
                 `ring_inv (l:B ring) ((h:A->B) c)`] (RING_RULE
   `!r x xi c ci:B.
      x IN ring_carrier r /\ xi IN ring_carrier r /\
      c IN ring_carrier r /\ ci IN ring_carrier r /\
      ring_mul r x xi = ring_1 r /\ ring_mul r c ci = ring_1 r
      ==> ring_sub r xi ci =
          ring_mul r (ring_mul r (ring_sub r c x) xi) ci`)) THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul (l:B ring) (ring_sub l ((h:A->B) c) x) (ring_inv l x) IN M`
   ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

let REGULAR_PROLONGATION_PLACE_MAP_ORD_CENTRE =
let iag1_b5_rr1 = RING_RULE
 `!(l:B ring) y a.
    y IN ring_carrier l /\ a IN ring_carrier l
    ==> ring_add l (ring_sub l y a) a = y` in
let iag1_b5_rr2 = RING_RULE
 `!(l:B ring) y a b.
    y IN ring_carrier l /\ a IN ring_carrier l /\ b IN ring_carrier l
    ==> ring_sub l a b = ring_sub l (ring_sub l y b) (ring_sub l y a)` in
let iag1_b5_rr3 = RING_RULE
 `!(l:B ring) y u.
    y IN ring_carrier l /\ u IN ring_carrier l
    ==> ring_sub l u y = ring_sub l (ring_0 l) (ring_sub l y u)` in
let iag1_b5_rr4 = RING_RULE
 `!(l:B ring) a b y u.
    a IN ring_carrier l /\ b IN ring_carrier l /\ y IN ring_carrier l /\
    u IN ring_carrier l /\ ring_mul l a y = ring_1 l /\
    ring_mul l b u = ring_1 l
    ==> ring_sub l a b = ring_mul l (ring_mul l a b) (ring_sub l u y)` in
let iag1_b5_rr5 = RING_RULE
 `!(l:B ring) y a.
    y IN ring_carrier l /\ a IN ring_carrier l
    ==> ring_sub l y (ring_sub l y a) = a` in
let iag1_b5_brp = prove
 (`!k l (h:A->B) pl y c.
        field_extension (k,l) h /\ curve_place (k,l) h pl /\
        y IN ring_carrier l /\ c IN ring_carrier k /\
        ring_sub l y (h c) IN
        {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))}
        ==> y IN pl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub l y ((h:A->B) c) IN pl` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_sub l y ((h:A->B) c) IN
       {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN pl` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(pl:B->bool) SUBSET ring_carrier l` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `y = ring_add l (ring_sub l y ((h:A->B) c)) (h c)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC iag1_b5_rr1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]) in
let iag1_b5_setup_tac =
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated (l:B ring) pl) M`
   ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `pl:B->bool`; `M:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "msr msub m0 m1 madd mmul munit mnonv" in
let iag1_b5_brq = prove
 (`!k l (h:A->B) pl y c d.
        field_extension (k,l) h /\ curve_place (k,l) h pl /\
        y IN ring_carrier l /\ c IN ring_carrier k /\ d IN ring_carrier k /\
        ring_sub l y (h c) IN
        {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))} /\
        ring_sub l y (h d) IN
        {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))}
        ==> c = d`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `M = {z | z IN pl /\ (z = ring_0 (l:B ring) \/ ~(ring_inv l z IN pl))}` THEN
  STRIP_TAC THEN iag1_b5_setup_tac THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ h d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k c d = ring_0 (k:A ring)` MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
  SUBGOAL_THEN `ring_sub k c d IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                 `ring_sub k c d:A`] CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:A`; `d:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `y:B`; `(h:A->B) c`; `(h:A->B) d`]
    iag1_b5_rr2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]) in
let iag1_b5_bri = prove
 (`!k l (h:A->B) pl y c.
        field_extension (k,l) h /\ curve_place (k,l) h pl /\
        y IN ring_carrier l /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        ring_sub l y (h c) IN
        {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))}
        ==> ring_sub l (ring_inv l y) (h(ring_inv k c)) IN
            {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `M = {z | z IN pl /\ (z = ring_0 (l:B ring) \/ ~(ring_inv l z IN pl))}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `y:B`; `c:A`]
    iag1_b5_brp) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `c:A`]
    CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN iag1_b5_setup_tac THEN
  SUBGOAL_THEN `(h:A->B) c IN pl /\ h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((y:B) IN M)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((h:A->B) c IN M)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) c = ring_sub l y (ring_sub l y (h c))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC iag1_b5_rr5 THEN ASM_REWRITE_TAC[];
      USE_THEN "madd" (MP_TAC o SPECL [`y:B`; `ring_sub l y ((h:A->B) c)`])
      THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "munit" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "munit" (MP_TAC o SPEC `(h:A->B) c`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_inv l y) (ring_inv l ((h:A->B) c)) =
    ring_mul l (ring_mul l (ring_inv l y) (ring_inv l (h c)))
     (ring_sub l (h c) y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC iag1_b5_rr4 THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  USE_THEN "mmul" (MP_TAC o SPECL
   [`ring_mul l (ring_inv l y) (ring_inv l ((h:A->B) c))`;
    `ring_sub l ((h:A->B) c) y`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((h:A->B) c) y = ring_sub l (ring_0 l) (ring_sub l y (h c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC iag1_b5_rr3 THEN ASM_REWRITE_TAC[];
    USE_THEN "madd" (MP_TAC o SPECL [`ring_0 (l:B ring)`;
                                     `ring_sub l y ((h:A->B) c)`]) THEN
    ASM_SIMP_TAC[]]) in
let iag1_b5_xp = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        (!z. integral_element
              (subring_generated fb (r x INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                     r y = z) /\
        (!z. integral_element
              (subring_generated fb
                (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                      I y /\
                     r y = z)
        ==> x IN ring_carrier l /\ ~(x = ring_0 l) /\
            r x IN ring_carrier fb /\ ~(r x = ring_0 fb) /\
            ring_inv l x IN w /\ r(ring_inv l x) = ring_inv fb (r x) /\
            transcendental_over (subfield_generated fb (IMAGE s v),fb) I
             (ring_inv fb (r x)) /\
            finite_extension
             (subfield_generated fb (ring_inv fb (r x) INSERT IMAGE s v),fb)
             I /\
            extension_degree
             (subfield_generated l
               (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I =
            extension_degree
             (subfield_generated fb (ring_inv fb (r x) INSERT IMAGE s v),fb)
             I /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
    REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier (l:B ring) /\ ~(x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
    REWRITE_TAC[transcendental_over] THEN ASM_SMT_TAC[ALGEBRAIC_OVER_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb /\ ~(r x = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (subfield_generated fb (IMAGE (s:A->C) v),
                                     fb) I ((r:B->C) x)` THEN
    REWRITE_TAC[transcendental_over] THEN
    ASM_SMT_TAC[ALGEBRAIC_OVER_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `fb:C ring`;
                 `x INSERT IMAGE (h:A->B) (ring_carrier k)`;
                 `(r:B->C) x INSERT IMAGE (s:A->C) v`]
    FINITE_EXTENSION_OF_EQ_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
                   REGULAR_PROLONGATION_RESIDUE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`; `(r:B->C) x`] TRANSCENDENTAL_OVER_RING_INV) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`; `(r:B->C) x`]
    SUBFIELD_GENERATED_INSERT_INV) THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k)`; `x:B`]
    SUBFIELD_GENERATED_INSERT_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]) in
let iag1_b5_gen = prove
 (`!k l (h:A->B) y.
        field_extension (k,l) h /\ y IN ring_carrier l
        ==> integral_element
             (subring_generated l (y INSERT IMAGE h (ring_carrier k)),l) I y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated l (y INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
   ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated l (y INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `I:B->B`; `y:B`] INTEGRAL_ELEMENT_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC THEN
  REWRITE_TAC[INSERT_SUBSET; IN_INSERT; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]) in
let iag1_b5_base_tac =
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`] iag1_b5_xp) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (ring_inv l x) = (x:B)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv fb (ring_inv fb ((r:B->C) x)) = r x` ASSUME_TAC
  THENL [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] in
let iag1_b5a = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        (!z. integral_element
              (subring_generated fb (r x INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                     r y = z) /\
        (!z. integral_element
              (subring_generated fb
                (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                      I y /\
                     r y = z)
        ==> (!pl. curve_place (k,l) h pl /\
                  (?a. a IN v /\
                       ring_sub l x (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                  ==> ?!wb.
               curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN wb /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}) /\
            (!pl. curve_place (k,l) h pl /\
                  (?a. a IN v /\
                       ring_sub l (ring_inv l x) (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                  ==> ?!wb.
               curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN wb /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}) /\
            (!pl. curve_place (k,l) h pl
                  ==>
              (?a. a IN v /\
                   ring_sub l x (h a) IN
                   {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) \/
              (?a. a IN v /\
                   ring_sub l (ring_inv l x) (h a) IN
                   {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`] iag1_b5_xp) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `pl:B->bool` THENL
   [DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`]
      REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `ring_inv l x:B`;
      `pl:B->bool`] REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `pl:B->bool`; `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_VALUATION_CASES) THEN
    ASM_REWRITE_TAC[]]) in
let iag1_b5c1 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        (!z. integral_element
              (subring_generated fb (r x INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                     r y = z) /\
        (!z. integral_element
              (subring_generated fb
                (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                      I y /\
                     r y = z)
        ==> !pm wb pl.
              (!pl. curve_place (k,l) h pl /\
                  (?a. a IN v /\
                       ring_sub l x (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                    ==>
               curve_place (subfield_generated fb (IMAGE s v),fb) I (pm pl) /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN pm pl /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN pm pl))}) /\
              (!pl. curve_place (k,l) h pl /\
                 ~(?a. a IN v /\
                       ring_sub l x (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                    ==>
               curve_place (subfield_generated fb (IMAGE s v),fb) I (pm pl) /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN pm pl /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN pm pl))}) /\
              curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
              r x IN wb /\ curve_place (k,l) h pl
              ==> (pm pl = wb <=>
               (?a. a IN v /\
                    ring_sub l x (h a) IN
                    {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN wb /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN wb))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`pm:(B->bool)->(C->bool)`; `wb:C->bool`; `pl:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hp1")
   (CONJUNCTS_THEN2 (LABEL_TAC "hp2") STRIP_ASSUME_TAC)) THEN
  iag1_b5_base_tac THEN
  ASM_CASES_TAC
   `?a. a IN v /\ ring_sub l x ((h:A->B) a) IN
        {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}` THEN
  ASM_REWRITE_TAC[] THENL
   [USE_THEN "hp1" (MP_TAC o SPEC `pl:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`]
        REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    USE_THEN "hp2" (MP_TAC o SPEC `pl:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `pl:B->bool`; `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_VALUATION_CASES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ring_inv l x:B`; `b:A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC iag1_b5_gen THEN
      ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    ASM_CASES_TAC `(s:A->C) b = ring_0 fb` THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_SUB_RZERO; RING_INV] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[FIELD_INV_EQ_0];
      DISCH_THEN(K ALL_TAC) THEN
      SUBGOAL_THEN `~((b:A) = ring_0 k) /\ ring_inv k b IN v`
       STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~((s:A->C) b = ring_0 fb)` THEN
        ASM_SIMP_TAC[DE_MORGAN_THM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_inv l x:B`; `b:A`] iag1_b5_bri) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; ASM_REWRITE_TAC[]] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `~(?a. a IN v /\ ring_sub l x ((h:A->B) a) IN
             {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `ring_inv k b:A` THEN
      ASM_REWRITE_TAC[]]]) in
let iag1_b5c2 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        (!z. integral_element
              (subring_generated fb (r x INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                     r y = z) /\
        (!z. integral_element
              (subring_generated fb
                (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                      I y /\
                     r y = z)
        ==> !pm wb pl.
              (!pl. curve_place (k,l) h pl /\
                  (?a. a IN v /\
                       ring_sub l x (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                    ==>
               curve_place (subfield_generated fb (IMAGE s v),fb) I (pm pl) /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN pm pl /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN pm pl))}) /\
              (!pl. curve_place (k,l) h pl /\
                 ~(?a. a IN v /\
                       ring_sub l x (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                    ==>
               curve_place (subfield_generated fb (IMAGE s v),fb) I (pm pl) /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN pm pl /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN pm pl))}) /\
              curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
              ~(r x IN wb) /\ curve_place (k,l) h pl
              ==> (pm pl = wb <=>
               (?a. a IN v /\
                    ring_sub l (ring_inv l x) (h a) IN
                    {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
               !e a. e IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I e /\
                     a IN v /\
                     ring_sub l e (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                     ==> ring_sub fb (r e) (s a) IN
                         {y | y IN wb /\
                              (y = ring_0 fb \/ ~(ring_inv fb y IN wb))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`pm:(B->bool)->(C->bool)`; `wb:C->bool`; `pl:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hp1")
   (CONJUNCTS_THEN2 (LABEL_TAC "hp2") STRIP_ASSUME_TAC)) THEN
  iag1_b5_base_tac THEN
  SUBGOAL_THEN `ring_inv fb ((r:B->C) x) IN wb` ASSUME_TAC THENL
   [SUBGOAL_THEN `valuation_subring (fb:C ring) wb` MP_TAC THENL
     [UNDISCH_TAC
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb` THEN
      SIMP_TAC[curve_place]; ALL_TAC] THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o SPEC `(r:B->C) x` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fb ((r:B->C) x) IN
    {y | y IN wb /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 fb IN IMAGE (s:A->C) v` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_0 fb IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))`
     MP_TAC THENL [MESON_TAC[RING_0; SUBFIELD_GENERATED]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?a. a IN v /\ ring_sub l x ((h:A->B) a) IN
        {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}` THENL
   [USE_THEN "hp1" (MP_TAC o SPEC `pl:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    MATCH_MP_TAC(TAUT `(p ==> F) /\ (q ==> F) ==> (p <=> q)`) THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `a:A`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC iag1_b5_gen THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((r:B->C) x IN wb)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `wb:C->bool`; `(r:B->C) x`; `(s:A->C) a`] iag1_b5_brp) THEN
      ASM_SIMP_TAC[I_THM; FUN_IN_IMAGE];
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)
        ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`ring_inv l x:B`; `b:A`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC iag1_b5_gen THEN
        ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `wb:C->bool`; `ring_inv fb ((r:B->C) x)`; `(s:A->C) b`;
        `ring_0 fb:C`] iag1_b5_brq) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[I_THM; FUN_IN_IMAGE; RING_INV; RING_SUB_RZERO];
        DISCH_TAC] THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
       STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `a = ring_0 (k:A ring)` THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `ring_inv l x:B`; `b:A`] iag1_b5_brp) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_TAC] THEN
        SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` ASSUME_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC
         `ring_sub l x ((h:A->B) a) IN
          {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}` THEN
        ASM_SIMP_TAC[RING_SUB_RZERO; IN_ELIM_THM];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `x:B`; `a:A`] iag1_b5_bri) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `ring_inv l x:B`; `ring_inv k a:A`; `b:A`] iag1_b5_brq) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_TAC] THEN
        UNDISCH_TAC `(s:A->C) b = ring_0 fb` THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
        ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_INV_INV; FIELD_UNIT]]];
    USE_THEN "hp2" (MP_TAC o SPEC `pl:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `pl:B->bool`; `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_VALUATION_CASES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `ring_inv l x:B`;
        `pl:B->bool`] REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]]) in
prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                 /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
            /\
        (!z. integral_element
              (subring_generated fb (r x INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                     r y = z) /\
        (!z. integral_element
              (subring_generated fb
                (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                      I y /\
                     r y = z)
        ==> ?pm:(B->bool)->(C->bool).
              (!pl. curve_place (k,l) h pl
                    ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                         (pm pl)) /\
              (!f d wb.
                 f IN w /\ ~(r f = ring_0 fb) /\
                 d IN group_carrier
                       (free_abelian_group {pl | curve_place (k,l) h pl}) /\
                 (!pl. curve_place (k,l) h pl
                       ==> dest_frag d pl = curve_ord l pl f) /\
                 curve_place (subfield_generated fb (IMAGE s v),fb) I wb
                 ==> dest_frag (frag_extend (frag_of o pm) d) wb =
                     curve_ord fb wb (r f)) /\
              (!pl. curve_place (k,l) (h:A->B) pl /\
                    (?a. a IN v /\
                         ring_sub l x (h a) IN
                         {y | y IN pl /\
                             (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                    ==>
                    curve_place (subfield_generated fb (IMAGE s v),fb) I (pm
                        pl) /\
                    !e a. e IN w /\
                          integral_element
                           (subring_generated l
                             (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                          a IN v /\
                          ring_sub l e (h a) IN
                          {y | y IN pl /\
                              (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                          ==> ring_sub fb (r e) (s a) IN
                              {y | y IN pm pl /\
                                   (y = ring_0 fb \/
                                       ~(ring_inv fb y IN pm pl))}) /\
              (!pl. curve_place (k,l) h pl /\
                    ~(?a. a IN v /\
                          ring_sub l x (h a) IN
                          {y | y IN pl /\
                              (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                    ==>
                    curve_place (subfield_generated fb (IMAGE s v),fb) I (pm
                        pl) /\
                    !e a. e IN w /\
                          integral_element
                           (subring_generated l
                             (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                                 I e /\
                          a IN v /\
                          ring_sub l e (h a) IN
                          {y | y IN pl /\
                              (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                          ==> ring_sub fb (r e) (s a) IN
                              {y | y IN pm pl /\
                                   (y = ring_0 fb \/
                                       ~(ring_inv fb y IN pm pl))})`,
  (* Local twin of DEST_FRAG_EXTEND_FRAG_OF_O (FLT/curvebcreduction.ml). *)
  let dfeolemma = prove
   (`!(r:A->B) d y.
          dest_frag (frag_extend (frag_of o r) d) y =
          isum {x | x IN frag_support d /\ r x = y} (dest_frag d)`,
    (* Library/frag.ml *)
    ACCEPT_TAC DEST_FRAG_EXTEND_FRAG_OF_O) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`] iag1_b5a) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ux")
   (CONJUNCTS_THEN2 (LABEL_TAC "uy") (LABEL_TAC "cov"))) THEN
  SUBGOAL_THEN
   `?pm:(B->bool)->(C->bool).
      (!pl. curve_place (k,l) (h:A->B) pl /\
            (?a. a IN v /\
                 ring_sub l x (h a) IN
                 {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
            ==>
            curve_place (subfield_generated fb (IMAGE s v),fb) I (pm pl) /\
            !e a. e IN w /\
                  integral_element
                   (subring_generated l
                     (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                  a IN v /\
                  ring_sub l e (h a) IN
                  {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                  ==> ring_sub fb (r e) (s a) IN
                      {y | y IN pm pl /\
                           (y = ring_0 fb \/ ~(ring_inv fb y IN pm pl))}) /\
      (!pl. curve_place (k,l) h pl /\
            ~(?a. a IN v /\
                  ring_sub l x (h a) IN
                  {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
            ==>
            curve_place (subfield_generated fb (IMAGE s v),fb) I (pm pl) /\
            !e a. e IN w /\
                  integral_element
                   (subring_generated l
                     (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I e /\
                  a IN v /\
                  ring_sub l e (h a) IN
                  {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                  ==> ring_sub fb (r e) (s a) IN
                      {y | y IN pm pl /\
                           (y = ring_0 fb \/ ~(ring_inv fb y IN pm pl))})`
   (X_CHOOSE_THEN `pm:(B->bool)->(C->bool)`
     (CONJUNCTS_THEN2 (LABEL_TAC "hp1") (LABEL_TAC "hp2"))) THENL
   [EXISTS_TAC
     `\pl:B->bool.
        if
           (?a. a IN v /\
                ring_sub l x ((h:A->B) a) IN
                {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
        then (@wb:C->bool.
           curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
           !e a. e IN w /\
                 integral_element
                  (subring_generated l
                    (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                 a IN v /\
                 ring_sub l e (h a) IN
                 {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                 ==> ring_sub fb (r e) (s a) IN
                     {y | y IN wb /\
                          (y = ring_0 fb \/ ~(ring_inv fb y IN wb))})
        else (@wb:C->bool.
           curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
           !e a. e IN w /\
                 integral_element
                  (subring_generated l
                    (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I e /\
                 a IN v /\
                 ring_sub l e (h a) IN
                 {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                 ==> ring_sub fb (r e) (s a) IN
                     {y | y IN wb /\
                          (y = ring_0 fb \/ ~(ring_inv fb y IN wb))})` THEN
    BETA_TAC THEN CONJ_TAC THEN X_GEN_TAC `pl:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THENL
     [USE_THEN "ux" (MP_TAC o SPEC `pl:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]);
      USE_THEN "cov" (MP_TAC o SPEC `pl:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "uy" (MP_TAC o SPEC `pl:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM])];
    ALL_TAC] THEN
  EXISTS_TAC `pm:(B->bool)->(C->bool)` THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ r ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ALL_TAC; CONJ_TAC THENL
    [USE_THEN "hp1" ACCEPT_TAC; USE_THEN "hp2" ACCEPT_TAC]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `(?a. a IN v /\
          ring_sub l x ((h:A->B) a) IN
          {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})` THENL
     [USE_THEN "hp1" (MP_TAC o SPEC `pl:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      USE_THEN "hp2" (MP_TAC o SPEC `pl:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `d:(B->bool)frag`; `wb:C->bool`] THEN
  STRIP_TAC THEN iag1_b5_base_tac THEN
  SUBGOAL_THEN
   `!pl:B->bool. ~(dest_frag d pl = &0) ==> curve_place (k,l) (h:A->B) pl`
   (LABEL_TAC "sup") THENL
   [UNDISCH_TAC
     `d IN group_carrier
        (free_abelian_group {pl:B->bool | curve_place (k,l) (h:A->B) pl})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support; SUBSET] THEN
    MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[dfeolemma] THEN
  ASM_CASES_TAC `(r:B->C) x IN wb` THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `x:B`; `f:B`; `wb:C->bool`; `d:(B->bool)frag`;
      `{pl:B->bool | pl IN frag_support d /\
                     (pm:(B->bool)->(C->bool)) pl = wb}`]
     REGULAR_PROLONGATION_SUM_ORD_EQ_ORD_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `pl:B->bool` THEN
    CONV_TAC(LAND_CONV(REWRITE_CONV[IN_ELIM_THM; frag_support])) THEN
    ASM_CASES_TAC `dest_frag d (pl:B->bool) = &0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) pl` ASSUME_TAC THENL
     [USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`] iag1_b5c1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ring_inv fb ((r:B->C) x) IN wb` ASSUME_TAC THENL
     [SUBGOAL_THEN `valuation_subring (fb:C ring) wb` MP_TAC THENL
       [UNDISCH_TAC
         `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb` THEN
        SIMP_TAC[curve_place]; ALL_TAC] THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `(r:B->C) x` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `ring_inv l x:B`; `f:B`; `wb:C->bool`;
      `d:(B->bool)frag`;
      `{pl:B->bool | pl IN frag_support d /\
                     (pm:(B->bool)->(C->bool)) pl = wb}`]
     REGULAR_PROLONGATION_SUM_ORD_EQ_ORD_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `pl:B->bool` THEN
    CONV_TAC(LAND_CONV(REWRITE_CONV[IN_ELIM_THM; frag_support])) THEN
    ASM_CASES_TAC `dest_frag d (pl:B->bool) = &0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) pl` ASSUME_TAC THENL
     [USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`] iag1_b5c2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
