(* ========================================================================= *)
(* Weil reciprocity for function fields of curves: the property, its         *)
(* transfer along finite separable extensions, and its proof for function    *)
(* fields over an algebraically closed field of any characteristic.          *)
(*                                                                           *)
(* The route: for a constant second function both sides are equal by the     *)
(* degree 0 of a principal divisor (CURVE_DIVISOR_EVAL_CONST_GEN); a         *)
(* nonconstant f2 makes l finite over k(X) along X -> f2, where reciprocity  *)
(* holds (ratfuncplaces.ml RATFUNC_WEIL_RECIPROCITY), and reciprocity passes *)
(* from k(X) to a finite separable extension by pullback, norm and           *)
(* pushforward of divisors (CURVE_WEIL_RECIPROCITY_ALGEBRA_MAP_SEPARABLE).   *)
(* In characteristic p, if f2 is not a p-th power then l is separable over   *)
(* k(f2); otherwise f2 = g^p and the claim descends to g, by induction on    *)
(* the order of f2 at a pole.                                                *)
(*                                                                           *)
(* New constant: curve_weil_reciprocity. The file needs                      *)
(* FLT/curveplacevalues.ml.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

needs "FLT/curveplacevalues.ml";;

(* ------------------------------------------------------------------------- *)
(* The Weil reciprocity property                                             *)
(* ------------------------------------------------------------------------- *)

let curve_weil_reciprocity = new_definition
 `curve_weil_reciprocity (k:A ring,l:B ring) (h:A->B) <=>
        !f1 f2 d1 d2.
            f1 IN ring_carrier l /\ ~(f1 = ring_0 l) /\
            f2 IN ring_carrier l /\ ~(f2 = ring_0 l) /\
            d1 IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
            d2 IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
            (!w. curve_place (k,l) h w
                 ==> dest_frag d1 w = curve_ord l w f1) /\
            (!w. curve_place (k,l) h w
                 ==> dest_frag d2 w = curve_ord l w f2) /\
            (!w. curve_place (k,l) h w
                 ==> curve_ord l w f1 = &0 \/ curve_ord l w f2 = &0) /\
            (!w. w IN frag_support d1
                 ==> curve_place_degree (k,l) h w = 1) /\
            (!w. w IN frag_support d2
                 ==> curve_place_degree (k,l) h w = 1)
            ==> curve_divisor_eval (k,l) h f1 d2 =
                curve_divisor_eval (k,l) h f2 d1`;;

(* ------------------------------------------------------------------------- *)
(* Values of constants; nonconstant elements                                 *)
(* ------------------------------------------------------------------------- *)

(* CURVE_DIVISOR_EVAL_CONST with rational places only on the support. *)
let CURVE_DIVISOR_EVAL_CONST_GEN =
  let product_zpow_isum = prove
 (`!k (c:A) (f:B->int) s.
        c IN group_carrier(unit_group k) /\ FINITE s
        ==> ring_product k s (\w. group_zpow (unit_group k) c (f w)) =
            group_zpow (unit_group k) c (isum s f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. group_zpow (unit_group k) (c:A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `c:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; ISUM_CLAUSES; GROUP_ZPOW_0; UNIT_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; ISUM_CLAUSES] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN REWRITE_TAC[UNIT_GROUP]) in
  prove
 (`!k l (h:A->B) c d.
        field_extension (k,l) h /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. w IN frag_support d ==> curve_place_degree (k,l) h w = 1)
        ==> curve_divisor_eval (k,l) h (h c) d =
            group_zpow (unit_group k) c (curve_divisor_degree (k,l) h d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(c:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d ==> curve_place (k,l) (h:A->B) w`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_divisor_eval; curve_divisor_degree] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k (frag_support (d:(B->bool)frag))
      (\w. group_zpow (unit_group k) (c:A) (dest_frag d w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[product_zpow_isum; FINITE_FRAG_SUPPORT] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[INT_MUL_RID]]);;

(* A nonconstant element is transcendental, with l finite over it. *)
let TRANSCENDENTAL_FINITE_NONCONSTANT = prove
 (`!k l (h:A->B) z x.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h z /\
        finite_extension
         (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l) I /\
        x IN ring_carrier l /\ ~(x IN IMAGE h (ring_carrier k))
        ==> transcendental_over (k,l) h x /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_HOM_NONCONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `finite_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (u:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RATFUNC_HOM_FINITE THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `j:(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN ASM_REWRITE_TAC[o_THM] THEN
    ASM_SMT_TAC[finite_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL 
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->B`]
      RATFUNC_HOM_IMAGE) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL 
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->B`]
      RATFUNC_HOM_FINITE_EQ) THEN ASM_SIMP_TAC[]]);;

(* The function form of CURVE_EVAL_BASE_CONG (FLT/curvefrobendo.ml, *)
(* not in this closure). *)
let CURVE_EVAL_BASE_CONG_FUN = prove
 (`!k l (h1:A->B) h2.
        (!c. c IN ring_carrier k ==> h1 c = h2 c)
        ==> curve_eval (k,l) h1 = curve_eval (k,l) h2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:B->bool`; `x:B`] THEN REWRITE_TAC[curve_eval] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:A` THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Weil reciprocity along finite separable extensions                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_RECIPROCITY_ALGEBRA_MAP_SEPARABLE = prove
 (`!k l l' (h:A->B) (j:B->C) f1 f2 d1 d2.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        curve_has_principal_divisors (k,l) h /\
        curve_has_principal_divisors (k,l') (j o h) /\
        curve_weil_reciprocity (k,l) h /\
        f1 IN ring_carrier l' /\ ~(f1 = ring_0 l') /\
        f2 IN ring_carrier l /\ ~(f2 = ring_0 l) /\
        d1 IN group_carrier
               (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
        d2 IN group_carrier
               (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
        (!w. curve_place (k,l') (j o h) w
             ==> dest_frag d1 w = curve_ord l' w f1) /\
        (!w. curve_place (k,l') (j o h) w
             ==> dest_frag d2 w = curve_ord l' w (j f2)) /\
        (!w. curve_place (k,l') (j o h) w
             ==> curve_ord l' w f1 = &0 \/ curve_ord l' w (j f2) = &0) /\
        (!w. w IN frag_support d1
             ==> curve_place_degree (k,l') (j o h) w = 1) /\
        (!v. curve_place (k,l) h v ==> curve_place_degree (k,l) h v = 1) /\
        (!v w. curve_place (k,l) h v /\ ~(curve_ord l v f2 = &0) /\
               curve_place (k,l') (j o h) w /\
               {y | y IN ring_carrier l /\ j y IN w} = v
               ==> curve_place_degree (k,l') (j o h) w = 1)
        ==> curve_divisor_eval (k,l') (j o h) f1 d2 =
            curve_divisor_eval (k,l') (j o h) (j f2) d1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 (fun s c -> LABEL_TAC s c)
    ["fe1"; "fe2"; "fin"; "sep"; "cpd1"; "cpd2"; "wr"; "f1c"; "f1z";
     "f2c"; "f2z"; "d1c"; "d2c"; "hd1"; "hd2"; "hdisj"; "hratf"; "hratl";
     "hratfib"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `field_extension (k:A ring,l':C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (l:B ring,l':C ring) (j:B->C)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w. curve_place (k,l) (h:A->B) v /\
          curve_place (k,l') ((j:B->C) o h) w /\
          (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
          ==> (curve_ord l' w (j (f2:B)) = &0 <=> curve_ord l v f2 = &0)`
  (LABEL_TAC "ordr") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `f2:B`] CURVE_ORD_RESTRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o GEN_REWRITE_RULE I [LT_NZ]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (l,l') (j:B->C) f1 IN ring_carrier l /\
    ~(algebra_norm (l,l') j f1 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `f1:C`]
      ALGEBRA_NORM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cpd1"
   (MP_TAC o GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `algebra_norm (l,l') (j:B->C) f1` th) THEN
    MP_TAC(SPEC `f2:B` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `divg:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `divn:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!d v. d IN group_carrier
            (free_abelian_group {x | curve_place (k,l) (h:A->B) x}) /\
          v IN frag_support d
          ==> curve_place (k,l) h v`
  (LABEL_TAC "supl") THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d w. d IN group_carrier
            (free_abelian_group
              {x | curve_place (k,l') ((j:B->C) o (h:A->B)) x}) /\
          w IN frag_support d
          ==> curve_place (k,l') (j o h) w`
  (LABEL_TAC "supc") THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN frag_support divg
        ==> curve_place (k,l) (h:A->B) v /\ ~(curve_ord l v (f2:B) = &0)`
  (LABEL_TAC "suppg") THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
     [USE_THEN "supl" MATCH_MP_TAC THEN EXISTS_TAC `divg:(B->bool)frag` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `(v:B->bool) IN frag_support divg` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d1
        ==> curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
            ~(curve_ord l' w (f1:C) = &0)`
  (LABEL_TAC "suppf") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w` ASSUME_TAC
    THENL
     [USE_THEN "supc" MATCH_MP_TAC THEN EXISTS_TAC `d1:(C->bool)frag` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `(w:C->bool) IN frag_support d1` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> curve_ord l v (algebra_norm (l,l') (j:B->C) f1) = &0 \/
            curve_ord l v f2 = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `curve_ord l v (f2:B) = &0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_ORD_NORM_ZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    USE_THEN "ordr" (MP_TAC o SPECL [`v:B->bool`; `w:C->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    USE_THEN "hdisj" (MP_TAC o SPEC `w:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d1
        ==> curve_place (k,l) (h:A->B)
              {y | y IN ring_carrier l /\ (j:B->C) y IN w} /\
            curve_ord l {y | y IN ring_carrier l /\ j y IN w} f2 = &0`
  (LABEL_TAC "resf") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    USE_THEN "suppf" (MP_TAC o SPEC `w:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    USE_THEN "ordr"
     (MP_TAC o SPECL [`{y | y IN ring_carrier l /\ (j:B->C) y IN w}`;
                      `w:C->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hdisj" (MP_TAC o SPEC `w:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `d2 = curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C) divg`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK]; ALL_TAC] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `divg:(B->bool)frag`; `f2:B`; `w:C->bool`]
           CURVE_DIVISOR_PULLBACK_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `f1:C`; `divg:(B->bool)frag`] CURVE_DIVISOR_EVAL_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      USE_THEN "hratl" MATCH_MP_TAC THEN
      USE_THEN "supl" MATCH_MP_TAC THEN EXISTS_TAC `divg:(B->bool)frag` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:C->bool`] THEN STRIP_TAC THEN
      USE_THEN "hratfib" MATCH_MP_TAC THEN EXISTS_TAC `v:B->bool` THEN
      USE_THEN "suppg" (MP_TAC o SPEC `v:B->bool`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])];
      MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:C->bool`] THEN STRIP_TAC THEN
      USE_THEN "suppg" (MP_TAC o SPEC `v:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "ordr" (MP_TAC o SPECL [`v:B->bool`; `w:C->bool`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        MESON_TAC[];
        ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
      USE_THEN "hdisj" (MP_TAC o SPEC `w:C->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "wr" (MP_TAC o
    SPECL [`algebra_norm (l,l') (j:B->C) f1`; `f2:B`;
           `divn:(B->bool)frag`; `divg:(B->bool)frag`] o
    GEN_REWRITE_RULE I [curve_weil_reciprocity]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN USE_THEN "hratl" MATCH_MP_TAC THEN
    USE_THEN "supl" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(rand(concl th))) THEN
                            REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                `f1:C`; `d1:(C->bool)frag`] CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `divn:(B->bool)frag` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_DIVISOR_EVAL_PUSHFORWARD THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:C->bool` THEN
  DISCH_TAC THEN USE_THEN "resf" (MP_TAC o SPEC `w:C->bool`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "hratl" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Weil reciprocity over an algebraically closed field                       *)
(* ------------------------------------------------------------------------- *)

(* Reciprocity when the second function is a nonzero constant. *)
let CURVE_WEIL_RECIPROCITY_CONSTANT = prove
 (`!k l (h:A->B) f1 c d1 d2.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        f1 IN ring_carrier l /\ ~(f1 = ring_0 l) /\
        c IN ring_carrier k /\ ~(h c = ring_0 l) /\
        d1 IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d1 w = curve_ord l w f1) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag d2 w = curve_ord l w (h c)) /\
        (!w. w IN frag_support d1 ==> curve_place_degree (k,l) h w = 1)
        ==> curve_divisor_eval (k,l) h f1 d2 =
            curve_divisor_eval (k,l) h (h c) d1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `d2:(B->bool)frag = frag_0` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; EXTENSION; NOT_IN_EMPTY] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
     [UNDISCH_TAC
       `d2 IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    UNDISCH_TAC `(w:B->bool) IN frag_support d2` THEN
    ASM_SIMP_TAC[frag_support; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) d1 = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `curve_has_principal_divisors (k,l) (h:A->B)` THEN
    REWRITE_TAC[curve_has_principal_divisors] THEN
    DISCH_THEN(MP_TAC o SPEC `f1:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `d1:(B->bool)frag = e` (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CURVE_DIVISOR_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`; `d1:(B->bool)frag`]
    CURVE_DIVISOR_EVAL_CONST_GEN) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_0; UNIT_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[curve_divisor_eval; FRAG_SUPPORT_0; RING_PRODUCT_CLAUSES]);;

let CURVE_WEIL_RECIPROCITY_CHAR_ZERO = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_has_principal_divisors (k,l) h
        ==> curve_weil_reciprocity (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
  (LABEL_TAC "deg1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                   `z:B`; `w:B->bool`]
      CURVE_PLACE_DEGREE_ONE_FINITE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN ASM_MESON_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,fraction_ring(poly_ring (k:A ring) (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) /\
    curve_has_principal_divisors (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) /\
    ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN
    ring_carrier(fraction_ring(poly_ring k (:1))) /\
    ~(ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) =
      ring_0(fraction_ring(poly_ring k (:1)))) /\
    (!v. curve_place (k,fraction_ring(poly_ring k (:1)))
          (ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v
         ==> curve_place_degree (k,fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
              v = 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION; RATFUNC_HAS_PRINCIPAL_DIVISORS;
                 RATFUNC_X; RATFUNC_PLACE_DEGREE_ALGCLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_reciprocity (k,fraction_ring(poly_ring (k:A ring) (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_reciprocity] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RATFUNC_WEIL_RECIPROCITY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_weil_reciprocity] THEN
  MAP_EVERY X_GEN_TAC
   [`f1:B`; `f2:B`; `d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(f2:B) IN IMAGE (h:A->B) (ring_carrier k)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
      REWRITE_RULE[IN_IMAGE]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC CURVE_WEIL_RECIPROCITY_CONSTANT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f2:B`]
    RATFUNC_HOM_NONCONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `finite_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (u:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RATFUNC_HOM_FINITE THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `j:(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN ASM_REWRITE_TAC[o_THM] THEN
    ASM_SMT_TAC[finite_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (u:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `ring_fractionate (poly_ring (k:A ring) (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k` THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (u:(((1->num)->A)#((1->num)->A)->bool)->B) /\
    curve_has_principal_divisors (k,l)
     (u o ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) /\
    (!c. c IN ring_carrier k
         ==> (u o ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o
                  poly_const k) c = (h:A->B) c)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension];
      MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_RATFUNC THEN
      ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(u:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(u:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_EVAL_BASE_CONG_FUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l)
     ((u:(((1->num)->A)#((1->num)->A)->bool)->B) o
      ring_fractionate (poly_ring (k:A ring) (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) f1 d2 =
    curve_divisor_eval (k,l)
     (u o ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (u(ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))) d1`
  MP_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_RECIPROCITY_ALGEBRA_MAP_SEPARABLE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "deg1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[curve_divisor_eval]]);;

let CURVE_WEIL_RECIPROCITY =
  let weilrec_separable = prove
 (`!k l (h:A->B) f1 f2 d1 d2.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!w. w IN frag_support d1 ==> curve_place_degree (k,l) h w = 1) /\
        transcendental_over (k,l) h f2 /\
        finite_extension
         (subfield_generated l (f2 INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (f2 INSERT IMAGE h (ring_carrier k)),l) I /\
        f1 IN ring_carrier l /\ ~(f1 = ring_0 l) /\
        f2 IN ring_carrier l /\ ~(f2 = ring_0 l) /\
        d1 IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d1 w = curve_ord l w f1) /\
        (!w. curve_place (k,l) h w ==> dest_frag d2 w = curve_ord l w f2) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w f1 = &0 \/ curve_ord l w f2 = &0)
        ==> curve_divisor_eval (k,l) h f1 d2 =
            curve_divisor_eval (k,l) h f2 d1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field_extension (k,fraction_ring(poly_ring (k:A ring) (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) /\
    curve_has_principal_divisors (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) /\
    ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN
    ring_carrier(fraction_ring(poly_ring k (:1))) /\
    ~(ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) =
      ring_0(fraction_ring(poly_ring k (:1)))) /\
    (!v. curve_place (k,fraction_ring(poly_ring k (:1)))
          (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v
         ==> curve_place_degree (k,fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
              v = 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION; RATFUNC_HAS_PRINCIPAL_DIVISORS;
                 RATFUNC_X; RATFUNC_PLACE_DEGREE_ALGCLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_reciprocity (k,fraction_ring(poly_ring (k:A ring) (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_reciprocity] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RATFUNC_WEIL_RECIPROCITY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f2:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (u:(((1->num)->A)#((1->num)->A)->bool)->B) /\
    curve_has_principal_divisors (k,l)
     (u o ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension];
      MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_RATFUNC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(u:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(u:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_EVAL_BASE_CONG_FUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l)
     ((u:(((1->num)->A)#((1->num)->A)->bool)->B) o
      ring_fractionate (poly_ring (k:A ring) (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) f1 d2 =
    curve_divisor_eval (k,l)
     (u o ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (u(ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))) d1`
  MP_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_RECIPROCITY_ALGEBRA_MAP_SEPARABLE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[curve_divisor_eval]]) in
  let weilrec_descent = prove
 (`!k l (h:A->B) z f1 d1.
        algebraically_closed_field k /\ ~(ring_char k = 0) /\
        field_extension (k,l) h /\ transcendental_over (k,l) h z /\
        finite_extension
         (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        f1 IN ring_carrier l /\ ~(f1 = ring_0 l) /\
        d1 IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d1 w = curve_ord l w f1)
        ==> !n f2 d2 v.
              f2 IN ring_carrier l /\ ~(f2 = ring_0 l) /\
              d2 IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
              (!w. curve_place (k,l) h w
                   ==> dest_frag d2 w = curve_ord l w f2) /\
              (!w. curve_place (k,l) h w
                   ==> curve_ord l w f1 = &0 \/ curve_ord l w f2 = &0) /\
              curve_place (k,l) h v /\ ~(n = 0) /\
              abs(curve_ord l v f2) = &n
              ==> curve_divisor_eval (k,l) h f1 d2 =
                  curve_divisor_eval (k,l) h f2 d1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 (fun s c -> LABEL_TAC s c)
    ["acl"; "chp"; "fext"; "ztr"; "zfin"; "princ"; "deg1"; "f1c"; "f1nz";
     "d1g"; "d1d"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `!w. w IN frag_support d1 ==> curve_place (k,l) (h:A->B) w`
  (LABEL_TAC "supd1") THENL
   [USE_THEN "d1g" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d1 ==> curve_place_degree (k,l) (h:A->B) w = 1`
  (LABEL_TAC "deg1d1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "deg1" MATCH_MP_TAC THEN
    USE_THEN "supd1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`f2:B`; `d2:(B->bool)frag`; `v:B->bool`] THEN
  DISCH_THEN(fun th -> EVERY (map2 (fun s c -> LABEL_TAC s c)
    ["f2c"; "f2nz"; "d2g"; "d2d"; "disj"; "vpl"; "nnz"; "absn"]
    (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~((f2:B) IN IMAGE (h:A->B) (ring_carrier k))` ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> USE_THEN "absn" MP_TAC THEN
      REWRITE_TAC[th; INT_ABS_NUM; INT_OF_NUM_EQ]) THEN
    USE_THEN "nnz" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `f2:B`]
    TRANSCENDENTAL_FINITE_NONCONSTANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `(f2:B) IN IMAGE (\y. ring_pow l y (ring_char (k:A ring)))
                   (ring_carrier l)`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC weilrec_separable THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `f2:B`]
      FUNCTION_FIELD_SEPARATING_NOT_POWER) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g1:B` STRIP_ASSUME_TAC o
    CONV_RULE(DEPTH_CONV BETA_CONV) o REWRITE_RULE[IN_IMAGE]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(g1:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "f2nz" MP_TAC THEN
    USE_THEN "chp" MP_TAC THEN SIMP_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  USE_THEN "princ"
   (MP_TAC o SPEC `g1:B` o REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag` (fun th ->
    EVERY (map2 (fun s c -> LABEL_TAC s c) ["eg"; "ed"; "edeg"]
    (CONJUNCTS th)))) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w (ring_pow l g1 (ring_char k)) =
            (&(ring_char k):int) * curve_ord l w g1`
  (LABEL_TAC "ordp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_ORD_POW THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w f1 = &0 \/ curve_ord l w g1 = &0`
  (LABEL_TAC "disj1") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "disj" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ordp" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d2 = frag_cmul ((&(ring_char (k:A ring))):int) (e:(B->bool)frag)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[DEST_FRAG_CMUL] THEN
    USE_THEN "eg" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
    ALL_TAC] THEN
  MP_TAC(SPEC `abs(curve_ord l v (g1:B))` INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  ABBREV_TAC `m = num_of_int(abs(curve_ord l v (g1:B)))` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = ring_char (k:A ring) * m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
    USE_THEN "absn" (SUBST1_TAC o SYM) THEN
    USE_THEN "ordp" (MP_TAC o SPEC `v:B->bool`) THEN
    ANTS_TAC THENL [USE_THEN "vpl" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(n = 0)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:num) < n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `(m:num) < p * m <=> 1 * m < p * m`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    MP_TAC(ISPEC `k:A ring` RING_CHAR_EQ_1) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    UNDISCH_TAC `~(ring_char (k:A ring) = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`g1:B`; `e:(B->bool)frag`; `v:B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!w. w IN frag_support d1 ==> curve_ord l w (g1:B) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
     [USE_THEN "supd1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "disj1" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(w:B->bool) IN frag_support d1` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    USE_THEN "d1d" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (g1:B) (ring_char (k:A ring)) =
    group_zpow (unit_group l) g1 (&(ring_char k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g1:B`;
                 `d1:(B->bool)frag`; `(&(ring_char (k:A ring))):int`]
    CURVE_DIVISOR_EVAL_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_CMUL]) in
  prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\ field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_has_principal_divisors (k,l) h
        ==> curve_weil_reciprocity (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_char (k:A ring) = 0` THENL
   [MATCH_MP_TAC CURVE_WEIL_RECIPROCITY_CHAR_ZERO THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                   `z:B`; `w:B->bool`]
      CURVE_PLACE_DEGREE_ONE_FINITE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN ASM_MESON_TAC[field_extension];
    ALL_TAC] THEN
  REWRITE_TAC[curve_weil_reciprocity] THEN
  MAP_EVERY X_GEN_TAC
   [`f1:B`; `f2:B`; `d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(f2:B) IN IMAGE (h:A->B) (ring_carrier k)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
      REWRITE_RULE[IN_IMAGE]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC CURVE_WEIL_RECIPROCITY_CONSTANT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `f2:B`]
    TRANSCENDENTAL_FINITE_NONCONSTANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f2:B`]
    CURVE_PLACE_POLE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `f1:B`;
                 `d1:(B->bool)frag`] weilrec_descent) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`num_of_int(abs(curve_ord l v (f2:B)))`; `f2:B`; `d2:(B->bool)frag`;
    `v:B->bool`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO] THEN
  UNDISCH_TAC `curve_ord l v (f2:B) < &0` THEN INT_ARITH_TAC);;
