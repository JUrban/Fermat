(* ========================================================================= *)
(* Places and classes fixed by automorphisms, lifted along a map of places.  *)
(*                                                                           *)
(* Four statements on function fields of one variable, with no modular       *)
(* curve in them.                                                            *)
(*                                                                           *)
(* CURVE_SEPARATING_ORD_EQ_1_COFINITE: over an algebraically closed k, for   *)
(* l finite and separable over k(x), at all but finitely many places w of l  *)
(* the function x is regular and x - x(w) has order 1 (the places that are   *)
(* unramified over k(x), CURVE_UNRAMIFIED_COFINITE, with                     *)
(* CURVE_RAMIFICATION_INDEX_EVAL).                                           *)
(*                                                                           *)
(* CURVE_PLACE_MAP_UNIQUE_ZERO: a map r of the places of l to a set and a    *)
(* function f with divisor d; if the image of d under r has the coefficient  *)
(* 1 at y and f is regular at the places above y, exactly one place above y  *)
(* is a zero of f. CURVE_PLACE_MAP_UNIQUE_ZERO_FIXED: an automorphism s that *)
(* fixes f and commutes with r fixes that place.                             *)
(*                                                                           *)
(* CURVE_PIC0_FIXED_LIFT: a map r of places that keeps degrees, with its map *)
(* pm of the classes of degree zero, and a set gam of automorphisms of l     *)
(* over automorphisms of k: if every place of the target outside a finite    *)
(* set is r of a place fixed by gam, then every class of the target is pm    *)
(* of a class fixed by gam (move the class off the finite set,               *)
(* CURVE_PIC0_AVOID_SUPPORT, and lift its divisor place by place).           *)
(* ========================================================================= *)

let mg_place_lift_fixed_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvehurwitz.ml";;
type_invention_error := false;;
needs "FLT/curveunramified.ml";;
type_invention_error := false;;
needs "FLT/curvepic0.ml";;
type_invention_error := false;;
needs "FLT/curvegalois.ml";;

let mg_place_lift_fixed_saved_interface = !the_interface;;
prioritize_real();; prioritize_int();; prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A separating function is a coordinate, up to its value, at all but        *)
(* finitely many places.                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_SEPARATING_ORD_EQ_1_COFINITE = prove
 (`!k l (h:A->B) x.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> ?s. FINITE s /\
                !w. curve_place (k,l) h w /\ ~(w IN s)
                    ==> x IN w /\
                        curve_ord l w
                         (ring_sub l x (h(curve_eval (k,l) h w x))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `kx = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `kx:B ring`]
    CURVE_SUBFIELD_GENERATED_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kx:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                 `x:B`] CURVE_UNRAMIFIED_COFINITE) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ram"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `x:B`]
    CURVE_POLES_FINITE_TRANSCENDENTAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    DISCH_TAC] THEN
  EXISTS_TAC `s UNION {w | curve_place (k,l) (h:A->B) w /\ ~(x IN w)}` THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
  X_GEN_TAC `w:B->bool` THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `ring_sub l x ((h:A->B)(curve_eval (k,l) h w x)) IN w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l x ((h:A->B)(curve_eval (k,l) h w x))`]
    CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
    CURVE_RAMIFICATION_INDEX_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ram" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A sum of integers that are at least 1 is 1 only over a singleton.         *)
(* ------------------------------------------------------------------------- *)

let ISUM_EQ_1_IMP_SING = prove
 (`!(f:X->int) t.
        FINITE t /\ (!x. x IN t ==> &1 <= f x) /\ isum t f = &1
        ==> ?a. t = {a} /\ f a = &1`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `t:X->bool = {}` THENL
   [UNDISCH_TAC `isum t (f:X->int) = &1` THEN
    ASM_REWRITE_TAC[ISUM_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:X` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `a:X` THEN
  MP_TAC(ISPECL [`f:X->int`; `t:X->bool`; `a:X`] ISUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= isum (t DELETE (a:X)) (f:X->int)` ASSUME_TAC THENL
   [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_DELETE] THEN
    ASM_MESON_TAC[INT_ARITH `&1 <= x ==> &0 <= x:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (f:X->int) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:X->int) a = &1 /\ isum (t DELETE a) f = &0`
  STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:X->int`; `t DELETE (a:X)`] ISUM_POS_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
    ASM_MESON_TAC[INT_ARITH `&1 <= x ==> &0 <= x:int`];
    REWRITE_TAC[IN_DELETE] THEN DISCH_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(a:X) IN t /\ (!b. b IN t /\ ~(b = a) ==> F) ==> t = {a}`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:X` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= (f:X->int) b /\ f b = &0` MP_TAC THENL
   [ASM_MESON_TAC[]; INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Exactly one zero above a place where the image of the divisor has the     *)
(* coefficient 1, when the function is regular at the places above it.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_MAP_UNIQUE_ZERO = prove
 (`!k l (h:A->B) (r:(B->bool)->C) f d y.
        f IN ring_carrier l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w f) /\
        dest_frag (frag_extend (frag_of o r) d) y = &1 /\
        (!w. curve_place (k,l) h w /\ r w = y ==> f IN w)
        ==> ?!w. curve_place (k,l) h w /\ r w = y /\ &0 < curve_ord l w f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O; FREE_ABELIAN_GROUP; IN_ELIM_THM;
              SUBSET] THEN
  INTRO_TAC "fl dp do su rg" THEN
  ABBREV_TAC
   `t = {x:B->bool | x IN frag_support d /\ (r:(B->bool)->C) x = y}` THEN
  SUBGOAL_THEN
   `!w. w IN t <=>
        curve_place (k,l) (h:A->B) w /\ (r:(B->bool)->C) w = y /\
        &0 < curve_ord l w (f:B)`
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC `w:B->bool` THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    ASM_CASES_TAC `(r:(B->bool)->C) w = y` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[frag_support; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`dest_frag (d:(B->bool)frag)`; `t:(B->bool)->bool`]
    ISUM_EQ_1_IMP_SING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN EXPAND_TAC "t" THEN SET_TAC[];
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `&0 < curve_ord l w (f:B)` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "tw" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[IN_SING; EXISTS_UNIQUE_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* No zero above a place where the image of the divisor has the coefficient  *)
(* 0, when the function is regular at the places above it.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_MAP_NO_ZERO = prove
 (`!k l (h:A->B) (r:(B->bool)->C) f d y.
        f IN ring_carrier l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w f) /\
        dest_frag (frag_extend (frag_of o r) d) y = &0 /\
        (!w. curve_place (k,l) h w /\ r w = y ==> f IN w)
        ==> !w. curve_place (k,l) h w /\ r w = y ==> curve_ord l w f = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O; FREE_ABELIAN_GROUP; IN_ELIM_THM;
              SUBSET] THEN
  INTRO_TAC "fl dp do su rg" THEN X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `dest_frag d (w:B->bool) = curve_ord l w (f:B)`
   (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`dest_frag (d:(B->bool)frag)`;
    `{x:B->bool | x IN frag_support d /\ (r:(B->bool)->C) x = y}`]
   ISUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN SET_TAC[];
      X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) u` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B->bool`; `f:B`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism that fixes the function and commutes with the map of      *)
(* places fixes the one zero above a place.                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_MAP_UNIQUE_ZERO_FIXED = prove
 (`!k l (h:A->B) (r:(B->bool)->C) f y s t w.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        f IN ring_carrier l /\ s f = f /\
        (!u. curve_place (k,l) h u ==> r (IMAGE s u) = r u) /\
        (!u u'. curve_place (k,l) h u /\ r u = y /\
                &0 < curve_ord l u f /\
                curve_place (k,l) h u' /\ r u' = y /\
                &0 < curve_ord l u' f
                ==> u = u') /\
        curve_place (k,l) h w /\ r w = y /\ &0 < curve_ord l w f
        ==> IMAGE s w = w`,
  REPEAT GEN_TAC THEN INTRO_TAC "sa ta st fl sf rs un pw rw ow" THEN
  REMOVE_THEN "un" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `w:B->bool`;
                   `f:B`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Classes fixed by a set of automorphisms above every class: if all but     *)
(* finitely many places of the target are images of fixed places.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_FIXED_LIFT =
  let deg_push = prove
   (`!k l k' l' (h:A->B) (h':C->D) (r:(B->bool)->(D->bool)) d.
          (!w. curve_place (k,l) h w
               ==> curve_place_degree (k',l') h' (r w) =
                   curve_place_degree (k,l) h w) /\
          d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w})
          ==> curve_divisor_degree (k',l') h' (frag_extend (frag_of o r) d) =
              curve_divisor_degree (k,l) h d`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
    MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
    REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
                CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB;
                CURVE_DIVISOR_DEGREE_OF; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]) in
  prove
 (`!k l (h:A->B) k' l' (h':C->D) (r:(B->bool)->(D->bool)) pm gam bad.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        curve_has_principal_divisors (k',l') h' /\
        (!w. curve_place (k,l) h w
             ==> curve_place (k',l') h' (r w) /\
                 curve_place_degree (k',l') h' (r w) =
                 curve_place_degree (k,l) h w) /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0
             ==> pm (right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {e | curve_divisor_degree (k,l) h e = &0}) d) =
                 right_coset
                  (free_abelian_group {w | curve_place (k',l') h' w})
                  (curve_principal_divisors (k',l') h' INTER
                   {e | curve_divisor_degree (k',l') h' e = &0})
                  (frag_extend (frag_of o r) d)) /\
        (!s. s IN gam
             ==> ring_automorphism l s /\
                 ?t. ring_automorphism k t /\
                     !c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        FINITE bad /\
        (!y. curve_place (k',l') h' y /\ ~(y IN bad)
             ==> ?w. curve_place (k,l) h w /\ r w = y /\
                     !s. s IN gam ==> IMAGE s w = w)
        ==> !x. x IN group_carrier(curve_pic0 (k',l') h')
                ==> ?c. c IN group_carrier(curve_pic0 (k,l) h) /\
                        pm c = x /\
                        !s. s IN gam
                            ==> IMAGE (frag_extend (frag_of o IMAGE s)) c =
                                c`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fe' pd rp pm ga fb li" THEN
  X_GEN_TAC `x:(D->bool)frag->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                 `x:(D->bool)frag->bool`; `bad:(D->bool)->bool`]
    CURVE_PIC0_AVOID_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(D->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "ed") (CONJUNCTS_THEN2 (LABEL_TAC "e0")
     (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "eb"))))) THEN
  REMOVE_THEN "li" (MP_TAC o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(D->bool)->(B->bool)` (LABEL_TAC "u")) THEN
  SUBGOAL_THEN
   `!y. y IN frag_support (d1:(D->bool)frag)
        ==> curve_place (k,l) (h:A->B) (u y) /\
            (r:(B->bool)->(D->bool)) (u y) = y /\
            !s. s IN gam ==> IMAGE s (u y) = u y`
  (LABEL_TAC "us") THENL
   [X_GEN_TAC `y:D->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "u" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "ed" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d0 = frag_extend (frag_of o (u:(D->bool)->(B->bool))) d1` THEN
  SUBGOAL_THEN
   `d0 IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  (LABEL_TAC "d0d") THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN EXPAND_TAC "d0" THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (u:(D->bool)->(B->bool)) (frag_support d1)` THEN
    REWRITE_TAC[FRAG_SUPPORT_EXTEND_OF_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o (r:(B->bool)->(D->bool))) d0 = d1`
  (LABEL_TAC "rd0") THENL
   [EXPAND_TAC "d0" THEN REWRITE_TAC[FRAG_EXTEND_COMPOSE] THEN
    GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `y:D->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) d0 = &0`
  (LABEL_TAC "d00") THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `r:(B->bool)->(D->bool)`;
                   `d0:(B->bool)frag`] deg_push) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  EXISTS_TAC
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {e | curve_divisor_degree (k,l) h e = &0}) d0` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "pm" (MP_TAC o SPEC `d0:(B->bool)frag`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    REMOVE_THEN "ga" (MP_TAC o SPEC `s:B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
      `d0:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN EXPAND_TAC "d0" THEN
    REWRITE_TAC[FRAG_EXTEND_COMPOSE] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `y:D->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_place_lift_fixed_saved_interface;;
type_invention_error := mg_place_lift_fixed_saved_tie;;
