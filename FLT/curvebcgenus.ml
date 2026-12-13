(* ========================================================================= *)
(* The genus of a curve l over an algebraically closed k does not change     *)
(* under a constant field extension l' = k'(l) with k' algebraically closed: *)
(* a lifted divisor with speciality index 0, the two inequalities and the    *)
(* equality of the genera, and the unique degree-0 lift of a degree-0        *)
(* divisor.                                                                  *)
(*                                                                           *)
(* The canonical lift (CURVE_BASE_CHANGE_CANONICAL_LIFT): the extension of   *)
(* places, Skolemized, is a map lp of places, injective, with the same       *)
(* orders on l and every place outside its image new. It preserves degrees   *)
(* of divisors (CURVE_BASE_CHANGE_LIFT_DEGREE: every place has degree 1 over *)
(* k and over k'), so with ell'(lp_* d) = ell(d) the Riemann-Roch formulas   *)
(* on l and l' (CURVE_GENUS_DIVISOR_FACTS_ALGCLOSED, from CURVE_GENUS_CURVE) *)
(* compare the genera: a lifted n P with index 0 on l' gives g' <= g, a d0   *)
(* of index 0 on l gives g <= g'.                                            *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them.               *)
(* ========================================================================= *)

needs "FLT/curvebcplaces.ml";;
needs "FLT/curvebcnewplaces.ml";;
needs "FLT/curveweil.ml";;

(* ------------------------------------------------------------------------- *)
(* Push-forwards of divisors along a map of places                           *)
(* ------------------------------------------------------------------------- *)

(* a map of places preserving place degrees preserves divisor degrees *)
let CURVE_DIVISOR_DEGREE_LIFT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (f:(B->bool)->(D->bool)) d.
        (!v. curve_place (k,l) h v
             ==> curve_place_degree (k',l') h' (f v) =
                 curve_place_degree (k,l) h v) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_divisor_degree (k',l') h'
              (frag_extend (\v. frag_of (f v)) d) =
            curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF;
              CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB;
              CURVE_DIVISOR_DEGREE_OF; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The canonical lift                                                        *)
(* ------------------------------------------------------------------------- *)

(* The places over the places of l define a lift lp: injective, with         *)
(* the same orders on l, and every place outside its image is new            *)
(* (internal; from CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED)              *)
let CURVE_BASE_CHANGE_CANONICAL_LIFT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_over (k,l) h
        ==> ?lp. (!P. curve_place (k,l) h P
                      ==> curve_place (k',l') h' (lp P)) /\
                 (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
                        ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
                 (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
                        lp P = lp Q ==> P = Q) /\
                 (!v. curve_place (k,l) h v
                      ==> {y | y IN ring_carrier l /\ j y IN lp v} = v) /\
                 (!w. curve_place (k',l') h' w /\
                      (!v. curve_place (k,l) h v ==> ~(lp v = w))
                      ==> (!v. curve_place (k,l) h v
                               ==> ~({y | y IN ring_carrier l /\ j y IN w} =
                                     v)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> ?w. curve_place (k',l') (h':C->D) w /\
                {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v /\
                (!f. f IN ring_carrier l
                     ==> curve_ord l' w (j f) = curve_ord l v f) /\
                !w'. curve_place (k',l') h' w' /\
                     {y | y IN ring_carrier l /\ j y IN w'} = v
                     ==> w' = w`
  MP_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
      CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)` (LABEL_TAC "lp") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `lp:(B->bool)->(D->bool)` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "lp" (MP_TAC o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`P:B->bool`; `f:B`] THEN STRIP_TAC THEN
    USE_THEN "lp" (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`P:B->bool`; `Q:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "lp" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    USE_THEN "lp" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) Q`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    USE_THEN "lp" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
    REWRITE_TAC[];
    X_GEN_TAC `w:D->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nw")) THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "nw" (MP_TAC o SPEC `v:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "lp" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      C MATCH_MP (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Degrees of lifted divisors                                                *)
(* ------------------------------------------------------------------------- *)

(* A lift of places preserves degrees of divisors (internal; all places      *)
(* have degree 1 over the algebraically closed k and k')                     *)
let CURVE_BASE_CHANGE_LIFT_DEGREE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w})
        ==> frag_extend (\v. frag_of (lp v)) d IN
            group_carrier
                (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h'
                (frag_extend (\v. frag_of (lp v)) d) =
            curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v ==> curve_place_degree (k,l) h v = 1`
  (LABEL_TAC "d1") THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_over (k,l) (h:A->B)` THEN REWRITE_TAC[curve_over] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w
        ==> curve_place_degree (k',l') h' w = 1`
  (LABEL_TAC "d1'") THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_over (k',l') (h':C->D)` THEN
    REWRITE_TAC[curve_over] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
                   `{v | curve_place (k,l) (h:A->B) v}`;
                   `{w | curve_place (k',l') (h':C->D) w}`;
                   `d:(B->bool)frag`] FRAG_EXTEND_FRAG_OF_IN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_LIFT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    USE_THEN "d1" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `curve_place (k,l) (h:A->B) v`)]) THEN
    USE_THEN "d1'" MATCH_MP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A lifted divisor with speciality index 0                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_SPECIALITY_ZERO_EXISTS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q)
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                curve_speciality_index (k',l') h'
                 (frag_extend (\v. frag_of (lp v)) d) = 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `finitely_generated_extension (k,l) (h:A->B) /\
    finitely_generated_extension (k',l') (h':C->D)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `?x. transcendental_over (k,l) (h:A->B) x /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
             I` THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      UNDISCH_TAC
       `?x. transcendental_over (k',l') (h':C->D) x /\
            finite_extension
             (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
             I` THEN
      DISCH_THEN(X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
      EXISTS_TAC `x:D` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT
    THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `P:B->bool` o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] CURVE_GENUS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT
    THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(D->bool)frag`
       STRIP_ASSUME_TAC))))] THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) ((lp:(B->bool)->(D->bool)) P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `g:int`;
                 `d0:(D->bool)frag`; `(lp:(B->bool)->(D->bool)) P`]
    CURVE_SPECIALITY_INDEX_MULTIPLE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `frag_cmul (&n) (frag_of (P:B->bool))` THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_CMUL; FRAG_EXTEND_OF] THEN
  MP_TAC(ISPECL [`{w | curve_place (k,l) (h:A->B) w}`; `frag_of(P:B->bool)`;
                 `frag_of(P:B->bool)`; `&n:int`]
    FREE_ABELIAN_GROUP_CLOSURE) THEN
  ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Degree-0 divisors lift uniquely: the theorem                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_DEGREE_ZERO_LIFT_UNIQUE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> ?!d'. d' IN group_carrier
                        (free_abelian_group {w | curve_place (k',l') h' w}) /\
                  curve_divisor_degree (k',l') h' d' = &0 /\
                  (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
                         {y | y IN ring_carrier l /\ j y IN w} = v
                         ==> dest_frag d' w = dest_frag d v) /\
                  (!w. curve_place (k',l') h' w /\
                       (!v. curve_place (k,l) h v
                            ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                       ==> dest_frag d' w = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> ?w. curve_place (k',l') (h':C->D) w /\
                {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v /\
                !w'. curve_place (k',l') h' w' /\
                     {y | y IN ring_carrier l /\ j y IN w'} = v
                     ==> w' = w`
  MP_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
      CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)` (LABEL_TAC "lp") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v ==> curve_place_degree (k,l) h v = 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_over (k,l) (h:A->B)` THEN REWRITE_TAC[curve_over] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w
        ==> curve_place_degree (k',l') h' w = 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_over (k',l') (h':C->D)` THEN
    REWRITE_TAC[curve_over] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. curve_place (k,l) (h:A->B) x /\ curve_place (k,l) h y /\
          (lp:(B->bool)->(D->bool)) x = lp y
          ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B->bool`; `y:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "lp" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) x`)) THEN
    USE_THEN "lp" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
      (ASSUME `curve_place (k,l) (h:A->B) y`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC
     `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
                     `{v | curve_place (k,l) (h:A->B) v}`;
                     `{w | curve_place (k',l') (h':C->D) w}`;
                     `d:(B->bool)frag`] FRAG_EXTEND_FRAG_OF_IN) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      USE_THEN "lp" (MP_TAC o CONJUNCT1 o C MATCH_MP
        (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
      REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                     `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_LIFT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
        USE_THEN "lp" (MP_TAC o CONJUNCT1 o C MATCH_MP
          (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`w:D->bool`; `v:B->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `w = (lp:(B->bool)->(D->bool)) v` SUBST1_TAC THENL
       [USE_THEN "lp" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o C MATCH_MP
          (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
                     `{v | curve_place (k,l) (h:A->B) v}`; `d:(B->bool)frag`;
                     `v:B->bool`] DEST_FRAG_EXTEND_FRAG_OF_INJ) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `w:D->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nw")) THEN
      MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
                     `{v | curve_place (k,l) (h:A->B) v}`; `d:(B->bool)frag`;
                     `w:D->bool`] DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REMOVE_THEN "nw" (MP_TAC o SPEC `v:B->bool`) THEN
      USE_THEN "lp" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
        (ASSUME `curve_place (k,l) (h:A->B) v`)) THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`d1:(D->bool)frag`; `d2:(D->bool)frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "v1") (LABEL_TAC "n1"))))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "v2") (LABEL_TAC "n2"))))) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `d1:(D->bool)frag`;
                   `d2:(D->bool)frag`] CURVE_DIVISOR_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->D) y IN w}`
    THENL
     [REMOVE_THEN "v1" (MP_TAC o SPECL
       [`w:D->bool`; `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`]) THEN
      REMOVE_THEN "v2" (MP_TAC o SPECL
       [`w:D->bool`; `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      SUBGOAL_THEN
       `!v. curve_place (k,l) (h:A->B) v
            ==> ~({y | y IN ring_carrier l /\ (j:B->D) y IN w} = v)`
      ASSUME_TAC THENL
       [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
        DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "n1" (MP_TAC o SPEC `w:D->bool`) THEN
      REMOVE_THEN "n2" (MP_TAC o SPEC `w:D->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The genus facts of curveweil.ml over an algebraically closed k            *)
(* ------------------------------------------------------------------------- *)

(* For l finite over k(x), k algebraically closed: a divisor d0 with         *)
(* ell(d0) = deg d0 + 1 - g, and for every divisor d, L(d) is                *)
(* finite-dimensional and i(d) = ell(d) - (deg d + 1 - g)                    *)
let CURVE_GENUS_DIVISOR_FACTS_ALGCLOSED = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\ field_extension (k,l) h /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I)
        ==> (?d0. d0 IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                  finitely_generated_module k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h d0)) /\
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d0))) =
                  curve_divisor_degree (k,l) h d0 + &1 -
                  &(curve_genus (k,l) h)) /\
            (!d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w})
                 ==> finitely_generated_module k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d)) /\
                     &(curve_speciality_index (k,l) h d) =
                     &(module_dimension k
                        (submodule_generated k (algebra_module (k,l) h)
                          (curve_lspace (k,l) h d))) -
                     (curve_divisor_degree (k,l) h d + &1 -
                      &(curve_genus (k,l) h)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `curve_over (k,l) (h:A->B) /\ finitely_generated_extension (k,l) h /\
    curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
    perfect_field k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_OVER_ALGCLOSED_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
      EXISTS_TAC `x:B` THEN ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
      MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC) (LABEL_TAC "idx")) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `curve_divisor_degree (k,l) (h:A->B) d0 -
      &(module_dimension k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0))) =
      &(curve_genus (k,l) h) - &1` THEN
    INT_ARITH_TAC;
    X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_OVER_LSPACE_FINITE THEN EXISTS_TAC `x:B` THEN
      ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
      REMOVE_THEN "idx" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;

(* ------------------------------------------------------------------------- *)
(* The genus theorems                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_GENUS_LE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h'
        ==> curve_genus (k',l') h' <= curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_GENUS_DIVISOR_FACTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rl" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
    CURVE_GENUS_DIVISOR_FACTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rl'" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->D->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `lp:(B->bool)->D->bool`]
    CURVE_BASE_CHANGE_SPECIALITY_ZERO_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `lp:(B->bool)->D->bool`; `d:(B->bool)frag`]
    CURVE_BASE_CHANGE_LIFT_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "rl" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ia")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `lp:(B->bool)->D->bool`; `d:(B->bool)frag`]
    CURVE_BASE_CHANGE_ELL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "rl'" (MP_TAC o SPEC
   `frag_extend (\v. frag_of ((lp:(B->bool)->D->bool) v))
                (d:(B->bool)frag)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REMOVE_THEN "ia" (fun th ->
    MP_TAC th THEN MP_TAC(SPEC (rand(lhs(concl th))) INT_POS)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC);;

let CURVE_BASE_CHANGE_GENUS_GE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h'
        ==> curve_genus (k,l) h <= curve_genus (k',l') h'`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_GENUS_DIVISOR_FACTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ia"))) o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
    CURVE_GENUS_DIVISOR_FACTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rl'" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->D->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `lp:(B->bool)->D->bool`; `d:(B->bool)frag`]
    CURVE_BASE_CHANGE_LIFT_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `lp:(B->bool)->D->bool`; `d:(B->bool)frag`]
    CURVE_BASE_CHANGE_ELL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "rl'" (MP_TAC o SPEC
   `frag_extend (\v. frag_of ((lp:(B->bool)->D->bool) v))
                (d:(B->bool)frag)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let th' = CONJUNCT2 th in
    MP_TAC th' THEN MP_TAC(SPEC (rand(lhs(concl th'))) INT_POS)) THEN
  REMOVE_THEN "ia" MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC);;

let CURVE_BASE_CHANGE_GENUS_EQ = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h'
        ==> curve_genus (k',l') h' = curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `(m:num) <= n /\ n <= m ==> m = n`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
      CURVE_BASE_CHANGE_GENUS_LE);
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
      CURVE_BASE_CHANGE_GENUS_GE)] THEN
  ASM_REWRITE_TAC[]);;
