(* ========================================================================= *)
(* THE SIZE OF AN ORTHOGONAL COMPLEMENT FOR THE WEIL PAIRING.                *)
(*                                                                           *)
(* Let l be the function field of a curve over an algebraically closed field *)
(* k of characteristic 0, J = curve_pic0 (k,l) h, n a nonzero number, J[n]   *)
(* the classes killed by n, and e a divisorial Weil pairing of the level n   *)
(* (curve_divisorial_weil_pairing, FLT/curveweilpair.ml). For a              *)
(* subgroup f of J[n] the orthogonal of f is the set of the u in J[n] with   *)
(* e u a = 1 for all a in f. The file proves                                 *)
(*                                                                           *)
(*      CARD J[n] <= CARD f * CARD (the orthogonal of f)                     *)
(*                                                                           *)
(* when k has an element of multiplicative order n (CURVE_WEIL_ORTHOGONAL_   *)
(* CARD_LE), and for every prime power n = p^j (CURVE_WEIL_ORTHOGONAL_PRIME_ *)
(* POWER_CARD_LE; the element of order p^j is taken from FLT/                *)
(* primroottower.ml).                                                        *)
(*                                                                           *)
(* How the proof goes. The general statement is on two finite groups G, H    *)
(* and a map e : G -> H -> r into a ring that is multiplicative in each      *)
(* argument and has its values among the powers of an element zeta of        *)
(* multiplicative order n (GROUP_ROOT_PAIRING_KERNEL_CARD_LE): the exponents *)
(* q x a with e x a = zeta^(q x a) are additive modulo n in each argument,   *)
(* so CARD_LE_MUL_CARD_INT_PAIRING_KERNEL of FLT/                            *)
(* reducedtorsionbound2.ml bounds CARD G by CARD H times the number of the   *)
(* x with q x a = 0 modulo n for all a, and for these e x a = 1. For the     *)
(* Weil pairing the values on J[n] are powers of zeta by                     *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_POW_EXISTS of FLT/                     *)
(* curvetatepair.ml.                                                         *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/mg_weil_orth.ml           the file of the orthogonal                *)
(*                                      complements; it brings               *)
(*                                      FLT/curvetatepair.ml                 *)
(*   FLT/primroottower.ml          ALGEBRAICALLY_CLOSED_FIELD_               *)
(*                                      PRIMITIVE_ROOT_TOWER                 *)
(*   FLT/reducedtorsionbound2.ml   CARD_LE_MUL_CARD_INT_PAIRING_KERNEL       *)
(* Three lines stand for the order only (FLT/finitefreemodule.ml,            *)
(* FLT/restrictscalars.ml, FLT/exterior.ml: files that the last              *)
(* line reads), and the numeral priorities are set before three lines, so    *)
(* that every file is read under priorities under which files that need it   *)
(* read it. The file pins the numeral priorities after its needs lines and   *)
(* restores the interface and the type invention flag at its end.            *)
(* ========================================================================= *)

let mg_weil_card_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_weil_orth.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/primroottower.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/finitefreemodule.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/restrictscalars.ml";;
type_invention_error := false;;
needs "FLT/exterior.ml";;
type_invention_error := false;;
needs "FLT/reducedtorsionbound2.ml";;
type_invention_error := true;;

let mg_weil_card_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* A PAIRING INTO THE POWERS OF AN ELEMENT OF FINITE ORDER.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two finite groups G, H (H abelian) and a map e into a ring that is        *)
(* multiplicative in each argument, with values among the powers of an       *)
(* element zeta of multiplicative order n: G has at most CARD H times as     *)
(* many elements as the left kernel of e.                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_ROOT_PAIRING_KERNEL_CARD_LE = prove
 (`!(G:A group) (H:B group) (r:C ring) (e:A->B->C) zeta n.
        ~(n = 0) /\ abelian_group H /\
        FINITE(group_carrier G) /\ FINITE(group_carrier H) /\
        zeta IN ring_carrier r /\ ring_order r zeta = n /\
        (!x a. x IN group_carrier G /\ a IN group_carrier H
               ==> ?i. ring_pow r zeta i = e x a) /\
        (!x a b. x IN group_carrier G /\ a IN group_carrier H /\
                 b IN group_carrier H
                 ==> e x (group_mul H a b) = ring_mul r (e x a) (e x b)) /\
        (!x y a. x IN group_carrier G /\ y IN group_carrier G /\
                 a IN group_carrier H
                 ==> e (group_mul G x y) a = ring_mul r (e x a) (e y a))
        ==> CARD(group_carrier G) <=
            CARD(group_carrier H) *
            CARD {x | x IN group_carrier G /\
                      !a. a IN group_carrier H ==> e x a = ring_1 r}`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz ab fg fh zc zo pw mr ml" THEN
  ABBREV_TAC
   `q = \(x:A) (a:B). (&(@i. ring_pow r (zeta:C) i = e x a)):int` THEN
  SUBGOAL_THEN
   `!(x:A) (a:B).
        x IN group_carrier G /\ a IN group_carrier H
        ==> ?i. (q x a:int) = &i /\ ring_pow r (zeta:C) i = e x a`
  (LABEL_TAC "qs") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "q" THEN REWRITE_TAC[] THEN
    EXISTS_TAC `@i. ring_pow r (zeta:C) i = (e:A->B->C) x a` THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "pw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `q:A->B->int`; `n:num`]
    CARD_LE_MUL_CARD_INT_PAIRING_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A`; `a:B`; `b:B`] THEN STRIP_TAC THEN
      REMOVE_THEN "qs" (fun th ->
        MP_TAC(SPECL [`x:A`; `group_mul H (a:B) b`] th) THEN
        MP_TAC(SPECL [`x:A`; `b:B`] th) THEN
        MP_TAC(SPECL [`x:A`; `a:B`] th));
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `a:B`] THEN STRIP_TAC THEN
      REMOVE_THEN "qs" (fun th ->
        MP_TAC(SPECL [`group_mul G (x:A) y`; `a:B`] th) THEN
        MP_TAC(SPECL [`y:A`; `a:B`] th) THEN
        MP_TAC(SPECL [`x:A`; `a:B`] th))] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `i1:num`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `i2:num`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `i3:num`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; GSYM num_congruent] THEN
    MP_TAC(ISPECL [`r:C ring`; `zeta:C`; `i3:num`; `i1 + i2:num`]
      RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_POW_ADD];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
    REWRITE_TAC[th]) THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REMOVE_THEN "qs" (MP_TAC o SPECL [`x:A`; `a:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    REMOVE_THEN "ker" (MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM num_congruent] THEN
    ASM_SIMP_TAC[RING_POW_EQ_1] THEN CONV_TAC NUMBER_RULE;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(G:A group)` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* ========================================================================= *)
(* THE ORTHOGONAL OF A SUBGROUP OF J[n] FOR THE WEIL PAIRING.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subgroup f of J[n] is finite, and J[n] has at most CARD f times as many *)
(* elements as the orthogonal of f, when k has an element of multiplicative  *)
(* order n.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_CARD_LE = prove
 (`!k l (h:A->B) n e f zeta.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        zeta IN ring_carrier k /\ ring_order k zeta = n /\
        f subgroup_of curve_pic0 (k,l) h /\
        (!a. a IN f
             ==> group_pow (curve_pic0 (k,l) h) a n =
                 group_id(curve_pic0 (k,l) h))
        ==> FINITE f /\
            CARD {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                      group_pow (curve_pic0 (k,l) h) x n =
                      group_id(curve_pic0 (k,l) h)} <=
            CARD f *
            CARD {u | u IN group_carrier(curve_pic0 (k,l) h) /\
                      group_pow (curve_pic0 (k,l) h) u n =
                      group_id(curve_pic0 (k,l) h) /\
                      !a. a IN f ==> e u a = ring_1 k}`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let x = `x:(B->bool)frag->bool` and y = `y:(B->bool)frag->bool`
  and a = `a:(B->bool)frag->bool` and b = `b:(B->bool)frag->bool` in
  let tset =
   `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h)}` in
  let at tm = subst [tset,`t:((B->bool)frag->bool)->bool`] tm in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac chz fex ex co nz pe zc zo fs ft" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   (at `(t:((B->bool)frag->bool)->bool) subgroup_of
        curve_pic0 (k:A ring,l:B ring) (h:A->B)`)
  (LABEL_TAC "ts") THENL
   [MATCH_MP_TAC CURVE_PIC0_TORSION_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (at `FINITE(t:((B->bool)frag->bool)->bool)`)
  (LABEL_TAC "tf") THENL
   [USE_THEN "ex" (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CURVE_PIC0_TORSION_FINITE THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN f
        ==> a IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
            group_pow (curve_pic0 (k,l) h) a n =
            group_id(curve_pic0 (k,l) h)`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC a THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "fs" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "ft" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(f:((B->bool)frag->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC tset THEN
    USE_THEN "tf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [at `subgroup_generated (curve_pic0 (k:A ring,l:B ring) (h:A->B))
          (t:((B->bool)frag->bool)->bool)`;
    `subgroup_generated (curve_pic0 (k:A ring,l:B ring) (h:A->B))
       (f:((B->bool)frag->bool)->bool)`;
    `k:A ring`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `zeta:A`; `n:num`]
   GROUP_ROOT_PAIRING_KERNEL_CARD_LE) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  USE_THEN "ts" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  USE_THEN "fs" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_CURVE_PIC0] THEN
  USE_THEN "tf" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [x; a] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [x; a; `zeta:A`])
      CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_POW_EXISTS) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [x; a; b] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [x; a; b])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [x; y; a] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [x; y; a])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same at a prime power level: an algebraically closed field of         *)
(* characteristic 0 has an element of multiplicative order p^j.              *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_PRIME_POWER_CARD_LE = prove
 (`!k l (h:A->B) p j e f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ prime p /\
        curve_divisorial_weil_pairing (k,l) h (p EXP j) e /\
        f subgroup_of curve_pic0 (k,l) h /\
        (!a. a IN f
             ==> group_pow (curve_pic0 (k,l) h) a (p EXP j) =
                 group_id(curve_pic0 (k,l) h))
        ==> FINITE f /\
            CARD {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                      group_pow (curve_pic0 (k,l) h) x (p EXP j) =
                      group_id(curve_pic0 (k,l) h)} <=
            CARD f *
            CARD {u | u IN group_carrier(curve_pic0 (k,l) h) /\
                      group_pow (curve_pic0 (k,l) h) u (p EXP j) =
                      group_id(curve_pic0 (k,l) h) /\
                      !a. a IN f ==> e u a = ring_1 k}`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac chz fex ex co pp pe fs ft" THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_TOWER) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:num->A` (ASSUME_TAC o CONJUNCT1)) THEN
  MATCH_MP_TAC CURVE_WEIL_ORTHOGONAL_CARD_LE THEN
  EXISTS_TAC `(zt:num->A) j` THEN ASM_REWRITE_TAC[EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_weil_card_saved_interface;;
type_invention_error := mg_weil_card_saved_tie;;
