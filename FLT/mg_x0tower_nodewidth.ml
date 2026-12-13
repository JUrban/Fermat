(* ========================================================================= *)
(* THE TOWER X_0(N l) OVER X_0(N) IN CHARACTERISTIC q: A SUPERSINGULAR PLACE *)
(* WITH TWO DIFFERENT RESTRICTIONS IS FULLY RAMIFIED OVER THE j-LINE.        *)
(*                                                                           *)
(* Let k be an algebraically closed field of characteristic q, N prime to    *)
(* q, l a prime other than q (it may divide N), and y' a supersingular       *)
(* place of X_0(N l) over k whose restrictions to X_0(N) along the           *)
(* inclusion and along the substitution f(q) -> f(q^l) are different. Then:  *)
(*  - X0NQ_TOWER_NODE_RAMIFICATION_J_EQ_JWIDTH_CHAR: the ramification index  *)
(*    of j at y' (place_ramification_j) is the width of the value of j at    *)
(*    y' (ec_jwidth_char: half the number of automorphisms of a curve with   *)
(*    that invariant);                                                       *)
(*  - X0NQ_TOWER_NODE_WIDTH_ONE: the width of y' (place_width_char) is 1;    *)
(*  - X0NQ_TOWER_NODE_WIDTHS: for the inclusion and for the substitution     *)
(*    the ramification index of the map at y' is the width of the            *)
(*    restriction of y';                                                     *)
(*  - X0NQ_TOWER_NODE_WIDTH: the statement for the inclusion alone.          *)
(*                                                                           *)
(* How the proof goes. Take a curve E0 over k with the invariant j(y'). The  *)
(* place y' belongs to a cyclic subgroup H of order N l of E0 such that      *)
(*   (ramification index of j at y') * (automorphisms of E0 that keep H)     *)
(*     = (automorphisms of E0),                                              *)
(* and such that the two restrictions of y' are equal as soon as the         *)
(* quotient of E0 by the part G of order l of H is isomorphic to E0 by a     *)
(* change of variables that carries the image of H to l H. An automorphism   *)
(* of E0 that keeps H and is neither the identity nor the negation gives     *)
(* such a change of variables (complex multiplication by an element of       *)
(* norm l that kills G). So here only the identity and the negation keep     *)
(* H, the stabilizer has two elements, and the ramification index of j at    *)
(* y' is half the number of automorphisms: the width of j(y'). The width of  *)
(* y' is the quotient of the two, and the ramification indices of the two    *)
(* maps times the width of y' are the widths of the restrictions             *)
(* (X0NQ_TOWER_NODE_RAMIFICATION of FLT/mg_x0tower_noderam.ml).              *)
(*                                                                           *)
(* The number of automorphisms of a curve over an algebraically closed       *)
(* field is EC_AUT_CARD_JWIDTH_CHAR of FLT/mg_x0moduli_base.ml. The          *)
(* subgroup H of a place with its two properties is                          *)
(* X0_TOWER_PLACE_RESTRICTIONS_EQ of FLT/mg_x0moduli_pair.ml; the            *)
(* change of variables of an extra automorphism is                           *)
(* EC_AUT_CYCLIC_SUBGROUP_QUOTIENT_ISOMORPHISM of                            *)
(* FLT/mg_ec_aut_cyclic_quotient.ml.                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0tower_nodewidth_saved_tie = !type_invention_error;;
(* The needs lines. The files of the tower come first (with them the         *)
(* covering vocabulary, whose files of glued curves must be read before      *)
(* ANT/number_field_places.ml). The line with priorities puts a file that    *)
(* FLT/mg_x0moduli_base.ml needs into the numeral priorities under           *)
(* which it has been read before.                                            *)
type_invention_error := false;;
needs "FLT/mg_x0tower_noderam.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_laurentsep.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_base.ml";;
type_invention_error := false;;
needs "FLT/mg_ec_aut_stabsub.ml";;
type_invention_error := false;;
(* The next needs line and the priorities in front of it make three files    *)
(* that FLT/mg_x0moduli_pair.ml brings be read under the order of the        *)
(* numeral priorities under which they have been read before.                *)
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/ecvredorder.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_pair.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "Elliptic/veluiso.ml";;
type_invention_error := false;;
needs "FLT/mg_ec_aut_cyclic_quotient.ml";;
type_invention_error := true;;

let mg_x0tower_nodewidth_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE RAMIFICATION OF j AT A SUPERSINGULAR PLACE WITH TWO RESTRICTIONS.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Only the identity and the negation keep the subgroup of the place, so     *)
(* the ramification index of j is half the number of automorphisms.          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_NODE_RAMIFICATION_J_EQ_JWIDTH_CHAR = prove
 (`!(k:A ring) q N l y'.
        field k /\ algebraically_closed_field k /\ prime q /\
        ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\ prime l /\
        ~(l = q) /\ y' IN ss_places q (N * l) k /\
        ~({c | c IN ring_carrier(x0_function_field k N) /\ c IN y'} =
          {c | c IN ring_carrier(x0_function_field k N) /\
               laurent_qexpand k l c IN y'})
        ==> place_ramification_j k (N * l) y' =
            ec_jwidth_char k q
             (curve_eval (k,x0_function_field k (N * l)) (laurent_const k) y'
                         (modular_jq k))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk ac pq ch n0 qn pl lq ssy ne" THEN
  SUBGOAL_THEN
   `~(l = 0) /\ ~(N * l = 0) /\
    ~(ring_of_num (k:A ring) (N * l) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_SIMP_TAC[MULT_EQ_0; PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME] THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  (* the place: j lies in it                                                 *)
  USE_THEN "ssy" (MP_TAC o
    REWRITE_RULE[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "py") (CONJUNCTS_THEN2
   (LABEL_TAC "dy") (CONJUNCTS_THEN2 (LABEL_TAC "afy")
     (LABEL_TAC "ssv")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * l`; `y':(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_PLACE_AFFINE_IFF_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jy") THEN
  (* a curve over k with the invariant of the place                          *)
  ABBREV_TAC
   `j0 = curve_eval (k,x0_function_field k (N * l)) (laurent_const k) y'
                    (modular_jq (k:A ring))` THEN
  SUBGOAL_THEN `(j0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "j0" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `j0:A`] EC_JINV_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `a3:A`
   (X_CHOOSE_THEN `a4:A` (X_CHOOSE_THEN `a6:A` STRIP_ASSUME_TAC))))) THEN
  (* the subgroup of the place                                               *)
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`; `l:num`;
    `y':(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      X0_TOWER_PLACE_RESTRICTIONS_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(A#A)option->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "hs") (CONJUNCTS_THEN2 (LABEL_TAC "hc")
     (CONJUNCTS_THEN2 (LABEL_TAC "hn") (CONJUNCTS_THEN2 (LABEL_TAC "prod")
       (LABEL_TAC "tow")))))) THEN
  (* an automorphism that keeps it is the identity or the negation           *)
  SUBGOAL_THEN
   `{c | c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
         IMAGE (ec_cov_point k c) H = (H:(A#A)option->bool)} HAS_SIZE 2`
  MP_TAC THENL
   [MATCH_MP_TAC EC_AUT_SUBGROUP_STABILIZER_HAS_SIZE_2 THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:A#A#A#A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `l:num`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `H:(A#A)option->bool`; `c:A#A#A#A`]
        EC_AUT_CYCLIC_SUBGROUP_QUOTIENT_ISOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A#A#A#A` MP_TAC) THEN
    DISCH_THEN(fun th -> USE_THEN "tow" (MP_TAC o C MATCH_MP th)) THEN
    USE_THEN "ne" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the count                                                               *)
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(fun th -> USE_THEN "prod" MP_TAC THEN
                       REWRITE_TAC[CONJUNCT2 th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_AUT_CARD_JWIDTH_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The width of the place is 1.                                              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_NODE_WIDTH_ONE = prove
 (`!(k:A ring) q N l y'.
        field k /\ algebraically_closed_field k /\ prime q /\
        ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\ prime l /\
        ~(l = q) /\ y' IN ss_places q (N * l) k /\
        ~({c | c IN ring_carrier(x0_function_field k N) /\ c IN y'} =
          {c | c IN ring_carrier(x0_function_field k N) /\
               laurent_qexpand k l c IN y'})
        ==> place_width_char k q (N * l) y' = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP X0NQ_TOWER_NODE_RAMIFICATION_J_EQ_JWIDTH_CHAR th) THEN
    MP_TAC(MATCH_MP X0NQ_TOWER_NODE_RAMIFICATION_DATA
            (end_itlist CONJ (butlast (CONJUNCTS th))))) THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[PLACE_WIDTH_CHAR] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MATCH_MP_TAC DIV_REFL THEN POP_ASSUM MP_TAC THEN ARITH_TAC);;

(* ========================================================================= *)
(* THE RAMIFICATION INDICES OF THE TWO MAPS ARE THE WIDTHS BELOW.            *)
(* ========================================================================= *)

let X0NQ_TOWER_NODE_WIDTHS = prove
 (`!(k:A ring) q N l y'.
        field k /\ algebraically_closed_field k /\ prime q /\
        ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\ prime l /\
        ~(l = q) /\ y' IN ss_places q (N * l) k /\
        ~({c | c IN ring_carrier(x0_function_field k N) /\ c IN y'} =
          {c | c IN ring_carrier(x0_function_field k N) /\
               laurent_qexpand k l c IN y'})
        ==> ramification_index
             (subring_generated (x0_function_field k N)
               {c | c IN ring_carrier(x0_function_field k N) /\ c IN y'},
              subring_generated (x0_function_field k (N * l)) y') I
             {z | z IN y' /\
                  (z = ring_0(x0_function_field k (N * l)) \/
                   ~(ring_inv(x0_function_field k (N * l)) z IN y'))} =
            place_width_char k q N
             {c | c IN ring_carrier(x0_function_field k N) /\ c IN y'} /\
            ramification_index
             (subring_generated (x0_function_field k N)
               {c | c IN ring_carrier(x0_function_field k N) /\
                    laurent_qexpand k l c IN y'},
              subring_generated (x0_function_field k (N * l)) y')
             (laurent_qexpand k l)
             {z | z IN y' /\
                  (z = ring_0(x0_function_field k (N * l)) \/
                   ~(ring_inv(x0_function_field k (N * l)) z IN y'))} =
            place_width_char k q N
             {c | c IN ring_carrier(x0_function_field k N) /\
                  laurent_qexpand k l c IN y'}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP X0NQ_TOWER_NODE_RAMIFICATION_J_EQ_JWIDTH_CHAR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_TOWER_NODE_WIDTH_ONE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`; `l:num`;
    `y':(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0NQ_TOWER_NODE_RAMIFICATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The statement for the inclusion alone: the ramification index of a        *)
(* supersingular place of X_0(N l) with two different restrictions over its  *)
(* restriction along the inclusion is the width of that restriction.         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_NODE_WIDTH = prove
 (`!(k:A ring) q N l y'.
        field k /\ algebraically_closed_field k /\ prime q /\
        ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\ prime l /\
        ~(l = q) /\ y' IN ss_places q (N * l) k /\
        ~({c | c IN ring_carrier(x0_function_field k N) /\ c IN y'} =
          {c | c IN ring_carrier(x0_function_field k N) /\
               laurent_qexpand k l c IN y'})
        ==> ramification_index
             (subring_generated (x0_function_field k N)
               {c | c IN ring_carrier(x0_function_field k N) /\ c IN y'},
              subring_generated (x0_function_field k (N * l)) y') I
             {z | z IN y' /\
                  (z = ring_0(x0_function_field k (N * l)) \/
                   ~(ring_inv(x0_function_field k (N * l)) z IN y'))} =
            place_width_char k q N
             {c | c IN ring_carrier(x0_function_field k N) /\ c IN y'}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP X0NQ_TOWER_NODE_WIDTHS));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0tower_nodewidth_saved_interface;;
type_invention_error := mg_x0tower_nodewidth_saved_tie;;
