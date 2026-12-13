(* ========================================================================= *)
(* The Frey curve at p with a Galois-stable line, and Serre's observation.   *)
(*                                                                           *)
(*   at p !| abc a stable line forces p !| a_p, hence an integral p-torsion  *)
(*   point and a proper subgroup absorbing inertia                           *)
(*   (FREY_TORSION_INTEGRAL_GOOD, FREY_TORSION_INTEGRAL_STABLE_LINE,         *)
(*   FREY_INERTIA_FILTRATION_GOOD)                                           *)
(*   inertia at p is trivial on a stable line N or on E[p]/N, at one place   *)
(*   and then uniformly (FREY_INERTIA_SUBMODULE_OR_QUOTIENT_AT,              *)
(*   FREY_INERTIA_SUBMODULE_OR_QUOTIENT)                                     *)
(*   Serre's observation: the Galois group fixes N or acts trivially on      *)
(*   E[p]/N (FREY_STABLE_FIXED_OR_COFIXED)                                   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultline.ml";;
needs "Elliptic/ecordinary.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecfreyp_iface = !the_interface;;
let ellport_ecfreyp_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Good p: integral p-torsion and the inertia filtration.                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Frey curve at its exponent p when p does not divide abc: good         *)
(* reduction at the odd prime p.                                             *)
(* ------------------------------------------------------------------------- *)

let FGD_FREY_GOOD = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        ~((&p:int) divides (a * b * c))
        ==> ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            prime p /\ ~(p = 2) /\
            ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime p /\ 5 <= p` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `frey_package (a,b,c,p)` THEN SIMP_TAC[frey_package];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                  `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [UNDISCH_TAC `5 <= (p:num)` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `p:num`]
    FREY_CURVE_INT_DISC_DIVIDES) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A p-torsion point with integral x at a place over p !| abc.               *)
(* ------------------------------------------------------------------------- *)

let FREY_TORSION_INTEGRAL_GOOD = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        ~((&p:int) divides (a * b * c)) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        valuation_lies_over k (v,m) p
        ==> ?x y. SOME(x,y) IN
                  ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p /\
                  x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FGD_FREY_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `N:(A#A)option->bool`]
    EC_STABLE_LINE_ORDINARY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_TORSION_INTEGRAL_ORDINARY) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same at every place over p, by cases on p | abc.                      *)
(* ------------------------------------------------------------------------- *)

let FREY_TORSION_INTEGRAL_STABLE_LINE = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        valuation_lies_over k (v,m) p
        ==> ?x y. SOME(x,y) IN
                  ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p /\
                  x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(&p:int) divides (a * b * c)` THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                         `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                         `v:A->bool`; `m:A->bool`]
      FREY_TORSION_INTEGRAL_DVD_ABC) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                         `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                         `N:(A#A)option->bool`; `v:A->bool`; `m:A->bool`]
      FREY_TORSION_INTEGRAL_GOOD) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At p !| abc a proper subgroup of E[p] absorbs the inertia displacements   *)
(* g R - R (the good ordinary case).                                         *)
(* ------------------------------------------------------------------------- *)

let FREY_INERTIA_FILTRATION_GOOD = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        ~((&p:int) divides (a * b * c)) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        valuation_lies_over k (v,m) p
        ==> ?M. M subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                M SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p /\
                ~(M = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p) /\
                !g R. g IN group_carrier
                            (inertia_group (subfield_generated k {},k)
                              I (subring_generated k v) m) /\
                      R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p
                      ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                           (ec_map g R)
                           (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) R) IN M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FGD_FREY_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_GALOIS_ORDINARY_LINE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                       `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                       `N:(A#A)option->bool`; `v:A->bool`; `m:A->bool`]
    FREY_TORSION_INTEGRAL_GOOD) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Serre's observation.                                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* SER part 1: subgroups of a group t of order p^2 (p prime).                *)
(* ------------------------------------------------------------------------- *)

(* A proper subgroup h of t with an element other than 1 has p elements.     *)

let SER_SUBGROUP_CARD_PRIME = prove
 (`!G (h:A->bool) t x p.
        h subgroup_of G /\ t subgroup_of G /\ h SUBSET t /\
        FINITE t /\ CARD t = p EXP 2 /\ prime p /\ ~(h = t) /\
        x IN h /\ ~(x = group_id G)
        ==> FINITE h /\ CARD h = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `CARD(h:A->bool) = 1 \/ CARD h = p \/ CARD h = p EXP 2`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (t:A->bool)`; `h:A->bool`]
      LAGRANGE_THEOREM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                 DIVIDES_PRIMEPOW] THEN
    REWRITE_TAC[ARITH_RULE `(i:num) <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[EXP; EXP_1];
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [UNDISCH_TAC `~(x:A = group_id G)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN `{group_id G:A} = h` (fun th ->
      UNDISCH_TAC `(x:A) IN h` THEN REWRITE_TAC[GSYM th; IN_SING]) THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[SING_SUBSET; CARD_SING] THEN
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `~(h:A->bool = t)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]]);;

(* Two proper subgroups of t sharing an element other than 1 are equal.     *)

let SER_SUBGROUP_LINES_EQ = prove
 (`!G (N:A->bool) M t x p.
        N subgroup_of G /\ M subgroup_of G /\ t subgroup_of G /\
        N SUBSET t /\ M SUBSET t /\ FINITE t /\ CARD t = p EXP 2 /\
        prime p /\ ~(N = t) /\ ~(M = t) /\
        x IN N /\ x IN M /\ ~(x = group_id G)
        ==> N = M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `N:A->bool`; `t:A->bool`; `x:A`; `p:num`]
    SER_SUBGROUP_CARD_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `M:A->bool`; `t:A->bool`; `x:A`; `p:num`]
    SER_SUBGROUP_CARD_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `N INTER M:A->bool`; `t:A->bool`; `x:A`;
                 `p:num`] SER_SUBGROUP_CARD_PRIME) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; IN_INTER] THEN
    MAP_EVERY UNDISCH_TAC
     [`(N:A->bool) SUBSET t`; `~(N:A->bool = t)`] THEN
    SET_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `N INTER M:A->bool = N /\ N INTER M = M` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    SET_TAC[]]);;

(* With a proper subgroup M of t absorbing the displacements act g R - R    *)
(* of R in t, a proper subgroup N of t stable under the action is M (and     *)
(* absorbs them) or meets M in 1 (and is fixed pointwise).                   *)

let SER_LINE_ALTERNATIVE = prove
 (`!G (N:A->bool) M t p (J:B->bool) act.
        N subgroup_of G /\ M subgroup_of G /\ t subgroup_of G /\
        N SUBSET t /\ M SUBSET t /\ FINITE t /\ CARD t = p EXP 2 /\
        prime p /\ ~(N = t) /\ ~(M = t) /\
        (!g R. g IN J /\ R IN N ==> act g R IN N) /\
        (!g R. g IN J /\ R IN t
               ==> group_mul G (act g R) (group_inv G R) IN M)
        ==> (!g R. g IN J /\ R IN N ==> act g R = R) \/
            (!g R. g IN J /\ R IN t
                   ==> group_mul G (act g R) (group_inv G R) IN N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "stab") (LABEL_TAC "disp")))))))))))) THEN
  ASM_CASES_TAC `N:A->bool = M` THENL
   [DISJ2_TAC THEN UNDISCH_TAC `N:A->bool = M` THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "disp" ACCEPT_TAC;
    DISJ1_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:B`; `R:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(R:A) IN t` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:B->A->A) g R IN N` ASSUME_TAC THENL
   [USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(R:A) IN group_carrier G /\ (act:B->A->A) g R IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((act:B->A->A) g R) (group_inv G R) = group_id G`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[GSYM group_div; GROUP_DIV_EQ_ID]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~(N:A->bool = M)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SER_SUBGROUP_LINES_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`G:A group`; `t:A->bool`;
    `group_mul G ((act:B->A->A) g R) (group_inv G R)`; `p:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV];
    USE_THEN "disp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* SER part 2: Serre's observation at one place over p.                      *)
(* ------------------------------------------------------------------------- *)

(* E[p] of an integral model over Q-bar: a subgroup with p^2 points.        *)

let SER_EC_TORS_FACTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p
        ==> ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) p subgroup_of
            ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) /\
            FINITE (ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p) /\
            CARD (ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p) = p EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[GSYM ec_tors; DIVIDES_ZERO; PRIME_IMP_NZ]);;

(* The line alternative for E[p] of an integral model.                       *)

let SER_EC_LINE_ALTERNATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p N M (J:(A->A)->bool).
        algebraically_closed_field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        M subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        M SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(M = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN J /\ R IN N ==> ec_map g R IN N) /\
        (!g R. g IN J /\
               R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p
               ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map g R)
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R) IN M)
        ==> (!g R. g IN J /\ R IN N ==> ec_map g R = R) \/
            (!g R. g IN J /\
                   R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p
                   ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                        (ec_map g R)
                        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`] SER_EC_TORS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                 ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
      `N:(A#A)option->bool`; `M:(A#A)option->bool`;
      `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p`;
      `p:num`; `J:(A->A)->bool`;
      `ec_map:(A->A)->(A#A)option->(A#A)option`]
     SER_LINE_ALTERNATIVE) THEN
    REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

let FREY_INERTIA_SUBMODULE_OR_QUOTIENT_AT = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        valuation_lies_over k (v,m) p
        ==> (!g R. g IN group_carrier
                         (inertia_group (subfield_generated k {},k)
                           I (subring_generated k v) m) /\
                   R IN N
                   ==> ec_map g R = R) \/
            (!g R. g IN group_carrier
                         (inertia_group (subfield_generated k {},k)
                           I (subring_generated k v) m) /\
                   R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p
                   ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                        (ec_map g R)
                        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier
                (inertia_group (subfield_generated k {},k)
                  I (subring_generated k v) m) /\
          R IN N
          ==> ec_map g R IN (N:(A#A)option->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QGD_INERTIA_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated k (v:A->bool)`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. M subgroup_of ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        M SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p /\
        ~(M = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,
                       ring_of_int k A6) p) /\
        !g R. g IN group_carrier
                    (inertia_group (subfield_generated k {},k)
                      I (subring_generated k v) m) /\
              R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) p
              ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)
                   (ec_map g R)
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) R) IN M`
  (X_CHOOSE_THEN `M:(A#A)option->bool` STRIP_ASSUME_TAC) THENL
   [ASM_CASES_TAC `(&p:int) divides (a * b * c)` THENL
     [MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                     `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `v:A->bool`; `m:A->bool`]
        FREY_INERTIA_FILTRATION_DVD_ABC);
      MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                     `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `N:(A#A)option->bool`; `v:A->bool`; `m:A->bool`]
        FREY_INERTIA_FILTRATION_GOOD)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SER_EC_LINE_ALTERNATIVE THEN
  EXISTS_TAC `M:(A#A)option->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* SER part 3: the alternative is the same at every place over p.            *)
(* ------------------------------------------------------------------------- *)

(* Q-bar has a place over every prime.                                       *)

let SER_PLACE_EXISTS = prove
 (`!(k:A ring) p.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> ?v m. valuation_lies_over k (v,m) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_VALUATION_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]);;

(* Inertia groups at two places over p are conjugate in the Galois group.    *)

let SER_INERTIA_CONJUGATE = prove
 (`!(k:A ring) p v m v' m' g'.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_lies_over k (v,m) p /\ valuation_lies_over k (v',m') p /\
        g' IN group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v') m')
        ==> ?f g. f IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  g IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m) /\
                  g' = f o g o inverse f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`; `f:A->A`]
    INERTIA_GROUP_VALUATION_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `g' IN group_carrier
          (inertia_group(subfield_generated k {},k) (I:A->A)
             (subring_generated k v') m')` THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`f:A->A`; `g:A->A`] THEN ASM_REWRITE_TAC[]);;

(* An endomorphism a of G maps x y^-1 to a(x) a(y)^-1.                       *)

let SER_GROUP_HOM_DISPLACEMENT = prove
 (`!G (a:A->A) x y.
        group_homomorphism(G,G) a /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> a (group_mul G x (group_inv G y)) =
            group_mul G (a x) (group_inv G (a y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `a:A->A`]
    GROUP_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `a:A->A`]
    GROUP_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* The same for the action of the Galois group on an integral model.         *)

let SER_EC_MAP_DISPLACEMENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 f P Q.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        f IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        P IN group_carrier
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)) /\
        Q IN group_carrier
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6))
        ==> ec_map f
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               P
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) Q)) =
            ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (ec_map f P)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (ec_map f Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `f:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
               ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
    `ec_map (f:A->A)`; `P:(A#A)option`; `Q:(A#A)option`]
   SER_GROUP_HOM_DISPLACEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* Conjugation f g f^-1 keeps "g fixes N" and "g is trivial on E[p]/N".      *)

let SER_EC_CONJ = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p N f g.
        field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        f IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ((!R. R IN N ==> ec_map g R = R)
             ==> !R. R IN N ==> ec_map (f o g o inverse f) R = R) /\
            ((!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p
                  ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                       (ec_map g R)
                       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) R) IN N)
             ==> !R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p
                     ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                          (ec_map (f o g o inverse f) R)
                          (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) R) IN N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `inverse f IN group_carrier
                  (galois_group(subfield_generated k {},k)
                     (I:A->A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated k {},k) (I:A->A)`;
      `f:A->A`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!S:(A#A)option. ec_map f (ec_map (inverse (f:A->A)) S) = S`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(f:A->A) o inverse f = I` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group(subfield_generated k {},k) (I:A->A)`;
        `f:A->A`] GROUP_MUL_RINV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ASM_REWRITE_TAC[EC_MAP_COMPOSE] THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; I_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S:(A#A)option. ec_map ((f:A->A) o (g:A->A) o inverse f) S =
                    ec_map f (ec_map g (ec_map (inverse f) S))`
  ASSUME_TAC THENL [REWRITE_TAC[EC_MAP_COMPOSE; o_ASSOC]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ec_map (inverse (f:A->A)) (R:(A#A)option) IN N`
    ASSUME_TAC THENL
     [USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dispv") THEN X_GEN_TAC `R:(A#A)option` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) p SUBSET
    group_carrier
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6))`
  (LABEL_TAC "sub") THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    MATCH_MP_TAC EC_TORS_SUBGROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (inverse (f:A->A)) (R:(A#A)option) IN
    ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ORA_GALOIS_TORS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (g:A->A) (ec_map (inverse (f:A->A)) (R:(A#A)option)) IN
    ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ORA_GALOIS_TORS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
     (ec_map ((f:A->A) o (g:A->A) o inverse f) R)
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R) =
    ec_map f
     (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
       (ec_map g (ec_map (inverse f) R))
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
         (ec_map (inverse f) (R:(A#A)option))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `f:A->A`;
                   `ec_map (g:A->A) (ec_map (inverse (f:A->A))
                                             (R:(A#A)option))`;
                   `ec_map (inverse (f:A->A)) (R:(A#A)option)`]
      SER_EC_MAP_DISPLACEMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dispv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Transfer of either alternative from the place (v0,m0) to (v,m).           *)

let SER_EC_CONJ_PLACE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p N v0 m0 v m g'.
        field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        valuation_lies_over k (v0,m0) p /\ valuation_lies_over k (v,m) p /\
        g' IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ((!g R. g IN group_carrier
                          (inertia_group (subfield_generated k {},k)
                            I (subring_generated k v0) m0) /\
                    R IN N
                    ==> ec_map g R = R)
             ==> !R. R IN N ==> ec_map g' R = R) /\
            ((!g R. g IN group_carrier
                          (inertia_group (subfield_generated k {},k)
                            I (subring_generated k v0) m0) /\
                    R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p
                    ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                         (ec_map g R)
                         (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) R) IN N)
             ==> !R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p
                     ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                          (ec_map g' R)
                          (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v0:A->bool`; `m0:A->bool`;
                 `v:A->bool`; `m:A->bool`; `g':A->A`]
    SER_INERTIA_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` (X_CHOOSE_THEN `g:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST1_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `N:(A#A)option->bool`; `f:A->A`;
                 `g:A->A`] SER_EC_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QGD_INERTIA_GALOIS THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated k (v0:A->bool)`; `m0:A->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ca") (LABEL_TAC "cb"))] THEN
  CONJ_TAC THEN DISCH_THEN(LABEL_TAC "one") THENL
   [REMOVE_THEN "ca" MATCH_MP_TAC; REMOVE_THEN "cb" MATCH_MP_TAC] THEN
  X_GEN_TAC `S:(A#A)option` THEN DISCH_TAC THEN
  USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let FREY_INERTIA_SUBMODULE_OR_QUOTIENT = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N)
        ==> (!v m g R. valuation_lies_over k (v,m) p /\
                       g IN group_carrier
                             (inertia_group (subfield_generated k {},
                                             k) I (subring_generated k v) m) /\
                       R IN N
                       ==> ec_map g R = R) \/
            (!v m g R. valuation_lies_over k (v,m) p /\
                       g IN group_carrier
                             (inertia_group (subfield_generated k {},
                                             k) I (subring_generated k v) m) /\
                       R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) p
                       ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)
                            (ec_map g R)
                            (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] SER_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_TAC `m0:A->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                 `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `N:(A#A)option->bool`; `v0:A->bool`; `m0:A->bool`]
    FREY_INERTIA_SUBMODULE_OR_QUOTIENT_AT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> d) ==> a \/ b ==> c \/ d`) THEN
  CONJ_TAC THEN DISCH_THEN(LABEL_TAC "one") THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `g':A->A`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `N:(A#A)option->bool`; `v0:A->bool`;
                 `m0:A->bool`; `v:A->bool`; `m:A->bool`; `g':A->A`]
    SER_EC_CONJ_PLACE) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ca") (LABEL_TAC "cb")) THENL
   [REMOVE_THEN "ca" (fun th -> USE_THEN "one" (MP_TAC o MATCH_MP th));
    REMOVE_THEN "cb" (fun th -> USE_THEN "one" (MP_TAC o MATCH_MP th))] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* SER part 4: inertia at every prime, and the Galois group.                 *)
(* ------------------------------------------------------------------------- *)

(* R - R lies in every subgroup.                                             *)

let SER_EC_SUB_SELF = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n N R.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n
        ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             R
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R) IN N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
     R
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R) = NONE`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `R:(A#A)option`; `R:(A#A)option`]
      EC_ADD_NEG_EQ_NONE) THEN
    REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    MP_TAC(ISPECL
     [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                 ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
      `N:(A#A)option->bool`] IN_SUBGROUP_ID) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* If inertia over p fixes N, inertia at every prime does.                   *)

let SER_FREY_FIXED_ALL_PRIMES = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        (!v m g R. valuation_lies_over k (v,m) p /\
                   g IN group_carrier
                         (inertia_group (subfield_generated k {},
                                         k) I (subring_generated k v) m) /\
                   R IN N
                   ==> ec_map g R = R)
        ==> !q v m g R.
                prime q /\ valuation_lies_over k (v,m) q /\
                g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                R IN N
                ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "atp" (last ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(R:(A#A)option) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) p`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `q:num = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `N:(A#A)option->bool`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`] FREY_INERTIA_TWO_STABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `q:num = p` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "atp" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                 `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`]
    FREY_GALOIS_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[ec_galois_unramified_at] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[]);;

(* If inertia over p is trivial on E[p]/N, inertia at every prime is.        *)

let SER_FREY_COFIXED_ALL_PRIMES = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        (!v m g R. valuation_lies_over k (v,m) p /\
                   g IN group_carrier
                         (inertia_group (subfield_generated k {},
                                         k) I (subring_generated k v) m) /\
                   R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p
                   ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                        (ec_map g R)
                        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) R) IN N)
        ==> !q v m g R.
                prime q /\ valuation_lies_over k (v,m) q /\
                g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p
                ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)
                     (ec_map g R)
                     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) R) IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "atp" (last ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `q:num = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `N:(A#A)option->bool`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`] FREY_INERTIA_TWO_STABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `q:num = p` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "atp" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_map g (R:(A#A)option) = R` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `q:num`] FREY_GALOIS_UNRAMIFIED) THEN
    ASM_REWRITE_TAC[ec_galois_unramified_at] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SER_EC_SUB_SELF THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[]]);;

let FREY_STABLE_FIXED_OR_COFIXED = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N)
        ==> (!g R. g IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
                   R IN N
                   ==> ec_map g R = R) \/
            (!g R. g IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
                   R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p
                   ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                        (ec_map g R)
                        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QGF_DISC_INT; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                 `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `N:(A#A)option->bool`]
    FREY_INERTIA_SUBMODULE_OR_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> d) ==> a \/ b ==> c \/ d`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`;
                   `real_of_int A2`; `real_of_int A3`; `real_of_int A4`;
                   `real_of_int A6`; `p:num`; `N:(A#A)option->bool`]
      EC_GALOIS_FIXED_OF_UNRAMIFIED) THEN
    ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `N:(A#A)option->bool`] SER_FREY_FIXED_ALL_PRIMES) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`;
                   `real_of_int A2`; `real_of_int A3`; `real_of_int A4`;
                   `real_of_int A6`; `p:num`; `N:(A#A)option->bool`]
      EC_GALOIS_QUOTIENT_FIXED_OF_UNRAMIFIED) THEN
    ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `N:(A#A)option->bool`] SER_FREY_COFIXED_ALL_PRIMES) THEN
    ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecfreyp_iface;;
type_invention_error := ellport_ecfreyp_tie;;
