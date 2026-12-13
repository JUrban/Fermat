(* ========================================================================= *)
(* THE TORSION OF Pic0 OF A CURVE OVER THE ALGEBRAIC CLOSURE OF A FINITE     *)
(* FIELD: FINITENESS, THE BOUND n^(2 genus), THE COUNT OF THE ell^n-TORSION. *)
(*                                                                           *)
(* k' is an algebraically closed field of characteristic p all of whose      *)
(* elements are fixed by some p^m-th power map (k' is algebraic over its     *)
(* prime field), and l' is a function field of one variable over k'          *)
(* (curve_over, finitely generated). Nothing is special to a particular      *)
(* curve.                                                                    *)
(*                                                                           *)
(* THE FROBENIUS DATUM (section 2). l' comes from a curve l over a finite    *)
(* subfield k of k' with q elements, and has an endomorphism fq that fixes   *)
(* k' and is the q-th power on l (the relative Frobenius); the pushforward   *)
(* of divisors along fq induces an endomorphism te of Pic0 of l':            *)
(*  CURVE_FROBENIUS_DATUM_EXISTS  k, l, fq, te exist with every hypothesis   *)
(*     of CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS and of                        *)
(*     CURVE_PIC0_FROBENIUS_ITERATE_FIXED;                                   *)
(*  CURVE_RELATIVE_FROBENIUS_ALGEBRAIC, _PUSHFORWARD_PRINCIPAL, _PIC0        *)
(*     (section 1)  for any relative Frobenius: l' is integral over fq(l'),  *)
(*     the pushforward of a principal divisor is principal, and te exists.   *)
(*                                                                           *)
(* THE COUNT (section 3). The classes fixed by the n-th iterate of te are    *)
(* finite in number, |Res(X^n - 1, P)| for a monic P in Z[X] of degree       *)
(* 2 genus with P(0) = q^genus, ell^v of them of ell-power order (v the      *)
(* valuation at ell), and every class is fixed by some iterate. For a prime  *)
(* ell other than p this gives m0 > 0 and c such that ITER m0 te has         *)
(* exactly ell^(2 genus * e + c) fixed classes of ell-power order under its  *)
(* ell^e-th iterate, for every e (GROUP_ENDOMORPHISM_PRIMARY_FIXED_FROM_     *)
(* RESULTANTS, CURVE_PIC0_FROBENIUS_COUNT_DATA), and then:                   *)
(*  CURVE_PIC0_PRIME_TORSION_CARD_LE_FROBENIUS (with a datum),               *)
(*  CURVE_PIC0_PRIME_TORSION_CARD_LE_CHARP  if every class of ell-power      *)
(*     order is an ell-th power, the classes killed by ell are finite in     *)
(*     number, at most ell^(2 genus);                                        *)
(*  CURVE_PIC0_TORSION_CARD_LE_CHARP  for n prime to p: if that holds for    *)
(*     every prime ell dividing n, the classes killed by n are finite in     *)
(*     number, at most n^(2 genus);                                          *)
(*  CURVE_PIC0_PRIME_TORSION_FINITE_FROBENIUS, CURVE_PIC0_TORSION_FINITE_    *)
(*     CHARP, CURVE_PIC0_PRIME_POWER_TORSION_FINITE_CHARP  with no           *)
(*     divisibility: the classes killed by n are finite in number for every  *)
(*     n prime to p (the counts alone do not give the bound n^(2 genus));    *)
(*  CURVE_PIC0_PRIME_POWER_TORSION_CARD_FROBENIUS, _CHARP  with the          *)
(*     divisibility for ell again, the exact count: ell^(2 genus * n)        *)
(*     classes are killed by ell^n, for every n.                             *)
(* The divisibility of Pic0 is an antecedent: for the residue curve of a     *)
(* curve with good reduction it follows from the divisibility in             *)
(* characteristic 0 (CURVE_PIC0_DIVISIBLE), the specialization of classes    *)
(* being onto.                                                               *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS (finite sets, iterates, torsion of abelian       *)
(* groups from the prime orders to all orders, fixed points of an            *)
(* endomorphism counted by resultants, finiteness of the l-torsion from the  *)
(* counts of fixed points; none uses a curve);                               *)
(* 1 the relative Frobenius on Pic0; 2 the Frobenius datum; 3 the            *)
(* count.                                                                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 27 theorems of this file are kept.  *)

let mg_pic0_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvecharpoly.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefiniteformdiv.ml";;
type_invention_error := true;;

let mg_pic0_count_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Finite sets, iterates, abelian groups.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A set that a map sends into a finite set t, with finite fibres of at most *)
(* m elements over the points of t, is finite with at most CARD t * m        *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_CARD_LE_FIBRES = prove
 (`!(f:A->B) s t m.
        FINITE t /\ (!x. x IN s ==> f x IN t) /\
        (!y. y IN t
             ==> FINITE {x | x IN s /\ f x = y} /\
                 CARD {x | x IN s /\ f x = y} <= m)
        ==> FINITE s /\ CARD s <= CARD t * m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s = UNIONS {{x | x IN s /\ (f:A->B) x = y} | y IN t}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE];
    MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_SIMP_TAC[HAS_SIZE]]);;

(* ------------------------------------------------------------------------- *)
(* A point fixed by the a-th iterate is fixed by the b-th for every multiple *)
(* b of a.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ITER_FIXPOINT_DIVIDES = prove
 (`!(f:A->A) x a b. ITER a f x = x /\ a divides b ==> ITER b f x = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[GSYM ITER_MUL] THEN MATCH_MP_TAC ITER_FIXPOINT THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The iterates of an endomorphism of a group are endomorphisms.             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_ITERATE = prove
 (`!(G:A group) f.
        group_homomorphism (G,G) f
        ==> !n. group_homomorphism (G,G) (ITER n f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER_POINTLESS] THENL
   [REWRITE_TAC[I_DEF; GROUP_HOMOMORPHISM_ID];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element fixed by the n-th power map is fixed by the (n EXP e)-th.      *)
(* ------------------------------------------------------------------------- *)

let RING_POW_FIXED_POW = prove
 (`!r (a:A) n e.
        a IN ring_carrier r /\ ring_pow r a n = a
        ==> ring_pow r a (n EXP e) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`e:num`,`e:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[EXP; RING_POW_1; GSYM RING_POW_POW]);;

(* ------------------------------------------------------------------------- *)
(* Torsion of an abelian group, from the prime orders to all orders. The     *)
(* fibres of the a-th power map have at most as many elements as its kernel; *)
(* so the elements killed by a * b are at most (those killed by a) times     *)
(* (those killed by b), and a bound l EXP r for every prime l dividing n     *)
(* gives the bound n EXP r for n.                                            *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_POW_FIBRE_CARD_LE = prove
 (`!(G:A group) a y.
        abelian_group G /\
        FINITE {x | x IN group_carrier G /\ group_pow G x a = group_id G}
        ==> FINITE {x | x IN group_carrier G /\ group_pow G x a = y} /\
            CARD {x | x IN group_carrier G /\ group_pow G x a = y} <=
            CARD {x | x IN group_carrier G /\ group_pow G x a = group_id G}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `{x:A | x IN group_carrier G /\ group_pow G x a = y} = {}`
  THENL [ASM_REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_POW]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
   `!s t:A->bool n. s SUBSET t /\ FINITE t /\ CARD t <= n
                    ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC
   `IMAGE (\z:A. group_mul G x0 z)
          {x | x IN group_carrier G /\ group_pow G x a = group_id G}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  EXISTS_TAC `group_mul G (group_inv G x0) (x:A)` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; ABELIAN_GROUP_MUL_POW;
               GSYM GROUP_INV_POW; GROUP_MUL_LINV; GROUP_MUL_ASSOC;
               GROUP_MUL_RINV; GROUP_MUL_LID]);;

let ABELIAN_GROUP_TORSION_CARD_MUL_LE = prove
 (`!(G:A group) a b.
        abelian_group G /\
        FINITE {x | x IN group_carrier G /\ group_pow G x a = group_id G} /\
        FINITE {x | x IN group_carrier G /\ group_pow G x b = group_id G}
        ==> FINITE {x | x IN group_carrier G /\
                        group_pow G x (a * b) = group_id G} /\
            CARD {x | x IN group_carrier G /\
                      group_pow G x (a * b) = group_id G} <=
            CARD {x | x IN group_carrier G /\ group_pow G x a = group_id G} *
            CARD {x | x IN group_carrier G /\ group_pow G x b = group_id G}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:A. group_pow G x a`;
    `{x:A | x IN group_carrier G /\ group_pow G x (a * b) = group_id G}`;
    `{x:A | x IN group_carrier G /\ group_pow G x b = group_id G}`;
    `CARD {x:A | x IN group_carrier G /\ group_pow G x a = group_id G}`]
   FINITE_CARD_LE_FIBRES) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[MULT_SYM]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW];
    ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `a:num`; `y:A`]
    ABELIAN_GROUP_POW_FIBRE_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
   `!s t:A->bool n. s SUBSET t /\ FINITE t /\ CARD t <= n
                    ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC `{x:A | x IN group_carrier G /\ group_pow G x a = y}` THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let ABELIAN_GROUP_TORSION_CARD_LE_FROM_PRIMES = prove
 (`!(G:A group) r n.
        abelian_group G /\ ~(n = 0) /\
        (!l. prime l /\ l divides n
             ==> FINITE {x | x IN group_carrier G /\
                             group_pow G x l = group_id G} /\
                 CARD {x | x IN group_carrier G /\
                           group_pow G x l = group_id G} <= l EXP r)
        ==> FINITE {x | x IN group_carrier G /\
                        group_pow G x n = group_id G} /\
            CARD {x | x IN group_carrier G /\
                      group_pow G x n = group_id G} <= n EXP r`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pr"))) THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[EXP_ONE] THEN
    SUBGOAL_THEN
     `{x:A | x IN group_carrier G /\ group_pow G x 1 = group_id G} =
      {group_id G}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      MESON_TAC[GROUP_POW_1; GROUP_ID];
      REWRITE_TAC[FINITE_SING; CARD_SING; LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {x:A | x IN group_carrier G /\ group_pow G x l = group_id G} /\
    CARD {x:A | x IN group_carrier G /\ group_pow G x l = group_id G}
    <= l EXP r`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {x:A | x IN group_carrier G /\ group_pow G x m = group_id G} /\
    CARD {x:A | x IN group_carrier G /\ group_pow G x m = group_id G}
    <= m EXP r`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `m:num`) THEN ANTS_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m`] THEN
      ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
      MATCH_MP_TAC(ARITH_RULE `2 <= l ==> 1 < l`) THEN
      ASM_SIMP_TAC[PRIME_GE_2];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `l':num` THEN STRIP_TAC THEN
    USE_THEN "pr" MATCH_MP_TAC THEN ASM_SIMP_TAC[DIVIDES_LMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `l:num`; `m:num`]
    ABELIAN_GROUP_TORSION_CARD_MUL_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS
   `CARD {x:A | x IN group_carrier G /\ group_pow G x l = group_id G} *
    CARD {x:A | x IN group_carrier G /\ group_pow G x m = group_id G}` THEN
  ASM_REWRITE_TAC[MULT_EXP] THEN MATCH_MP_TAC LE_MULT2 THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism te of a group G whose iterates have finitely many fixed   *)
(* points, counted by the resultants of X^n - 1 with a monic integer         *)
(* polynomial P, the l-primary ones l^(the l-adic valuation of that          *)
(* resultant) in number, every element being fixed by a positive iterate.    *)
(* For a prime l that does not divide P(0) there are m0 > 0 and c such that  *)
(* the iterate tu = ITER m0 te has exactly l^(deg(P) * e + c) fixed points   *)
(* of l-power order under its l^e-th iterate, for every e, and every         *)
(* element of l-power order is fixed by some l^e-th iterate of tu. (The      *)
(* valuations of the resultants of X^(m0 * j * l^e) - 1 and P are deg(P) * e *)
(* + c for all j prime to l: INT_POLY_RESULTANT_X_POW_SUB1_FACTORIZATION_    *)
(* LINEAR; an element fixed by the n-th iterate, n = l^e * j, lies in the    *)
(* fixed set for m0 * j * l^e, which contains the one for m0 * l^e and has   *)
(* as many elements.)                                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_ENDOMORPHISM_PRIMARY_FIXED_FROM_RESULTANTS = prove
 (`!(G:A group) te (P:(1->num)->int) l.
        group_homomorphism (G,G) te /\ prime l /\
        ring_polynomial integer_ring P /\ monic integer_ring P /\
        ~((&l:int) divides P (\v. 0)) /\
        (!x. x IN group_carrier G ==> ?n. 0 < n /\ ITER n te x = x) /\
        (!n. 0 < n
             ==> FINITE {x | x IN group_carrier G /\ ITER n te x = x} /\
                 poly_resultant integer_ring
                  (poly_sub integer_ring
                    (ring_pow (poly_ring integer_ring (:1))
                      (poly_var integer_ring one) n)
                    (poly_const integer_ring (&1))) P =
                 &(CARD {x | x IN group_carrier G /\ ITER n te x = x}) /\
                 CARD {x | x IN group_carrier G /\ ITER n te x = x /\
                           ?m. group_pow G x (l EXP m) = group_id G} =
                 l EXP index l
                  (num_of_int(abs(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) n)
                      (poly_const integer_ring (&1))) P))))
        ==> ?m0 c.
              0 < m0 /\
              (!x. x IN group_carrier G /\
                   (?m. group_pow G x (l EXP m) = group_id G)
                   ==> ?e. ITER (l EXP e) (ITER m0 te) x = x) /\
              (!e. FINITE {x | x IN group_carrier G /\
                               (?m. group_pow G x (l EXP m) = group_id G) /\
                               ITER (l EXP e) (ITER m0 te) x = x} /\
                   CARD {x | x IN group_carrier G /\
                             (?m. group_pow G x (l EXP m) = group_id G) /\
                             ITER (l EXP e) (ITER m0 te) x = x} =
                   l EXP (poly_deg integer_ring P * e + c))`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom pl rp mon ndiv orb cnt" THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(l = 1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 0 < n
        ==> ~(poly_resultant integer_ring
               (poly_sub integer_ring
                 (ring_pow (poly_ring integer_ring (:1))
                   (poly_var integer_ring one) n)
                 (poly_const integer_ring (&1))) (P:(1->num)->int) = &0)`
  (LABEL_TAC "res") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "cnt" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MP_TAC(ISPEC `{x:A | x IN group_carrier G /\ ITER n te x = x}`
      CARD_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `group_id G:A` THEN REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "hom" (fun th ->
      MP_TAC(SPEC `n:num` (MATCH_MP GROUP_HOMOMORPHISM_ITERATE th))) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:(1->num)->int`; `l:num`]
    INT_POLY_RESULTANT_X_POW_SUB1_FACTORIZATION_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:num` (LABEL_TAC "idx")))) THEN
  SUBGOAL_THEN
   `!e. ITER (l EXP e) (ITER m0 (te:A->A)) = ITER (m0 * 1 * l EXP e) te`
  (LABEL_TAC "tp") THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ITER_MUL; MULT_CLAUSES] THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j e. 0 < j /\ ~(l divides j)
          ==> FINITE {x:A | x IN group_carrier G /\
                            (?m. group_pow G x (l EXP m) = group_id G) /\
                            ITER (m0 * j * l EXP e) te x = x} /\
              CARD {x:A | x IN group_carrier G /\
                          (?m. group_pow G x (l EXP m) = group_id G) /\
                          ITER (m0 * j * l EXP e) te x = x} =
              l EXP (poly_deg integer_ring (P:(1->num)->int) * e + c)`
  (LABEL_TAC "hc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `0 < m0 * j * l EXP e` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_MULT; EXP_LT_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:A | x IN group_carrier G /\
             (?m. group_pow G x (l EXP m) = group_id G) /\
             ITER (m0 * j * l EXP e) te x = x} =
      {x | x IN group_carrier G /\ ITER (m0 * j * l EXP e) te x = x /\
           ?m. group_pow G x (l EXP m) = group_id G}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "cnt" (MP_TAC o SPEC `m0 * j * l EXP e`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
    USE_THEN "idx" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x:A | x IN group_carrier G /\ ITER (m0 * j * l EXP e) te x = x}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`m0:num`; `c:num`] THEN
  USE_THEN "tp" (fun th -> ASM_REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `e:num` THEN
    USE_THEN "hc" (MP_TAC o SPECL [`1`; `e:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH; DIVIDES_ONE]; REWRITE_TAC[]]] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  USE_THEN "orb" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(nn = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`nn:num`; `l:num`] INDEX_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `e0 = index l nn` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
   (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `0 < j` ASSUME_TAC THENL
   [ASM_SMT_TAC[LT_MULT]; ALL_TAC] THEN
  EXISTS_TAC `e0:num` THEN
  SUBGOAL_THEN
   `(x:A) IN {x | x IN group_carrier G /\
                  (?m. group_pow G x (l EXP m) = group_id G) /\
                  ITER (m0 * 1 * l EXP e0) te x = x}`
  MP_TAC THENL [ALL_TAC; SIMP_TAC[IN_ELIM_THM]] THEN
  SUBGOAL_THEN
   `{x:A | x IN group_carrier G /\
           (?m. group_pow G x (l EXP m) = group_id G) /\
           ITER (m0 * 1 * l EXP e0) te x = x} =
    {x | x IN group_carrier G /\
         (?m. group_pow G x (l EXP m) = group_id G) /\
         ITER (m0 * j * l EXP e0) te x = x}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    USE_THEN "hc" (MP_TAC o SPECL [`j:num`; `e0:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hc" (MP_TAC o SPECL [`1`; `e0:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH; DIVIDES_ONE]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ITER_FIXPOINT_DIVIDES THEN
    EXISTS_TAC `m0 * 1 * l EXP e0` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `j:num` THEN
    REWRITE_TAC[MULT_CLAUSES; MULT_AC];
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ITER_FIXPOINT_DIVIDES THEN
    EXISTS_TAC `l EXP e0 * j` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `m0:num` THEN
    REWRITE_TAC[MULT_AC]]);;

(* ------------------------------------------------------------------------- *)
(* In the same setting, if moreover G is abelian and every element of        *)
(* l-power order is an l-th power, the elements killed by l are finite in    *)
(* number, at most l^deg(P)                                                  *)
(* (ABELIAN_GROUP_TORSIONBY_FINITE_CARD_LE_FROM_FIXED_PRIMARY for the        *)
(* endomorphism tu).                                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_ENDOMORPHISM_TORSION_CARD_LE_FROM_RESULTANTS = prove
 (`!(G:A group) te (P:(1->num)->int) l.
        abelian_group G /\
        group_homomorphism (G,G) te /\ prime l /\
        ring_polynomial integer_ring P /\ monic integer_ring P /\
        ~((&l:int) divides P (\v. 0)) /\
        (!x. x IN group_carrier G ==> ?n. 0 < n /\ ITER n te x = x) /\
        (!n. 0 < n
             ==> FINITE {x | x IN group_carrier G /\ ITER n te x = x} /\
                 poly_resultant integer_ring
                  (poly_sub integer_ring
                    (ring_pow (poly_ring integer_ring (:1))
                      (poly_var integer_ring one) n)
                    (poly_const integer_ring (&1))) P =
                 &(CARD {x | x IN group_carrier G /\ ITER n te x = x}) /\
                 CARD {x | x IN group_carrier G /\ ITER n te x = x /\
                           ?m. group_pow G x (l EXP m) = group_id G} =
                 l EXP index l
                  (num_of_int(abs(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) n)
                      (poly_const integer_ring (&1))) P)))) /\
        (!x. x IN group_carrier G /\
             (?m. group_pow G x (l EXP m) = group_id G)
             ==> ?y. y IN group_carrier G /\ group_pow G y l = x)
        ==> FINITE {x | x IN group_carrier G /\
                        group_pow G x l = group_id G} /\
            CARD {x | x IN group_carrier G /\ group_pow G x l = group_id G}
            <= l EXP (poly_deg integer_ring P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `te:A->A`; `P:(1->num)->int`; `l:num`]
    GROUP_ENDOMORPHISM_PRIMARY_FIXED_FROM_RESULTANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (X_CHOOSE_THEN `c:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fx"))))) THEN
  MATCH_MP_TAC ABELIAN_GROUP_TORSIONBY_FINITE_CARD_LE_FROM_FIXED_PRIMARY THEN
  EXISTS_TAC `ITER m0 (te:A->A)` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITERATE] THEN
  EXISTS_TAC `c:num` THEN X_GEN_TAC `e:num` THEN
  USE_THEN "fx" (MP_TAC o SPEC `e:num`) THEN
  SIMP_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of the l-torsion from the counts of fixed points, without      *)
(* divisibility: for an endomorphism tu of an abelian group G such that      *)
(* every element of l-power order is fixed by some l^k-th iterate of tu and  *)
(* the elements of l-power order fixed by the l^k-th iterate are at most     *)
(* l^(r * k + c) for all k, the elements killed by l are finite in number.   *)
(* This is the first step of the proof of ABELIAN_GROUP_TORSIONBY_FINITE_    *)
(* CARD_LE_FROM_FIXED_PRIMARY of FLT/finabelian.ml (on the elements          *)
(* killed by l the l^j-th iterate of tu fixes x exactly when the l^j-th      *)
(* iterate of z |-> tu(z) / z kills x; the kernels of the iterates of that   *)
(* map form a chain of subgroups that is stationary once two of them are     *)
(* equal and grows by a factor l at least at each strict step, which the     *)
(* bound l^(r * k + c) forbids for l^k steps when k is large). The local     *)
(* lemmas are those of that proof, which does not export them.               *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_TORSIONBY_FINITE_FROM_FIXED_PRIMARY =
  let mc223_hcar = prove
   (`!(G:A group) sg x.
       group_homomorphism (G,G) sg /\ x IN group_carrier G
       ==> sg x IN group_carrier G`,
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[])
      in
  let mc223_dcar = prove
   (`!(G:A group) sg y.
       group_homomorphism (G,G) sg /\ y IN group_carrier G
       ==> !i. ITER i (\z. group_div G (sg z) z) y IN group_carrier G`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ITER; GROUP_DIV; mc223_hcar]) in
  let mc223_sumsuc = prove
   (`!(G:A group) n (f:num->A).
          abelian_group G /\ f 0 IN group_carrier G
          ==> group_sum G (0..SUC n) f =
              group_mul G (f 0) (group_sum G (0..n) (f o SUC))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `0..SUC n = 0 INSERT IMAGE SUC (0..n)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_IMAGE; IN_NUMSEG; LE_0] THEN
      INDUCT_TAC THEN
      REWRITE_TAC[LE_0; NOT_SUC; SUC_INJ; LE_SUC; UNWIND_THM1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `0:num`; `IMAGE SUC (0..n)`; `f:num->A`]
           ABELIAN_GROUP_SUM_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_IMAGE; FINITE_NUMSEG];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[IN_IMAGE; ARITH_RULE `~(0 = SUC x)`] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_SUM_IMAGE THEN ASM_REWRITE_TAC[SUC_INJ] THEN
    MESON_TAC[])
      in
  let mc223_sumext = prove
   (`!(G:A group) n (f:num->A).
       abelian_group G /\ f (SUC n) = group_id G
       ==> group_sum G (0..SUC n) f = group_sum G (0..n) f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[NUMSEG_CLAUSES; LE_0] THEN
    MP_TAC(ISPECL [`G:A group`; `SUC n`; `0..n`; `f:num->A`]
           ABELIAN_GROUP_SUM_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[IN_NUMSEG; GROUP_ID; ARITH_RULE `~(SUC n <= n)`] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_SUM]) in
  let MC223_B1 = prove
   (`!(G:A group) sg n y.
        abelian_group G /\ group_homomorphism (G,G) sg /\
        y IN group_carrier G
        ==> ITER n sg y =
            group_sum G (0..n)
             (\i. group_pow G (ITER i (\z. group_div G (sg z) z) y)
                              (binom(n,i)))`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[ITER; NUMSEG_SING; GROUP_SUM_SING; binom; GROUP_POW_1];
      ALL_TAC] THEN
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. ITER i (\z. group_div G (sg z) z) (y:A) IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[mc223_dcar]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 ITER] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `sg:A->A`; `0..n`;
      `\i. group_pow G (ITER i (\z. group_div G (sg z) z) (y:A))
                       (binom(n,i))`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; GROUP_POW] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN BETA_TAC THEN
    SUBGOAL_THEN
     `!i. sg (group_pow G (ITER i (\z. group_div G (sg z) z) (y:A))
                             (binom(n,i))) =
          group_mul G
           (group_pow G (ITER i (\z. group_div G (sg z) z) y) (binom(n,i)))
           (group_pow G (ITER (SUC i) (\z. group_div G (sg z) z) y)
                        (binom(n,i)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `i:num` THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GSYM ABELIAN_GROUP_MUL_POW]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ITER] THEN BETA_TAC THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_CANCEL; mc223_hcar];
      ALL_TAC] THEN
    ASM_SIMP_TAC[mc223_sumsuc; GROUP_POW] THEN
    REWRITE_TAC[o_DEF; CONJUNCT1 ITER; binom] THEN BETA_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; ABELIAN_GROUP_SUM_MUL;
                 FINITE_RESTRICT; FINITE_NUMSEG; GROUP_POW] THEN
    SUBGOAL_THEN
     `group_sum G (0..n)
       (\i. group_pow G (ITER i (\z. group_div G (sg z) z) (y:A))
                        (binom(n,i))) =
      group_mul G y
       (group_sum G (0..n)
        (\i. group_pow G (ITER (SUC i) (\z. group_div G (sg z) z) y)
                         (binom(n,SUC i))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `n:num`;
        `\i. group_pow G (ITER i (\z. group_div G (sg z) z) (y:A))
                         (binom(n,i))`] mc223_sumext) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[BINOM_LT; ARITH_RULE `n < SUC n`; GROUP_POW_0];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[mc223_sumsuc; GROUP_POW] THEN
      REWRITE_TAC[o_DEF; CONJUNCT1 ITER; binom] THEN BETA_TAC THEN
      ASM_SIMP_TAC[GROUP_POW_1];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_SUM]]) in
  let mc223_dpow = prove
   (`!(G:A group) sg l y.
       abelian_group G /\ group_homomorphism (G,G) sg /\
       y IN group_carrier G /\ group_pow G y l = group_id G
       ==> !i. group_pow G (ITER i (\z. group_div G (sg z) z) y) l =
               group_id G`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `sg (group_id G) = group_id (G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o GSYM o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`G:A group`; `sg:A->A`; `y:A`] mc223_dcar) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN BETA_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [group_div] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; mc223_hcar;
                 GSYM GROUP_INV_POW; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]) in
  let mc223_sumlast = prove
   (`!(G:A group) m (gf:num->A).
       abelian_group G /\ gf m IN group_carrier G /\
       (!i. i < m ==> gf i = group_id G)
       ==> group_sum G (0..m) gf = gf m`,
    GEN_TAC THEN INDUCT_TAC THENL
     [SIMP_TAC[NUMSEG_SING; GROUP_SUM_SING]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NUMSEG_CLAUSES; LE_0] THEN
    MP_TAC(ISPECL [`G:A group`; `SUC m`; `0..m`; `gf:num->A`]
           ABELIAN_GROUP_SUM_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0; ARITH_RULE `~(SUC m <= m)`] THEN
    SUBGOAL_THEN `group_sum G (0..m) (gf:num->A) = group_id G` SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[GROUP_MUL_RID]]) in
  let MC223_B2 = prove
   (`!(G:A group) sg l y.
        abelian_group G /\ group_homomorphism (G,G) sg /\ prime l /\
        y IN group_carrier G /\ group_pow G y l = group_id G
        ==> ITER l (\z. group_div G (sg z) z) y =
            group_div G (ITER l sg y) y`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `sg:A->A`; `l:num`; `y:A`] mc223_dpow) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `sg:A->A`; `y:A`] mc223_dcar) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `sg:A->A`; `l:num`; `y:A`] MC223_B1) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      MATCH_MP (MESON[num_CASES] `~(l = 0) ==> ?m. l = SUC m`) o
      MATCH_MP PRIME_IMP_NZ) THEN
    ASM_SIMP_TAC[mc223_sumsuc; GROUP_POW] THEN
    REWRITE_TAC[o_DEF; CONJUNCT1 ITER; CONJUNCT1 binom] THEN BETA_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_1] THEN
    MP_TAC(ISPECL [`G:A group`; `m:num`;
      `\i. group_pow G (ITER (SUC i) (\z. group_div G (sg z) z) (y:A))
                       (binom(SUC m,SUC i))`] mc223_sumlast) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`SUC i`; `SUC m`] DIVIDES_PRIME_BINOM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[divides] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN REWRITE_TAC[BINOM_REFL] THEN ASM_SIMP_TAC[GROUP_POW_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_mul G y (ITER (SUC m) (\z. group_div G (sg z) z) (y:A)) =
      group_mul G (ITER (SUC m) (\z. group_div G (sg z) z) y) y`
    SUBST1_TAC THENL [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID]) in
  let mc223_iterhom = prove
   (`!(G:A group) f.
       group_homomorphism (G,G) f ==> !n. group_homomorphism (G,G) (ITER n f)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[ITER_POINTLESS] THENL
     [REWRITE_TAC[group_homomorphism; I_THM; IMAGE_I; SUBSET_REFL];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `G:A group` THEN
      ASM_REWRITE_TAC[]]) in
  let mc223_iteragree = prove
   (`!(f:A->A) gf s.
       (!x. x IN s ==> f x IN s /\ gf x = f x)
       ==> !n x. x IN s ==> ITER n gf x = ITER n f x /\ ITER n f x IN s`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER]) in
  let MC223_B3 = prove
   (`!(G:A group) tu l k y.
        abelian_group G /\ group_homomorphism (G,G) tu /\ prime l /\
        y IN group_carrier G /\ group_pow G y l = group_id G
        ==> ITER (l EXP k) (\z. group_div G (tu z) z) y =
            group_div G (ITER (l EXP k) tu y) y`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[EXP; ONE; ITER] THEN BETA_TAC THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    REWRITE_TAC[EXP; GSYM ITER_MUL] THEN
    SUBGOAL_THEN `group_homomorphism (G,G) (ITER (l EXP k) (tu:A->A))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[mc223_iterhom]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. group_div G (ITER (l EXP k) tu z) (z:A)`;
      `ITER (l EXP k) (\z. group_div G (tu z) (z:A))`;
      `{x | x IN group_carrier G /\ group_pow G x l = group_id (G:A group)}`]
     mc223_iteragree) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `ITER (l EXP k) (tu:A->A)`; `l:num`; `x:A`]
             mc223_dpow) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `SUC 0`) THEN
      REWRITE_TAC[ITER] THEN BETA_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_DIV; mc223_hcar];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:num`; `y:A`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MC223_B2 THEN ASM_REWRITE_TAC[]) in
  let MC223_PC = prove
   (`!(G:A group) l s.
        prime l /\ s subgroup_of G /\ FINITE s /\
        (!x. x IN s ==> group_pow G x l = group_id G)
        ==> ?d. CARD s = l EXP d`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `l:num`]
           FINITE_PGROUP_SING) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[pgroup; IN_SING] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `x:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `x:A`; `l:num`]
           GROUP_POW_EQ_ID) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED;
                 CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
    ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_PRIME_PRIME]) in
  let mc223_dhom = prove
   (`!(G:A group) sg.
       abelian_group G /\ group_homomorphism (G,G) sg
       ==> group_homomorphism (G,G) (\z. group_div G (sg z) z)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
    MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_REWRITE_TAC[ETA_AX; ABELIAN_GROUP_HOMOMORPHISM_INVERSION]) in
  let mc223_stab = prove
   (`!(kf:num->B).
       (!j. kf j = kf (SUC j) ==> kf (SUC j) = kf (SUC (SUC j)))
       ==> !n. kf n = kf (SUC n) ==> !m. n <= m ==> kf m = kf n`,
    GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!d. kf (n + d) = kf (SUC (n + d)) /\ kf (n + d) = (kf:num->B) n`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[];
      REWRITE_TAC[LE_EXISTS] THEN ASM_MESON_TAC[]]) in
  let MC223_KS = prove
   (`!(G:A group) tu l kf.
        abelian_group G /\ group_homomorphism (G,G) tu /\
        (!n. kf n = {x | x IN group_carrier G /\
                        group_pow G x l = group_id G /\
                        ITER n (\z. group_div G (tu z) z) x = group_id G})
        ==> (!n. kf n subgroup_of G) /\
            (!m n. m <= n ==> kf m SUBSET kf n) /\
            (!n. kf n = kf (SUC n) ==> !m. n <= m ==> kf m = kf n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (G,G) (\z. group_div G (tu z) (z:A))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[mc223_dhom]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ITER n (\z. group_div G (tu z) z) (group_id G) = group_id (G:A
       group)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC ITER_FIXPOINT THEN
      ASM_SMT_TAC[group_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. kf j = kf (SUC j)
          ==> kf (SUC j) = (kf:num->A->bool) (SUC (SUC j))`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
      X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `group_pow G (x:A) l = group_id G` THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[ITER_ALT] THEN BETA_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `tu:A->A`; `l:num`; `x:A`] mc223_dpow) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o BETA_RULE o REWRITE_RULE[ITER] o SPEC `SUC 0`)
        THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_div G (tu x) (x:A)`) THEN
      ASM_SIMP_TAC[GROUP_DIV; mc223_hcar];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `\z. group_div G (tu z) (z:A)`]
             mc223_iterhom) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_POW_ID;
                   GSYM GROUP_INV_POW; ABELIAN_GROUP_MUL_POW; GROUP_INV_ID;
                   GROUP_MUL_LID];
      REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
      REWRITE_TAC[GSYM ITER_ADD] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC mc223_stab THEN FIRST_ASSUM ACCEPT_TAC]) in
  let MC223_KG = prove
   (`!(G:A group) l (kf:num->A->bool).
        prime l /\ (!n. kf n subgroup_of G) /\
        (!m n. m <= n ==> kf m SUBSET kf n) /\
        (!n x. x IN kf n ==> group_pow G x l = group_id G)
        ==> !n. FINITE (kf n) /\ (!j. j < n ==> ~(kf j = kf (SUC j)))
                ==> l EXP n <= CARD (kf n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[EXP; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_MESON_TAC[subgroup_of];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE ((kf:num->A->bool) n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; ARITH_RULE `n <= SUC n`]; ALL_TAC] THEN
    SUBGOAL_THEN `l EXP n <= CARD((kf:num->A->bool) n)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[ARITH_RULE `j < n ==> j < SUC n`];
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD((kf:num->A->bool) n) < CARD(kf(SUC n))` MP_TAC THENL
     [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET] THEN
      ASM_MESON_TAC[ARITH_RULE `n <= SUC n`; ARITH_RULE `n < SUC n`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `l:num`; `(kf:num->A->bool) n`] MC223_PC) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_THEN `a:num` SUBST1_TAC)] THEN
    MP_TAC(ISPECL [`G:A group`; `l:num`; `(kf:num->A->bool) (SUC n)`]
           MC223_PC) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST1_TAC)] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_SIMP_TAC[LT_EXP; LE_EXP; ARITH_RULE `2 <= l ==> ~(l = 0) /\ ~(l = 1)`]
      THEN
    ARITH_TAC) in
  let mc223_el2 = prove
   (`!r c. ?k. r * k + c < 2 EXP k`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `!d. r * (r + d) + c + d <= 2 EXP (r + d) + r * r + c`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[ADD_CLAUSES] THEN ARITH_TAC;
        REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; EXP] THEN
        MP_TAC(SPEC `r:num` LT_POW2_REFL) THEN
        SUBGOAL_THEN `2 EXP r <= 2 EXP (r + d)` MP_TAC THENL
         [REWRITE_TAC[LE_EXP; ARITH_EQ] THEN ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `r * (r + d) + c + d <= 2 EXP (r + d) + r * r + c` THEN
        ARITH_TAC];
      EXISTS_TAC `r + r * r + c + 1` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r * r + c + 1`) THEN ARITH_TAC]) in
  let MC223_EL = prove
   (`!l r c. 2 <= l ==> ?k. r * k + c < l EXP k`,
    REPEAT STRIP_TAC THEN MP_TAC(SPECL [`r:num`; `c:num`] mc223_el2) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN
    MATCH_MP_TAC(ARITH_RULE `(b:num) <= c ==> a < b ==> a < c`) THEN
    ASM_SIMP_TAC[EXP_MONO_LE]) in
  let mc224_itercar = prove
   (`!(G:A group) tu n x.
       group_homomorphism (G,G) tu /\ x IN group_carrier G
       ==> ITER n tu x IN group_carrier G`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP mc223_iterhom) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]) in
  let mc224_fixd = prove
   (`!(G:A group) tu l j x.
       abelian_group G /\ group_homomorphism (G,G) tu /\ prime l /\
       x IN group_carrier G /\ group_pow G x l = group_id G
       ==> (ITER (l EXP j) (\z. group_div G (tu z) z) x = group_id G <=>
            ITER (l EXP j) tu x = x)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MC223_B3] THEN
    MATCH_MP_TAC GROUP_DIV_EQ_ID THEN ASM_SIMP_TAC[mc224_itercar]) in
  let mc224_subcard = prove
   (`!s t:A->bool n. s SUBSET t /\ FINITE t /\ CARD t <= n
                     ==> FINITE s /\ CARD s <= n`,
    MESON_TAC[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]) in
  let MC224_F1 = prove
   (`!(G:A group) l tu r c.
        abelian_group G /\ prime l /\ group_homomorphism (G,G) tu /\
        (!x. x IN group_carrier G /\ (?m. group_pow G x (l EXP m) = group_id G)
             ==> ?k. ITER (l EXP k) tu x = x) /\
        (!k. FINITE {x | x IN group_carrier G /\
                         (?m. group_pow G x (l EXP m) = group_id G) /\
                         ITER (l EXP k) tu x = x} /\
             CARD {x | x IN group_carrier G /\
                       (?m. group_pow G x (l EXP m) = group_id G) /\
                       ITER (l EXP k) tu x = x} <= l EXP (r * k + c))
        ==> ?kf. !x. x IN group_carrier G /\ group_pow G x l = group_id G
                    ==> ITER (l EXP kf) tu x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?kf:num->A->bool.
        (!n. kf n subgroup_of G) /\ (!m n. m <= n ==> kf m SUBSET kf n) /\
        (!n. kf n = kf (SUC n) ==> !m. n <= m ==> kf m = kf n) /\
        (!n x. x IN kf n ==> group_pow G x l = group_id G) /\
        (!j. FINITE (kf (l EXP j)) /\
             CARD (kf (l EXP j)) <= l EXP (r * j + c)) /\
        (!j x. x IN group_carrier G /\ group_pow G x l = group_id G
               ==> (x IN kf (l EXP j) <=> ITER (l EXP j) tu x = x))`
    STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN
      `?kf:num->A->bool. !n. kf n =
         {x | x IN group_carrier G /\ group_pow G x l = group_id G /\
              ITER n (\z. group_div G (tu z) z) x = group_id G}`
     (X_CHOOSE_TAC `kf:num->A->bool`) THENL
     [EXISTS_TAC
       `\n. {x | x IN group_carrier G /\ group_pow G x l = group_id G /\
                 ITER n (\z. group_div G ((tu:A->A) z) z) x = group_id G}` THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
     EXISTS_TAC `kf:num->A->bool` THEN
     MP_TAC(ISPECL [`G:A group`; `tu:A->A`; `l:num`; `kf:num->A->bool`]
       MC223_KS) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
     REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      X_GEN_TAC `j:num` THEN MATCH_MP_TAC mc224_subcard THEN
      EXISTS_TAC `{x | x IN group_carrier G /\
                       (?m. group_pow G x (l EXP m) = group_id G) /\
                       ITER (l EXP j) (tu:A->A) x = x}` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_1];
        ASM_MESON_TAC[mc224_fixd]];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[mc224_fixd]];
     ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0) /\ ~(l = 1)` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `r:num`; `c:num`] MC223_EL) THEN
    ASM_SIMP_TAC[PRIME_GE_2] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
    ASM_CASES_TAC `?j. j < l EXP k /\ (kf:num->A->bool) j = kf (SUC j)` THENL
    [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
     SUBGOAL_THEN `!m. j <= m ==> (kf:num->A->bool) m = kf j` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
     X_GEN_TAC `x:A` THEN STRIP_TAC THEN
     SUBGOAL_THEN `?i. ITER (l EXP i) (tu:A->A) x = x`
     (X_CHOOSE_TAC `i:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_1];
      ALL_TAC] THEN
     SUBGOAL_THEN `(x:A) IN kf (l EXP i)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `(kf:num->A->bool) (l EXP i + l EXP k) = kf j /\
                   kf (l EXP k) = kf j` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `j < l EXP k` THEN ARITH_TAC;
      ALL_TAC] THEN
     SUBGOAL_THEN `(x:A) IN kf (l EXP k)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(kf:num->A->bool) (l EXP i) SUBSET kf (l EXP i + l EXP k)`
      MP_TAC THENL
      [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
       ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]];
      ASM_SMT_TAC[]];
     MATCH_MP_TAC(TAUT `F ==> p`) THEN
     MP_TAC(ISPECL [`G:A group`; `l:num`; `kf:num->A->bool`] MC223_KG) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l EXP k`) THEN
     ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
     SUBGOAL_THEN `l EXP (l EXP k) <= l EXP (r * k + c)` MP_TAC THENL
     [ASM_SMT_TAC[LE_TRANS]; ASM_REWRITE_TAC[LE_EXP]] THEN
     REWRITE_TAC[GSYM NOT_LT] THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(G:A group) l r tu.
        abelian_group G /\ prime l /\ group_homomorphism (G,G) tu /\
        (!x. x IN group_carrier G /\ (?m. group_pow G x (l EXP m) = group_id G)
             ==> ?k. ITER (l EXP k) tu x = x) /\
        (?c. !k.
           FINITE {x | x IN group_carrier G /\
                       (?m. group_pow G x (l EXP m) = group_id G) /\
                       ITER (l EXP k) tu x = x} /\
           CARD {x | x IN group_carrier G /\
                     (?m. group_pow G x (l EXP m) = group_id G) /\
                     ITER (l EXP k) tu x = x} <= l EXP (r * k + c))
        ==> FINITE {x | x IN group_carrier G /\
                        group_pow G x l = group_id G}`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:num` (LABEL_TAC "fx")))))) THEN
    MP_TAC(ISPECL [`G:A group`; `l:num`; `tu:A->A`; `r:num`; `c:num`]
      MC224_F1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `k1:num`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x:A | x IN group_carrier G /\
             (?m. group_pow G x (l EXP m) = group_id G) /\
             ITER (l EXP k1) tu x = x}` THEN
    CONJ_TAC THENL
     [USE_THEN "fx" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_1];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The exact count of the l^n-torsion: in the setting of                     *)
(* GROUP_ENDOMORPHISM_TORSION_CARD_LE_FROM_RESULTANTS (G abelian, every      *)
(* element of l-power order an l-th power) the elements killed by l^n are    *)
(* l^(deg(P) * n) in number, for every n. (The l-torsion is finite, so some  *)
(* l^k1-th iterate sg of tu fixes it; then the l-th iterate of sg fixes the  *)
(* l^2-torsion: sg x = x e with e killed by l and fixed by sg, and the i-th  *)
(* iterate of sg sends x to x e^i;                                           *)
(* ABELIAN_GROUP_TORSIONBY_CARD_POW_FROM_FIXED_PRIMARY for that iterate.)    *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_ITER_MUL_FIXED = prove
 (`!(G:A group) hh x e.
        abelian_group G /\ group_homomorphism (G,G) hh /\
        x IN group_carrier G /\ e IN group_carrier G /\
        hh x = group_mul G x e /\ hh e = e
        ==> !m. ITER m hh x = group_mul G x (group_pow G e m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ITER; group_pow; GROUP_MUL_RID] THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_MUL_ASSOC]);;

(* ========================================================================= *)
(* 1. THE RELATIVE FROBENIUS ON Pic0.                                        *)
(*                                                                           *)
(* The setting of CURVE_RELATIVE_FROBENIUS_ENDO_BIJECTIVE and of             *)
(* CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS: k finite with q elements, l a       *)
(* function field over k, k' algebraically closed, l' = k'(j(l)) a curve     *)
(* over k', and fq an endomorphism of l' that fixes the constants h'(k')     *)
(* and is the q-th power on j(l).                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* l' is algebraic, hence integral, over fq(l') (every x^q is a value of     *)
(* fq: CURVE_RELATIVE_FROBENIUS_IMAGE).                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_RELATIVE_FROBENIUS_ALGEBRAIC = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fq.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l',l') fq /\
        (!c. c IN ring_carrier k' ==> fq (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fq (j x) = j (ring_pow l x (CARD (ring_carrier k))))
        ==> algebraic_extension (l',l') fq /\ integral_extension (l',l') fq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l':D ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l',l') (fq:D->D)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fq:D->D`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (l':D ring)`) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (l',l') (fq:D->D)`)] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD (ring_carrier (k:A ring)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`]
    CURVE_RELATIVE_FROBENIUS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IMAGE_EQ_IMP_VALUES o CONJUNCT2) THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "val" o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[algebraic_extension] THEN
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    USE_THEN "val" (MP_TAC o SPEC `x:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`fq:D->D`; `l':D ring`; `l':D ring`; `x:D`;
                   `CARD (ring_carrier (k:A ring))`]
      ALGEBRAIC_OVER_POW_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_THEN
     `(fq:D->D) y = ring_pow l' x (CARD (ring_carrier (k:A ring)))`
     (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[algebraic_extension; integral_extension] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC]]);;

(* ------------------------------------------------------------------------- *)
(* The pushforward along fq of a principal divisor is principal: the         *)
(* restriction along fq is a bijection of the places of l' with residue      *)
(* degree 1 (CURVE_RELATIVE_FROBENIUS_ENDO_BIJECTIVE) and ramification index *)
(* q (CURVE_FROBENIUS_ENDO_RAMIFICATION_INDEX), so the pushforward of the    *)
(* divisor of x is the divisor of the y with fq y = x^q.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_RELATIVE_FROBENIUS_PUSHFORWARD_PRINCIPAL = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fq d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l',l') fq /\
        (!c. c IN ring_carrier k' ==> fq (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fq (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
        d IN curve_principal_divisors (k',l') h'
        ==> curve_divisor_pushforward (l',l') fq d IN
            curve_principal_divisors (k',l') h'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`]
    CURVE_RELATIVE_FROBENIUS_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(CARD (ring_carrier (k:A ring)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`]
    CURVE_RELATIVE_FROBENIUS_ENDO_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = CARD (ring_carrier (k:A ring))` THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "v1") (LABEL_TAC "v2"))
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rd"))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[BIJ; INJ; SURJ; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "inj"))
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "srj"))) THEN
  SUBGOAL_THEN `field (l':D ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l',l') (fq:D->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier l'
         ==> ((fq:D->D) y = ring_0 l' <=> y = ring_0 l')) /\
    (!x. x IN ring_carrier l'
         ==> (ring_pow l' (x:D) q = ring_0 l' <=> x = ring_0 l'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
      MP_TAC(ISPECL [`l':D ring`; `x:D`; `q:num`]
        INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k',l') ((fq:D->D) o (h':C->D)) = curve_place (k',l') h'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fq:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w x y. curve_place (k',l') (h':C->D) w /\ x IN ring_carrier l' /\
            y IN ring_carrier l' /\ (fq:D->D) y = ring_pow l' x q
            ==> curve_ord l' {z | z IN ring_carrier l' /\ fq z IN w} y =
                curve_ord l' w x`
  (LABEL_TAC "ordt") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                   `fq:D->D`; `{z | z IN ring_carrier l' /\ (fq:D->D) z IN w}`;
                   `w:D->bool`; `y:D`] CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fq:D->D`; `q:num`;
                   `w:D->bool`] CURVE_FROBENIUS_ENDO_RAMIFICATION_INDEX) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `x:D`; `q:num`] CURVE_ORD_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC
     `curve_ord l' w ((fq:D->D) y) =
      &(ramification_index
         (subring_generated l' {z | z IN ring_carrier l' /\ fq z IN w},
          subring_generated l' w) fq
         {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
      curve_ord l' {z | z IN ring_carrier l' /\ fq z IN w} y` THEN
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d ==> curve_place (k',l') (h':C->D) w`
  (LABEL_TAC "sup") THENL
   [UNDISCH_TAC
     `d IN group_carrier
            (free_abelian_group {w | curve_place (k',l') (h':C->D) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_pushforward (l',l') (fq:D->D) d IN
    group_carrier (free_abelian_group {w | curve_place (k',l') (h':C->D) w})`
  ASSUME_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fq:D->D`;
                   `d:(D->bool)frag`] CURVE_DIVISOR_PUSHFORWARD_SUPPORT) THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `v:D->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "pl" MATCH_MP_TAC THEN USE_THEN "sup" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w
        ==> dest_frag (curve_divisor_pushforward (l',l') (fq:D->D) d)
             {y | y IN ring_carrier l' /\ fq y IN w} =
            dest_frag d w`
  (LABEL_TAC "pd") THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_APPLY] THEN
    TRANS_TAC EQ_TRANS
     `isum (frag_support d)
           (\u:D->bool. if u = w then dest_frag d w else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `u:D->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `curve_place (k',l') (h':C->D) u` ASSUME_TAC THENL
       [USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `u:D->bool = w` THENL
       [UNDISCH_TAC `u:D->bool = w` THEN DISCH_THEN SUBST_ALL_TAC THEN
        REWRITE_TAC[] THEN USE_THEN "rd" (MP_TAC o SPEC `w:D->bool`) THEN
        ASM_SIMP_TAC[INT_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~({y | y IN ring_carrier l' /\ (fq:D->D) y IN u} =
          {y | y IN ring_carrier l' /\ fq y IN w})`
       (fun th -> REWRITE_TAC[th]) THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(u:D->bool = w)` THEN
        REWRITE_TAC[] THEN USE_THEN "inj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[ISUM_DELTA; frag_support; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "v1" (MP_TAC o SPEC `x:D`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
  USE_THEN "srj" (MP_TAC o SPEC `v:D->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  USE_THEN "pd" (MP_TAC o SPEC `u:D->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `curve_ord l' u (x:D)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  USE_THEN "ordt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism of Pic0 of l' induced by the pushforward along fq: the   *)
(* class of a divisor d of degree 0 goes to the class of its pushforward     *)
(* (CURVE_PIC0_PUSHFORWARD for the extension fq of l' by itself).            *)
(* ------------------------------------------------------------------------- *)

let CURVE_RELATIVE_FROBENIUS_PIC0 = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fq.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l',l') fq /\
        (!c. c IN ring_carrier k' ==> fq (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fq (j x) = j (ring_pow l x (CARD (ring_carrier k))))
        ==> ?te. group_homomorphism
                  (curve_pic0 (k',l') h',curve_pic0 (k',l') h') te /\
                 (!d. d IN group_carrier
                            (free_abelian_group
                              {w | curve_place (k',l') h' w}) /\
                      curve_divisor_degree (k',l') h' d = &0
                      ==> te (right_coset
                               (free_abelian_group
                                 {w | curve_place (k',l') h' w})
                               (curve_principal_divisors (k',l') h' INTER
                                {e | curve_divisor_degree (k',l') h' e = &0})
                               d) =
                          right_coset
                           (free_abelian_group
                             {w | curve_place (k',l') h' w})
                           (curve_principal_divisors (k',l') h' INTER
                            {e | curve_divisor_degree (k',l') h' e = &0})
                           (curve_divisor_pushforward (l',l') fq d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`]
    CURVE_RELATIVE_FROBENIUS_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fq:D->D) o (h':C->D)`;
                 `h':C->D`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_pic0 (k',l') ((fq:D->D) o (h':C->D)) = curve_pic0 (k',l') h'`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[curve_pic0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                 `fq:D->D`] CURVE_PIC0_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:(D->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_RELATIVE_FROBENIUS_PUSHFORWARD_PRINCIPAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `j:B->D`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC(rand(concl(CONJUNCT1 th))) THEN MP_TAC th) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. THE FROBENIUS DATUM OF A CURVE OVER THE ALGEBRAIC CLOSURE OF A FINITE  *)
(* FIELD.                                                                    *)
(*                                                                           *)
(* k' algebraically closed of characteristic p, every element fixed by some  *)
(* p^m-th power map (k' is algebraic over its prime field), l' a finitely    *)
(* generated curve over k'. Then l' comes from a curve l over a finite       *)
(* subfield k of k' (EXISTS_FINITE_CONSTANTFIELD_FORM_PULLBACKCONSTANTS_EQ   *)
(* at the divisor 0), with a relative Frobenius fq                           *)
(* (CURVE_RELATIVE_FROBENIUS_EXISTS) and its endomorphism te of Pic0: every  *)
(* hypothesis of CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS and of                 *)
(* CURVE_PIC0_FROBENIUS_ITERATE_FIXED holds for k, l, k', l', h', h', I,     *)
(* fq, te (the maps of k into l and of l into l' are h' and the identity).   *)
(* ========================================================================= *)

let CURVE_FROBENIUS_DATUM_EXISTS = prove
 (`!(k':A ring) (l':B ring) (h':A->B) p.
        algebraically_closed_field k' /\ prime p /\ ring_char k' = p /\
        (!a. a IN ring_carrier k'
             ==> ?m. 0 < m /\ ring_pow k' a (p EXP m) = a) /\
        finitely_generated_extension (k',l') h' /\ curve_over (k',l') h'
        ==> ?k l fq te.
              field_extension (k,l) h' /\ field_extension (k',l') h' /\
              field_extension (l,l') I /\
              FINITE (ring_carrier k) /\
              (?r. 0 < r /\ CARD (ring_carrier k) = p EXP r) /\
              curve_over (k,l) h' /\
              finitely_generated_extension (k,l) h' /\
              curve_lspace (k,l) h' frag_0 = IMAGE h' (ring_carrier k) /\
              subfield_generated l'
               (IMAGE h' (ring_carrier k') UNION ring_carrier l) = l' /\
              (!a. a IN ring_carrier k'
                   ==> ?n. 0 < n /\
                           ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
              ring_homomorphism (l',l') fq /\
              (!c. c IN ring_carrier k' ==> fq (h' c) = h' c) /\
              integral_extension (l',l') fq /\
              algebraic_extension (l',l') fq /\
              (!x. x IN ring_carrier l
                   ==> fq x = ring_pow l x (CARD (ring_carrier k))) /\
              group_homomorphism
               (curve_pic0 (k',l') h',curve_pic0 (k',l') h') te /\
              (!d. d IN group_carrier
                         (free_abelian_group
                           {w | curve_place (k',l') h' w}) /\
                   curve_divisor_degree (k',l') h' d = &0
                   ==> te (right_coset
                            (free_abelian_group
                              {w | curve_place (k',l') h' w})
                            (curve_principal_divisors (k',l') h' INTER
                             {e | curve_divisor_degree (k',l') h' e = &0})
                            d) =
                       right_coset
                        (free_abelian_group
                          {w | curve_place (k',l') h' w})
                        (curve_principal_divisors (k',l') h' INTER
                         {e | curve_divisor_degree (k',l') h' e = &0})
                        (curve_divisor_pushforward (l',l') fq d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pp chp fix fg cv" THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT) THEN
  MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `t:B`]
    CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `p:num`;
                 `frag_0:(B->bool)frag`]
    EXISTS_FINITE_CONSTANTFIELD_FORM_PULLBACKCONSTANTS_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                  EMPTY_SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `d0:(B->bool)frag`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 9 (CONJUNCTS th)))) THEN
  SUBGOAL_THEN `algebraic_extension (k:A ring,k') I` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_OF_PRIME_POWER_FIXED THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':A ring`; `l':B ring`;
                 `h':A->B`; `h':A->B`; `I:A->A`; `I:B->B`]
    CURVE_RELATIVE_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[I_THM; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `fq:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:A ring) = p` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k'
        ==> ?n. 0 < n /\
                ring_pow k' (a:A) (CARD (ring_carrier (k:A ring)) EXP n) = a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "fix" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `p EXP r = CARD (ring_carrier (k:A ring))`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXP_EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM EXP_EXP] THEN MATCH_MP_TAC RING_POW_FIXED_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l'
     (IMAGE (h':A->B) (ring_carrier k') UNION ring_carrier (l:B ring)) = l'`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[UNION_COMM] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
    MP_TAC(ISPECL
     [`l':B ring`;
      `ring_carrier (l:B ring) UNION IMAGE (h':A->B) (ring_carrier k')`]
     SUBRING_SUBSET_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':A ring`; `l':B ring`;
                 `h':A->B`; `h':A->B`; `I:B->B`; `fq:B->B`]
    CURVE_RELATIVE_FROBENIUS_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[I_THM; IMAGE_I] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':A ring`; `l':B ring`;
                 `h':A->B`; `h':A->B`; `I:B->B`; `fq:B->B`]
    CURVE_RELATIVE_FROBENIUS_PIC0) THEN
  ASM_REWRITE_TAC[I_THM; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `te:((B->bool)frag->bool)->((B->bool)frag->bool)` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `l:B ring`; `fq:B->B`;
    `te:((B->bool)frag->bool)->((B->bool)frag->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[LT_NZ]);;

(* ========================================================================= *)
(* 3. THE COUNT OF THE TORSION OF Pic0.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In the setting of section 1, for a prime ell that is not 0 in k': the     *)
(* endomorphism te of Pic0 of l' and the polynomial P of                     *)
(* CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS (monic in Z[X] of degree 2 genus,    *)
(* P(0) = q^genus prime to ell) satisfy the hypotheses of                    *)
(* GROUP_ENDOMORPHISM_PRIMARY_FIXED_FROM_RESULTANTS (every class is fixed by *)
(* a positive iterate: CURVE_PIC0_FROBENIUS_ITERATE_FIXED; the constants of  *)
(* l are k: CURVE_FROBENIUS_CONSTANTS_ARE_BASE).                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_FROBENIUS_COUNT_DATA = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fq ell.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        (!a. a IN ring_carrier k'
             ==> ?n. 0 < n /\
                     ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
        ring_homomorphism (l',l') fq /\
        (!c. c IN ring_carrier k' ==> fq (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fq (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
        prime ell /\ ~(ring_of_num k' ell = ring_0 k')
        ==> ?te (P:(1->num)->int).
              group_homomorphism
               (curve_pic0 (k',l') h',curve_pic0 (k',l') h') te /\
              ring_polynomial integer_ring P /\ monic integer_ring P /\
              poly_deg integer_ring P = 2 * curve_genus (k',l') h' /\
              ~((&ell:int) divides P (\v. 0)) /\
              (!x. x IN group_carrier (curve_pic0 (k',l') h')
                   ==> ?n. 0 < n /\ ITER n te x = x) /\
              (!n. 0 < n
                   ==> FINITE {x | x IN group_carrier
                                         (curve_pic0 (k',l') h') /\
                                   ITER n te x = x} /\
                       poly_resultant integer_ring
                        (poly_sub integer_ring
                          (ring_pow (poly_ring integer_ring (:1))
                            (poly_var integer_ring one) n)
                          (poly_const integer_ring (&1))) P =
                       &(CARD {x | x IN group_carrier
                                         (curve_pic0 (k',l') h') /\
                                   ITER n te x = x}) /\
                       CARD {x | x IN group_carrier
                                       (curve_pic0 (k',l') h') /\
                                 ITER n te x = x /\
                                 ?m. group_pow (curve_pic0 (k',l') h') x
                                               (ell EXP m) =
                                     group_id (curve_pic0 (k',l') h')} =
                       ell EXP index ell
                        (num_of_int(abs(poly_resultant integer_ring
                          (poly_sub integer_ring
                            (ring_pow (poly_ring integer_ring (:1))
                              (poly_var integer_ring one) n)
                            (poly_const integer_ring (&1))) P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`]
    CURVE_FROBENIUS_CONSTANTS_ARE_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`]
    CURVE_RELATIVE_FROBENIUS_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`]
    CURVE_RELATIVE_FROBENIUS_PIC0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `te:((D->bool)frag->bool)->((D->bool)frag->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`;
                 `te:((D->bool)frag->bool)->((D->bool)frag->bool)`]
    CURVE_PIC0_FROBENIUS_ITERATE_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`;
                 `te:((D->bool)frag->bool)->((D->bool)frag->bool)`]
    CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:(1->num)->int`; `alpha:num->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c0")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "cls"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`te:((D->bool)frag->bool)->((D->bool)frag->bool)`;
    `P:(1->num)->int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "c0" MP_TAC THEN REWRITE_TAC[coeff] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ell divides CARD (ring_carrier (k:A ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[PRIME_DIVEXP]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `prime (ring_char (k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `ell = ring_char (k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    UNDISCH_TAC `~(ring_of_num (k':C ring) ell = ring_0 k')` THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    SUBGOAL_THEN `ring_char (k':C ring) = ring_char (k:A ring)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "cls" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `ell:num`)))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The ell-torsion of Pic0, in the setting of section 1: if every class of   *)
(* ell-power order is an ell-th power, the classes killed by ell are finite  *)
(* in number, at most ell^(2 genus). This is the first half of the proof of  *)
(* the count of the ell^n-torsion for a curve with a relative Frobenius,     *)
(* with the divisibility of Pic0 as an antecedent.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PRIME_TORSION_CARD_LE_FROBENIUS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fq ell.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        (!a. a IN ring_carrier k'
             ==> ?n. 0 < n /\
                     ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
        ring_homomorphism (l',l') fq /\
        (!c. c IN ring_carrier k' ==> fq (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fq (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
        prime ell /\ ~(ring_of_num k' ell = ring_0 k') /\
        (!x. x IN group_carrier (curve_pic0 (k',l') h') /\
             (?m. group_pow (curve_pic0 (k',l') h') x (ell EXP m) =
                  group_id (curve_pic0 (k',l') h'))
             ==> ?y. y IN group_carrier (curve_pic0 (k',l') h') /\
                     group_pow (curve_pic0 (k',l') h') y ell = x)
        ==> FINITE {x | x IN group_carrier (curve_pic0 (k',l') h') /\
                        group_pow (curve_pic0 (k',l') h') x ell =
                        group_id (curve_pic0 (k',l') h')} /\
            CARD {x | x IN group_carrier (curve_pic0 (k',l') h') /\
                      group_pow (curve_pic0 (k',l') h') x ell =
                      group_id (curve_pic0 (k',l') h')} <=
            ell EXP (2 * curve_genus (k',l') h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `fq:D->D`; `ell:num`]
    CURVE_PIC0_FROBENIUS_COUNT_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `te:((D->bool)frag->bool)->((D->bool)frag->bool)`
    (X_CHOOSE_THEN `P:(1->num)->int` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k':C ring,l':D ring) h'`;
    `te:((D->bool)frag->bool)->((D->bool)frag->bool)`;
    `P:(1->num)->int`; `ell:num`]
   GROUP_ENDOMORPHISM_TORSION_CARD_LE_FROM_RESULTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN ASM_SMT_TAC[field_extension]);;

(* ------------------------------------------------------------------------- *)
(* The same for a curve over the algebraic closure of a finite field, with   *)
(* no datum: k' algebraically closed of characteristic p with every element  *)
(* fixed by some p^m-th power map, l' a finitely generated curve over k',    *)
(* ell a prime other than p.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PRIME_TORSION_CARD_LE_CHARP = prove
 (`!(k':A ring) (l':B ring) (h':A->B) p ell.
        algebraically_closed_field k' /\ prime p /\ ring_char k' = p /\
        (!a. a IN ring_carrier k'
             ==> ?m. 0 < m /\ ring_pow k' a (p EXP m) = a) /\
        finitely_generated_extension (k',l') h' /\ curve_over (k',l') h' /\
        prime ell /\ ~(ell = p) /\
        (!x. x IN group_carrier (curve_pic0 (k',l') h') /\
             (?m. group_pow (curve_pic0 (k',l') h') x (ell EXP m) =
                  group_id (curve_pic0 (k',l') h'))
             ==> ?y. y IN group_carrier (curve_pic0 (k',l') h') /\
                     group_pow (curve_pic0 (k',l') h') y ell = x)
        ==> FINITE {x | x IN group_carrier (curve_pic0 (k',l') h') /\
                        group_pow (curve_pic0 (k',l') h') x ell =
                        group_id (curve_pic0 (k',l') h')} /\
            CARD {x | x IN group_carrier (curve_pic0 (k',l') h') /\
                      group_pow (curve_pic0 (k',l') h') x ell =
                      group_id (curve_pic0 (k',l') h')} <=
            ell EXP (2 * curve_genus (k',l') h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `p:num`]
    CURVE_FROBENIUS_DATUM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `fq:B->B`;
    `te:((B->bool)frag->bool)->((B->bool)frag->bool)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (filter (not o is_exists o concl) (CONJUNCTS th))) THEN
  MATCH_MP_TAC CURVE_PIC0_PRIME_TORSION_CARD_LE_FROBENIUS THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `l:B ring`; `h':A->B`; `I:B->B`; `fq:B->B`] THEN
  ASM_REWRITE_TAC[I_THM; IMAGE_I] THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The n-torsion for n prime to p: if for every prime ell dividing n every   *)
(* class of ell-power order is an ell-th power, the classes killed by n are  *)
(* finite in number, at most n^(2 genus)                                     *)
(* (ABELIAN_GROUP_TORSION_CARD_LE_FROM_PRIMES). The hypothesis that p does   *)
(* not divide n contains n <> 0.                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_TORSION_CARD_LE_CHARP = prove
 (`!(k':A ring) (l':B ring) (h':A->B) p n.
        algebraically_closed_field k' /\ prime p /\ ring_char k' = p /\
        (!a. a IN ring_carrier k'
             ==> ?m. 0 < m /\ ring_pow k' a (p EXP m) = a) /\
        finitely_generated_extension (k',l') h' /\ curve_over (k',l') h' /\
        ~(p divides n) /\
        (!ell x. prime ell /\ ell divides n /\
                 x IN group_carrier (curve_pic0 (k',l') h') /\
                 (?m. group_pow (curve_pic0 (k',l') h') x (ell EXP m) =
                      group_id (curve_pic0 (k',l') h'))
                 ==> ?y. y IN group_carrier (curve_pic0 (k',l') h') /\
                         group_pow (curve_pic0 (k',l') h') y ell = x)
        ==> FINITE {x | x IN group_carrier (curve_pic0 (k',l') h') /\
                        group_pow (curve_pic0 (k',l') h') x n =
                        group_id (curve_pic0 (k',l') h')} /\
            CARD {x | x IN group_carrier (curve_pic0 (k',l') h') /\
                      group_pow (curve_pic0 (k',l') h') x n =
                      group_id (curve_pic0 (k',l') h')} <=
            n EXP (2 * curve_genus (k',l') h')`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pp chp fix fg cv pn dv" THEN
  MATCH_MP_TAC ABELIAN_GROUP_TORSION_CARD_LE_FROM_PRIMES THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    ASM_MESON_TAC[FINITELY_GENERATED_IMP_FIELD_EXTENSION; field_extension];
    ASM_MESON_TAC[DIVIDES_0];
    ALL_TAC] THEN
  X_GEN_TAC `ell:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PIC0_PRIME_TORSION_CARD_LE_CHARP THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
  USE_THEN "dv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_pic0_count_saved_interface;;
type_invention_error := mg_pic0_count_saved_tie;;
