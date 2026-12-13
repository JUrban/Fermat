(* ========================================================================= *)
(* THE GROWTH OF THE TORSION OF PRIME POWER ORDER OF Pic0 OF A CURVE OVER    *)
(* THE ALGEBRAIC CLOSURE OF A FINITE FIELD, UP TO CONSTANT FACTORS.          *)
(*                                                                           *)
(* k' is an algebraically closed field of characteristic p all of whose      *)
(* elements are fixed by some p^m-th power map, l' is a function field of    *)
(* one variable over k' (curve_over, finitely generated), g is its genus and *)
(* ell is a prime other than p. Then the classes of Pic0 of l' killed by     *)
(* ell^e are finite in number for every e, and their number N e satisfies    *)
(*      N e <= c2 * ell^(2 g e)   and   ell^(2 g e) <= c1 * N e              *)
(* for two constants c1 <> 0 and c2 that do not depend on e:                 *)
(*  CURVE_PIC0_PRIME_POWER_TORSION_GROWTH_CHARP    both bounds;              *)
(*  CURVE_PIC0_PRIME_POWER_TORSION_GROWTH_FROBENIUS  the same for a curve    *)
(*     with a Frobenius datum (a model over a finite field and its relative  *)
(*     Frobenius);                                                           *)
(*  G6_TORQ_U, G6_TORQ_L   the two bounds one by one, the prime given by     *)
(*     ~(ring_of_num k' ell = ring_0 k').                                    *)
(* Nothing is special to a particular curve, and no divisibility of Pic0 is  *)
(* used: with the divisibility of the classes of ell-power order the count   *)
(* is exact, N e = ell^(2 g e) (CURVE_PIC0_PRIME_POWER_TORSION_CARD_CHARP of *)
(* FLT/mg_pic0_count.ml).                                                    *)
(*                                                                           *)
(* THE PROOF. FLT/mg_pic0_count.ml gives a model of l' over a finite         *)
(* field with its relative Frobenius and the endomorphism te of Pic0 that    *)
(* it induces (CURVE_FROBENIUS_DATUM_EXISTS), and a monic integer polynomial *)
(* P of degree 2 g with ell not dividing P(0) such that every class is fixed *)
(* by a positive iterate of te and the classes fixed by the n-th iterate are *)
(* |Res(X^n - 1, P)| in number, ell^v of them of ell-power order, v the      *)
(* valuation at ell (CURVE_PIC0_FROBENIUS_COUNT_DATA). So some iterate tu of *)
(* te has exactly ell^(2 g k + c) fixed classes of ell-power order under its *)
(* ell^k-th iterate, for every k, and every class of ell-power order is      *)
(* fixed by one of these iterates (GROUP_ENDOMORPHISM_PRIMARY_FIXED_FROM_    *)
(* RESULTANTS). The growth theorem for an endomorphism of an abelian group   *)
(* with such counts (ABELIAN_GROUP_TORSION_GROWTH_FROM_FIXED_PRIMARY of      *)
(* FLT/mg_torsion_growth.ml) turns them into the two bounds:                 *)
(* GROUP_ENDOMORPHISM_TORSION_GROWTH_FROM_RESULTANTS, in the section GENERAL *)
(* LEMMAS (no curve).                                                        *)
(*                                                                           *)
(* No new definitions. The file pins the numeral priorities after its needs  *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)

let mg_pic0_growth_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pic0_count.ml";;
type_invention_error := false;;
needs "FLT/mg_torsion_growth.ml";;

let mg_pic0_growth_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The growth of the torsion from counts of fixed points.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An endomorphism te of an abelian group G whose iterates have finitely     *)
(* many fixed points, counted by the resultants of X^n - 1 with a monic      *)
(* integer polynomial P, the l-primary ones l^(the l-adic valuation of that  *)
(* resultant) in number, every element being fixed by a positive iterate     *)
(* (the antecedents of GROUP_ENDOMORPHISM_PRIMARY_FIXED_FROM_RESULTANTS).    *)
(* For a prime l that does not divide P(0) the elements killed by l^e are    *)
(* finite in number, at most c2 * l^(deg(P) * e) and at least                *)
(* l^(deg(P) * e) / c1, for constants c1 <> 0 and c2. No divisibility of G   *)
(* is used; with it the number is l^(deg(P) * e)                             *)
(* (GROUP_ENDOMORPHISM_TORSION_POW_CARD_FROM_RESULTANTS).                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_ENDOMORPHISM_TORSION_GROWTH_FROM_RESULTANTS = prove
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
                      (poly_const integer_ring (&1))) P))))
        ==> (?c2. !e. FINITE {x | x IN group_carrier G /\
                                  group_pow G x (l EXP e) = group_id G} /\
                      CARD {x | x IN group_carrier G /\
                                group_pow G x (l EXP e) = group_id G} <=
                      c2 * l EXP (poly_deg integer_ring P * e)) /\
            (?c1. ~(c1 = 0) /\
                  !e. l EXP (poly_deg integer_ring P * e) <=
                      c1 * CARD {x | x IN group_carrier G /\
                                     group_pow G x (l EXP e) = group_id G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `te:A->A`; `P:(1->num)->int`; `l:num`]
    GROUP_ENDOMORPHISM_PRIMARY_FIXED_FROM_RESULTANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (X_CHOOSE_THEN `c:num`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ABELIAN_GROUP_TORSION_GROWTH_FROM_FIXED_PRIMARY THEN
  MAP_EVERY EXISTS_TAC [`ITER m0 (te:A->A)`; `c:num`] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITERATE; HAS_SIZE]);;

(* ========================================================================= *)
(* The growth of the torsion of prime power order of Pic0.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a curve with a Frobenius datum (the antecedents of                    *)
(* CURVE_PIC0_FROBENIUS_COUNT_DATA) and a prime ell that is not zero in the  *)
(* constant field: the classes killed by ell^e are finite in number, at most *)
(* c2 * ell^(2 genus * e) and at least ell^(2 genus * e) / c1.               *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PRIME_POWER_TORSION_GROWTH_FROBENIUS = prove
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
        ==> (?c2. !e. FINITE {x | x IN group_carrier
                                        (curve_pic0 (k',l') h') /\
                                  group_pow (curve_pic0 (k',l') h') x
                                            (ell EXP e) =
                                  group_id (curve_pic0 (k',l') h')} /\
                      CARD {x | x IN group_carrier
                                      (curve_pic0 (k',l') h') /\
                                group_pow (curve_pic0 (k',l') h') x
                                          (ell EXP e) =
                                group_id (curve_pic0 (k',l') h')} <=
                      c2 * ell EXP (2 * curve_genus (k',l') h' * e)) /\
            (?c1. ~(c1 = 0) /\
                  !e. ell EXP (2 * curve_genus (k',l') h' * e) <=
                      c1 * CARD {x | x IN group_carrier
                                           (curve_pic0 (k',l') h') /\
                                     group_pow (curve_pic0 (k',l') h') x
                                               (ell EXP e) =
                                     group_id (curve_pic0 (k',l') h')})`,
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
   GROUP_ENDOMORPHISM_TORSION_GROWTH_FROM_RESULTANTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The same for every curve over an algebraically closed field of            *)
(* characteristic p all of whose elements are fixed by some p^m-th power     *)
(* map, and every prime ell other than p (the Frobenius datum:               *)
(* CURVE_FROBENIUS_DATUM_EXISTS).                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PRIME_POWER_TORSION_GROWTH_CHARP = prove
 (`!(k':A ring) (l':B ring) (h':A->B) p ell.
        algebraically_closed_field k' /\ prime p /\ ring_char k' = p /\
        (!a. a IN ring_carrier k'
             ==> ?m. 0 < m /\ ring_pow k' a (p EXP m) = a) /\
        finitely_generated_extension (k',l') h' /\ curve_over (k',l') h' /\
        prime ell /\ ~(ell = p)
        ==> (?c2. !e. FINITE {x | x IN group_carrier
                                        (curve_pic0 (k',l') h') /\
                                  group_pow (curve_pic0 (k',l') h') x
                                            (ell EXP e) =
                                  group_id (curve_pic0 (k',l') h')} /\
                      CARD {x | x IN group_carrier
                                      (curve_pic0 (k',l') h') /\
                                group_pow (curve_pic0 (k',l') h') x
                                          (ell EXP e) =
                                group_id (curve_pic0 (k',l') h')} <=
                      c2 * ell EXP (2 * curve_genus (k',l') h' * e)) /\
            (?c1. ~(c1 = 0) /\
                  !e. ell EXP (2 * curve_genus (k',l') h' * e) <=
                      c1 * CARD {x | x IN group_carrier
                                           (curve_pic0 (k',l') h') /\
                                     group_pow (curve_pic0 (k',l') h') x
                                               (ell EXP e) =
                                     group_id (curve_pic0 (k',l') h')})`,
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
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':A ring`; `l':B ring`;
                 `h':A->B`; `h':A->B`; `I:B->B`; `fq:B->B`; `ell:num`]
    CURVE_PIC0_PRIME_POWER_TORSION_GROWTH_FROBENIUS) THEN
  ASM_REWRITE_TAC[I_THM; IMAGE_I] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[DIVIDES_PRIME_PRIME];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The two bounds one by one, the prime p given as not zero in k: the upper  *)
(* and the lower half of the count of the classes killed by p^e, up to       *)
(* constant factors.                                                         *)
(* ------------------------------------------------------------------------- *)

let G6_TORQ_U = prove
 (`!(k:A ring) (l:B ring) (h:A->B) q p.
     algebraically_closed_field k /\ prime q /\ ring_char k = q /\
     (!a. a IN ring_carrier k ==> ?n. 0 < n /\ ring_pow k a (q EXP n) = a) /\
     finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
     prime p /\ ~(ring_of_num k p = ring_0 k)
     ==> ?c2. !e. FINITE {y | y IN group_carrier (curve_pic0 (k,l) h) /\
                              group_pow (curve_pic0 (k,l) h) y (p EXP e) =
                              group_id (curve_pic0 (k,l) h)} /\
                  CARD {y | y IN group_carrier (curve_pic0 (k,l) h) /\
                            group_pow (curve_pic0 (k,l) h) y (p EXP e) =
                            group_id (curve_pic0 (k,l) h)} <=
                  c2 * p EXP (2 * curve_genus (k,l) h * e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:num`; `p:num`]
    CURVE_PIC0_PRIME_POWER_TORSION_GROWTH_CHARP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k:A ring) p = ring_0 k)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

let G6_TORQ_L = prove
 (`!(k:A ring) (l:B ring) (h:A->B) q p.
     algebraically_closed_field k /\ prime q /\ ring_char k = q /\
     (!a. a IN ring_carrier k ==> ?n. 0 < n /\ ring_pow k a (q EXP n) = a) /\
     finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
     prime p /\ ~(ring_of_num k p = ring_0 k)
     ==> ?c1. ~(c1 = 0) /\
              !e. p EXP (2 * curve_genus (k,l) h * e) <=
                  c1 * CARD {y | y IN group_carrier (curve_pic0 (k,l) h) /\
                                 group_pow (curve_pic0 (k,l) h) y (p EXP e) =
                                 group_id (curve_pic0 (k,l) h)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:num`; `p:num`]
    CURVE_PIC0_PRIME_POWER_TORSION_GROWTH_CHARP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k:A ring) p = ring_0 k)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_pic0_growth_saved_interface;;
type_invention_error := mg_pic0_growth_saved_tie;;
