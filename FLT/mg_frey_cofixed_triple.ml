(* ========================================================================= *)
(* The triple of the quotient of a Frey curve by a cofixed line.             *)
(*                                                                           *)
(* FREY_COFIXED_QUOTIENT_TRIPLE: let (a,b,c,p) be as in frey_package, N a    *)
(* subgroup of order p of E[p] of the Frey model with trivial Galois action  *)
(* on E[p]/N, B an integral model with a Galois-equivariant homomorphism ph  *)
(* of kernel N as in EC_QUOTIENT_DATUM_PRIME_J (multiplicative where the     *)
(* Frey model is, away from p, with the zero components related, and with    *)
(* the j-invariant of Velu's quotient by a generator Q of N). If every       *)
(* Galois-fixed point of order p of B is outside the zero component at       *)
(* every multiplicative prime other than p, then the images of the three     *)
(* points of order 2 have abscissas xa, xb, xc with 4 xa, 4 xb, 4 xc         *)
(* integers ea, eb, ec, and with gd the common divisor of the differences:   *)
(* eb - ec = gd Ya, ec - ea = gd Yb, ea - eb = gd Yc, the Y pairwise         *)
(* coprime, and up to powers of p: abs Ya = abs a^(p^2),                     *)
(* 2^(4p-4) abs Yb = abs b^(p^2), abs Yc = abs c^(p^2).                      *)
(* Proof: the line N lies in the zero component at every multiplicative      *)
(* prime l not p (EC_QUOTIENT_STABLE_LINE_ZERO_COMPONENT), so                *)
(* ord_l disc(B) = p ord_l disc (EC_VELU_DISC_INDEX_ZERO_COMPONENT); the     *)
(* point of order 2 in the zero component is the same for both curves        *)
(* (EC_ZERO_COMPONENT_TWO_TORSION_TRANSFER) and is read off the differences  *)
(* of the roots (EC_TORS2_RATIONAL_TRIPLE, EC_TORS2_ZERO_COMPONENT_LABEL);   *)
(* at the good primes j is integral (EC_VELU_GOOD_PRIME_J_INTEGRAL); then    *)
(* ISOGENY_TRIPLE_SIZES.                                                     *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_frey_cofixed_triple_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_torsion.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_tors2.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_label.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_good.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_arith.ml";;

let mg_frey_cofixed_triple_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let FREY_COFIXED_QUOTIENT_TRIPLE = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N B1 B2 B3 B4 B6 ph Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
          galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\ frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
          /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int
          k A3,ring_of_int k A4,ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) p /\ FINITE N /\ CARD N = p /\
        (!f R. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
          R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) p
               ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                 A3,ring_of_int k A4,ring_of_int k A6) (ec_map f R) (ec_neg
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                 A3,ring_of_int k A4,ring_of_int k A6) R) IN N) /\
        ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        group_homomorphism (ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),ec_group
          (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,ring_of_int k
          B4,ring_of_int k B6)) ph /\
        (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) R ==> (ph R = NONE <=> R IN N))
          /\
        (!f R. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
          ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) R ==> ph(ec_map f R) = ec_map f
          (ph R)) /\
        (!q. prime q /\ ~(q = p) /\ (&q:int) divides
          ec_disc(integer_ring,A1,A2,A3,A4,A6) /\ ~((&q:int) divides
          ec_c4(integer_ring,A1,A2,A3,A4,A6))
             ==> (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
               ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
                 !v m R. valuation_lies_over k (v,m) q /\ ec_curve
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                   A3,ring_of_int k A4,ring_of_int k A6) R
                         ==> (ec_zero_component k (v,m) (B1,B2,B3,B4,B6) (ph R)
                           <=>
                              ?R0. R0 IN N /\
                                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                                     (ec_add (k,ring_of_int k A1,ring_of_int k
                                     A2,ring_of_int k A3,ring_of_int k
                                     A4,ring_of_int k A6) R (ec_neg
                                     (k,ring_of_int k A1,ring_of_int k
                                     A2,ring_of_int k A3,ring_of_int k
                                     A4,ring_of_int k A6) R0)))) /\
        Q IN N /\ group_element_order (ec_group (k,ring_of_int k A1,ring_of_int
          k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) Q = p /\
        ring_div k (ring_pow k (ring_of_int k
          (ec_c4(integer_ring,B1,B2,B3,B4,B6))) 3) (ring_of_int k
          (ec_disc(integer_ring,B1,B2,B3,B4,B6))) =
        ring_div k (ring_pow k (ec_c4(ec_velu_quotient (k,ring_of_int k
          A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k
          A6) (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,ring_of_int
          k A3,ring_of_int k A4,ring_of_int k A6) Q ((p - 1) DIV 2)))) 3)
          (ec_disc(ec_velu_quotient (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
          (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) Q ((p - 1) DIV 2)))) /\
        (!P l v m. P IN group_carrier(ec_group (k,ring_of_int k B1,ring_of_int
          k B2,ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)) /\
                   (!f. f IN group_carrier(galois_group(subfield_generated k
                     {},k) I) ==> ec_map f P = P) /\
                   group_element_order (ec_group (k,ring_of_int k
                     B1,ring_of_int k B2,ring_of_int k B3,ring_of_int k
                     B4,ring_of_int k B6)) P = p /\
                   prime l /\ ~(l = p) /\ (&l:int) divides
                     ec_disc(integer_ring,B1,B2,B3,B4,B6) /\ ~((&l:int) divides
                     ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
                   valuation_lies_over k (v,m) l
                   ==> ~ec_zero_component k (v,m) (B1,B2,B3,B4,B6) P)
        ==> ?xa ya xb yb xc yc ea eb ec gd Ya Yb Yc.
              ph(SOME(ring_neg k (ring_div k (ring_of_int k (b pow p))
                (ring_of_num k 4)),ring_div k (ring_of_int k (b pow p))
                (ring_of_num k 8))) = SOME(xa,ya) /\
              ph(SOME(ring_div k (ring_of_int k (a pow p)) (ring_of_num k
                4),ring_neg k (ring_div k (ring_of_int k (a pow p))
                (ring_of_num k 8)))) = SOME(xb,yb) /\
              ph(SOME(ring_0 k,ring_0 k)) = SOME(xc,yc) /\
              ring_of_int k ea = ring_mul k (ring_of_num k 4) xa /\
              ring_of_int k eb = ring_mul k (ring_of_num k 4) xb /\
              ring_of_int k ec = ring_mul k (ring_of_num k 4) xc /\
              eb - ec = gd * Ya /\ ec - ea = gd * Yb /\ ea - eb = gd * Yc /\
              coprime(Ya,Yb) /\ coprime(Yb,Yc) /\ coprime(Yc,Ya) /\ Ya + Yb +
                Yc = &0 /\
              (?i u. abs Ya * &p pow i = abs a pow (p EXP 2) * &p pow u) /\
              (?i u. &2 pow (4 * p - 4) * abs Yb * &p pow i = abs b pow (p EXP
                2) * &p pow u) /\
              (?i u. abs Yc * &p pow i = abs c pow (p EXP 2) * &p pow u)`,
  let lab_b xs es =
  MP_TAC(ISPECL ([`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `l:num`; `v:A->bool`; `m:A->bool`] @
                 xs @ es) EC_TORS2_ZERO_COMPONENT_LABEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] in
  let lab_w xs es =
  MP_TAC(ISPECL ([`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `l:num`; `v:A->bool`; `m:A->bool`] @
                 xs @ es) EC_TORS2_ZERO_COMPONENT_LABEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  let transfer t =
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `l:num`; `v:A->bool`; `m:A->bool`;
                 `p:num`; `N:(A#A)option->bool`; t]
    EC_ZERO_COMPONENT_TWO_TORSION_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "trvm" (MP_TAC o SPEC t) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i cs) [0;1;2;3;4;5;6;7;8;10;15;16]) THEN
    LABEL_TAC "cof" (el 9 cs) THEN LABEL_TAC "hom" (el 11 cs) THEN
    LABEL_TAC "ker" (el 12 cs) THEN LABEL_TAC "equi" (el 13 cs) THEN
    LABEL_TAC "tr" (el 14 cs) THEN LABEL_TAC "jeq" (el 17 cs) THEN
    LABEL_TAC "off" (el 18 cs)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
    `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ODD p /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_ODD; PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
    `A2:int`; `A3:int`; `A4:int`; `A6:int`] FREY_TWO_TORSION_POINTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 9 cs)) THEN
    MAP_EVERY (ASSUME_TAC o GSYM) (map (fun i -> el i cs) [6;7;8]) THEN
    LABEL_TAC "rat" (el 9 cs)) THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) 2 ==> ec_curve (k,ring_of_int k
     A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R`
  (LABEL_TAC "t2c") THENL
   [SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) (SOME(ring_neg k (ring_div k
     (ring_of_int k (b pow p)) (ring_of_num k 4)),ring_div k (ring_of_int k (b
     pow p)) (ring_of_num k 8))) /\
    ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int
      k A4,ring_of_int k A6) (SOME(ring_div k (ring_of_int k (a pow p))
      (ring_of_num k 4),ring_neg k (ring_div k (ring_of_int k (a pow p))
      (ring_of_num k 8)))) /\
    ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int
      k A4,ring_of_int k A6) (SOME(ring_0 k,ring_0 k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "t2c" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Q IN group_carrier(ec_group (k:A ring,ring_of_int k A1,ring_of_int k
     A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k
     A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
     `N:(A#A)option->bool`]
      SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) 2 /\ ~(R = NONE)
        ==> ?x y. (ph:(A#A)option->(A#A)option) R = SOME(x,y)`
  (LABEL_TAC "img") THENL
   [X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
    MATCH_MP_TAC(prove
     (`!z:(A#A)option. ~(z = NONE) ==> ?x y. z = SOME(x,y)`,
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_INJ;
                  PAIR_EQ] THEN MESON_TAC[])) THEN
    USE_THEN "ker" (MP_TAC o SPEC `R:(A#A)option`) THEN
    ANTS_TAC THENL
     [USE_THEN "t2c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
      `A6:int`; `p:num`; `R:(A#A)option`]
      EC_TORS_COPRIME_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(R:(A#A)option) IN N` THEN
    UNDISCH_TAC
     `N SUBSET ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int
       k A3,ring_of_int k A4,ring_of_int k A6) p` THEN
    SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "img" (MP_TAC o SPEC `SOME(ring_neg (k:A ring) (ring_div k
    (ring_of_int k (b pow p)) (ring_of_num k 4)),ring_div k (ring_of_int k (b
    pow p)) (ring_of_num k 8))`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT];
    DISCH_THEN(X_CHOOSE_THEN `xa:A` (X_CHOOSE_THEN `ya:A` ASSUME_TAC))] THEN
  USE_THEN "img" (MP_TAC o SPEC `SOME(ring_div (k:A ring) (ring_of_int k (a pow
    p)) (ring_of_num k 4),ring_neg k (ring_div k (ring_of_int k (a pow p))
    (ring_of_num k 8)))`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT];
    DISCH_THEN(X_CHOOSE_THEN `xb:A` (X_CHOOSE_THEN `yb:A` ASSUME_TAC))] THEN
  USE_THEN "img" (MP_TAC o SPEC `SOME(ring_0 (k:A ring),ring_0 k)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT];
    DISCH_THEN(X_CHOOSE_THEN `xc:A` (X_CHOOSE_THEN `yc:A` ASSUME_TAC))] THEN
  SUBGOAL_THEN
   `SOME(xa:A,ya:A) IN ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int
     k B3,ring_of_int k B4,ring_of_int k B6) 2 /\
    SOME(xb:A,yb:A) IN ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int
      k B3,ring_of_int k B4,ring_of_int k B6) 2 /\
    SOME(xc:A,yc:A) IN ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int
      k B3,ring_of_int k B4,ring_of_int k B6) 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
       `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                     `ph:(A#A)option->(A#A)option`; `2`; `SOME(ring_neg (k:A
                       ring) (ring_div k (ring_of_int k (b pow p)) (ring_of_num
                       k 4)),ring_div k (ring_of_int k (b pow p)) (ring_of_num
                       k 8))`]
        EC_HOMOMORPHISM_TORS);
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
        `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                     `ph:(A#A)option->(A#A)option`; `2`; `SOME(ring_div (k:A
                       ring) (ring_of_int k (a pow p)) (ring_of_num k
                       4),ring_neg k (ring_div k (ring_of_int k (a pow p))
                       (ring_of_num k 8)))`]
        EC_HOMOMORPHISM_TORS);
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
        `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                     `ph:(A#A)option->(A#A)option`; `2`; `SOME(ring_0 (k:A
                       ring),ring_0 k)`]
        EC_HOMOMORPHISM_TORS)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(xa:A = xb) /\ ~(xa = xc) /\ ~(xb = xc)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
                     `ring_of_int k B3:A`; `ring_of_int k B4:A`;
                     `ring_of_int k B6:A`; `xb:A`; `ya:A`; `yb:A`]
        EC_TORS_TWO_SAME_X) THEN
      ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
        `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                     `ph:(A#A)option->(A#A)option`; `N:(A#A)option->bool`;
                     `p:num`; `SOME(ring_neg (k:A ring) (ring_div k
                       (ring_of_int k (b pow p)) (ring_of_num k 4)),ring_div k
                       (ring_of_int k (b pow p)) (ring_of_num k 8))`;
                       `SOME(ring_div (k:A ring) (ring_of_int k (a pow p))
                       (ring_of_num k 4),ring_neg k (ring_div k (ring_of_int k
                       (a pow p)) (ring_of_num k 8)))`]
        EC_HOMOMORPHISM_INJECTIVE_TWO_TORSION);
      MP_TAC(ISPECL [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
                     `ring_of_int k B3:A`; `ring_of_int k B4:A`;
                     `ring_of_int k B6:A`; `xc:A`; `ya:A`; `yc:A`]
        EC_TORS_TWO_SAME_X) THEN
      ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
        `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                     `ph:(A#A)option->(A#A)option`; `N:(A#A)option->bool`;
                     `p:num`; `SOME(ring_neg (k:A ring) (ring_div k
                       (ring_of_int k (b pow p)) (ring_of_num k 4)),ring_div k
                       (ring_of_int k (b pow p)) (ring_of_num k 8))`;
                       `SOME(ring_0 (k:A ring),ring_0 k)`]
        EC_HOMOMORPHISM_INJECTIVE_TWO_TORSION);
      MP_TAC(ISPECL [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
                     `ring_of_int k B3:A`; `ring_of_int k B4:A`;
                     `ring_of_int k B6:A`; `xc:A`; `yb:A`; `yc:A`]
        EC_TORS_TWO_SAME_X) THEN
      ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
        `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                     `ph:(A#A)option->(A#A)option`; `N:(A#A)option->bool`;
                     `p:num`; `SOME(ring_div (k:A ring) (ring_of_int k (a pow
                       p)) (ring_of_num k 4),ring_neg k (ring_div k
                       (ring_of_int k (a pow p)) (ring_of_num k 8)))`;
                       `SOME(ring_0 (k:A ring),ring_0 k)`]
        EC_HOMOMORPHISM_INJECTIVE_TWO_TORSION)] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(xb:A = xa) /\ ~(xc = xa) /\ ~(xc:A = xb)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> f (xa:A) = xa /\ f xb = xb /\ f xc = xc`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      ALL_TAC] THEN
    USE_THEN "rat" (MP_TAC o SPEC `f:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "equi" (MP_TAC o SPECL [`f:A->A`; `SOME(ring_neg (k:A ring)
      (ring_div k (ring_of_int k (b pow p)) (ring_of_num k 4)),ring_div k
      (ring_of_int k (b pow p)) (ring_of_num k 8))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "equi" (MP_TAC o SPECL [`f:A->A`; `SOME(ring_div (k:A ring)
      (ring_of_int k (a pow p)) (ring_of_num k 4),ring_neg k (ring_div k
      (ring_of_int k (a pow p)) (ring_of_num k 8)))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "equi" (MP_TAC o SPECL [`f:A->A`; `SOME(ring_0 (k:A ring),ring_0
      k)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `xa:A`; `ya:A`; `xb:A`; `yb:A`; `xc:A`;
                 `yc:A`] EC_TORS2_RATIONAL_TRIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ea:int` (X_CHOOSE_THEN `eb:int`
   (X_CHOOSE_THEN `ec:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `coprime((a:int) pow p,b pow p) /\ (&2:int) divides b pow p /\
    &256 * ec_disc(integer_ring,A1,A2,A3,A4,A6) =
    ((a:int) pow p * b pow p * c pow p) pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INT_COPRIME_POW_IMP THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[INT_PRIME_DIVIDES_POW_EQ; PRIME_2];
      MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
        `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      REWRITE_TAC[INT_POW_MUL; INT_POW_POW] THEN
      REWRITE_TAC[ARITH_RULE `p * 2 = 2 * p`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l = p) /\
      (&l:int) divides a pow p * b pow p * c pow p
      ==> ~((&l:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
          index l (num_of_int(abs(ec_disc(integer_ring,B1,B2,B3,B4,B6)))) =
          p * index l (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))))
            /\
          ((&l:int) divides (eb - ec) <=> (&l:int) divides a pow p) /\
          ((&l:int) divides (ec - ea) <=> (&l:int) divides b pow p) /\
          ((&l:int) divides (ea - eb) <=> (&l:int) divides c pow p)`
  (LABEL_TAC "mult") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  UNDISCH_TAC `~(l:num = p)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(GSYM th)) THEN
  SUBGOAL_THEN `(&l:int) divides a * b * c` ASSUME_TAC THENL
   [UNDISCH_TAC `(&l:int) divides a pow p * b pow p * c pow p` THEN
    ASM_SIMP_TAC[INT_PRIME_DIVIDES_POW_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&l:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
     `A3:int`; `A4:int`; `A6:int`; `l:num`] FREY_CURVE_INT_DISC_DIVIDES) THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
      `A3:int`; `A4:int`; `A6:int`; `l:num`] FREY_CURVE_INT_C4) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "tr" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "trl"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`]
    ALGEBRAICALLY_CLOSED_VALUATION_OVER_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. ec_curve (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) R
        ==> (ec_zero_component k (v,m) (B1,B2,B3,B4,B6) (ph R) <=>
             ?R0. R0 IN N /\
                  ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                     A3,ring_of_int k A4,ring_of_int k A6) R (ec_neg
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                     A3,ring_of_int k A4,ring_of_int k A6) R0)))`
  (LABEL_TAC "trvm") THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "trl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier(ec_group (k:A ring,ring_of_int k B1,ring_of_int k
     B2,ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)) /\
        (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I) ==>
          ec_map f P = P) /\
        group_element_order (ec_group (k,ring_of_int k B1,ring_of_int k
          B2,ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)) P = p
        ==> ~ec_zero_component k (v,m) (B1,B2,B3,B4,B6) P`
  (LABEL_TAC "offvm") THENL
   [X_GEN_TAC `P:(A#A)option` THEN STRIP_TAC THEN
    USE_THEN "off" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`; `p:num`;
    `N:(A#A)option->bool`;
                 `ph:(A#A)option->(A#A)option`; `l:num`; `v:A->bool`;
                 `m:A->bool`] EC_QUOTIENT_STABLE_LINE_ZERO_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "nz")] THEN
  SUBGOAL_THEN `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (Q:(A#A)option)`
  ASSUME_TAC THENL
   [USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`; `p:num`; `Q:(A#A)option`;
    `l:num`;
                 `v:A->bool`; `m:A->bool`]
    EC_VELU_DISC_INDEX_ZERO_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [lab_b [`xa:A`; `ya:A`; `xb:A`; `yb:A`; `xc:A`; `yc:A`]
                  [`ea:int`; `eb:int`; `ec:int`] THEN
    lab_w [`ring_neg (k:A ring) (ring_div k (ring_of_int k (b pow p))
      (ring_of_num k 4))`; `ring_div (k:A ring) (ring_of_int k (b pow p))
      (ring_of_num k 8)`; `ring_div (k:A ring) (ring_of_int k (a pow p))
      (ring_of_num k 4)`; `ring_neg (k:A ring) (ring_div k (ring_of_int k (a
      pow p)) (ring_of_num k 8))`;
                   `ring_0 (k:A ring)`; `ring_0 (k:A ring)`]
                  [`--((b:int) pow p)`; `(a:int) pow p`; `&0:int`] THEN
    REWRITE_TAC[INT_SUB_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    transfer `SOME(ring_neg (k:A ring) (ring_div k (ring_of_int k (b
      pow p)) (ring_of_num k 4)),ring_div k (ring_of_int k (b pow p))
      (ring_of_num k 8))`;
    lab_b [`xb:A`; `yb:A`; `xc:A`; `yc:A`; `xa:A`; `ya:A`]
                  [`eb:int`; `ec:int`; `ea:int`] THEN
    lab_w [`ring_div (k:A ring) (ring_of_int k (a pow p)) (ring_of_num
      k 4)`; `ring_neg (k:A ring) (ring_div k (ring_of_int k (a pow p))
      (ring_of_num k 8))`; `ring_0 (k:A ring)`;
                   `ring_0 (k:A ring)`; `ring_neg (k:A ring) (ring_div k
                     (ring_of_int k (b pow p)) (ring_of_num k 4))`; `ring_div
                     (k:A ring) (ring_of_int k (b pow p)) (ring_of_num k 8)`]
                  [`(a:int) pow p`; `&0:int`; `--((b:int) pow p)`] THEN
    REWRITE_TAC[INT_ARITH `&0 - --x:int = x`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    transfer `SOME(ring_div (k:A ring) (ring_of_int k (a pow p))
      (ring_of_num k 4),ring_neg k (ring_div k (ring_of_int k (a pow p))
      (ring_of_num k 8)))`;
    lab_b [`xc:A`; `yc:A`; `xa:A`; `ya:A`; `xb:A`; `yb:A`]
                  [`ec:int`; `ea:int`; `eb:int`] THEN
    lab_w [`ring_0 (k:A ring)`; `ring_0 (k:A ring)`; `ring_neg (k:A
      ring) (ring_div k (ring_of_int k (b pow p)) (ring_of_num k 4))`;
                   `ring_div (k:A ring) (ring_of_int k (b pow p)) (ring_of_num
                     k 8)`; `ring_div (k:A ring) (ring_of_int k (a pow p))
                     (ring_of_num k 4)`; `ring_neg (k:A ring) (ring_div k
                     (ring_of_int k (a pow p)) (ring_of_num k 8))`]
                  [`&0:int`; `--((b:int) pow p)`; `(a:int) pow p`] THEN
    REWRITE_TAC[INT_ARITH `--y - x:int = --(x + y)`] THEN
    UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; INT_DIVIDES_RNEG] THEN
                         ASSUME_TAC th) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    transfer `SOME(ring_0 (k:A ring),ring_0 k)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l n. prime l /\ ~(l = p) /\
        ~((&l:int) divides a pow p * b pow p * c pow p) /\
        (&l:int) pow n divides ec_disc(integer_ring,B1,B2,B3,B4,B6)
        ==> (&l:int) pow n divides ec_c4(integer_ring,B1,B2,B3,B4,B6) pow 3`
  (LABEL_TAC "good") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~(p:num = l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
         `A3:int`; `A4:int`; `A6:int`; `l:num`] FREY_CURVE_INT_DISC_DIVIDES)
         THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        UNDISCH_TAC
         `~((&l:int) divides a pow p * b pow p * c pow p)` THEN
        ASM_SIMP_TAC[INT_PRIME_DIVIDES_POW_PRODUCT];
        UNDISCH_TAC `~(l:num = p)` THEN MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
      `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`; `p:num`;
      `Q:(A#A)option`;
                   `l:num`; `n:num`] EC_VELU_GOOD_PRIME_J_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `(a:int) pow p`; `(b:int) pow p`; `(c:int) pow p`;
                `ec_disc(integer_ring,A1,A2,A3,A4,A6)`;
                  `ec_c4(integer_ring,B1,B2,B3,B4,B6)`;
                  `ec_disc(integer_ring,B1,B2,B3,B4,B6)`;
                `eb - ec:int`; `ec - ea:int`; `ea - eb:int`]
    ISOGENY_TRIPLE_SIZES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_POW_EQ_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_POW; INT_POW_POW; GSYM EXP_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `gd:int` (X_CHOOSE_THEN `Ya:int`
   (X_CHOOSE_THEN `Yb:int` (X_CHOOSE_THEN `Yc:int`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`xa:A`; `ya:A`; `xb:A`; `yb:A`; `xc:A`; `yc:A`; `ea:int`; `eb:int`;
    `ec:int`; `gd:int`; `Ya:int`; `Yb:int`; `Yc:int`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_frey_cofixed_triple_saved_interface;;
type_invention_error := mg_frey_cofixed_triple_saved_tie;;
