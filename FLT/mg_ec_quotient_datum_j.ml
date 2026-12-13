(* ========================================================================= *)
(* The quotient datum of an elliptic curve over Z by a Galois-stable         *)
(* subgroup of odd prime order, with a generator and the j-invariant.        *)
(*                                                                           *)
(* EC_QUOTIENT_DATUM_PRIME_J is EC_QUOTIENT_DATUM_PRIME of                   *)
(* Elliptic/ecveluzero.ml (for a curve E over Z, taken over an               *)
(* algebraically closed field k of characteristic 0, and a Galois-stable     *)
(* subgroup L of E(k) of odd prime order p: an integral model B of the       *)
(* quotient curve, the isogeny ph with kernel L, its Galois equivariance,    *)
(* multiplicative reduction and the zero components at the primes q <> p)    *)
(* with the same variables, hypotheses and five clauses, and three clauses   *)
(* more: there is a point Q with Q IN L, of order p, such that the           *)
(* j-invariant c4^3/disc of B, through the integer invariants of B mapped    *)
(* to k, is the j-invariant of Velu's quotient                               *)
(* ec_velu_quotient E (ec_summing_set E Q ((p - 1) DIV 2)) of the curve by   *)
(* Q. These are the two expressions of TATE_CUSP_CRITERION_JQUOT_VELU        *)
(* (FLT/tatecuspvelu.ml), so that the cusp criterion can be read on          *)
(* the model B of the datum.                                                 *)
(*                                                                           *)
(* The proof is that of EC_QUOTIENT_DATUM_PRIME, phrase by phrase, with the  *)
(* generator Q of QDT_PRIME_SUBGROUP kept as a witness: the eight clauses    *)
(* are split into the five of that proof and the three new ones. For the     *)
(* last, B is the change of variables of Velu's quotient by the scalar       *)
(* u = 1 / p^e (EC_VELU_RESCALE_INTEGRAL), Velu's quotient is nonsingular    *)
(* (VELU_NONSINGULAR), and the j-invariant does not change under a change    *)
(* of variables (EC_COV_JINV).                                               *)
(*                                                                           *)
(* Section 1: the j-invariant of the image in a ring of an integral model,   *)
(* through its integer invariants (QDJ_EC_JINV_INT), and the j-invariant of  *)
(* an integral model that is a change of variables of a nonsingular curve    *)
(* over a field (QDJ_EC_COV_JINV_INT). Section 2: the theorem.               *)
(*                                                                           *)
(* Numeral priorities: num, then real (those of Elliptic/ecveluzero.ml),     *)
(* pinned after the needs line; the interface and the type invention flag    *)
(* of the caller are restored at the end.                                    *)
(* ========================================================================= *)

let mg_ec_quotient_datum_j_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Elliptic/ecveluzero.ml";;
type_invention_error := true;;

let mg_ec_quotient_datum_j_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Section 1. The j-invariant of an integral model.                          *)
(* ------------------------------------------------------------------------- *)

(* The j-invariant of the image of an integral model in any ring is the      *)
(* quotient of the images of the integer invariants c4^3 and disc.           *)

let QDJ_EC_JINV_INT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        ec_jinv(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) =
        ring_div k
         (ring_pow k (ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)
         (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)))`,
  REWRITE_TAC[ec_jinv; GXA_EC_DISC_INT_EQ; ZCC_INT_INVARIANTS]);;

(* If a change of variables of a nonsingular curve over a field k is the     *)
(* image of an integral model B, then the j-invariant of B, through its      *)
(* integer invariants, is the j-invariant c4^3/disc of the curve.            *)

let QDJ_EC_COV_JINV_INT = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 u r s t B1 B2 B3 B4 B6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_cov (k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6)
        ==> ring_div k
             (ring_pow k
               (ring_of_int k (ec_c4(integer_ring,B1,B2,B3,B4,B6))) 3)
             (ring_of_int k (ec_disc(integer_ring,B1,B2,B3,B4,B6))) =
            ring_div k (ring_pow k (ec_c4(k,a1,a2,a3,a4,a6)) 3)
                       (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM QDJ_EC_JINV_INT; GSYM ec_jinv] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_COV_JINV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The quotient datum with a generator and the j-invariant.       *)
(* ------------------------------------------------------------------------- *)

let EC_QUOTIENT_DATUM_PRIME_J = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p L.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        FINITE L /\ CARD L = p /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN L
               ==> ec_map g R IN L)
        ==> ?B1 B2 B3 B4 B6 ph Q.
              ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
              group_homomorphism
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),
                ec_group (k,ring_of_int k B1,ring_of_int k B2,
                          ring_of_int k B3,ring_of_int k B4,ring_of_int k B6))
               ph /\
              (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R
                   ==> (ph R = NONE <=> R IN L)) /\
              (!g R. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                     ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) R
                     ==> ph(ec_map g R) = ec_map g (ph R)) /\
              (!q. prime q /\ ~(q = p) /\
                   (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
                   ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
                   ==> (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
                       ~((&q:int) divides
                         ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
                       !v m R. valuation_lies_over k (v,m) q /\
                               ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6) R
                               ==> (ec_zero_component k (v,m)
                                     (B1,B2,B3,B4,B6) (ph R) <=>
                                    ?S. S IN L /\
                                        ec_zero_component k (v,m)
                                         (A1,A2,A3,A4,A6)
                                         (ec_add (k,ring_of_int k A1,
                                                  ring_of_int k A2,
                                                  ring_of_int k A3,
                                                  ring_of_int k A4,
                                                  ring_of_int k A6)
                                           R
                                           (ec_neg (k,ring_of_int k A1,
                                                    ring_of_int k A2,
                                                    ring_of_int k A3,
                                                    ring_of_int k A4,
                                                    ring_of_int k A6) S)))) /\
              Q IN L /\
              group_element_order
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) Q = p /\
              ring_div k
               (ring_pow k
                 (ring_of_int k (ec_c4(integer_ring,B1,B2,B3,B4,B6))) 3)
               (ring_of_int k (ec_disc(integer_ring,B1,B2,B3,B4,B6))) =
              ring_div k
               (ring_pow k
                 (ec_c4(ec_velu_quotient
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
                   (ec_summing_set
                     (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     Q ((p - 1) DIV 2)))) 3)
               (ec_disc(ec_velu_quotient
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
                 (ec_summing_set
                   (k,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   Q ((p - 1) DIV 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "gst") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)`;
                 `L:(A#A)option->bool`; `p:num`] QDT_PRIME_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN group_carrier
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `2 * (p - 1) DIV 2 + 1 = p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * r) - 1 = 2 * r`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\ ring_of_int k A2 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier k /\ ring_of_int k A4 IN ring_carrier k /\
    ring_of_int (k:A ring) A6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`]
    EC_VELU_RESCALE_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "gst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                       `e:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ABBREV_TAC `u = ring_inv k (ring_pow k (ring_of_num k p) e):A` THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `e:num`] QDT_INV_POW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ufix"))) THEN
  SUBGOAL_THEN
   `ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
     (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
       Q ((p - 1) DIV 2)) =
    ec_velu (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) L`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
      EC_VELU_QUOTIENT_SUMMING_SET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cov" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  SUBGOAL_THEN
   `ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) L IN ring_carrier k /\
    ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) L
    IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_velu_t (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) L IN ring_carrier k /\
      ec_velu_w (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) L
      IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
    REWRITE_TAC[ec_velu_a4; ec_velu_a6] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) o
     ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6) L`;
    `Q:(A#A)option`] THEN
  MATCH_MP_TAC(TAUT
   `(p6 /\ p7 /\ p8) /\ p1 /\ p2 /\ p3 /\ p4 /\ p5
    ==> p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6 /\ p7 /\ p8`) THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `L:(A#A)option->bool`]
      VELU_NONSINGULAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cov" MP_TAC THEN REWRITE_TAC[ec_velu] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC QDJ_EC_COV_JINV_INT THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `ec_group(ec_velu (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) L)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VELU_MAP_HOM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      USE_THEN "cov" (SUBST1_TAC o SYM) THEN REWRITE_TAC[ec_velu] THEN
      MATCH_MP_TAC EC_COV_GROUP_ISOMORPHISM THEN
      ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[VCO_COV_NONE] THEN
    MATCH_MP_TAC VELU_MAP_KERNEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_automorphism k (g:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (g:A->A)(ring_of_int k n) = ring_of_int k n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`]
      TMC_EC_MAP_AUTOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`; `L:(A#A)option->bool`]
      TMD_VELU_CORE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
      USE_THEN "gst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `R:(A#A)option` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC QDT_COV_POINT_MAP THEN
    MAP_EVERY EXISTS_TAC
     [`ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6) L`;
      `ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6) L`] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `L:(A#A)option->bool`;
                   `R:(A#A)option`] VELU_MAP_CURVE) THEN
    ASM_REWRITE_TAC[ec_velu];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v0,m0) q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v0:A->bool`; `m0:A->bool`; `p:num`;
                 `Q:(A#A)option`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`; `e:num`] EC_VELU_RESCALE_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `R:(A#A)option`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `(R:(A#A)option) IN L` THENL
   [ASM_REWRITE_TAC[ec_velu_map; ec_cov_point] THEN
    REWRITE_TAC[ec_zero_component] THEN EXISTS_TAC `R:(A#A)option` THEN
    ASM_SIMP_TAC[EC_ADD_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((R:(A#A)option) = NONE)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((R:(A#A)option) IN L)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `L:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. (R:(A#A)option) = SOME(x,y)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`FST(ec_coords(R:(A#A)option))`;
                          `SND(ec_coords(R:(A#A)option))`] THEN
    ASM_SIMP_TAC[PAIR; VLA_SOME_COORDS];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(p:num = q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `p:num`;
                 `e:num`] QDT_INV_POW_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`;
                 `x:A`; `y:A`] QDT_VELU_MAP_SUMMING_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`; `u:A`; `q:num`;
                 `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    EC_VELU_ZERO_COMPONENT_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ec_quotient_datum_j_saved_interface;;
type_invention_error := mg_ec_quotient_datum_j_saved_tie;;
