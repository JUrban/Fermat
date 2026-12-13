(* ========================================================================= *)
(* The index-two statement and the covering property of the addition laws:   *)
(*                                                                           *)
(*   for a semistable curve over Q and an odd prime p with rho_{E,p}         *)
(*   irreducible, the restriction of rho_{E,p} to any subgroup of index 2 of *)
(*   Gal(Qbar/Q) is absolutely irreducible (EC_GALOIS_REP_RESTRICT_INDEX_2), *)
(*   from GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE_COND            *)
(*   over any ring with Delta a unit, the six coordinates of the two         *)
(*   projective addition laws at two unimodular solutions generate the unit  *)
(*   ideal (EC_PADD_UNIT_IDEAL)                                              *)
(*                                                                           *)
(* FLT/galrepindex2.ml is loaded with the constants V, Z, PI and FV of       *)
(* arithlib.ml hidden, if they exist, and type_invention_error off; both are *)
(* restored.                                                                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecdensity.ml";;
needs "Elliptic/ecgalcond.ml";;
needs "Elliptic/ecaddring.ml";;
let ecindextwo_tie = !type_invention_error;;
let ecindextwo_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ecindextwo_hide;;
needs "FLT/galrepindex2.ml";;
do_list unhide_constant ecindextwo_hide;;
type_invention_error := ecindextwo_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecindextwo_iface = !the_interface;;
let ellport_ecindextwo_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The restriction of rho_{E,p} to a subgroup of index 2.                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* rho_{E,n} and the action on E[n] have images of the same size on any set  *)
(* of Galois elements.                                                       *)
(* ------------------------------------------------------------------------- *)

let IX2_CARD_REP_RES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n P Q s.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n (P,Q) /\
        s SUBSET group_carrier
                  (galois_group(subfield_generated k {},k) I)
        ==> CARD(IMAGE (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) n (P,Q)) s) =
            CARD(IMAGE (\g. RESTRICTION
                             (ec_tors(k,ring_of_int k A1,
                                ring_of_int k A2,ring_of_int k A3,
                                ring_of_int k A4,ring_of_int k A6) n)
                             (ec_map g)) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `n:num`] SSH_TORSION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "coords") (LABEL_TAC "fix")))) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,
                    ring_of_int (k:A ring) A6) n (P:(A#A)option,Q)`;
    `\g. RESTRICTION (ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6) n)
                     (ec_map (g:A->A))`;
    `s:(A->A)->bool`] SSH_CARD_IMAGE_EQ) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group(integer_mod_ring n):
                              (int^2^2)group)` THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP; FINITE_INTEGER_MOD_RING] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `n:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    UNDISCH_TAC
     `(s:(A->A)->bool) SUBSET
      group_carrier(galois_group(subfield_generated k {},k) I)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g1:A->A`; `g2:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `g1 IN group_carrier
           (galois_group(subfield_generated k {},k) (I:A->A)) /\
    g2 IN group_carrier
           (galois_group(subfield_generated k {},k) (I:A->A))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `l:A->bool`; `g1:A->A`; `g2:A->A`] SSH_REP_RES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `n:num`; `l:A->bool`; `g1:A->A`; `g2:A->A`]
    DSA_ACT_RES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The index-two statement.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_RESTRICT_INDEX_2 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        prime p /\ ~(p = 2) /\
        ec_galois_irreducible (subfield_generated k {},k) I
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        u subgroup_of galois_group(subfield_generated k {},k) I /\
        {left_coset (galois_group(subfield_generated k {},k) I) g u |
         g | g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)}
        HAS_SIZE 2
        ==> absolutely_irreducible_group_module (integer_mod_ring p)
              (subgroup_generated
                (galois_group(subfield_generated k {},k) I) u)
              (free_module (integer_mod_ring p) {i | i < dimindex(:2)})
              (matrix_action (integer_mod_ring p)
                (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "semi") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN `ring_carrier(integer_mod_ring p) HAS_SIZE p` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_GALOIS_REP_RESIDUAL) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_GALOIS_IRREDUCIBLE_REP) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_GALOIS_REP_ODD) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring p`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,
                    ring_of_int (k:A ring) A6) p (P:(A#A)option,Q)`;
    `p:num`] GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE_COND) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `u:(A->A)->bool`) THEN ASM_REWRITE_TAC[]] THEN
  (REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)) THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_GALOIS_REP_UNIPOTENT_ON_INERTIA THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "semi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `x:int`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_GALOIS_REP_DET_INERTIA_SURJECTIVE THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT;
                 FIELD_INTEGER_MOD_RING];
    ASM_CASES_TAC
     `(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
      ~((&p:int) divides
        ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                 A4 rem &p,A6 rem &p))` THENL
     [DISJ1_TAC THEN MATCH_MP_TAC EC_GALOIS_REP_ORDINARY_AT THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "semi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[DE_MORGAN_THM; NOT_CLAUSES]) THEN
      MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                     `v:A->bool`; `m:A->bool`]
        EC_SUPERSINGULAR_INERTIA_SHAPE) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN SMT_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unr3") (LABEL_TAC "tame3")) THEN
    SUBGOAL_THEN
     `!s. s SUBSET group_carrier
                    (galois_group(subfield_generated k {},k) (I:A->A))
          ==> CARD(IMAGE (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int (k:A ring) A6) 3
                                        (P:(A#A)option,Q)) s) =
              CARD(IMAGE (\g:A->A. RESTRICTION
                               (ec_tors(k,ring_of_int k A1,
                                  ring_of_int k A2,ring_of_int k A3,
                                  ring_of_int k A4,ring_of_int k A6) 3)
                               (ec_map g)) s)`
    (LABEL_TAC "card") THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC IX2_CARD_REP_RES THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    USE_THEN "card" (MP_TAC o SPEC
     `group_carrier(galois_group(subfield_generated k {},k)
                     (I:A->A))`) THEN
    REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_GALOIS_THREE_IMAGE_CARD_LE_TWO THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                           `R:(A#A)option`] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP QGD_INERTIA_GALOIS) THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                     `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `3`; `P:(A#A)option`;
                     `Q:(A#A)option`; `g:A->A`] EC_GALOIS_REP_KERNEL) THEN
      ASM_REWRITE_TAC[I_THM; ARITH_EQ] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL
       [USE_THEN "unr3" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
      USE_THEN "card" (MP_TAC o SPEC
       `group_carrier(inertia_group(subfield_generated k {},k)
                       (I:A->A) (subring_generated k v) m)`) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET] THEN MESON_TAC[QGD_INERTIA_GALOIS];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "tame3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The two addition laws cover the product.                                  *)
(* ------------------------------------------------------------------------- *)

let UIL_UNIMODULAR_IMAGE = prove
 (`!(R:A ring) (k:B ring) h X0 Y0 Z0.
        field k /\ ring_homomorphism(R,k) h /\
        X0 IN ring_carrier R /\ Y0 IN ring_carrier R /\ Z0 IN ring_carrier R /\
        ideal_generated R {X0,Y0,Z0} = ring_carrier R
        ==> ring_unit k (h X0) \/ ring_unit k (h Y0) \/ ring_unit k (h Z0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier R /\ ~ring_unit k ((h:A->B) x) ==> h x = ring_0 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q /\ ~r ==> F) ==> p \/ q \/ r`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_generated R {X0:A,Y0,Z0} SUBSET ring_kernel(R,k) (h:A->B)`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; ring_kernel; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 R:A`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]]);;

let EC_PADD_UNIT_IDEAL = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ring_unit R (ec_disc(R,a1,a2,a3,a4,a6)) /\
        ideal_generated R {X1,Y1,Z1} = ring_carrier R /\
        ideal_generated R {X2,Y2,Z2} = ring_carrier R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3)))) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y2 2) Z2)
                       (ring_mul R a1 (ring_mul R X2 (ring_mul R Y2 Z2))))
          (ring_mul R a3 (ring_mul R Y2 (ring_pow R Z2 2))) =
        ring_add R (ring_pow R X2 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X2 2) Z2))
            (ring_add R (ring_mul R a4 (ring_mul R X2 (ring_pow R Z2 2)))
                      (ring_mul R a6 (ring_pow R Z2 3)))) /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> ideal_generated R {X3,Y3,Z3,X4,Y4,Z4} = ring_carrier R`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL ([`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`]) PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL ([`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`]) PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IDEAL_GENERATED_UNIT_FIELD_TEST THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:(A->bool) ring`; `h:A->A->bool`] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun v -> ASSUME_TAC(REWRITE_RULE[] (SPEC v th)))
      [`X3:A`; `Y3:A`; `Z3:A`; `X4:A`; `Y4:A`; `Z4:A`]) THEN
  SUBGOAL_THEN `~trivial_ring(k:(A->bool) ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL ([`k:(A->bool) ring`; `(h:A->A->bool) a1`; `(h:A->A->bool) a2`;
                 `(h:A->A->bool) a3`; `(h:A->A->bool) a4`; `(h:A->A->bool) a6`;
                 `(h:A->A->bool) X1`; `(h:A->A->bool) Y1`; `(h:A->A->bool) Z1`;
                 `(h:A->A->bool) X2`; `(h:A->A->bool) Y2`; `(h:A->A->bool) Z2`;
                 `ring_0 k:A->bool`; `ring_0 k:A->bool`; `ring_0 k:A->bool`;
                 `ring_0 k:A->bool`; `ring_0 k:A->bool`; `ring_0 k:A->bool`])
    EC_PADD_LOCAL) THEN
  ASM_REWRITE_TAC[RING_UNIT_0] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_LOCAL_RING];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MP_TAC(ISPECL [`R:A ring`; `k:(A->bool) ring`; `h:A->A->bool`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC UIL_UNIMODULAR_IMAGE THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC UIL_UNIMODULAR_IMAGE THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PLD_PCURVE_HOM THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PLD_PCURVE_HOM THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`R:A ring`; `k:(A->bool) ring`; `h:A->A->bool`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X3:A`; `Y3:A`; `Z3:A`] EC_PADD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`R:A ring`; `k:(A->bool) ring`; `h:A->A->bool`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X4:A`; `Y4:A`; `Z4:A`] EC_PADD3_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecindextwo_iface;;
type_invention_error := ellport_ecindextwo_tie;;
