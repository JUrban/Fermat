(* ========================================================================= *)
(* The mod 3 representation of a semistable elliptic curve over the          *)
(* rationals with irreducible 3-torsion is onto GL2(Z/3), and the statement  *)
(* lt_e3_rep_hyp of FLT/lthltreduction.ml for all its arguments.             *)
(*                                                                           *)
(* GL2_MOD_3_EQ_INDEX_2_NONABELIAN (Library/linear_groups_mod_3.ml, written  *)
(*     for this file): a subgroup h of GL2(Z/3) that contains an element of  *)
(*     determinant <> 1 and such that no subgroup k of h with                *)
(*     CARD h = 2 * CARD k is abelian is GL2(Z/3).                           *)
(* EC_GALOIS_REP_MOD_3_ONTO: for k algebraically closed of characteristic 0  *)
(*     and Galois over its prime subfield, integers A1, A2, A3, A4, A6 with  *)
(*     discriminant <> 0 such that no prime divides both the discriminant    *)
(*     and c4, and such that the 3-torsion is irreducible, the               *)
(*     representation ec_galois_rep (k,ring_of_int k A1,..) 3 (P,Q) on a     *)
(*     basis (P,Q) of the 3-torsion maps the Galois group of k over its      *)
(*     prime subfield onto GL2(Z/3).                                         *)
(* LT_E3_REP: !k w. lt_e3_rep_hyp k w.                                       *)
(*                                                                           *)
(* The proof rests on                                                        *)
(*   EC_GALOIS_REP_RESTRICT_INDEX_2 (Elliptic/ecindextwo.ml):                *)
(*     under the same hypotheses                                             *)
(*     the representation is absolutely irreducible on every subgroup of     *)
(*     index 2 of the Galois group;                                          *)
(*   the theorem on GL2(Z/3) above.                                          *)
(* An absolutely irreducible action of rank 2 has a non-abelian image, since *)
(* only scalars commute with it (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_       *)
(* COMMUTANT of FLT/galrepmatrix2.ml), and a subgroup of index 2 of the      *)
(* image is the image of a subgroup of index 2 of the Galois group           *)
(* (SUBGROUP_INDEX_2_PREIMAGE). The determinant takes the value 2,           *)
(* being the cyclotomic character mod 3, which is onto the units             *)
(* (ALGEBRAIC_CLOSURE_CYCLOTOMIC_CHARACTER of ANT/cyclotomic_character.ml).  *)
(*                                                                           *)
(* The conjuncts of lt_e3_rep_hyp for rho = ec_galois_rep (k,ring_of_int k   *)
(* A1,..,ring_of_int k A6) 3 (P,Q), (P,Q) a basis of the 3-torsion           *)
(* (EC_TORSION_BASIS_EXISTS of Elliptic/ecgalrep.ml):                        *)
(*   residual_galois_rep           EC_GALOIS_REP_RESIDUAL (ecgalrep.ml)      *)
(*   image = GL2(Z/3)              EC_GALOIS_REP_MOD_3_ONTO (this file)      *)
(*   det = cyclotomic character    EC_GALOIS_REP_DET (ecgalrep.ml)           *)
(*   trace of Frobenius = a_l      EC_GALOIS_REP_FROBENIUS (ecgalfrob.ml)    *)
(*                                                                           *)
(* The general lemmas are in the library: those on SL2(Z/3) and GL2(Z/3)     *)
(* in Library/linear_groups_mod_3.ml, the one on the preimage of a           *)
(* subgroup of index 2 (SUBGROUP_INDEX_2_PREIMAGE) at the end of             *)
(* Library/grouptheory.ml. The file sets its own numeral priorities after    *)
(* the needs lines and restores the interface at the end.                    *)
(* ========================================================================= *)

(* FLT/lthltreduction.ml comes first, so that its files are loaded in        *)
(* the order in which they have been checked; Elliptic/ecindextwo.ml then    *)
(* adds eight files, and the library file on GL2(Z/3) comes last.            *)

needs "FLT/lthltreduction.ml";;
needs "Elliptic/ecindextwo.ml";;
needs "Library/linear_groups_mod_3.ml";;

let lte3rep_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;

(* ========================================================================= *)
(* The mod 3 representation of a semistable elliptic curve is onto GL2(Z/3). *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The image of an absolutely irreducible matrix action of rank 2 is not     *)
(* abelian: by ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT                *)
(* (FLT/galrepmatrix2.ml) only scalars commute with it, so an abelian        *)
(* image would consist of scalars, and then every matrix would commute with  *)
(* it.                                                                       *)
(* ------------------------------------------------------------------------- *)

let LTE3_ABSOLUTELY_IRREDUCIBLE_IMAGE_NONABELIAN = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2).
        field a /\ group_homomorphism(G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:2)}) (matrix_action a r)
        ==> ~abelian_group
              (subgroup_generated (general_linear_group a)
                 (IMAGE r (group_carrier G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`]
    ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comm" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `IMAGE (r:H->A^2^2) (group_carrier G) subgroup_of general_linear_group a`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[abelian_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "ab") THEN
  SUBGOAL_THEN
   `!g:H. g IN group_carrier G ==> ring_matrix a ((r:H->A^2^2) g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                IN_GENERAL_LINEAR_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:H. g IN group_carrier G
          ==> ?c. c IN ring_carrier a /\
                  (r:H->A^2^2) g = ring_matrix_scalar a c`
  ASSUME_TAC THENL
   [X_GEN_TAC `g0:H` THEN DISCH_TAC THEN USE_THEN "comm" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "comm" (MP_TAC o SPEC
   `ring_mat2 (ring_0 a) (ring_1 a) (ring_0 a) (ring_0 a):A^2^2`) THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1; NOT_IMP] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1];
    REWRITE_TAC[RING_MAT2_EQ_SCALAR] THEN ASM_SMT_TAC[field]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem. The image h of the representation is a subgroup of GL2(Z/3); *)
(* it contains an element of determinant 2, since the determinant is the     *)
(* cyclotomic character mod 3 (EC_GALOIS_REP_DET), which is onto the units   *)
(* (ALGEBRAIC_CLOSURE_CYCLOTOMIC_CHARACTER); and a subgroup j of index 2 of  *)
(* h is the image of its preimage u, a subgroup of index 2 of the Galois     *)
(* group (SUBGROUP_INDEX_2_PREIMAGE), on which the representation is         *)
(* absolutely irreducible (EC_GALOIS_REP_RESTRICT_INDEX_2), so that j is not *)
(* abelian. Hence h is GL2(Z/3) by GL2_MOD_3_EQ_INDEX_2_NONABELIAN.          *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_MOD_3_ONTO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int k A6) 3 /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) 3 (P,Q)
        ==> IMAGE (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) 3 (P,Q))
                  (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
            group_carrier(general_linear_group(integer_mod_ring 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_RESIDUAL)) THEN
  ASM_REWRITE_TAC[PRIME_3; residual_galois_rep] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_det (integer_mod_ring 3)
              (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 3 (P,Q) g) =
            cyclotomic_character k 3 g`
  (LABEL_TAC "det") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[I_THM] (ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
      `P:(A#A)option`; `Q:(A#A)option`; `g:A->A`] EC_GALOIS_REP_DET)) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `rho = ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) 3 (P,Q)` THEN
  ABBREV_TAC
   `h = IMAGE (rho:(A->A)->int^2^2)
              (group_carrier(galois_group(subfield_generated k {},k) I))` THEN
  SUBGOAL_THEN
   `(h:(int^2^2)->bool) subgroup_of general_linear_group(integer_mod_ring 3)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MATCH_MP_TAC GL2_MOD_3_EQ_INDEX_2_NONABELIAN THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `3`]
      ALGEBRAIC_CLOSURE_CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[ARITH_EQ; group_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `&2:int`) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; IN_IMAGE;
                RING_UNIT_INTEGER_MOD_RING_3] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(rho:(A->A)->int^2^2) g` THEN CONJ_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "det" (MP_TAC o SPEC `g:A->A`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> is_eq(concl th) && lhs(concl th) = `&2:int`)) THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  X_GEN_TAC `j:(int^2^2)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
    `j:(int^2^2)->bool`; `h:(int^2^2)->bool`]
   SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
    `rho:(A->A)->int^2^2`; `j:(int^2^2)->bool`]
   SUBGROUP_INDEX_2_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group(integer_mod_ring 3):
                              (int^2^2)group)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; FINITE_GENERAL_LINEAR_GROUP;
                 FINITE_INTEGER_MOD_RING; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = {g | g IN group_carrier
                   (galois_group(subfield_generated k {},k) (I:A->A)) /\
             (rho:(A->A)->int^2^2) g IN j}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`;
                 `u:(A->A)->bool`] EC_GALOIS_REP_RESTRICT_INDEX_2) THEN
  ASM_REWRITE_TAC[PRIME_3; ARITH_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 3`;
    `subgroup_generated (galois_group(subfield_generated k {},k) (I:A->A))
                        u`;
    `rho:(A->A)->int^2^2`]
   LTE3_ABSOLUTELY_IRREDUCIBLE_IMAGE_NONABELIAN) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN `IMAGE (rho:(A->A)->int^2^2) u = j`
   (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(j:(int^2^2)->bool) SUBSET h` THEN
  EXPAND_TAC "h" THEN EXPAND_TAC "u" THEN SET_TAC[]);;

(* ========================================================================= *)
(* The statement lt_e3_rep_hyp.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The body of lt_e3_rep_hyp in the notions of Elliptic/: the witness is     *)
(* rho = ec_galois_rep (k,ring_of_int k A1,..,ring_of_int k A6) 3 (P,Q) for  *)
(* a basis (P,Q) of the 3-torsion (EC_TORSION_BASIS_EXISTS); the conjuncts   *)
(* are EC_GALOIS_REP_RESIDUAL, EC_GALOIS_REP_MOD_3_ONTO, EC_GALOIS_REP_DET   *)
(* and EC_GALOIS_REP_FROBENIUS. The setting is derived as in                 *)
(* EC_INERTIA_IMAGE_COPRIME_MOD3 of Elliptic/ecfrobdens.ml (GXB_QBAR_CURVE,  *)
(* GRC_CURVE_L).                                                             *)
(* ------------------------------------------------------------------------- *)

let LTE3_EC_GALOIS_REP_MOD_3 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int k A6) 3
        ==> ?rho:(A->A)->int^2^2.
              residual_galois_rep (subfield_generated k {},k) I
                (integer_mod_ring 3) rho /\
              IMAGE rho (group_carrier
                          (galois_group(subfield_generated k {},k) I)) =
              group_carrier(general_linear_group(integer_mod_ring 3)) /\
              (!g. g IN group_carrier
                          (galois_group(subfield_generated k {},k) I)
                   ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                       cyclotomic_character k 3 g) /\
              !l v m g.
                prime l /\
                ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
                ~(l = 3) /\
                valuation_lies_over k (v,m) l /\
                is_frobenius_at (subfield_generated k {},k) I
                  (v,m) l g
                ==> ring_matrix_trace (integer_mod_ring 3) (rho g) =
                    ring_of_int (integer_mod_ring 3)
                     (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,
                               A3 rem &l,A4 rem &l,A6 rem &l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[RING_OF_INT; DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  EXISTS_TAC
   `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                  3 (P,Q)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[I_THM] (ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
      `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_RESIDUAL)) THEN
    ASM_REWRITE_TAC[PRIME_3];
    MATCH_MP_TAC EC_GALOIS_REP_MOD_3_ONTO THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[I_THM] (ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
      `P:(A#A)option`; `Q:(A#A)option`; `g:A->A`] EC_GALOIS_REP_DET)) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `g:A->A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `l:num`; `3`; `P:(A#A)option`;
                   `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      EC_GALOIS_REP_FROBENIUS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_3; ARITH_EQ];
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING_OF_INT; ec_trace; CARD_INTEGER_MOD_RING;
                 PRIME_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The statement lt_e3_rep_hyp for every k and w.                            *)
(* ------------------------------------------------------------------------- *)

let LT_E3_REP = prove
 (`!(k:A ring) w. lt_e3_rep_hyp k w`,
  REWRITE_TAC[lt_e3_rep_hyp; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  REWRITE_TAC[qbar_setting; ec_semistable_model; ec_mod_rep_irreducible;
              ec_good_prime_for; ec_ap] THEN
  STRIP_TAC THEN MATCH_MP_TAC LTE3_EC_GALOIS_REP_MOD_3 THEN
  ASM_REWRITE_TAC[]);;

the_interface := lte3rep_saved_interface;;
