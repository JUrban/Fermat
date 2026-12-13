(* ========================================================================= *)
(* Weierstrass curves with a prescribed j-invariant.                         *)
(*                                                                           *)
(* Curves are tuples (f,a1,a2,a3,a4,a6) as in Elliptic/ecgroup.ml. ec_ofj0   *)
(* f, ec_ofj1728 f and ec_ofj_generic f j are the curves y^2 + y = x^3, y^2  *)
(* = x^3 + x and the curve with a1 = j - 1728, a4 = -36 (j - 1728)^3 and a6  *)
(* = -(j - 1728)^5; their c4 and discriminants are EC_OFJ0_C4 to             *)
(* EC_OFJ_GENERIC_DISC. The discriminant is a unit when 3, when 2, or when j *)
(* and j - 1728 are units (EC_OFJ0_DISC_UNIT, EC_OFJ1728_DISC_UNIT,          *)
(* EC_OFJ_GENERIC_DISC_UNIT), and then the j-invariants are 0, 1728 and j    *)
(* (EC_OFJ0_JINV, EC_OFJ1728_JINV, EC_OFJ_GENERIC_JINV). Over a field f,     *)
(* ec_ofj f j is one of the three curves, chosen by j and the                *)
(* characteristic; EC_OFJ_0_THREE_NZ to EC_OFJ_GENERIC are its cases,        *)
(* EC_OFJ_DISC_UNIT says that its discriminant is a unit and EC_OFJ_JINV     *)
(* says that its j-invariant is j.                                           *)
(*                                                                           *)
(* The file needs Elliptic/ecgroup.ml.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 21 theorems of this file are kept.  *)

needs "Elliptic/ecgroup.ml";;

(* ------------------------------------------------------------------------- *)
(* The curves of j-invariant 0 and 1728 and the generic curve.               *)
(* ------------------------------------------------------------------------- *)

let ec_ofj0 = new_definition
 `ec_ofj0 (f:A ring) = (f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)`;;

let EC_OFJ0_C4 = prove
 (`!f:A ring. ec_c4(ec_ofj0 f) = ring_0 f`,
  REWRITE_TAC[ec_ofj0; ec_c4; ec_b2; ec_b4] THEN RING_TAC);;

let EC_OFJ0_DISC = prove
 (`!f:A ring. ec_disc(ec_ofj0 f) = ring_neg f (ring_of_num f 27)`,
  REWRITE_TAC[ec_ofj0; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let ec_ofj1728 = new_definition
 `ec_ofj1728 (f:A ring) = (f,ring_0 f,ring_0 f,ring_0 f,ring_1 f,ring_0 f)`;;

let EC_OFJ1728_C4 = prove
 (`!f:A ring. ec_c4(ec_ofj1728 f) = ring_neg f (ring_of_num f 48)`,
  REWRITE_TAC[ec_ofj1728; ec_c4; ec_b2; ec_b4] THEN RING_TAC);;

let EC_OFJ1728_DISC = prove
 (`!f:A ring. ec_disc(ec_ofj1728 f) = ring_neg f (ring_of_num f 64)`,
  REWRITE_TAC[ec_ofj1728; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let ec_ofj_generic = new_definition
 `ec_ofj_generic (f:A ring) (j:A) =
        (f,ring_sub f j (ring_of_num f 1728),ring_0 f,ring_0 f,
         ring_mul f (ring_neg f (ring_of_num f 36))
                    (ring_pow f (ring_sub f j (ring_of_num f 1728)) 3),
         ring_neg f (ring_pow f (ring_sub f j (ring_of_num f 1728)) 5))`;;

let EC_OFJ_GENERIC_C4 = prove
 (`!f j:A.
        j IN ring_carrier f
        ==> ec_c4(ec_ofj_generic f j) =
            ring_mul f j (ring_pow f (ring_sub f j (ring_of_num f 1728)) 3)`,
  REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_ofj_generic; ec_c4; ec_b2; ec_b4] THEN RING_TAC);;

let EC_OFJ_GENERIC_DISC = prove
 (`!f j:A.
        j IN ring_carrier f
        ==> ec_disc(ec_ofj_generic f j) =
            ring_mul f (ring_pow f j 2)
                       (ring_pow f (ring_sub f j (ring_of_num f 1728)) 9)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_ofj_generic; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Their discriminants are units and their j-invariants.                     *)
(* ------------------------------------------------------------------------- *)

let EC_OFJ0_DISC_UNIT = prove
 (`!f:A ring.
        ring_unit f (ring_of_num f 3) ==> ring_unit f (ec_disc(ec_ofj0 f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EC_OFJ0_DISC] THEN
  MATCH_MP_TAC RING_UNIT_NEG THEN
  SUBGOAL_THEN `ring_of_num f 27 = ring_pow f (ring_of_num f 3) 3:A`
  SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_UNIT_POW]]);;

let EC_OFJ0_JINV = prove
 (`!f:A ring.
        ring_unit f (ring_of_num f 3) ==> ec_jinv(ec_ofj0 f) = ring_0 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:A ring` EC_OFJ0_C4) THEN
    MP_TAC(SPEC `f:A ring` EC_OFJ0_DISC) THEN
  REWRITE_TAC[ec_ofj0; ec_jinv; ring_div] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_of_num f 27):A`] RING_INV) THEN
  SIMP_TAC[RING_NEG; RING_OF_NUM] THEN
  SPEC_TAC(`ring_inv f (ring_neg f (ring_of_num f 27)):A`,`i:A`) THEN
    RING_TAC);;

let EC_OFJ1728_DISC_UNIT = prove
 (`!f:A ring.
        ring_unit f (ring_of_num f 2) ==> ring_unit f (ec_disc(ec_ofj1728 f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EC_OFJ1728_DISC] THEN
  MATCH_MP_TAC RING_UNIT_NEG THEN
  SUBGOAL_THEN `ring_of_num f 64 = ring_pow f (ring_of_num f 2) 6:A`
  SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_UNIT_POW]]);;

let EC_OFJ1728_JINV = prove
 (`!f:A ring.
        ring_unit f (ring_of_num f 2)
        ==> ec_jinv(ec_ofj1728 f) = ring_of_num f 1728`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit f (ring_neg f (ring_of_num f 64):A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EC_OFJ1728_DISC_UNIT; EC_OFJ1728_DISC]; ALL_TAC] THEN
  MP_TAC(SPEC `f:A ring` EC_OFJ1728_C4) THEN
    MP_TAC(SPEC `f:A ring` EC_OFJ1728_DISC) THEN
  REWRITE_TAC[ec_ofj1728; ec_jinv; ring_div] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`;
    `ring_neg f (ring_of_num f 64):A`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_of_num f 64):A`] RING_INV) THEN
  ASM_SIMP_TAC[RING_NEG; RING_OF_NUM] THEN
  SPEC_TAC(`ring_inv f (ring_neg f (ring_of_num f 64)):A`,`i:A`) THEN
    RING_TAC);;

let EC_OFJ_GENERIC_DISC_UNIT = prove
 (`!f j:A.
        ring_unit f j /\ ring_unit f (ring_sub f j (ring_of_num f 1728))
        ==> ring_unit f (ec_disc(ec_ofj_generic f j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EC_OFJ_GENERIC_DISC; RING_UNIT_IN_CARRIER; RING_UNIT_MUL;
    RING_UNIT_POW]);;

let EC_OFJ_GENERIC_JINV = prove
 (`!f j:A.
        ring_unit f j /\ ring_unit f (ring_sub f j (ring_of_num f 1728))
        ==> ec_jinv(ec_ofj_generic f j) = j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(j:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPECL [`f:A ring`; `j:A`] EC_OFJ_GENERIC_DISC_UNIT) THEN
  MP_TAC(SPECL [`f:A ring`; `j:A`] EC_OFJ_GENERIC_C4) THEN
  MP_TAC(SPECL [`f:A ring`; `j:A`] EC_OFJ_GENERIC_DISC) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_ofj_generic; ec_jinv; ring_div] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_pow f (ring_mul f j (ring_pow f (ring_sub f j (ring_of_num f 1728)) 3))
              3 =
    ring_mul f j (ring_mul f (ring_pow f j 2)
                  (ring_pow f (ring_sub f j (ring_of_num f 1728)) 9)):A`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  ABBREV_TAC `d = ring_mul f (ring_pow f j 2)
                   (ring_pow f (ring_sub f j (ring_of_num f 1728)) 9):A` THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RINV; RING_INV; RING_MUL_RID;
               RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The curve with a prescribed j-invariant over a field.                     *)
(* ------------------------------------------------------------------------- *)

let ec_ofj = new_definition
 `ec_ofj (f:A ring) (j:A) =
        if j = ring_0 f
        then if ring_of_num f 3 = ring_0 f then ec_ofj1728 f else ec_ofj0 f
        else if j = ring_of_num f 1728 then ec_ofj1728 f
        else ec_ofj_generic f j`;;

let EC_OFJ_GENERIC = prove
 (`!f j:A.
        field f /\ ~(j = ring_0 f) /\ ~(j = ring_of_num f 1728)
        ==> ec_ofj f j = ec_ofj_generic f j`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ec_ofj]);;

let EC_OFJ_DISC_UNIT = prove
 (`!f j:A.
        field f /\ j IN ring_carrier f
        ==> ring_unit f (ec_disc(ec_ofj f j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f ==> (ring_unit f x <=> ~(x = ring_0 f))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num f 3 = ring_0 f ==> ~(ring_of_num f 2 = ring_0 f:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SUBGOAL_THEN `ring_1 f = ring_0 f:A` MP_TAC THENL
     [SUBGOAL_THEN `ring_1 f = ring_sub f (ring_of_num f 3) (ring_of_num f 2):A`
      SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 f ==> ring_of_num f 1728 = ring_0 f:A`
  ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_ofj] THEN ASM_CASES_TAC `j = ring_0 f:A` THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC EC_OFJ1728_DISC_UNIT THEN ASM_SIMP_TAC[RING_OF_NUM];
    MATCH_MP_TAC EC_OFJ0_DISC_UNIT THEN ASM_SIMP_TAC[RING_OF_NUM];
    MATCH_MP_TAC EC_OFJ1728_DISC_UNIT THEN ASM_SIMP_TAC[RING_OF_NUM] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC EC_OFJ_GENERIC_DISC_UNIT THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_SUB_EQ_0]]);;

let EC_OFJ_JINV = prove
 (`!f j:A.
        field f /\ j IN ring_carrier f
        ==> ec_jinv(ec_ofj f j) = j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f ==> (ring_unit f x <=> ~(x = ring_0 f))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num f 3 = ring_0 f ==> ~(ring_of_num f 2 = ring_0 f:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SUBGOAL_THEN `ring_1 f = ring_0 f:A` MP_TAC THENL
     [SUBGOAL_THEN `ring_1 f = ring_sub f (ring_of_num f 3) (ring_of_num f 2):A`
      SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 f ==> ring_of_num f 1728 = ring_0 f:A`
  ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num f 3 = ring_0 f ==> ring_of_num f 1728 = ring_0 f:A`
  ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_ofj] THEN ASM_CASES_TAC `j = ring_0 f:A` THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[EC_OFJ1728_JINV; RING_OF_NUM];
    ASM_SIMP_TAC[EC_OFJ0_JINV; RING_OF_NUM];
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 f:A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[EC_OFJ1728_JINV; RING_OF_NUM]];
    MATCH_MP_TAC EC_OFJ_GENERIC_JINV THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_SUB_EQ_0]]);;
