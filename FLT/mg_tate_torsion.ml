(* ========================================================================= *)
(* The torsion of the Tate curve over a Laurent series field of any          *)
(* characteristic: the group law on the toric and non-toric points.          *)
(*                                                                           *)
(* The theorems are MODULAR_QTWIST_NONTORICPOINT_OF_POW_EQ_ONE,              *)
(* EXISTS_POINT_TATELAURENT_NSMUL_EQ_TORICPOINT and                          *)
(* EXISTS_POINT_TATEBASE_QTWIST_EQ_ADD.                                      *)
(*                                                                           *)
(* The points as pairs of power series (modular_tateps k p c j: the toric    *)
(* point of c at j = 0, the non-toric point of c t^j at 0 < j < p) and as    *)
(* points of the Tate base curve over k((t)) (modular_tatept). They are the  *)
(* points modular_tatepoint k p c j of FLT/modcurve_tatecusps.ml, so         *)
(* they lie on the curve and add as their parameters multiply, for every     *)
(* field k (MODULAR_TATEPT_POINT, MODULAR_TATEPT_CHORD_ADD,                  *)
(* MODULAR_TATEPT_TORIC_INV; the antecedent of the chord theorem on the      *)
(* x-coordinates is not used). Then the coefficients that separate the       *)
(* points, and the theorems: the multiples of the toric point of a primitive *)
(* M-th root of unity and of the non-toric point of the slot 1, the twist    *)
(* t -> zt t as a group homomorphism, and the independence of the two        *)
(* points modulo M (an abstract lemma on abelian groups,                     *)
(* GROUP_ZPOW_INDEPENDENT_OF_SHEAR).                                         *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 26 theorems of this file are kept.  *)

needs "FLT/mg_tate_add0.ml";;
needs "FLT/modcurve_cuspmap.ml";;
needs "FLT/modcurve_tatecusps.ml";;

let mg_tate_torsion_saved_interface = !the_interface;;
let mg_tate_torsion_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The power series points. modular_tateps k p c j is the pair of power      *)
(* series of the toric point of c (j = 0) or of the non-toric point of the   *)
(* slot j.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TORICSERIES_IN_CARRIER = prove
 (`!(k:A ring) p c.
     c IN ring_carrier k
     ==> modular_toricseries k p c IN ring_carrier(powser_ring k (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_POWSER_RING_1_CARRIER;
      modular_toricseries] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_INV THEN
    MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_SUB THEN
    ASM_REWRITE_TAC[RING_1];
    MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_SUM] THEN
    MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_SUM; RING_0]]);;

let MODULAR_TORICSERIESY_IN_CARRIER = prove
 (`!(k:A ring) p c.
     c IN ring_carrier k
     ==> modular_toricseriesy k p c IN ring_carrier(powser_ring k (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_POWSER_RING_1_CARRIER;
      modular_toricseriesy] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_POW THEN
      MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1]];
    MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[RING_SUM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_SUM; RING_0]]);;

let modular_tateps = new_definition
 `modular_tateps (k:A ring) p (c:A) j =
    if j = 0
    then (modular_toricseries k p c,modular_toricseriesy k p c)
    else (modular_slotsubst k p c j modular_tateunivx,
          modular_slotsubst k p c j modular_tateunivy)`;;

let MODULAR_TATEPS_IN_CARRIER = prove
 (`!(k:A ring) p c j.
     c IN ring_carrier k
     ==> FST(modular_tateps k p c j) IN ring_carrier(powser_ring k (:1)) /\
         SND(modular_tateps k p c j) IN ring_carrier(powser_ring k (:1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[modular_tateps] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[FST; SND; MODULAR_TORICSERIES_IN_CARRIER;
               MODULAR_TORICSERIESY_IN_CARRIER;
               MODULAR_SLOTSUBST_IN_POWSER_CARRIER]);;

let MODULAR_TATEPS_LAURENT = prove
 (`!(k:A ring) p c j.
     (laurent_embed k (FST(modular_tateps k p c j)),
      laurent_embed k (SND(modular_tateps k p c j))) =
     if j = 0 then modular_toricpoint k p c
     else modular_nontoricpoint k p c j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_tateps] THEN COND_CASES_TAC THEN
  REWRITE_TAC[FST; SND; modular_toricpoint; modular_nontoricpoint;
              modular_toricseries; modular_toricseriesy]);;

(* ------------------------------------------------------------------------- *)
(* The group law on the Laurent series points. modular_tatept k p c j is     *)
(* the point of the Tate base curve over k((t)) with the coordinates         *)
(* modular_tateps k p c j: the toric point of c at j = 0 and the non-toric   *)
(* point of the slot j at 0 < j < p. It is the point modular_tatepoint k p   *)
(* c j, but for the toric point of 1, which is no point of the curve.        *)
(* ------------------------------------------------------------------------- *)

let modular_tatept = new_definition
 `modular_tatept (k:A ring) p (c:A) j =
    SOME(laurent_embed k (FST(modular_tateps k p c j)),
         laurent_embed k (SND(modular_tateps k p c j)))`;;

let MODULAR_TATEPT = prove
 (`!(k:A ring) p c j.
     modular_tatept k p c j =
     if j = 0 then SOME(modular_toricpoint k p c)
     else SOME(modular_nontoricpoint k p c j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_tatept; MODULAR_TATEPS_LAURENT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let MODULAR_TATEPT_TATEPOINT = prove
 (`!(k:A ring) p c j.
     ~(j = 0 /\ c = ring_1 k)
     ==> modular_tatept k p c j = modular_tatepoint k p c j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_TATEPT; modular_tatepoint] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let MODULAR_TATEPT_POINT = prove
 (`!(k:A ring) p c j.
     field k /\ ~(p = 0) /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
     j < p /\ ~(j = 0 /\ c = ring_1 k)
     ==> modular_tatept k p c j IN ec_points(modular_tatebase k p)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_TATEPT_TATEPOINT; MODULAR_TATEPOINT_IN_POINTS]);;

(* The sum of two points.                                                    *)

let MODULAR_TATEPT_CHORD_ADD = prove
 (`!(k:A ring) p z a b i j.
     field k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\ i + j < p /\
     (i = 0 ==> ~(ring_pow k z a = ring_1 k)) /\
     (j = 0 ==> ~(ring_pow k z b = ring_1 k)) /\
     (i + j = 0 ==> ~(ring_pow k z (a + b) = ring_1 k)) /\
     ~(FST(modular_tateps k p (ring_pow k z a) i) =
       FST(modular_tateps k p (ring_pow k z b) j))
     ==> ec_add (modular_tatebase k p)
           (modular_tatept k p (ring_pow k z a) i)
           (modular_tatept k p (ring_pow k z b) j) =
         modular_tatept k p (ring_pow k z (a + b)) (i + j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (z:A) a IN ring_carrier k /\
    ring_pow k z b IN ring_carrier k /\
    ~(ring_pow k z a = ring_0 k) /\ ~(ring_pow k z b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_tatept k p (ring_pow k (z:A) a) i =
    modular_tatepoint k p (ring_pow k z a) i /\
    modular_tatept k p (ring_pow k z b) j =
    modular_tatepoint k p (ring_pow k z b) j /\
    modular_tatept k p (ring_pow k z (a + b)) (i + j) =
    modular_tatepoint k p (ring_pow k z (a + b)) (i + j)`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULAR_TATEPT_TATEPOINT THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN MATCH_MP_TAC MODULAR_TATEPOINT_ADD THEN
  ASM_REWRITE_TAC[]);;

(* Constants of the toric series; inverses.                                  *)

let MODULAR_TORIC_INV_CONST = prove
 (`!(k:A ring) c.
     field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(c = ring_1 k)
     ==> ring_div k (ring_inv k c)
           (ring_pow k (ring_sub k (ring_1 k) (ring_inv k c)) 2) =
         ring_div k c (ring_pow k (ring_sub k (ring_1 k) c) 2) /\
         ring_div k (ring_pow k (ring_inv k c) 2)
           (ring_pow k (ring_sub k (ring_1 k) (ring_inv k c)) 3) =
         ring_neg k
          (ring_add k
            (ring_div k (ring_pow k c 2)
                        (ring_pow k (ring_sub k (ring_1 k) c) 3))
            (ring_div k c (ring_pow k (ring_sub k (ring_1 k) c) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k c IN ring_carrier k /\
    ring_inv k (ring_sub k (ring_1 k) c) IN ring_carrier k /\
    ring_mul k c (ring_inv k c) = ring_1 k /\
    ring_mul k (ring_sub k (ring_1 k) c)
               (ring_inv k (ring_sub k (ring_1 k) c)) = ring_1 (k:A ring)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1; FIELD_MUL_RINV;
                 RING_SUB_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `z:A = ring_inv k c` THEN
  ABBREV_TAC `w:A = ring_inv k (ring_sub k (ring_1 k) c)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (ring_sub k (ring_1 k) z) = ring_neg k (ring_mul k c w):A`
   (fun th -> ASM_SIMP_TAC[th; ring_div; RING_INV_POW; RING_SUB; RING_1])
  THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC];
    CONJ_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th))))) THEN
  RING_TAC);;

(* The coefficients that separate the points.                                *)

let MODULAR_TORIC_CONST_INJ = prove
 (`!(k:A ring) c d.
     field k /\ c IN ring_carrier k /\ d IN ring_carrier k /\
     ~(c = ring_1 k) /\ ~(d = ring_1 k) /\
     ring_div k c (ring_pow k (ring_sub k (ring_1 k) c) 2) =
     ring_div k d (ring_pow k (ring_sub k (ring_1 k) d) 2)
     ==> c = d \/ ring_mul k c d = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (ring_sub k (ring_1 k) c) IN ring_carrier k /\
    ring_inv k (ring_sub k (ring_1 k) d) IN ring_carrier k /\
    ring_mul k (ring_sub k (ring_1 k) c)
               (ring_inv k (ring_sub k (ring_1 k) c)) = ring_1 k /\
    ring_mul k (ring_sub k (ring_1 k) d)
               (ring_inv k (ring_sub k (ring_1 k) d)) = ring_1 (k:A ring)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1; FIELD_MUL_RINV;
                 RING_SUB_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW; RING_SUB; RING_1] THEN
  ABBREV_TAC `w:A = ring_inv k (ring_sub k (ring_1 k) c)` THEN
  ABBREV_TAC `v:A = ring_inv k (ring_sub k (ring_1 k) d)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k c d)
               (ring_sub k (ring_1 k) (ring_mul k c d)) = ring_0 (k:A ring)`
  MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th))))) THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB; RING_MUL; RING_1; RING_SUB_EQ_0] THEN
  MESON_TAC[]);;

let MODULAR_SLOTSUBST_TATEUNIVX_COEFF_0 = prove
 (`!(k:A ring) p c j.
     ring_unit k c /\ 0 < j /\ j < p
     ==> coeff 0 (modular_slotsubst k p c j modular_tateunivx) = ring_0 k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_COEFF_SLOTSUBST_TATEUNIVX] THEN
  REWRITE_TAC[NUMSEG_SING; RING_SUM_SING; DIV_0; RING_OF_NUM_0;
              EMPTY_GSPEC; RING_SUM_CLAUSES; RING_0; COND_ID; RING_POW_0] THEN
  SIMP_TAC[RING_MUL_LZERO; RING_1; COND_ID; RING_ADD_LZERO; RING_0]);;

let MODULAR_TATEPS_TORIC_NONTORIC_FST_NE = prove
 (`!(k:A ring) p c d j.
     field k /\ c IN ring_carrier k /\ d IN ring_carrier k /\
     ~(c = ring_0 k) /\ ~(c = ring_1 k) /\ ~(d = ring_0 k) /\
     0 < j /\ j < p
     ==> ~(FST(modular_tateps k p c 0) = FST(modular_tateps k p d j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `0 < j` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[modular_tateps; FST] THEN
  DISCH_THEN(MP_TAC o C AP_THM `(\v:1. 0)`) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `d:A`; `j:num`]
    MODULAR_SLOTSUBST_TATEUNIVX_COEFF_0) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN REWRITE_TAC[coeff] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[modular_toricseries; ring_div] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_1 k) c IN ring_carrier k /\
    ~(ring_sub k (ring_1 k) c = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_INV; RING_POW; FIELD_INV_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* First the twist of a non-toric point by an M-th root of unity             *)
(* (MODULAR_NONTORICPOINT_QTWIST of modcurve_cuspmap.ml).                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_QTWIST_NONTORICPOINT_OF_POW_EQ_ONE = prove
 (`!(k:A ring) M zt c j.
     field k /\ ring_unit k zt /\ ring_pow k zt M = ring_1 k /\
     ring_unit k c /\ 0 < j /\ j < M
     ==> (laurent_qtwist k zt (FST(modular_nontoricpoint k M c j)),
          laurent_qtwist k zt (SND(modular_nontoricpoint k M c j))) =
         modular_nontoricpoint k M (ring_mul k c (ring_pow k zt j)) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`; `c:A`; `j:num`]
    MODULAR_NONTORICPOINT_QTWIST) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[PAIR]);;

(* The multiples of the toric point of a primitive M-th root of unity.       *)

let MODULAR_TATEPT_TORIC_POW = prove
 (`!(k:A ring) p M zt.
     field k /\ ~(p = 0) /\ 2 <= M /\ zt IN ring_carrier k /\
     ring_order k zt = M
     ==> !n. group_pow (ec_group(modular_tatebase k p))
               (modular_tatept k p zt 0) n =
             if M divides n then NONE
             else modular_tatept k p (ring_pow k zt n) 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_pow k (zt:A) n = ring_1 k <=> M divides n`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_ORDER_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(M divides 1) /\ 0 < p` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DIVIDES_ONE] THEN
    MAP_EVERY UNDISCH_TAC [`2 <= M`; `~(p = 0)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((zt:A) = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
    REWRITE_TAC[DIVIDES_REFL; RING_POW_ZERO] THEN
    COND_CASES_TAC THENL
     [UNDISCH_TAC `2 <= M` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_MESON_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((zt:A) = ring_1 k)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (ec_group(modular_tatebase k p))
                  (modular_tatept k p (zt:A) 0) n =
        modular_tatepoint k p (ring_pow k zt n) 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MODULAR_TATEPT_TATEPOINT] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] MODULAR_TATEBASE_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ring_pow] THENL
     [REWRITE_TAC[modular_tatepoint];
      MP_TAC(ISPECL
       [`k:A ring`; `p:num`; `zt:A`; `ring_pow k (zt:A) n`; `0`; `0`]
       MODULAR_TATEPOINT_ADD) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ADD_CLAUSES]];
    GEN_TAC THEN ASM_REWRITE_TAC[modular_tatepoint; MODULAR_TATEPT]]);;

let MODULAR_PRIMITIVE_ROOT_FACTS = prove
 (`!(k:A ring) M zt.
     field k /\ 2 <= M /\ zt IN ring_carrier k /\ ring_order k zt = M
     ==> ~(zt = ring_0 k) /\ ~(zt = ring_1 k) /\
         (!n. ring_pow k zt n = ring_1 k <=> M divides n) /\
         (!n. ring_pow k zt n IN ring_carrier k) /\
         (!n. ~(ring_pow k zt n = ring_0 k)) /\
         (!n. ~(M divides n) ==> ~(ring_pow k zt n = ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_pow k (zt:A) n = ring_1 k <=> M divides n`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_ORDER_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(M divides 1) /\ ~(M = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DIVIDES_ONE] THEN UNDISCH_TAC `2 <= M` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((zt:A) = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; RING_POW_ZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
  ASM_SIMP_TAC[RING_POW_1; RING_1]);;

let EC_MAP_SOME = prove
 (`!(h:A->B) p. ec_map h (SOME p) = SOME(h(FST p),h(SND p))`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_map]);;

let EXISTS_POINT_TATELAURENT_NSMUL_EQ_TORICPOINT = prove
 (`!(k:A ring) M zt (L:B ring)
    (j:(((1->num)->A)#((1->num)->A)->bool)->B).
     field k /\ 2 <= M /\ zt IN ring_carrier k /\ ring_order k zt = M /\
     field L /\ ring_homomorphism (laurent_field k,L) j
     ==> ?P. P IN ec_points
                   (L,ring_1 L,ring_0 L,ring_0 L,
                    j (laurent_ofint k modular_tatea4),
                    j (laurent_ofint k modular_tatea6)) /\
             (!n. group_pow
                    (ec_group
                      (L,ring_1 L,ring_0 L,ring_0 L,
                       j (laurent_ofint k modular_tatea4),
                       j (laurent_ofint k modular_tatea6))) P n = NONE <=>
                  M divides n) /\
             (!n. ~(M divides n)
                  ==> SOME(j (FST (modular_toricpoint k 1 (ring_pow k zt n))),
                           j (SND (modular_toricpoint k 1 (ring_pow k zt n))))
                      IN ec_points
                          (L,ring_1 L,ring_0 L,ring_0 L,
                           j (laurent_ofint k modular_tatea4),
                           j (laurent_ofint k modular_tatea6)) /\
                      group_pow
                       (ec_group
                         (L,ring_1 L,ring_0 L,ring_0 L,
                          j (laurent_ofint k modular_tatea4),
                          j (laurent_ofint k modular_tatea6))) P n =
                      SOME(j (FST (modular_toricpoint k 1 (ring_pow k zt n))),
                           j (SND (modular_toricpoint k 1
                                     (ring_pow k zt n)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
    MODULAR_PRIMITIVE_ROOT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism (laurent_field (k:A ring),(L:B ring)) j`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `L:B ring`;
      `j:(((1->num)->A)#((1->num)->A)->bool)->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field (k:A ring))`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_ELLIPTIC) THEN
  ASM_SIMP_TAC[modular_tatelaurent; FIELD_UNIT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `L:B ring`;
    `j:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ring_1(laurent_field (k:A ring))`; `ring_0(laurent_field (k:A ring))`;
    `ring_0(laurent_field (k:A ring))`;
    `laurent_ofint (k:A ring) modular_tatea4`;
    `laurent_ofint (k:A ring) modular_tatea6`]
    EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_0; RING_1; LAURENT_OFINT_CARRIER] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(M divides 1)` ASSUME_TAC THENL
   [REWRITE_TAC[DIVIDES_ONE] THEN UNDISCH_TAC `2 <= M` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `M:num`; `zt:A`]
    MODULAR_TATEPT_TORIC_POW) THEN
  ASM_SIMP_TAC[ARITH_EQ; MODULAR_TATEBASE_1] THEN
  REWRITE_TAC[modular_tatelaurent; MODULAR_TATEPT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ~(M divides n)
        ==> SOME(modular_toricpoint (k:A ring) 1 (ring_pow k zt n)) IN
            group_carrier(ec_group (laurent_field k,ring_1(laurent_field k),
              ring_0(laurent_field k),ring_0(laurent_field k),
              laurent_ofint k modular_tatea4,laurent_ofint k modular_tatea6))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`; `ring_pow k (zt:A) n`; `0`]
      MODULAR_TATEPT_POINT) THEN
    ASM_SIMP_TAC[ARITH_EQ; ARITH_RULE `0 < 1`; MODULAR_TATEBASE_1] THEN
    REWRITE_TAC[modular_tatelaurent; MODULAR_TATEPT] THEN
    ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1; LAURENT_OFINT_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `~(M divides 1)`) o SPEC `1`) THEN
  SUBGOAL_THEN `ring_pow k (zt:A) 1 = zt` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_1]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(L:B ring,ring_1 L,ring_0 L,ring_0 L,
      j (laurent_ofint (k:A ring) modular_tatea4),
      j (laurent_ofint k modular_tatea6))) =
    ec_points(L,ring_1 L,ring_0 L,ring_0 L,
      j (laurent_ofint k modular_tatea4),
      j (laurent_ofint k modular_tatea6))`
   (fun th -> REWRITE_TAC[GSYM th])
  THENL
   [MP_TAC(ISPECL
     [`L:B ring`; `ring_1 (L:B ring)`; `ring_0 (L:B ring)`;
      `ring_0 (L:B ring)`;
      `(j:(((1->num)->A)#((1->num)->A)->bool)->B)
       (laurent_ofint (k:A ring) modular_tatea4)`;
      `(j:(((1->num)->A)#((1->num)->A)->bool)->B)
       (laurent_ofint (k:A ring) modular_tatea6)`] EC_GROUP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[RING_0; RING_1] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; LAURENT_OFINT_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  EXISTS_TAC
   `ec_map (j:(((1->num)->A)#((1->num)->A)->bool)->B)
           (SOME(modular_toricpoint (k:A ring) 1 zt))` THEN
  REWRITE_TAC[GSYM EC_MAP_SOME] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ec_map; EC_MAP_SOME; option_DISTINCT]);;

let GROUP_ZPOW_INDEPENDENT_OF_SHEAR = prove
 (`!(G:A group) (f:A->A) x y M.
     abelian_group G /\ group_homomorphism (G,G) f /\
     x IN group_carrier G /\ y IN group_carrier G /\
     f x = x /\ f y = group_mul G x y /\
     (!n. group_pow G x n = group_id G <=> M divides n) /\
     group_pow G y M = group_id G
     ==> !a b. group_mul G (group_zpow G x a) (group_zpow G y b) = group_id G
               ==> &M divides a /\ &M divides b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `group_element_order G (x:A) = M` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow G (x:A) a IN group_carrier G /\
    group_zpow G (y:A) b IN group_carrier G /\
    group_zpow G (x:A) b IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `b:int`] GROUP_MUL_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `f:A->A` th)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_zpow G (x:A) b = group_id G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `group_zpow G (y:A) b` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:A group`; `group_zpow G (x:A) a`;
      `group_mul G (group_zpow G (x:A) b) (group_zpow G y b)`;
      `group_zpow G (y:A) b`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&M divides (b:int)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `x:A`; `b:int`] GROUP_ZPOW_EQ_ID) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_zpow G (y:A) b = group_id G` ASSUME_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:int` SUBST1_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_NPOW; GROUP_ZPOW_ID];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul G (group_zpow G x a) (group_zpow G y b) =
    group_id (G:A group)` THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ZPOW_EQ_ID]);;

let MODULAR_TATEPT_SLOT_POW = prove
 (`!(k:A ring) p.
     field k /\ 2 <= p
     ==> (!n. 0 < n /\ n < p
              ==> group_pow (ec_group(modular_tatebase k p))
                    (modular_tatept k p (ring_1 k) 1) n =
                  modular_tatept k p (ring_1 k) n) /\
         group_pow (ec_group(modular_tatebase k p))
           (modular_tatept k p (ring_1 k) 1) p = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(p = 0) /\ 1 < p /\ ~(p - 1 = 0) /\ p - 1 < p`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 k IN ring_carrier k /\ ~(ring_1 k = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] MODULAR_TATEBASE_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_tatept k p (ring_1 (k:A ring)) 1 =
    modular_tatepoint k p (ring_1 k) 1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULAR_TATEPT_TATEPOINT THEN REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n < p
        ==> group_pow (ec_group(modular_tatebase k p))
                      (modular_tatepoint k p (ring_1 (k:A ring)) 1) n =
            modular_tatepoint k p (ring_1 k) n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THENL
     [REWRITE_TAC[modular_tatepoint];
      DISCH_TAC THEN
      SUBGOAL_THEN `n < p /\ 1 + n < p /\ 1 + n = SUC n` STRIP_ASSUME_TAC
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `p:num`; `ring_1 (k:A ring)`; `ring_1 (k:A ring)`;
        `1`; `n:num`] MODULAR_TATEPOINT_ADD) THEN
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_TATEPT_TATEPOINT THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < n ==> ~(n = 0)`];
    SUBGOAL_THEN `p = SUC(p - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[group_pow] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `ring_1 (k:A ring)`; `1`]
      MODULAR_TATEPOINT_NEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `ring_1 (k:A ring)`; `1`]
      MODULAR_TATEPOINT_IN_POINTS) THEN
    ASM_REWRITE_TAC[RING_INV_1; ARITH_EQ] THEN DISCH_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`ec_group(modular_tatebase (k:A ring) p)`;
      `modular_tatepoint k p (ring_1 (k:A ring)) 1`] GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[]]);;

let MODULAR_TATEBASE_QTWIST_HOMOMORPHISM = prove
 (`!(k:A ring) p zt.
     field k /\ ~(p = 0) /\ zt IN ring_carrier k /\ ~(zt = ring_0 k) /\
     ring_pow k zt p = ring_1 k
     ==> group_homomorphism
           (ec_group(modular_tatebase k p),ec_group(modular_tatebase k p))
           (ec_map (laurent_qtwist k zt))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (laurent_field k,laurent_field k)
                      (laurent_qtwist (k:A ring) zt)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (laurent_field k,laurent_field k)
                      (laurent_qtwist (k:A ring) zt)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_monomorphism] THEN
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->A)#((1->num)->A)->bool`;
      `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `zt:A`;
                   `x:((1->num)->A)#((1->num)->A)->bool`;
                   `y:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_QTWIST_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_field k)
        ==> laurent_qexpand (k:A ring) p x IN ring_carrier(laurent_field k) /\
            laurent_qtwist k zt (laurent_qexpand k p x) =
            laurent_qexpand k p x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      ASM_SIMP_TAC[LAURENT_QTWIST_QEXPAND; LAURENT_QTWIST_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_qtwist (k:A ring) zt`;
    `laurent_qexpand (k:A ring) p (ring_1(laurent_field k))`;
    `laurent_qexpand (k:A ring) p (ring_0(laurent_field k))`;
    `laurent_qexpand (k:A ring) p (ring_0(laurent_field k))`;
    `laurent_qexpand (k:A ring) p (laurent_ofint k modular_tatea4)`;
    `laurent_qexpand (k:A ring) p (laurent_ofint k modular_tatea6)`]
    EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_0; RING_1; LAURENT_OFINT_CARRIER] THEN
  REWRITE_TAC[GSYM modular_tatebase] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] MODULAR_TATEBASE_ELLIPTIC) THEN
  ASM_SIMP_TAC[FIELD_UNIT]);;

let MODULAR_TATEBASE_ABELIAN = prove
 (`!(k:A ring) p.
     field k /\ ~(p = 0) ==> abelian_group(ec_group(modular_tatebase k p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_EMBED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[MODULAR_TATEBASE_LAURENT] THEN
  MATCH_MP_TAC ABELIAN_EC_GROUP THEN
  ASM_SIMP_TAC[RING_0; RING_1; POWSER_QEXPANDINT_IN_CARRIER]);;

let EXISTS_POINT_TATEBASE_QTWIST_EQ_ADD = prove
 (`!(k:A ring) M zt.
     field k /\ 2 <= M /\ zt IN ring_carrier k /\ ring_order k zt = M
     ==> ?xa ya xb yb.
           SOME(xa,ya) IN ec_points (modular_tatebase k M) /\
           SOME(xb,yb) IN ec_points (modular_tatebase k M) /\
           SOME(laurent_qtwist k zt xb,laurent_qtwist k zt yb) IN
           ec_points (modular_tatebase k M) /\
           group_pow (ec_group (modular_tatebase k M)) (SOME(xa,ya)) M =
           NONE /\
           group_pow (ec_group (modular_tatebase k M)) (SOME(xb,yb)) M =
           NONE /\
           (!a b. group_mul (ec_group (modular_tatebase k M))
                    (group_zpow (ec_group (modular_tatebase k M))
                       (SOME(xa,ya)) a)
                    (group_zpow (ec_group (modular_tatebase k M))
                       (SOME(xb,yb)) b) = NONE
                  ==> &M divides a /\ &M divides b) /\
           laurent_qtwist k zt xa = xa /\
           laurent_qtwist k zt ya = ya /\
           SOME(laurent_qtwist k zt xb,laurent_qtwist k zt yb) =
           group_mul (ec_group (modular_tatebase k M))
             (SOME(xa,ya)) (SOME(xb,yb))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
    MODULAR_PRIMITIVE_ROOT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0) /\ 0 < M /\ 1 < M /\ 0 < 1 /\ ~(M divides 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DIVIDES_ONE] THEN UNDISCH_TAC `2 <= M` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (zt:A) M = ring_1 k /\ ring_pow k (zt:A) 1 = zt /\
    ring_pow k (zt:A) 0 = ring_1 k /\ ring_1 k IN ring_carrier k /\
    ~(ring_1 k = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_REFL; DIVIDES_0; RING_POW_1; RING_POW_0; RING_1;
                 FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
    MODULAR_TATEBASE_QTWIST_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_tatept k M (zt:A) 0 IN ec_points(modular_tatebase k M) /\
    modular_tatept k M (ring_1 (k:A ring)) 1 IN
    ec_points(modular_tatebase k M) /\
    modular_tatept k M (zt:A) 1 IN ec_points(modular_tatebase k M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULAR_TATEPT_POINT THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (modular_tatebase k M) (modular_tatept k M (zt:A) 0)
           (modular_tatept k M (ring_1 k) 1) = modular_tatept k M zt 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`; `1`; `0`; `0`; `1`]
      MODULAR_TATEPT_CHORD_ADD) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`; `ring_1 (k:A ring)`; `1`]
      MODULAR_TATEPS_TORIC_NONTORIC_FST_NE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`; `zt:A`]
    MODULAR_TORICPOINT_QTWIST) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`; `ring_1 (k:A ring)`; `1`]
    MODULAR_QTWIST_NONTORICPOINT_OF_POW_EQ_ONE) THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_MUL_LID; DIVIDES_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `M:num`; `zt:A`]
    MODULAR_TATEPT_TORIC_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEPT_SLOT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`FST(modular_toricpoint (k:A ring) M zt)`;
    `SND(modular_toricpoint (k:A ring) M zt)`;
    `FST(modular_nontoricpoint (k:A ring) M (ring_1 k) 1)`;
    `SND(modular_nontoricpoint (k:A ring) M (ring_1 k) 1)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `SOME(modular_toricpoint (k:A ring) M zt) = modular_tatept k M zt 0 /\
    SOME(modular_nontoricpoint (k:A ring) M (ring_1 k) 1) =
    modular_tatept k M (ring_1 k) 1 /\
    SOME(modular_nontoricpoint (k:A ring) M zt 1) = modular_tatept k M zt 1`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[MODULAR_TATEPT; ARITH_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  MP_TAC(ISPECL
   [`ec_group(modular_tatebase (k:A ring) M)`;
    `ec_map (laurent_qtwist (k:A ring) zt)`;
    `modular_tatept (k:A ring) M zt 0`;
    `modular_tatept (k:A ring) M (ring_1 k) 1`; `M:num`]
    GROUP_ZPOW_INDEPENDENT_OF_SHEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[MODULAR_TATEPT; ARITH_EQ; EC_MAP_SOME] THEN
  ASM_REWRITE_TAC[PAIR] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tate_torsion_saved_interface;;
type_invention_error := mg_tate_torsion_saved_tie;;
