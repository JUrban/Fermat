(* ========================================================================= *)
(* The Steinberg hypothesis of the level-lowering head at a prime v0 of Tp,  *)
(* v0 = 1 mod p: in the Taylor-Wiles setting of the discharge theorems, if   *)
(* the module of the level N DIV v0 is zero, then for a Frobenius element f  *)
(* at v0 the discriminant tr^2 - 4 det of rho(f) acts on the quotient of     *)
(* the Taylor-Wiles module with trivial character at Tp through multiples    *)
(* of lam, for every lam that divides v0 - 1 (ml_ia_steinberg_hyp of         *)
(* FLT/ml_q_defs.ml).                                                        *)
(*                                                                           *)
(* The argument. Put E = v0 tr^2 - (1 + v0)^2 det. Then tr^2 - 4 det =       *)
(* E - (v0 - 1)(tr^2 - (v0 + 3) det), so it is enough that E kills the       *)
(* quotient M0. (1) The traces and determinants of rho lie in the subring    *)
(* of the Hecke ring generated over r by the operators T_l (l outside Sp,    *)
(* prime to the level) and the diamonds: at the Frobenius elements by        *)
(* hypothesis, everywhere by density and Krull's intersection theorem.       *)
(* (2) The quotient of the Hecke ring by the annihilator of M0 is finite     *)
(* and free over r; its points in complete discrete valuation rings detect   *)
(* its nilradical. (3) At such a point the diamonds at Tp are 1; a newform   *)
(* new at v0 has the twisted traces of the point as coefficients             *)
(* (ML_TW_POINT_NEW_AT); by MG_G5_ORDQ_SELF its representation has a line    *)
(* with Frobenius eigenvalue ep v0 at v0 and quotient ep, so v0 tr^2 = (1 +  *)
(* v0)^2 det for it at f; the two representations have the same ratio        *)
(* trace^2 / determinant at the Frobenius elements, hence everywhere (no     *)
(* character is constructed), so E vanishes at the point. (4) A power of E   *)
(* kills M0, hence E does (no nilpotents: MLCAR_REDUCED_POINTWISE_CHAR).     *)
(*                                                                           *)
(* Sections 1, 2: traces and determinants of 2 x 2 matrices, density         *)
(* statements for adic representations of rank 2.                            *)
(* Sections 3, 4, 5: operator rings, their points, the relation at a point,  *)
(* the argument for an abstract datum (ML_IA_ST_CORE). Sections 6, 7: the    *)
(* Taylor-Wiles side and the statement ML_IA_STEINBERG.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 47 theorems of this file are kept.  *)

let ml_q_steinberg_saved_tie = !type_invention_error;;

(* Loading. FLT/mg_g5_ordq.ml (MG_G5_ORDQ_SELF) and                          *)
(* FLT/ml_aut_eigenspan_transport.ml (MLCAR_REDUCED_POINTWISE_CHAR)          *)
(* come first. The next line (FLT/ml_inputs.ml) brings                       *)
(* FLT/galrep.ml, galrepfrob.ml                                              *)
(* (FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND,                                   *)
(* GALOIS_REP_FROBENIUS_CONG_1_TRACE_NE) and the library. The following      *)
(* lines bring, in the order of a fresh load of                              *)
(* FLT/ml_aut_repchi_ring.ml and under its numeral priorities (the           *)
(* files do not pin theirs; the complex numbers last where that              *)
(* load has not met them): ml_aut_defs.ml (ml_non_eisenstein);               *)
(* iatwauxremove.ml, iatwcoinv2.ml, iatwqold.ml (IA_TW_FREE_, _COINV_,       *)
(* _QOLD_HYP_DISCHARGE and the Hecke data); ml_q_defs.ml                     *)
(* (ml_ia_steinberg_hyp); ml_q_iacore.ml (ML_IAC_RA81_.., RA82_.., RA83_..,  *)
(* RA107_..); dvrpoints.ml (INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL,              *)
(* FREE_BASIS_QUOTIENT_RING_FINITE); ml_aut_repchi_ring.ml (MLREP_RING_AT,   *)
(* MLREP_DIAMONDS_AT, MLREP_FREE_BASIS, MLREP_COMPLETE_DVR_POINTS, ..). The  *)
(* last three lines: commringfacts.ml (KRULL_INTERSECTION_JACOBSON_          *)
(* SUBMODULE), galrepindex2.ml (RING_MATRIX_TRACE_1_2), ml_aut_newat.ml      *)
(* (ML_TW_POINT_NEW_AT).                                                     *)

type_invention_error := false;;
needs "FLT/mg_g5_ordq.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_eigenspan_transport.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
(* priorities for the next lines: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/heckeinst.ml";;
type_invention_error := false;;
needs "FLT/cohdclasscomm.ml";;
(* priorities for the next lines: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_defs.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "Algebra/cohenmacaulay.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
(* priorities for the next lines: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "Algebra/hopf.ml";;
type_invention_error := false;;
needs "Library/dickson.ml";;
(* priorities for the next lines: real, complex, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "Algebra/powseries.ml";;
(* priorities for the next lines: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/heckefull.ml";;
type_invention_error := false;;
needs "Algebra/dvr.ml";;
needs "FLT/iaring.ml";;
needs "FLT/localrings.ml";;
needs "FLT/cohtransferexact.ml";;
needs "FLT/cohtwqold.ml";;
needs "FLT/iatwauxprime.ml";;
needs "FLT/iatwfreedirect.ml";;
(* priorities for the next lines: real, complex, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/iatwcoinv1.ml";;
(* priorities for the next lines: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
(* priorities for the next lines: real, complex, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/iatwcoinvdirect.ml";;
(* priorities for the next lines: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/iatwqold.ml";;
type_invention_error := false;;
needs "FLT/ml_q_defs.ml";;
(* priorities for the next lines: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_q_iacore.ml";;
(* priorities for the next lines: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/cohrungp.ml";;
(* priorities for the next lines: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/tracealgebra.ml";;
(* priorities for the next lines: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_ring.ml";;
(* priorities for the next lines: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/commringfacts.ml";;
(* priorities for the next lines: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/galrepindex2.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_newat.ml";;

let ml_q_steinberg_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* Abbreviations for long types (parsing only; removed at the end of the     *)
(* file): an element of the Taylor-Wiles module, a coset of it, an element   *)
(* of the localized polynomial ring that acts on both, an element of the     *)
(* Hecke ring, an element of a discrete valuation ring at a point of a       *)
(* quotient of a ring with elements of type U, and of the Hecke ring.        *)

new_type_abbrev("mlst_ml",`:(int^2^2->R)#((num+int->num)->R)->bool`);;
new_type_abbrev("mlst_mq",
 `:((int^2^2->R)#((num+int->num)->R)->bool)->bool`);;
new_type_abbrev("mlst_ar",
 `:((num+int->num)->R)#((num+int->num)->R)->bool`);;
new_type_abbrev("mlst_tq",
 `:((int^2^2->R)#((num+int->num)->R)->bool)->
   ((int^2^2->R)#((num+int->num)->R)->bool)`);;
new_type_abbrev("mlst_pu",`:((U->bool)->bool)#((U->bool)->bool)->bool`);;
new_type_abbrev("mlst_pt",
 `:((mlst_tq->bool)->bool)#((mlst_tq->bool)->bool)->bool`);;

(* The instance at the terms tms of the assumption labelled lab, rewritten   *)
(* with thl and the other assumptions (not with the assumption itself, which *)
(* would rewrite its own instance to T), as an antecedent of the goal.       *)

let ML_IA_ST_INST_TAC lab tms thl =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN ASM_REWRITE_TAC thl THEN LABEL_TAC lab th);;

(* Membership of a ring expression in the carrier of the ring, and in a      *)
(* subring, by its structure (the simplifier gives up at depth 3 of          *)
(* conditional rewrites); the atoms from the assumptions.                    *)

let ML_IA_ST_CARRIER_TAC =
  REPEAT((MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_ADD ORELSE
          MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE
          MATCH_MP_TAC RING_NEG) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_1; RING_0; RING_MATRIX_TRACE_IN_CARRIER;
                  RING_MATRIX_DET];;

let ML_IA_ST_SUBRING_TAC =
  REPEAT((MATCH_MP_TAC IN_SUBRING_SUB ORELSE MATCH_MP_TAC IN_SUBRING_ADD ORELSE
          MATCH_MP_TAC IN_SUBRING_MUL ORELSE MATCH_MP_TAC IN_SUBRING_POW ORELSE
          MATCH_MP_TAC IN_SUBRING_NUM ORELSE MATCH_MP_TAC IN_SUBRING_1) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Two sequences with the recursion x(j+2) = t x(j+1) - d x(j) of the traces *)
(* of the powers of a 2 x 2 matrix: if t^2 d' = t'^2 d then the same         *)
(* relation holds between the squares of the j-th terms and the j-th powers  *)
(* of d, d' (the two steps of the induction).                                *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_CROSS_STEP_A = RING_RULE
 `!r (t:A) d t' d' a b a' b' e e'.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        t' IN ring_carrier r /\ d' IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        e IN ring_carrier r /\ e' IN ring_carrier r /\
        ring_mul r (ring_pow r t 2) d' = ring_mul r (ring_pow r t' 2) d /\
        ring_mul r (ring_pow r a 2) e' = ring_mul r (ring_pow r a' 2) e /\
        ring_mul r (ring_pow r b 2) (ring_mul r d' e') =
        ring_mul r (ring_pow r b' 2) (ring_mul r d e) /\
        ring_mul r (ring_mul r t (ring_mul r a b)) (ring_mul r d' e') =
        ring_mul r (ring_mul r t' (ring_mul r a' b')) (ring_mul r d e)
        ==> ring_mul r
             (ring_pow r (ring_sub r (ring_mul r t b) (ring_mul r d a)) 2)
             (ring_mul r d' (ring_mul r d' e')) =
            ring_mul r
             (ring_pow r (ring_sub r (ring_mul r t' b') (ring_mul r d' a')) 2)
             (ring_mul r d (ring_mul r d e))`;;

let ML_IA_ST_CROSS_STEP_B = RING_RULE
 `!r (t:A) d t' d' a b a' b' e e'.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        t' IN ring_carrier r /\ d' IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        e IN ring_carrier r /\ e' IN ring_carrier r /\
        ring_mul r (ring_pow r t 2) d' = ring_mul r (ring_pow r t' 2) d /\
        ring_mul r (ring_pow r b 2) (ring_mul r d' e') =
        ring_mul r (ring_pow r b' 2) (ring_mul r d e) /\
        ring_mul r (ring_mul r t (ring_mul r a b)) (ring_mul r d' e') =
        ring_mul r (ring_mul r t' (ring_mul r a' b')) (ring_mul r d e)
        ==> ring_mul r
             (ring_mul r t (ring_mul r b
                (ring_sub r (ring_mul r t b) (ring_mul r d a))))
             (ring_mul r d' (ring_mul r d' e')) =
            ring_mul r
             (ring_mul r t' (ring_mul r b'
                (ring_sub r (ring_mul r t' b') (ring_mul r d' a'))))
             (ring_mul r d (ring_mul r d e))`;;

let ML_IA_ST_CROSS_BASE_A = RING_RULE
 `!r (t:A) d t' d'.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        t' IN ring_carrier r /\ d' IN ring_carrier r /\
        ring_mul r (ring_pow r t 2) d' = ring_mul r (ring_pow r t' 2) d
        ==> ring_mul r (ring_pow r t 2) (ring_mul r d' (ring_1 r)) =
            ring_mul r (ring_pow r t' 2) (ring_mul r d (ring_1 r))`;;

let ML_IA_ST_CROSS_BASE_B = RING_RULE
 `!r (t:A) d t' d' c.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        t' IN ring_carrier r /\ d' IN ring_carrier r /\
        c IN ring_carrier r /\
        ring_mul r (ring_pow r t 2) d' = ring_mul r (ring_pow r t' 2) d
        ==> ring_mul r (ring_mul r t (ring_mul r c t))
                       (ring_mul r d' (ring_1 r)) =
            ring_mul r (ring_mul r t' (ring_mul r c t'))
                       (ring_mul r d (ring_1 r))`;;

let ML_IA_ST_RECURRENCE_CROSS = prove
 (`!(r:A ring) t d t' d' (x:num->A) (x':num->A).
        t IN ring_carrier r /\ d IN ring_carrier r /\
        t' IN ring_carrier r /\ d' IN ring_carrier r /\
        (!j. x j IN ring_carrier r) /\ (!j. x' j IN ring_carrier r) /\
        x 0 = ring_of_num r 2 /\ x' 0 = ring_of_num r 2 /\
        x (SUC 0) = t /\ x' (SUC 0) = t' /\
        (!j. x (SUC(SUC j)) =
             ring_sub r (ring_mul r t (x (SUC j))) (ring_mul r d (x j))) /\
        (!j. x' (SUC(SUC j)) =
             ring_sub r (ring_mul r t' (x' (SUC j))) (ring_mul r d' (x' j))) /\
        ring_mul r (ring_pow r t 2) d' = ring_mul r (ring_pow r t' 2) d
        ==> !j. ring_mul r (ring_pow r (x j) 2) (ring_pow r d' j) =
                ring_mul r (ring_pow r (x' j) 2) (ring_pow r d j)`,
  let isrec th =
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_eq b && is_comb(lhs b) && is_comb(rand(lhs b)) &&
     is_const(rator(rand(lhs b))) &&
     fst(dest_const(rator(rand(lhs b)))) = "SUC") in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ring_mul r (ring_pow r ((x:num->A) j) 2) (ring_pow r d' j) =
        ring_mul r (ring_pow r (x' j) 2) (ring_pow r d j) /\
        ring_mul r (ring_pow r (x (SUC j)) 2) (ring_pow r d' (SUC j)) =
        ring_mul r (ring_pow r (x' (SUC j)) 2) (ring_pow r d (SUC j)) /\
        ring_mul r (ring_mul r t (ring_mul r (x j) (x (SUC j))))
                   (ring_pow r d' (SUC j)) =
        ring_mul r (ring_mul r t' (ring_mul r (x' j) (x' (SUC j))))
                   (ring_pow r d (SUC j))`
   (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ring_pow] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ML_IA_ST_CROSS_BASE_A THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ML_IA_ST_CROSS_BASE_B THEN
      ASM_REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_pow]) THEN
  REWRITE_TAC[ring_pow] THEN
  EVERY_ASSUM(fun th -> if isrec th then REWRITE_TAC[th] else ALL_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ML_IA_ST_CROSS_STEP_A;
    MATCH_MP_TAC ML_IA_ST_CROSS_STEP_B] THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Powers of an invertible 2 x 2 matrix: the determinant of the j-th power   *)
(* is the j-th power of the determinant; the traces of the powers start      *)
(* with 2 and the trace and satisfy the recursion of Cayley and Hamilton.    *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_DET_POW = prove
 (`!(b:C ring) (m:C^2^2) j.
        m IN group_carrier(general_linear_group b)
        ==> ring_matrix_det b (group_pow (general_linear_group b) m j) =
            ring_pow b (ring_matrix_det b m) j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `b:C ring`
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_RING_MATRIX_DET)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  DISCH_THEN(MP_TAC o SPECL [`m:C^2^2`; `j:num`]) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW]);;

let ML_IA_ST_TRACE_POW_RECURRENCE = prove
 (`!(b:C ring) (m:C^2^2).
        m IN group_carrier(general_linear_group b)
        ==> ring_matrix_trace b (group_pow (general_linear_group b) m 0) =
            ring_of_num b 2 /\
            ring_matrix_trace b
             (group_pow (general_linear_group b) m (SUC 0)) =
            ring_matrix_trace b m /\
            (!j. ring_matrix_trace b
                  (group_pow (general_linear_group b) m (SUC(SUC j))) =
                 ring_sub b
                  (ring_mul b (ring_matrix_trace b m)
                     (ring_matrix_trace b
                       (group_pow (general_linear_group b) m (SUC j))))
                  (ring_mul b (ring_matrix_det b m)
                     (ring_matrix_trace b
                       (group_pow (general_linear_group b) m j))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix b (m:C^2^2) /\
    !j. ring_matrix b (group_pow (general_linear_group b) (m:C^2^2) j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; GEN_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group (b:C ring):(C^2^2)group`;
                   `m:C^2^2`] GROUP_POW) THEN
    ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(K ALL_TAC); DISCH_THEN(MP_TAC o SPEC `j:num`)] THEN
    UNDISCH_TAC `(m:C^2^2) IN group_carrier(general_linear_group b)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_TRACE_1_2] THEN
    REWRITE_TAC[num_CONV `2`; num_CONV `1`; ring_of_num] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_1];
    AP_TERM_TAC THEN REWRITE_TAC[group_pow] THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC RING_MATRIX_TRACE_CAYLEY_HAMILTON_2 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If tr(m)^2 det(m') = tr(m')^2 det(m) for invertible 2 x 2 matrices m, m'  *)
(* then the same holds for their j-th powers, for every j.                   *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_TRACE_POW_CROSS = prove
 (`!(b:C ring) (m:C^2^2) (m':C^2^2).
        m IN group_carrier(general_linear_group b) /\
        m' IN group_carrier(general_linear_group b) /\
        ring_mul b (ring_pow b (ring_matrix_trace b m) 2)
                   (ring_matrix_det b m') =
        ring_mul b (ring_pow b (ring_matrix_trace b m') 2)
                   (ring_matrix_det b m)
        ==> !j. ring_mul b
                 (ring_pow b
                   (ring_matrix_trace b
                     (group_pow (general_linear_group b) m j)) 2)
                 (ring_matrix_det b
                   (group_pow (general_linear_group b) m' j)) =
                ring_mul b
                 (ring_pow b
                   (ring_matrix_trace b
                     (group_pow (general_linear_group b) m' j)) 2)
                 (ring_matrix_det b
                   (group_pow (general_linear_group b) m j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  ASM_SIMP_TAC[ML_IA_ST_DET_POW] THEN
  MP_TAC(ISPECL
   [`b:C ring`; `ring_matrix_trace b (m:C^2^2)`;
    `ring_matrix_det b (m:C^2^2)`; `ring_matrix_trace b (m':C^2^2)`;
    `ring_matrix_det b (m':C^2^2)`;
    `\j. ring_matrix_trace b
          (group_pow (general_linear_group b) (m:C^2^2) j)`;
    `\j. ring_matrix_trace b
          (group_pow (general_linear_group b) (m':C^2^2) j)`]
   ML_IA_ST_RECURRENCE_CROSS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET;
                 ML_IA_ST_TRACE_POW_RECURRENCE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The traces and determinants of the powers of an invertible 2 x 2 matrix   *)
(* lie in every subring that contains its trace and its determinant.         *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_TRACE_DET_POW_IN_SUBRING = prove
 (`!(rg:X ring) s (m:X^2^2).
        s subring_of rg /\ m IN group_carrier(general_linear_group rg) /\
        ring_matrix_trace rg m IN s /\ ring_matrix_det rg m IN s
        ==> !j. ring_matrix_trace rg
                 (group_pow (general_linear_group rg) m j) IN s /\
                ring_matrix_det rg
                 (group_pow (general_linear_group rg) m j) IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ML_IA_ST_DET_POW; IN_SUBRING_POW] THEN
  SUBGOAL_THEN
   `!j. ring_matrix_trace rg
         (group_pow (general_linear_group rg) (m:X^2^2) j) IN s /\
        ring_matrix_trace rg
         (group_pow (general_linear_group rg) m (SUC j)) IN s`
   (fun th -> MESON_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_IA_ST_TRACE_POW_RECURRENCE) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC IN_SUBRING_NUM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A 2 x 2 matrix m with a line spanned by the first column v of an          *)
(* invertible matrix P such that m v = al v and m x - be x lies in the line  *)
(* for every x: its trace is al + be and its determinant al be.              *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_LINE_ALG_TR = RING_RULE
 `!r (m11:A) m12 m21 m22 p11 p12 p21 p22 al be c1 c2 u.
     m11 IN ring_carrier r /\ m12 IN ring_carrier r /\
     m21 IN ring_carrier r /\ m22 IN ring_carrier r /\
     p11 IN ring_carrier r /\ p12 IN ring_carrier r /\
     p21 IN ring_carrier r /\ p22 IN ring_carrier r /\
     al IN ring_carrier r /\ be IN ring_carrier r /\
     c1 IN ring_carrier r /\ c2 IN ring_carrier r /\ u IN ring_carrier r /\
     ring_add r (ring_mul r m11 p11) (ring_mul r m12 p21) =
     ring_mul r al p11 /\
     ring_add r (ring_mul r m21 p11) (ring_mul r m22 p21) =
     ring_mul r al p21 /\
     ring_sub r m11 (ring_mul r be (ring_1 r)) = ring_mul r c1 p11 /\
     ring_sub r m21 (ring_mul r be (ring_0 r)) = ring_mul r c1 p21 /\
     ring_sub r m12 (ring_mul r be (ring_0 r)) = ring_mul r c2 p11 /\
     ring_sub r m22 (ring_mul r be (ring_1 r)) = ring_mul r c2 p21 /\
     ring_mul r (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21)) u =
     ring_1 r
     ==> ring_add r m11 m22 = ring_add r al be`;;

let ML_IA_ST_LINE_ALG_DET = RING_RULE
 `!r (m11:A) m12 m21 m22 p11 p12 p21 p22 al be c1 c2 u.
     m11 IN ring_carrier r /\ m12 IN ring_carrier r /\
     m21 IN ring_carrier r /\ m22 IN ring_carrier r /\
     p11 IN ring_carrier r /\ p12 IN ring_carrier r /\
     p21 IN ring_carrier r /\ p22 IN ring_carrier r /\
     al IN ring_carrier r /\ be IN ring_carrier r /\
     c1 IN ring_carrier r /\ c2 IN ring_carrier r /\ u IN ring_carrier r /\
     ring_add r (ring_mul r m11 p11) (ring_mul r m12 p21) =
     ring_mul r al p11 /\
     ring_add r (ring_mul r m21 p11) (ring_mul r m22 p21) =
     ring_mul r al p21 /\
     ring_sub r m11 (ring_mul r be (ring_1 r)) = ring_mul r c1 p11 /\
     ring_sub r m21 (ring_mul r be (ring_0 r)) = ring_mul r c1 p21 /\
     ring_sub r m12 (ring_mul r be (ring_0 r)) = ring_mul r c2 p11 /\
     ring_sub r m22 (ring_mul r be (ring_1 r)) = ring_mul r c2 p21 /\
     ring_mul r (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21)) u =
     ring_1 r
     ==> ring_sub r (ring_mul r m11 m22) (ring_mul r m12 m21) =
         ring_mul r al be`;;

let ML_IA_ST_MATVEC_2 = prove
 (`!(b:C ring) (m:C^2^2) (x:C^2).
        ring_matrix b m /\ ring_vector b x
        ==> (ring_matrix_vector_mul b m x)$1 =
            ring_add b (ring_mul b (m$1$1) (x$1)) (ring_mul b (m$1$2) (x$2)) /\
            (ring_matrix_vector_mul b m x)$2 =
            ring_add b (ring_mul b (m$2$1) (x$1)) (ring_mul b (m$2$2) (x$2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2_2;
              FORALL_1_2] THEN
  STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_2 o lhand o snd) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN ACCEPT_TAC]));;

let ML_IA_ST_LINE_TRACE_DET = prove
 (`!(b:C ring) (m:C^2^2) (P:C^2^2) al be.
        ring_matrix b m /\ ring_matrix b P /\
        ring_unit b (ring_matrix_det b P) /\
        al IN ring_carrier b /\ be IN ring_carrier b /\
        ring_matrix_vector_mul b m (lambda i. P$i$1) =
        (lambda i. ring_mul b al (P$i$1)) /\
        (!x. ring_vector b x
             ==> ((lambda i. ring_sub b (ring_matrix_vector_mul b m x$i)
                                        (ring_mul b be (x$i))):C^2) IN
                 ring_vector_line b (lambda i. P$i$1))
        ==> ring_matrix_trace b m = ring_add b al be /\
            ring_matrix_det b m = ring_mul b al be`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ev")
     (LABEL_TAC "qu"))))))) THEN
  SUBGOAL_THEN
   `(m:C^2^2)$1$1 IN ring_carrier b /\ m$1$2 IN ring_carrier b /\
    m$2$1 IN ring_carrier b /\ m$2$2 IN ring_carrier b /\
    (P:C^2^2)$1$1 IN ring_carrier b /\ P$1$2 IN ring_carrier b /\
    P$2$1 IN ring_carrier b /\ P$2$2 IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix b (m:C^2^2)` THEN
    UNDISCH_TAC `ring_matrix b (P:C^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v:C^2 = lambda i. (P:C^2^2)$i$1` THEN
  SUBGOAL_THEN `(v:C^2)$1 = (P:C^2^2)$1$1 /\ v$2 = P$2$1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector b (v:C^2)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ev" (MP_TAC o GEN_REWRITE_RULE I [CART_EQ]) THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2] THEN
  MP_TAC(ISPECL [`b:C ring`; `m:C^2^2`; `v:C^2`] ML_IA_ST_MATVEC_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  USE_THEN "qu" (MP_TAC o SPEC `ring_vector_basis b 1:C^2`) THEN
  REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS; IN_RING_VECTOR_LINE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:C` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; DIMINDEX_2; ARITH;
               ring_vector_basis; LAMBDA_BETA] THEN
  STRIP_TAC THEN
  USE_THEN "qu" (MP_TAC o SPEC `ring_vector_basis b 2:C^2`) THEN
  REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS; IN_RING_VECTOR_LINE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:C` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; DIMINDEX_2; ARITH;
               ring_vector_basis; LAMBDA_BETA] THEN
  STRIP_TAC THEN
  USE_THEN "un" (MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`b:C ring`; `(m:C^2^2)$1$1`; `(m:C^2^2)$1$2`; `(m:C^2^2)$2$1`;
      `(m:C^2^2)$2$2`; `(P:C^2^2)$1$1`; `(P:C^2^2)$1$2`; `(P:C^2^2)$2$1`;
      `(P:C^2^2)$2$2`; `al:C`; `be:C`; `c1:C`; `c2:C`; `u:C`]
     ML_IA_ST_LINE_ALG_TR);
    MP_TAC(ISPECL
     [`b:C ring`; `(m:C^2^2)$1$1`; `(m:C^2^2)$1$2`; `(m:C^2^2)$2$1`;
      `(m:C^2^2)$2$2`; `(P:C^2^2)$1$1`; `(P:C^2^2)$1$2`; `(P:C^2^2)$2$1`;
      `(P:C^2^2)$2$2`; `al:C`; `be:C`; `c1:C`; `c2:C`; `u:C`]
     ML_IA_ST_LINE_ALG_DET)] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 2. Frobenius density for traces and determinants,                 *)
(* and two consequences for adic representations.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Density, for finitely many representations at once: n homomorphisms rb i  *)
(* of the Galois group into GL2(b i), each of finite level modulo an ideal   *)
(* J i; a finite set t of primes; an element sg. Then there are a prime l    *)
(* outside t, a Frobenius element f at l and j such that the trace and the   *)
(* determinant of rb i (sg) are those of (rb i (f))^j modulo J i, for all    *)
(* i < n (sg agrees with a conjugate of f^j on a finite Galois subfield that *)
(* contains the level sets of all the rb i).                                 *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_FROBENIUS_POW_FAMILY = prove
 (`!(k:Q ring) (b:num->C ring) (J:num->C->bool) (rb:num->(Q->Q)->C^2^2)
    n t sg.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!i. i < n
             ==> ring_ideal (b i) (J i) /\
                 group_homomorphism
                  (galois_group(subfield_generated k {},k) I,
                   general_linear_group (b i)) (rb i) /\
                 galois_rep_finite_level (subfield_generated k {},k) I
                  (general_linear_group (quotient_ring (b i) (J i)))
                  (\s. ring_matrix_map (ring_coset (b i) (J i)) (rb i s))) /\
        FINITE t /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ?l v m f j.
              prime l /\ ~(l IN t) /\ valuation_lies_over k (v,m) l /\
              is_frobenius_at (subfield_generated k {},k) I (v,m) l f /\
              !i. i < n
                  ==> ring_sub (b i)
                        (ring_matrix_trace (b i) (rb i sg))
                        (ring_matrix_trace (b i)
                          (group_pow (general_linear_group (b i))
                                     (rb i f) j)) IN J i /\
                      ring_sub (b i)
                        (ring_matrix_det (b i) (rb i sg))
                        (ring_matrix_det (b i)
                          (group_pow (general_linear_group (b i))
                                     (rb i f) j)) IN J i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "reps") STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `G = galois_group(subfield_generated (k:Q ring) {},k) I` THEN
  SUBGOAL_THEN
   `?lv. !i. i < n
             ==> FINITE(lv i) /\ lv i SUBSET ring_carrier (k:Q ring) /\
                 !s. s IN group_carrier G /\ (!x. x IN lv i ==> s x = x)
                     ==> ring_matrix_map (ring_coset (b i) (J i))
                           ((rb:num->(Q->Q)->C^2^2) i s) =
                         group_id(general_linear_group
                                   (quotient_ring ((b:num->C ring) i)
                                                  (J i)))`
  (X_CHOOSE_THEN `lv:num->Q->bool` (LABEL_TAC "lev")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ML_IA_ST_INST_TAC "reps" [`i:num`] [] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[galois_rep_finite_level] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:Q->Q`; `subfield_generated (k:Q ring) {}`; `k:Q ring`;
                 `UNIONS (IMAGE (lv:num->Q->bool) {i | i < n})`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FINITE_NUMSEG_LT;
               FORALL_IN_IMAGE; IN_ELIM_THM; UNIONS_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:Q->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub"))) THEN
  MP_TAC(ISPECL [`k:Q ring`; `e:Q->bool`; `sg:Q->Q`; `t:num->bool`]
    FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `v:Q->bool`
   (X_CHOOSE_THEN `m:Q->bool` (X_CHOOSE_THEN `f:Q->Q`
   (X_CHOOSE_THEN `c:Q->Q` (X_CHOOSE_THEN `j:num`
     STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC
   [`l:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(f:Q->Q) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) l (f:Q->Q)` THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ML_IA_ST_INST_TAC "reps" [`i:num`] [] THEN
  STRIP_TAC THEN
  ML_IA_ST_INST_TAC "lev" [`i:num`] [] THEN
  STRIP_TAC THEN
  ML_IA_ST_INST_TAC "sub" [`i:num`] [] THEN
  DISCH_TAC THEN
  ABBREV_TAC `bi = (b:num->C ring) i` THEN
  ABBREV_TAC `Ji = (J:num->C->bool) i` THEN
  ABBREV_TAC `ri = (rb:num->(Q->Q)->C^2^2) i` THEN
  ABBREV_TAC `cf = group_conjugation G c (group_pow G (f:Q->Q) j)` THEN
  SUBGOAL_THEN `(cf:Q->Q) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "cf" THEN ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bi:C ring`; `Ji:C->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> ring_matrix bi ((ri:(Q->Q)->C^2^2) s) /\
            ring_unit bi (ring_matrix_det bi (ri s)) /\
            ri s IN group_carrier(general_linear_group bi)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (G,general_linear_group bi)
        (ri:(Q->Q)->C^2^2)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_coset bi Ji) ((ri:(Q->Q)->C^2^2) sg) =
    ring_matrix_map (ring_coset bi Ji) (ri (cf:Q->Q))`
  (LABEL_TAC "mm") THENL
   [MP_TAC(ISPECL
     [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
      `general_linear_group(quotient_ring bi (Ji:C->bool)):
       (((C->bool)^2^2))group`;
      `\s. ring_matrix_map (ring_coset bi Ji) ((ri:(Q->Q)->C^2^2) s)`;
      `(lv:num->Q->bool) i`; `sg:Q->Q`; `cf:Q->Q`]
     GALOIS_REP_FIXED_SET_AGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
      EXISTS_TAC `bi:C ring` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:Q` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(lv:num->Q->bool) i SUBSET e` THEN
      UNDISCH_TAC `(x:Q) IN lv (i:num)` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace bi ((ri:(Q->Q)->C^2^2) cf) =
    ring_matrix_trace bi
     (group_pow (general_linear_group bi) (ri (f:Q->Q)) j) /\
    ring_matrix_det bi (ri cf) =
    ring_matrix_det bi (group_pow (general_linear_group bi) (ri f) j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cf" THEN
    MP_TAC(ISPECL
     [`G:(Q->Q)group`; `general_linear_group bi:(C^2^2)group`;
      `ri:(Q->Q)->C^2^2`; `c:Q->Q`; `group_pow G (f:Q->Q) j`]
     GROUP_HOMOMORPHISM_OF_CONJUGATION) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`G:(Q->Q)group`; `general_linear_group bi:(C^2^2)group`;
      `ri:(Q->Q)->C^2^2`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP] THEN
    MP_TAC(ISPECL
     [`general_linear_group bi:(C^2^2)group`; `(ri:(Q->Q)->C^2^2) f`;
      `j:num`] GROUP_POW) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_TRACE_CONJUGATE;
      MATCH_MP_TAC RING_MATRIX_DET_CONJUGATE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "mm" (fun th ->
    MP_TAC(AP_TERM
     `ring_matrix_trace (quotient_ring bi (Ji:C->bool)):
      (C->bool)^2^2->(C->bool)` th) THEN
    MP_TAC(AP_TERM
     `ring_matrix_det (quotient_ring bi (Ji:C->bool)):
      (C->bool)^2^2->(C->bool)` th)) THEN
  ASM_SIMP_TAC[ISPECL [`bi:C ring`; `quotient_ring bi (Ji:C->bool)`]
                 RING_MATRIX_TRACE_MAP;
               ISPECL [`bi:C ring`; `quotient_ring bi (Ji:C->bool)`]
                 RING_MATRIX_DET_MAP] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_MATRIX_TRACE_IN_CARRIER;
               RING_MATRIX_DET] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two adic representations r1, r2 of rank 2 over a local Noetherian ring    *)
(* with tr(r1)^2 det(r2) = tr(r2)^2 det(r1) at the Frobenius elements at the *)
(* primes outside a finite set satisfy this relation everywhere (r1 and a    *)
(* twist of r2 by a character have the same ratio trace^2 / determinant; no  *)
(* character is needed). By density modulo every power of the ideal, the     *)
(* relation for powers, and Krull's intersection theorem.                    *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_GROUP_HOM_CARRIER = prove
 (`!(G:A group) (H:B group) f.
        group_homomorphism (G,H) f
        ==> !x. x IN group_carrier G ==> f x IN group_carrier H`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let ML_IA_ST_RATIO_ALG = RING_RULE
 `!r (x1:A) x1' y1 y1' x2 x2' y2 y2'.
     x1 IN ring_carrier r /\ x1' IN ring_carrier r /\
     y1 IN ring_carrier r /\ y1' IN ring_carrier r /\
     x2 IN ring_carrier r /\ x2' IN ring_carrier r /\
     y2 IN ring_carrier r /\ y2' IN ring_carrier r /\
     ring_mul r (ring_pow r x1' 2) y2' = ring_mul r (ring_pow r x2' 2) y1'
     ==> ring_sub r (ring_mul r (ring_pow r x1 2) y2)
                    (ring_mul r (ring_pow r x2 2) y1) =
         ring_sub r
          (ring_add r
            (ring_mul r (ring_sub r x1 x1')
              (ring_mul r (ring_add r x1 x1') y2))
            (ring_mul r (ring_sub r y2 y2') (ring_pow r x1' 2)))
          (ring_add r
            (ring_mul r (ring_sub r x2 x2')
              (ring_mul r (ring_add r x2 x2') y1))
            (ring_mul r (ring_sub r y1 y1') (ring_pow r x2' 2)))`;;

let ML_IA_ST_TRACE_RATIO_OF_FROBENIUS = prove
 (`!(k:Q ring) (a:C ring) j (r1:(Q->Q)->C^2^2) (r2:(Q->Q)->C^2^2) t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        FINITE t /\
        (!l v m f.
            prime l /\ ~(l IN t) /\ valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ring_mul a (ring_pow a (ring_matrix_trace a (r1 f)) 2)
                           (ring_matrix_det a (r2 f)) =
                ring_mul a (ring_pow a (ring_matrix_trace a (r2 f)) 2)
                           (ring_matrix_det a (r1 f)))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_mul a (ring_pow a (ring_matrix_trace a (r1 g)) 2)
                               (ring_matrix_det a (r2 g)) =
                    ring_mul a (ring_pow a (ring_matrix_trace a (r2 g)) 2)
                               (ring_matrix_det a (r1 g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a1")
   (CONJUNCTS_THEN2 (LABEL_TAC "a2") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fr"))))))))) THEN
  X_GEN_TAC `g:Q->Q` THEN DISCH_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated (k:Q ring) {},k) I` THEN
  SUBGOAL_THEN
   `group_homomorphism (G,general_linear_group a) (r1:(Q->Q)->C^2^2) /\
    group_homomorphism (G,general_linear_group a) (r2:(Q->Q)->C^2^2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "a1" MP_TAC THEN USE_THEN "a2" MP_TAC THEN
    REWRITE_TAC[galois_rep_adic] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `x = ring_sub a
         (ring_mul a (ring_pow a (ring_matrix_trace a
                        ((r1:(Q->Q)->C^2^2) g)) 2)
                     (ring_matrix_det a ((r2:(Q->Q)->C^2^2) g)))
         (ring_mul a (ring_pow a (ring_matrix_trace a (r2 g)) 2)
                     (ring_matrix_det a (r1 g)))` THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier a` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_MATRIX_TRACE_IN_CARRIER;
             RING_MATRIX_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:C) IN {ring_0 a}` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_SING] THEN EXPAND_TAC "x" THEN
    SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_POW;
             RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]] THEN
  MATCH_MP_TAC KRULL_INTERSECTION_RING_LOCAL_IDEAL THEN
  MAP_EVERY EXISTS_TAC [`a:C ring`; `j:C->bool`] THEN
  ASM_REWRITE_TAC[RING_IDEAL_0] THEN
  X_GEN_TAC `n:num` THEN EXISTS_TAC `x:C` THEN
  ASM_SIMP_TAC[RING_SUB_REFL; IN_SING] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `(\i. a):num->C ring`;
    `(\i. ideal_pow a j n):num->C->bool`;
    `(\i. if i = 0 then r1 else r2):num->(Q->Q)->C^2^2`;
    `2`; `t:num->bool`; `g:Q->Q`] ML_IA_ST_FROBENIUS_POW_FAMILY) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "a1" MP_TAC; USE_THEN "a2" MP_TAC] THEN
    REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `v:Q->bool`
   (X_CHOOSE_THEN `m:Q->bool` (X_CHOOSE_THEN `f:Q->Q`
   (X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th))))))))))) THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:Q->Q) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) l (f:Q->Q)` THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:C ring`; `(r1:(Q->Q)->C^2^2) f`; `(r2:(Q->Q)->C^2^2) f`]
    ML_IA_ST_TRACE_POW_CROSS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ML_IA_ST_GROUP_HOM_CARRIER];
      ASM_SMT_TAC[ML_IA_ST_GROUP_HOM_CARRIER];
      USE_THEN "fr" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(ASSUME_TAC o SPEC `e:num`)] THEN
  MP_TAC(ISPECL
   [`a:C ring`;
    `ring_matrix_trace a ((r1:(Q->Q)->C^2^2) g)`;
    `ring_matrix_trace a
      (group_pow (general_linear_group a) ((r1:(Q->Q)->C^2^2) f) e)`;
    `ring_matrix_det a ((r1:(Q->Q)->C^2^2) g)`;
    `ring_matrix_det a
      (group_pow (general_linear_group a) ((r1:(Q->Q)->C^2^2) f) e)`;
    `ring_matrix_trace a ((r2:(Q->Q)->C^2^2) g)`;
    `ring_matrix_trace a
      (group_pow (general_linear_group a) ((r2:(Q->Q)->C^2^2) f) e)`;
    `ring_matrix_det a ((r2:(Q->Q)->C^2^2) g)`;
    `ring_matrix_det a
      (group_pow (general_linear_group a) ((r2:(Q->Q)->C^2^2) f) e)`]
   ML_IA_ST_RATIO_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_ADD; RING_POW;
               RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* Closedness of a subring for the traces. Let T be a local Noetherian ring, *)
(* free of finite rank over a discrete valuation ring O with finite residue  *)
(* field, rho an adic representation of rank 2 over T, pr : T -> R a ring    *)
(* homomorphism into a finite O-algebra and s a subring of R that contains   *)
(* the image of O. If the images of the traces and determinants of rho at    *)
(* the Frobenius elements at the primes outside a finite set lie in s, then  *)
(* so do the images of all traces and determinants. (Modulo the n-th power   *)
(* of a uniformizer the trace at g is the trace of a power of a Frobenius    *)
(* element, by density; Krull's intersection theorem for the O-module R and  *)
(* its submodule s.)                                                         *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_SUB_EQ_ADD = RING_RULE
 `!r (x:A) a w.
        x IN ring_carrier r /\ a IN ring_carrier r /\ w IN ring_carrier r /\
        ring_sub r x a = w
        ==> x = ring_add r a w`;;

let ML_IA_ST_HOM_ADD_MUL = prove
 (`!r r' (f:A->B) a c x.
        ring_homomorphism (r,r') f /\ a IN ring_carrier r /\
        c IN ring_carrier r /\ x IN ring_carrier r
        ==> f (ring_add r a (ring_mul r c x)) =
            ring_add r' (f a) (ring_mul r' (f c) (f x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_MUL th;
    RING_MUL]));;

let ML_IA_ST_TRACE_DET_CLOSED = prove
 (`!(k:Q ring) (O:B ring) (kf:K ring) (pl:B->K) (tq:X ring) (hT:B->X) nb w
    jT (rho:(Q->Q)->X^2^2) (R:Y ring) (pr:X->Y) (s:Y->bool) t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        DVR O /\ residue_map (O,kf) pl /\ FINITE(ring_carrier kf) /\
        local_ring tq /\ noetherian_ring tq /\ proper_ideal tq jT /\
        ring_homomorphism (O,tq) hT /\ free_basis (O,tq) hT nb w /\
        galois_rep_adic (subfield_generated k {},k) I tq jT rho /\
        ring_homomorphism (tq,R) pr /\ finite_algebra (O,R) (pr o hT) /\
        s subring_of R /\ (!c. c IN ring_carrier O ==> pr (hT c) IN s) /\
        FINITE t /\
        (!l v m f.
            prime l /\ ~(l IN t) /\ valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> pr (ring_matrix_trace tq (rho f)) IN s /\
                pr (ring_matrix_det tq (rho f)) IN s)
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> pr (ring_matrix_trace tq (rho g)) IN s /\
                    pr (ring_matrix_det tq (rho g)) IN s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `g:Q->Q` THEN DISCH_TAC THEN
  SUBGOAL_THEN `PID (O:B ring) /\ local_ring O /\ noetherian_ring O`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:B ring)` THEN
    SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (O:B ring,kf:K ring) pl /\
    ring_kernel (O,kf) pl SUBSET jacobson_radical O`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (O:B ring,kf:K ring) pl` THEN
    ASM_SIMP_TAC[residue_map; ring_epimorphism; JACOBSON_RADICAL_LOCAL_RING;
                 SUBSET_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `jo = ring_kernel (O:B ring,kf:K ring) pl` THEN
  SUBGOAL_THEN `ring_ideal (O:B ring) jo` ASSUME_TAC THENL
   [EXPAND_TAC "jo" THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w0. w0 IN ring_carrier (O:B ring) /\ ideal_generated O {w0} = jo`
  (X_CHOOSE_THEN `w0:B` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `PID (O:B ring)` THEN
    REWRITE_TAC[PID; principal_ideal] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w0:B) IN jo` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `{w0:B}`; `w0:B`] IDEAL_GENERATED_INC_GEN) THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN jo
        ==> ?y. y IN ring_carrier (O:B ring) /\ c = ring_mul O w0 y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `w0:B`] IDEAL_GENERATED_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hT:B->X) w0 IN ring_carrier tq` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `J1 = ideal_generated (tq:X ring) {(hT:B->X) w0}` THEN
  SUBGOAL_THEN `ring_ideal (tq:X ring) J1 /\ (hT:B->X) w0 IN J1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J1" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (tq:X ring) J1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`O:B ring`; `kf:K ring`; `pl:B->K`; `tq:X ring`; `hT:B->X`; `nb:num`;
      `w:num->X`; `J1:X->bool`] FREE_BASIS_QUOTIENT_RING_FINITE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(c:B) IN jo`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`O:B ring`; `tq:X ring`; `hT:B->X`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (k:Q ring) {},k) I,
      general_linear_group (tq:X ring)) (rho:(Q->Q)->X^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated (k:Q ring) {},k) I
        (tq:X ring) jT (rho:(Q->Q)->X^2^2)` THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group (tq:X ring),general_linear_group (R:Y ring))
     (\x:X^2^2. ring_matrix_map (pr:X->Y) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (tq:X ring):(X^2^2)group`; `tq:X ring`;
      `R:Y ring`; `pr:X->Y`; `\x:X^2^2. x`]
     GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (O:B ring)
     (ring_additive_group (R:Y ring),
      (\a y. ring_mul R (((pr:X->Y) o (hT:B->X)) a) y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `R:Y ring`; `(pr:X->Y) o (hT:B->X)`]
      MODULE_ALGEBRA_MODULE) THEN
    REWRITE_TAC[algebra_module] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `finite_algebra (O:B ring,R:Y ring) ((pr:X->Y) o (hT:B->X))` THEN
    SIMP_TAC[finite_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (R:Y ring)
        ==> (!n. x IN group_setmul (ring_additive_group R) s
                   (module_ideal_pow O
                     (ring_additive_group R,
                      (\a y. ring_mul R (((pr:X->Y) o (hT:B->X)) a) y))
                     jo n))
            ==> x IN s`
  (LABEL_TAC "krull") THENL
   [MP_TAC(ISPECL
     [`O:B ring`; `ring_additive_group (R:Y ring)`;
      `\(a:B) (y:Y). ring_mul R (((pr:X->Y) o (hT:B->X)) a) y`;
      `jo:B->bool`; `s:Y->bool`] KRULL_INTERSECTION_JACOBSON_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC
       `finite_algebra (O:B ring,R:Y ring) ((pr:X->Y) o (hT:B->X))` THEN
      REWRITE_TAC[finite_algebra; algebra_module] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
      UNDISCH_TAC `(s:Y->bool) subring_of R` THEN
      REWRITE_TAC[subring_of] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN X_GEN_TAC `x:Y` THEN DISCH_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhand(concl th)) &&
        (try fst(dest_const(rator(lhand(concl th)))) = "INTERS"
         with Failure _ -> false))) THEN
      REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?ct ad yt yd.
          ct IN s /\ ad IN s /\
          yt IN ring_carrier (R:Y ring) /\ yd IN ring_carrier R /\
          (pr:X->Y) (ring_matrix_trace tq ((rho:(Q->Q)->X^2^2) g)) =
          ring_add R ct
            (ring_mul R ((pr o (hT:B->X)) (ring_pow O w0 n)) yt) /\
          pr (ring_matrix_det tq (rho g)) =
          ring_add R ad (ring_mul R ((pr o hT) (ring_pow O w0 n)) yd)`
  (LABEL_TAC "approx") THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`tq:X ring`; `J1:X->bool`; `n:num`]
      FINITE_QUOTIENT_RING_IDEAL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`; `tq:X ring`;
      `jT:X->bool`; `rho:(Q->Q)->X^2^2`; `ideal_pow (tq:X ring) J1 n`]
     GALOIS_REP_ADIC_FINITE_LEVEL_QUOTIENT) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:Q ring`; `(\i. tq):num->X ring`;
      `(\i. ideal_pow tq J1 n):num->X->bool`;
      `(\i. rho):num->(Q->Q)->X^2^2`; `1`; `t:num->bool`; `g:Q->Q`]
     ML_IA_ST_FROBENIUS_POW_FAMILY) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `v:Q->bool`
     (X_CHOOSE_THEN `m:Q->bool` (X_CHOOSE_THEN `f:Q->Q`
     (X_CHOOSE_THEN `e:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o SPEC `0`)))))))))) THEN
    REWRITE_TAC[ARITH] THEN
    MP_TAC(ISPECL [`tq:X ring`; `(hT:B->X) w0`; `n:num`]
      IDEAL_POW_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `tq:X ring`; `hT:B->X`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    SUBGOAL_THEN `(hT:B->X) (ring_pow O w0 n) IN ring_carrier tq`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `O:B ring` THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o last o CONJUNCTS) (MP_TAC o last o CONJUNCTS)) THEN
    DISCH_THEN(X_CHOOSE_THEN `sd:X` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `st:X` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(f:Q->Q) IN
      group_carrier(galois_group(subfield_generated (k:Q ring) {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) l (f:Q->Q)` THEN
      REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `mf = group_pow (general_linear_group (tq:X ring))
                     ((rho:(Q->Q)->X^2^2) f) e` THEN
    SUBGOAL_THEN
     `(rho:(Q->Q)->X^2^2) f IN group_carrier(general_linear_group (tq:X ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ML_IA_ST_GROUP_HOM_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(mf:X^2^2) IN group_carrier(general_linear_group (tq:X ring))`
    ASSUME_TAC THENL
     [EXPAND_TAC "mf" THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix tq (mf:X^2^2) /\ ring_matrix tq ((rho:(Q->Q)->X^2^2) f)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(mf:X^2^2) IN group_carrier(general_linear_group (tq:X ring))` THEN
      UNDISCH_TAC
       `(rho:(Q->Q)->X^2^2) f IN
        group_carrier(general_linear_group (tq:X ring))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(pr:X->Y) (ring_matrix_trace tq (mf:X^2^2)) IN s /\
      pr (ring_matrix_det tq mf) IN s`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (tq:X ring):(X^2^2)group`;
        `general_linear_group (R:Y ring):(Y^2^2)group`;
        `\x:X^2^2. ring_matrix_map (pr:X->Y) x`] GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(rho:(Q->Q)->X^2^2) f`; `e:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`R:Y ring`; `s:Y->bool`;
        `ring_matrix_map (pr:X->Y) ((rho:(Q->Q)->X^2^2) f)`]
       ML_IA_ST_TRACE_DET_POW_IN_SUBRING) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[ISPECL [`tq:X ring`; `R:Y ring`] RING_MATRIX_TRACE_MAP;
                     ISPECL [`tq:X ring`; `R:Y ring`] RING_MATRIX_DET_MAP] THEN
        SUBGOAL_THEN
         `(pr:X->Y) (ring_matrix_trace tq ((rho:(Q->Q)->X^2^2) f)) IN s /\
          pr (ring_matrix_det tq (rho f)) IN s`
         (fun th -> REWRITE_TAC[th]) THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          MAP_EVERY EXISTS_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`] THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`general_linear_group (tq:X ring):(X^2^2)group`;
          `general_linear_group (R:Y ring):(Y^2^2)group`;
          `\x:X^2^2. ring_matrix_map (pr:X->Y) x`]
         ML_IA_ST_GROUP_HOM_CARRIER) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `(rho:(Q->Q)->X^2^2) f`) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPEC `e:num`) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          let isgp t = is_const t && fst(dest_const t) = "group_pow" in
          is_eq(concl th) && can (find_term isgp) (rand(concl th)) &&
          not (can (find_term isgp) (lhand(concl th))))) THEN
        ASM_SIMP_TAC[ISPECL [`tq:X ring`; `R:Y ring`] RING_MATRIX_TRACE_MAP;
                     ISPECL [`tq:X ring`; `R:Y ring`] RING_MATRIX_DET_MAP]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(pr:X->Y) (ring_matrix_trace tq (mf:X^2^2))`;
      `(pr:X->Y) (ring_matrix_det tq (mf:X^2^2))`;
      `(pr:X->Y) st`; `(pr:X->Y) sd`] THEN
    ASM_REWRITE_TAC[o_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tq:X ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tq:X ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`tq:X ring`; `ring_matrix_trace tq ((rho:(Q->Q)->X^2^2) g)`;
        `ring_matrix_trace tq (mf:X^2^2)`;
        `ring_mul tq ((hT:B->X) (ring_pow O w0 n)) st`]
       ML_IA_ST_SUB_EQ_ADD) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC ML_IA_ST_HOM_ADD_MUL THEN
      ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER];
      MP_TAC(ISPECL
       [`tq:X ring`; `ring_matrix_det tq ((rho:(Q->Q)->X^2^2) g)`;
        `ring_matrix_det tq (mf:X^2^2)`;
        `ring_mul tq ((hT:B->X) (ring_pow O w0 n)) sd`]
       ML_IA_ST_SUB_EQ_ADD) THEN
      ASM_SIMP_TAC[RING_MATRIX_DET; RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC ML_IA_ST_HOM_ADD_MUL THEN
      ASM_REWRITE_TAC[RING_MATRIX_DET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (y:Y). y IN ring_carrier R
          ==> ring_mul R (((pr:X->Y) o (hT:B->X)) (ring_pow O w0 n)) y IN
              module_ideal_pow O
               (ring_additive_group R,
                (\a y. ring_mul R ((pr o hT) a) y)) jo n`
  (LABEL_TAC "small") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`O:B ring`;
      `(ring_additive_group (R:Y ring),
        (\(a:B) (y:Y). ring_mul R (((pr:X->Y) o (hT:B->X)) a) y))`;
      `jo:B->bool`; `n:num`; `ring_pow O (w0:B) n`; `y:Y`]
     MODULE_IDEAL_POW_INC) THEN
    ASM_SIMP_TAC[FST; SND; RING_ADDITIVE_GROUP; RING_POW_IN_IDEAL_POW];
    ALL_TAC] THEN
  CONJ_TAC THEN
  USE_THEN "krull" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
     EXISTS_TAC `tq:X ring` THEN
     ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
     ALL_TAC]) THEN
  X_GEN_TAC `n:num` THEN USE_THEN "approx" (MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ct:Y`; `ad:Y`; `yt:Y`; `yd:Y`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM; RING_ADDITIVE_GROUP] THENL
   [MAP_EVERY EXISTS_TAC
     [`ct:Y`;
      `ring_mul R (((pr:X->Y) o (hT:B->X)) (ring_pow O w0 n)) (yt:Y)`];
    MAP_EVERY EXISTS_TAC
     [`ad:Y`;
      `ring_mul R (((pr:X->Y) o (hT:B->X)) (ring_pow O w0 n)) (yd:Y)`]] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "small" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 3. A ring T of operators (an epimorphic image of a ring A that    *)
(* acts on a module) and the annihilator of a second A-module on which the   *)
(* action factors through T: the ideal, its quotient, the points of the      *)
(* quotient in complete discrete valuation rings.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The image in T of the annihilator of the module is an ideal; an element   *)
(* of A maps into it exactly when it kills the module.                       *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_ANN_IDEAL = prove
 (`!(A:P ring) (tq:U ring) (ph:P->U) (G:B group) (e:P->B->B).
        module A (G,e) /\ ring_epimorphism (A,tq) ph /\
        (!a a' x. a IN ring_carrier A /\ a' IN ring_carrier A /\
                  ph a = ph a' /\ x IN group_carrier G
                  ==> e a x = e a' x)
        ==> ring_ideal tq (IMAGE ph (module_annihilator A (G,e))) /\
            (!a. a IN ring_carrier A
                 ==> (ph a IN IMAGE ph (module_annihilator A (G,e)) <=>
                      !x. x IN group_carrier G ==> e a x = group_id G)) /\
            (!u. u IN ring_carrier tq
                 ==> (ring_coset tq (IMAGE ph (module_annihilator A (G,e))) u =
                      ring_0 (quotient_ring tq
                               (IMAGE ph (module_annihilator A (G,e)))) <=>
                      u IN IMAGE ph (module_annihilator A (G,e))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "cong"))) THEN
  SUBGOAL_THEN
   `ring_ideal tq (IMAGE (ph:P->U) (module_annihilator A (G:B group,e)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN EXISTS_TAC `A:P ring` THEN
    ASM_SIMP_TAC[RING_IDEAL_MODULE_ANNIHILATOR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:P` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE; module_annihilator; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a':P` STRIP_ASSUME_TAC) THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "cong" (MP_TAC o SPECL [`a:P`; `a':P`; `x:B`]) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `a:P` THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of T by that ideal: not trivial when the module is not, and  *)
(* without torsion over a ring O when the module is.                         *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_ANN_QUOTIENT = prove
 (`!(O:C ring) (A:P ring) (tq:U ring) (ph:P->U) (hA:C->P) (G:B group)
    (e:P->B->B).
        module A (G,e) /\ ring_epimorphism (A,tq) ph /\
        (!a a' x. a IN ring_carrier A /\ a' IN ring_carrier A /\
                  ph a = ph a' /\ x IN group_carrier G
                  ==> e a x = e a' x) /\
        ring_homomorphism (O,A) hA /\
        (!c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
               x IN group_carrier G /\ e (hA c) x = group_id G
               ==> x = group_id G) /\
        ~trivial_group G
        ==> ~trivial_ring
              (quotient_ring tq (IMAGE ph (module_annihilator A (G,e)))) /\
            (!c y. c IN ring_carrier O /\
                   y IN ring_carrier
                     (quotient_ring tq
                       (IMAGE ph (module_annihilator A (G,e)))) /\
                   ring_mul
                    (quotient_ring tq (IMAGE ph (module_annihilator A (G,e))))
                    (ring_coset tq (IMAGE ph (module_annihilator A (G,e)))
                       (ph (hA c))) y =
                   ring_0
                    (quotient_ring tq (IMAGE ph (module_annihilator A (G,e))))
                   ==> c = ring_0 O \/
                       y = ring_0
                        (quotient_ring tq
                          (IMAGE ph (module_annihilator A (G,e)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cong") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tf") ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`A:P ring`; `tq:U ring`; `ph:P->U`; `G:B group`;
                 `e:P->B->B`] ML_IA_ST_ANN_IDEAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `aa = IMAGE (ph:P->U) (module_annihilator A (G:B group,e))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "z"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SIMP_TAC[QUOTIENT_RING_1] THEN
    USE_THEN "z" (MP_TAC o SPEC `ring_1 (tq:U ring)`) THEN
    REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    USE_THEN "mem" (MP_TAC o SPEC `ring_1 (A:P ring)`) THEN
    REWRITE_TAC[RING_1] THEN
    MP_TAC(ISPECL [`A:P ring`; `tq:U ring`; `ph:P->U`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~trivial_group (G:B group)` THEN
    REWRITE_TAC[trivial_group] THEN
    MATCH_MP_TAC(SET_RULE
     `(a:B) IN s /\ (!x. x IN s ==> x = a) ==> s = {a}`) THEN
    REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `y:U->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `c = ring_0 (O:C ring)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?a. a IN ring_carrier A /\ y = ring_coset tq aa ((ph:P->U) a)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:U->bool) IN ring_carrier (quotient_ring tq aa)` THEN
    MP_TAC(ISPECL [`tq:U ring`; `aa:U->bool`] RING_EPIMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[ring_epimorphism] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    UNDISCH_TAC `IMAGE (ph:P->U) (ring_carrier A) = ring_carrier tq` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(hA:C->P) c IN ring_carrier A` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `O:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:P->U) a IN ring_carrier tq /\ ph ((hA:C->P) c) IN ring_carrier tq /\
    ring_mul A (hA c) a IN ring_carrier A /\
    ph (ring_mul A (hA c) a) IN ring_carrier tq`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `A:P ring` THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mul (quotient_ring tq aa) (ring_coset tq aa ((ph:P->U) ((hA:C->P) c)))
      (ring_coset tq aa (ph (a:P))) = ring_0 (quotient_ring tq aa)` THEN
  MP_TAC(ISPECL [`tq:U ring`; `aa:U->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tq:U ring`; `quotient_ring tq (aa:U->bool)`;
                 `ring_coset (tq:U ring) aa`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`A:P ring`; `tq:U ring`; `ph:P->U`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  USE_THEN "z" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "mem" (fun th -> ASM_SIMP_TAC[th]) THEN
  DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "tf" MATCH_MP_TAC THEN EXISTS_TAC `c:C` THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]));;

(* ------------------------------------------------------------------------- *)
(* The points of the quotient: when O is a complete discrete valuation ring  *)
(* with finite residue field, T is finite over O and the module has no       *)
(* torsion over O, there are finitely many homomorphisms chi i of T into     *)
(* complete discrete valuation rings that kill the annihilator, and an       *)
(* element of A that all of them kill has a power that kills the module.     *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_ANN_POINTS = prove
 (`!(O:C ring) (k:K ring) (pl:C->K) (A:P ring) (tq:U ring) (ph:P->U)
    (hA:C->P) (G:B group) (e:P->B->B).
        residue_map (O,k) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        FINITE(ring_carrier k) /\ ring_char O = 0 /\
        module A (G,e) /\ ring_epimorphism (A,tq) ph /\
        (!a a' x. a IN ring_carrier A /\ a' IN ring_carrier A /\
                  ph a = ph a' /\ x IN group_carrier G
                  ==> e a x = e a' x) /\
        ring_homomorphism (O,A) hA /\ finite_algebra (O,tq) (ph o hA) /\
        (!c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
               x IN group_carrier G /\ e (hA c) x = group_id G
               ==> x = group_id G) /\
        ~trivial_group G
        ==> ?n (Ai:num->(((U->bool)->bool)#((U->bool)->bool)->bool) ring)
              hi chi.
              (!i. i < n
                   ==> DVR(Ai i) /\
                       (?M. maximal_ideal (Ai i) M /\
                            adically_complete (Ai i) M /\
                            FINITE(ring_carrier(quotient_ring (Ai i) M))) /\
                       ring_char(Ai i) = 0 /\
                       ring_homomorphism(O,Ai i) (hi i) /\
                       finite_algebra (O,Ai i) (hi i) /\
                       (!c. c IN ring_carrier O /\ ring_unit (Ai i) (hi i c)
                            ==> ring_unit O c) /\
                       ring_homomorphism(tq,Ai i) (chi i) /\
                       (!c. c IN ring_carrier O
                            ==> chi i (ph (hA c)) = hi i c) /\
                       (!a. a IN ring_carrier A /\
                            (!x. x IN group_carrier G
                                 ==> e a x = group_id G)
                            ==> chi i (ph a) = ring_0 (Ai i))) /\
              (!a. a IN ring_carrier A /\
                   (!i. i < n ==> chi i (ph a) = ring_0 (Ai i))
                   ==> ?m. ~(m = 0) /\
                           !x. x IN group_carrier G
                               ==> e (ring_pow A a m) x = group_id G)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"cong";"";"";"tf";""] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`O:C ring`; `A:P ring`; `tq:U ring`; `ph:P->U`; `hA:C->P`;
                 `G:B group`; `e:P->B->B`] ML_IA_ST_ANN_QUOTIENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`A:P ring`; `tq:U ring`; `ph:P->U`; `G:B group`;
                 `e:P->B->B`] ML_IA_ST_ANN_IDEAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `aa = IMAGE (ph:P->U) (module_annihilator A (G:B group,e))` THEN
  ABBREV_TAC `R = quotient_ring (tq:U ring) aa` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "z"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tfR")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  MP_TAC(ISPECL [`tq:U ring`; `aa:U->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_algebra (O:C ring,R:(U->bool)ring)
      (ring_coset tq aa o ((ph:P->U) o (hA:C->P)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC FINITE_ALGEBRA_QUOTIENT_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:C ring`; `R:(U->bool)ring`;
                 `ring_coset tq aa o ((ph:P->U) o (hA:C->P))`]
    MLREP_FREE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN USE_THEN "tfR" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nb:num` (X_CHOOSE_TAC `w:num->U->bool`)) THEN
  MP_TAC(ISPECL [`O:C ring`; `k:K ring`; `pl:C->K`; `R:(U->bool)ring`;
                 `ring_coset tq aa o ((ph:P->U) o (hA:C->P))`; `nb:num`;
                 `w:num->U->bool`] MLREP_COMPLETE_DVR_POINTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]);
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `Ai:num->(((U->bool)->bool)#((U->bool)->bool)->bool) ring`;
    `hi:num->C->((U->bool)->bool)#((U->bool)->bool)->bool`;
    `chi0:num->(U->bool)->((U->bool)->bool)#((U->bool)->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pt") (LABEL_TAC "rad")) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `Ai:num->(((U->bool)->bool)#((U->bool)->bool)->bool) ring`;
    `hi:num->C->((U->bool)->bool)#((U->bool)->bool)->bool`;
    `\i. (chi0:num->(U->bool)->((U->bool)->bool)#((U->bool)->bool)->bool) i o
         ring_coset (tq:U ring) aa`] THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ML_IA_ST_INST_TAC "pt" [`i:num`] [] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `R:(U->bool)ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:P` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_coset tq aa ((ph:P->U) a) = ring_0 (R:(U->bool)ring)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(ph:P->U) a IN ring_carrier tq` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `A:P ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "z" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "mem" (fun th -> ASM_SIMP_TAC[th]);
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `a:P` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ph:P->U) a IN ring_carrier tq` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `A:P ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rad" (MP_TAC o SPEC `ring_coset tq aa ((ph:P->U) a)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `tq:U ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[radical; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow A (a:P) m IN ring_carrier A /\
    ring_pow tq ((ph:P->U) a) m IN ring_carrier tq`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  REMOVE_THEN "mem" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`A:P ring`; `tq:U ring`; `ph:P->U`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REMOVE_THEN "z" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`tq:U ring`; `R:(U->bool)ring`; `ring_coset (tq:U ring) aa`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The last step in a module G over A on which the action factors through    *)
(* T: when PE maps to q t^2 - (1 + q)^2 d and kills G, and al divides q - 1, *)
(* an element P that maps to the discriminant t^2 - 4 d acts on G through    *)
(* multiples of al.                                                          *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_FINAL_IDENTITY = RING_RULE
 `!r (t:A) d a b m.
      t IN ring_carrier r /\ d IN ring_carrier r /\ a IN ring_carrier r /\
      b IN ring_carrier r /\ m IN ring_carrier r /\ ring_mul r a b = m
      ==> ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) d) =
          ring_add r
           (ring_sub r
             (ring_mul r (ring_add r m (ring_1 r)) (ring_pow r t 2))
             (ring_mul r
               (ring_pow r (ring_add r (ring_1 r) (ring_add r m (ring_1 r)))
                           2)
               d))
           (ring_mul r a
             (ring_neg r
               (ring_mul r b
                 (ring_sub r (ring_pow r t 2)
                   (ring_mul r
                     (ring_add r (ring_add r m (ring_1 r)) (ring_of_num r 3))
                     d)))))`;;

let ML_IA_ST_FINAL_ALG = prove
 (`!(A:P ring) (tq:U ring) (ph:P->U) (G:B group) (e:P->B->B) t d q PE P al x.
        module A (G,e) /\ ring_epimorphism (A,tq) ph /\
        (!a a' x. a IN ring_carrier A /\ a' IN ring_carrier A /\
                  ph a = ph a' /\ x IN group_carrier G
                  ==> e a x = e a' x) /\
        t IN ring_carrier tq /\ d IN ring_carrier tq /\ ~(q = 0) /\
        PE IN ring_carrier A /\
        (!x. x IN group_carrier G ==> e PE x = group_id G) /\
        ph PE =
        ring_sub tq (ring_mul tq (ring_of_num tq q) (ring_pow tq t 2))
                   (ring_mul tq
                     (ring_pow tq (ring_add tq (ring_1 tq)
                        (ring_of_num tq q)) 2)
                     d) /\
        al IN ring_carrier A /\
        ring_divides A al (ring_of_num A (q - 1)) /\
        P IN ring_carrier A /\
        ph P = ring_sub tq (ring_pow tq t 2)
                           (ring_mul tq (ring_of_num tq 4) d) /\
        x IN group_carrier G
        ==> ?y. y IN group_carrier G /\ e P x = e al y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"cong";"";"";"";"";"ann";"pe";"";"dv";"";"pp";""]
          (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  USE_THEN "dv" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
                 GEN_REWRITE_RULE I [ring_divides]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:P` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?u. u IN ring_carrier A /\
        (ph:P->U) u =
        ring_sub tq (ring_pow tq t 2)
         (ring_mul tq
           (ring_add tq (ring_add tq (ring_of_num tq (q - 1)) (ring_1 tq))
                       (ring_of_num tq 3)) d)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub tq (ring_pow tq t 2)
       (ring_mul tq
         (ring_add tq (ring_add tq (ring_of_num tq (q - 1)) (ring_1 tq))
                     (ring_of_num tq 3)) (d:U)) IN ring_carrier tq`
    MP_TAC THENL
     [ML_IA_ST_CARRIER_TAC;
      UNDISCH_TAC `IMAGE (ph:P->U) (ring_carrier A) = ring_carrier tq` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:P->U) al IN ring_carrier tq /\ ph (b:P) IN ring_carrier tq /\
    ring_neg A (ring_mul A b u) IN ring_carrier A`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `A:P ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul tq ((ph:P->U) al) (ph (b:P)) = ring_of_num tq (q - 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`A:P ring`; `tq:U ring`; `ph:P->U`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q - 1`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (tq:U ring) q =
    ring_add tq (ring_of_num tq (q - 1)) (ring_1 tq)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `q = SUC(q - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [UNDISCH_TAC `~(q = 0)` THEN ARITH_TAC; REWRITE_TAC[ring_of_num]];
    ALL_TAC] THEN
  EXISTS_TAC `(e:P->B->B) (ring_neg A (ring_mul A b u)) x` THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) THEN
  SUBGOAL_THEN
   `(e:P->B->B) P x =
    e (ring_add A PE (ring_mul A al (ring_neg A (ring_mul A b u)))) x`
  SUBST1_TAC THENL
   [USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    USE_THEN "pp" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`tq:U ring`; `t:U`; `d:U`; `(ph:P->U) al`; `(ph:P->U) b`;
      `ring_of_num (tq:U ring) (q - 1)`] ML_IA_ST_FINAL_IDENTITY) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th; RING_MUL; RING_NEG]);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
                 MATCH_MP MODULE_SMUL th; RING_MUL; GROUP_MUL_LID]));;

(* ========================================================================= *)
(* Section 4. The relation q tr^2 = (1 + q)^2 det at a point.                *)
(* ========================================================================= *)

let ML_IA_ST_POINT_ALG = RING_RULE
 `!r (xt:A) xd ep q.
      xt IN ring_carrier r /\ xd IN ring_carrier r /\ ep IN ring_carrier r /\
      q IN ring_carrier r /\ ring_mul r ep ep = ring_1 r /\
      ring_mul r (ring_pow r xt 2) (ring_mul r (ring_mul r ep q) ep) =
      ring_mul r (ring_pow r (ring_add r (ring_mul r ep q) ep) 2) xd
      ==> ring_sub r (ring_mul r q (ring_pow r xt 2))
                     (ring_mul r (ring_pow r (ring_add r (ring_1 r) q) 2) xd) =
          ring_0 r`;;

let ML_IA_ST_HOM_STEINBERG_FORM = prove
 (`!(r:A ring) (r':B ring) f t d q.
      ring_homomorphism (r,r') f /\
      t IN ring_carrier r /\ d IN ring_carrier r
      ==> f (ring_sub r (ring_mul r (ring_of_num r q) (ring_pow r t 2))
               (ring_mul r
                 (ring_pow r (ring_add r (ring_1 r) (ring_of_num r q)) 2) d)) =
          ring_sub r' (ring_mul r' (ring_of_num r' q) (ring_pow r' (f t) 2))
               (ring_mul r'
                 (ring_pow r' (ring_add r' (ring_1 r') (ring_of_num r' q)) 2)
                 (f d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add r (ring_1 r) (ring_of_num r q) IN ring_carrier (r:A ring) /\
    ring_pow r (ring_add r (ring_1 r) (ring_of_num r q)) 2 IN
    ring_carrier r /\
    ring_pow r (t:A) 2 IN ring_carrier r /\
    ring_mul r (ring_of_num r q) (ring_pow r t 2) IN ring_carrier r /\
    ring_mul r (ring_pow r (ring_add r (ring_1 r) (ring_of_num r q)) 2) d IN
    ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ML_IA_ST_CARRIER_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                 MATCH_MP RING_HOMOMORPHISM_1 th;
                 RING_OF_NUM; RING_1]));;

(* ------------------------------------------------------------------------- *)
(* An adic representation rho over a local ring T, integral over a local     *)
(* ring O, and a homomorphism xb of T into a discrete valuation ring b that  *)
(* carries a second adic representation rho0 with the same ratio trace^2 /   *)
(* determinant at the Frobenius elements outside a finite set. If at one     *)
(* element f the matrix rho0 f has a line on which it acts by ep q with the  *)
(* quotient ep, ep^2 = 1, then q tr(rho f)^2 = (1 + q)^2 det(rho f) at the   *)
(* point xb.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_POINT_STEINBERG = prove
 (`!(k:Q ring) (O:B ring) (tq:X ring) (hT:B->X) jT (rho:(Q->Q)->X^2^2)
    (b:C ring) jb (rho0:(Q->Q)->C^2^2) (xb:X->C) (hb:B->C) t (P:C^2^2)
    ep q f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        local_ring O /\ local_ring tq /\ maximal_ideal tq jT /\
        integral_extension (O,tq) hT /\
        galois_rep_adic (subfield_generated k {},k) I tq jT rho /\
        DVR b /\ maximal_ideal b jb /\
        galois_rep_adic (subfield_generated k {},k) I b jb rho0 /\
        ring_homomorphism (tq,b) xb /\ ring_homomorphism (O,b) hb /\
        (!c. c IN ring_carrier O ==> xb (hT c) = hb c) /\
        (!c. c IN ring_carrier O /\ ring_unit b (hb c) ==> ring_unit O c) /\
        FINITE t /\
        (!l v m g.
            prime l /\ ~(l IN t) /\ valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l g
            ==> ring_mul b (ring_pow b (xb (ring_matrix_trace tq (rho g))) 2)
                           (ring_matrix_det b (rho0 g)) =
                ring_mul b (ring_pow b (ring_matrix_trace b (rho0 g)) 2)
                           (xb (ring_matrix_det tq (rho g)))) /\
        f IN group_carrier (galois_group(subfield_generated k {},k) I) /\
        ep IN ring_carrier b /\ ring_mul b ep ep = ring_1 b /\
        ring_matrix b P /\ ring_unit b (ring_matrix_det b P) /\
        ring_matrix_vector_mul b (rho0 f) (lambda i. P$i$1) =
        (lambda i. ring_mul b (ring_mul b ep (ring_of_num b q)) (P$i$1)) /\
        (!x. ring_vector b x
             ==> ((lambda i. ring_sub b
                     (ring_matrix_vector_mul b (rho0 f) x$i)
                     (ring_mul b ep (x$i))):C^2) IN
                 ring_vector_line b (lambda i. P$i$1))
        ==> xb (ring_sub tq
                 (ring_mul tq (ring_of_num tq q)
                    (ring_pow tq (ring_matrix_trace tq (rho f)) 2))
                 (ring_mul tq
                    (ring_pow tq (ring_add tq (ring_1 tq)
                       (ring_of_num tq q)) 2)
                    (ring_matrix_det tq (rho f)))) = ring_0 b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"";"";"";"";"";"xh";"ur";"";"fr";"";"";"";"";
           "";"ln1";"ln2"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `local_ring (b:C ring) /\ noetherian_ring b`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (b:C ring)` THEN
    SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:X. y IN jT <=> y IN ring_carrier tq /\ ~ring_unit tq y`
  (LABEL_TAC "jT") THENL
   [MP_TAC(ISPECL [`tq:X ring`; `jT:X->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN jb <=> y IN ring_carrier b /\ ~ring_unit b y`
  (LABEL_TAC "jb") THENL
   [MP_TAC(ISPECL [`b:C ring`; `jb:C->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (xb:X->C) jT SUBSET jb` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:X` THEN
    USE_THEN "jT" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jb" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tq:X ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~ring_unit tq (y:X)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL
       [`O:B ring`; `tq:X ring`; `b:C ring`; `hT:B->X`; `hb:B->C`;
        `xb:X->C`; `y:X`] INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal tq (jT:X->bool) /\ ring_ideal b (jb:C->bool) /\
    proper_ideal b jb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_adic (subfield_generated (k:Q ring) {},k) I (b:C ring) jb
      (\g:Q->Q. ring_matrix_map (xb:X->C) ((rho:(Q->Q)->X^2^2) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`tq:X ring`; `jT:X->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (galois_group(subfield_generated (k:Q ring) {},k) I)
        ==> ring_matrix tq ((rho:(Q->Q)->X^2^2) g) /\
            ring_matrix b ((rho0:(Q->Q)->C^2^2) g)`
  (LABEL_TAC "mat") THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated (k:Q ring) {},k) I (tq:X ring) jT
        (rho:(Q->Q)->X^2^2)` THEN
    UNDISCH_TAC
     `galois_rep_adic (subfield_generated (k:Q ring) {},k) I (b:C ring) jb
        (rho0:(Q->Q)->C^2^2)` THEN
    REWRITE_TAC[galois_rep_adic; group_homomorphism; GENERAL_LINEAR_GROUP;
                SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `b:C ring`; `jb:C->bool`;
    `\g:Q->Q. ring_matrix_map (xb:X->C) ((rho:(Q->Q)->X^2^2) g)`;
    `rho0:(Q->Q)->C^2^2`; `t:num->bool`]
   ML_IA_ST_TRACE_RATIO_OF_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `g:Q->Q`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(g:Q->Q) IN
      group_carrier (galois_group(subfield_generated (k:Q ring) {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) l (g:Q->Q)` THEN
      REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ML_IA_ST_INST_TAC "mat" [`g:Q->Q`] [] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[ISPECL [`tq:X ring`; `b:C ring`] RING_MATRIX_TRACE_MAP;
                 ISPECL [`tq:X ring`; `b:C ring`] RING_MATRIX_DET_MAP] THEN
    USE_THEN "fr" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:Q->Q`) THEN ASM_REWRITE_TAC[] THEN
  ML_IA_ST_INST_TAC "mat" [`f:Q->Q`] [] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[ISPECL [`tq:X ring`; `b:C ring`] RING_MATRIX_TRACE_MAP;
               ISPECL [`tq:X ring`; `b:C ring`] RING_MATRIX_DET_MAP] THEN
  MP_TAC(ISPECL
   [`b:C ring`; `(rho0:(Q->Q)->C^2^2) f`; `P:C^2^2`;
    `ring_mul b ep (ring_of_num (b:C ring) q)`; `ep:C`]
   ML_IA_ST_LINE_TRACE_DET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`tq:X ring`; `b:C ring`; `xb:X->C`;
    `ring_matrix_trace tq ((rho:(Q->Q)->X^2^2) f)`;
    `ring_matrix_det tq ((rho:(Q->Q)->X^2^2) f)`; `q:num`]
   ML_IA_ST_HOM_STEINBERG_FORM) THEN
  ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ML_IA_ST_POINT_ALG THEN EXISTS_TAC `ep:C` THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `tq:X ring` THEN
  ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* The class of a prime that does not divide L is a unit modulo L.           *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_REDUCED_INDEX_UNIT = prove
 (`!L l. prime l /\ ~(l divides L)
         ==> (&l:int) rem &L IN
             group_carrier(unit_group(integer_mod_ring L))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM; INT_COPRIME_LREM;
              GSYM num_coprime] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ]);;

let ML_IA_ST_NEG1_SQ = RING_RULE
 `!r:A ring. ring_mul r (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)) =
             ring_1 r`;;

let ML_IA_ST_TWIST_ALG = RING_RULE
 `!r (dd:A) tt ee ll.
      dd IN ring_carrier r /\ tt IN ring_carrier r /\ ee IN ring_carrier r /\
      ll IN ring_carrier r /\ ring_mul r (ring_mul r dd dd) ee = ring_1 r
      ==> ring_mul r (ring_pow r tt 2) ll =
          ring_mul r (ring_pow r (ring_mul r dd tt) 2) (ring_mul r ll ee)`;;

(* ------------------------------------------------------------------------- *)
(* A point x of T that carries a newform f0, new at v0, whose coefficients   *)
(* are the twisted traces x(dm d) x(tl l), d d l in H: by the theorem        *)
(* MG_G5_ORDQ_SELF (the representation of f0 has a line with Frobenius ep v0 *)
(* and quotient ep at v0) the relation v0 tr^2 = (1 + v0)^2 det of rho at a  *)
(* Frobenius element at v0 holds at x. Here tl l and dm d stand for the      *)
(* operators T_l and the diamonds; H is a group of classes on which the      *)
(* diamonds are 1.                                                           *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_POINT_NEWFORM = prove
 (`!(k:Q ring) (O:D ring) (tq:X ring) (hT:D->X) jT (rho:(Q->Q)->X^2^2)
    (a:B ring) ja (x:X->B) (hi:D->B) p L (H:int->bool) (sp:num->bool)
    (tl:num->X) (dm:int->X) v0 v m f M (f0:complex->complex) io.
    qbar_setting k /\ prime p /\ FINITE sp /\ ~(L = 0) /\
    local_ring O /\ local_ring tq /\ maximal_ideal tq jT /\
    integral_extension (O,tq) hT /\
    galois_rep_adic (subfield_generated k {},k) I tq jT rho /\
    (!l v m g.
        prime l /\ ~(l IN sp) /\ ~(l divides L * p) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l g
        ==> ring_matrix_trace tq (rho g) = tl l /\
            ring_matrix_det tq (rho g) =
            ring_mul tq (ring_of_num tq l) (dm (&l rem &L))) /\
    (!d. d IN group_carrier(unit_group(integer_mod_ring L))
         ==> dm d IN ring_carrier tq) /\
    (!d d'. d IN group_carrier(unit_group(integer_mod_ring L)) /\
            d' IN group_carrier(unit_group(integer_mod_ring L))
            ==> dm (ring_mul (integer_mod_ring L) d d') =
                ring_mul tq (dm d) (dm d')) /\
    (!d. d IN H ==> dm d = ring_1 tq) /\
    (!l. prime l /\ ~(l divides L)
         ==> ?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                 ring_mul (integer_mod_ring L)
                   (ring_mul (integer_mod_ring L) d d) (&l rem &L) IN H) /\
    DVR a /\ maximal_ideal a ja /\ adically_complete a ja /\
    FINITE(ring_carrier(quotient_ring a ja)) /\ ring_char a = 0 /\
    ring_of_num a p IN ja /\
    ring_homomorphism (tq,a) x /\ ring_homomorphism (O,a) hi /\
    (!c. c IN ring_carrier O ==> x (hT c) = hi c) /\
    (!c. c IN ring_carrier O /\ ring_unit a (hi c) ==> ring_unit O c) /\
    ~(M = 0) /\ newform M 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
    v0 divides M /\ ~(v0 EXP 2 divides M) /\
    (!q. prime q /\ q divides M ==> q divides L) /\
    ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) f0 qg | qg |
        prime qg /\ ~(qg divides M) /\
        ~(qg IN sp UNION {qd | prime qd /\ qd divides L})},a) io /\
    (!l d. prime l /\ ~(l IN sp) /\ ~(l divides L) /\
           d IN group_carrier(unit_group(integer_mod_ring L)) /\
           ring_mul (integer_mod_ring L)
             (ring_mul (integer_mod_ring L) d d) (&l rem &L) IN H
           ==> io (qcoefficient (&1) f0 l) =
               ring_mul a (x (dm d)) (x (tl l))) /\
    prime v0 /\ ~(v0 = p) /\ valuation_lies_over k (v,m) v0 /\
    is_frobenius_at (subfield_generated k {},k) I (v,m) v0 f
    ==> x (ring_sub tq
            (ring_mul tq (ring_of_num tq v0)
               (ring_pow tq (ring_matrix_trace tq (rho f)) 2))
            (ring_mul tq
               (ring_pow tq (ring_add tq (ring_1 tq)
                  (ring_of_num tq v0)) 2)
               (ring_matrix_det tq (rho f)))) = ring_0 a`,
  LABEL_TAC "g5" MG_G5_ORDQ_SELF THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"";"";"tr";"dmc";"dmm";"dmh";"tw";"";"";"";
           "";"";"";"";"";"xh";"ua";"";"";"";"";"";"ml";"";"io";"";"";"";""]
          (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "g5" (MP_TAC o SPECL [`k:Q ring`; `a:B ring`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`M:num`; `f0:complex->complex`; `p:num`;
    `sp UNION {qd:num | prime qd /\ qd divides L}`; `ja:B->bool`;
    `io:complex->B`; `v0:num`; `v:Q->bool`; `m:Q->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides L}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `hh:B->B`; `jb:B->bool`; `rho0:(Q->Q)->B^2^2`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"inj";"ub";"";"";"";"";"";"";"";"ft";"";"line"]
          (CONJUNCTS th))) THEN
  REMOVE_THEN "line"
   (X_CHOOSE_THEN `P:B^2^2` (X_CHOOSE_THEN `ep:B` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["epc";"";"";"";"";"";"lf1";"lf2"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(ep:B) IN ring_carrier b /\ ring_mul b ep ep = ring_1 b`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "epc" (DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2)) THEN
    SIMP_TAC[RING_1; RING_NEG; RING_MUL_LID; ML_IA_ST_NEG1_SQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:Q->Q) l (v':Q->bool) (m':Q->bool).
        is_frobenius_at (subfield_generated (k:Q ring) {},k) I (v',m') l g
        ==> g IN group_carrier (galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "fg") THENL
   [REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul b ((rho0:(Q->Q)->B^2^2) f)
      (lambda i. (P:B^2^2)$i$1) =
    (lambda i. ring_mul b (ring_mul b ep (ring_of_num b v0)) (P$i$1)) /\
    (!y. ring_vector b y
         ==> ((lambda i. ring_sub b (ring_matrix_vector_mul b (rho0 f) y$i)
                                    (ring_mul b ep (y$i))):B^2) IN
             ring_vector_line b (lambda i. P$i$1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "lf1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:B^2` THEN DISCH_TAC THEN USE_THEN "lf2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (tq,b) ((hh:B->B) o (x:X->B)) /\
    ring_homomorphism (O,b) ((hh:B->B) o (hi:D->B))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier O
         ==> (hh:B->B) ((x:X->B) ((hT:D->X) c)) = hh ((hi:D->B) c)) /\
    (!c. c IN ring_carrier O /\ ring_unit b ((hh:B->B) ((hi:D->B) c))
         ==> ring_unit O c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `c:D` THEN STRIP_TAC THENL
     [USE_THEN "xh" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "ua" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `O:D ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (sp UNION {lq:num | lq divides L * p})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN MATCH_MP_TAC FINITE_DIVISORS THEN
    ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l (v':Q->bool) (m':Q->bool) (g:Q->Q).
        prime l /\ ~(l IN sp UNION {lq:num | lq divides L * p}) /\
        valuation_lies_over k (v',m') l /\
        is_frobenius_at (subfield_generated (k:Q ring) {},k) I (v',m') l g
        ==> ring_mul b
             (ring_pow b
               ((hh:B->B)
                 ((x:X->B) (ring_matrix_trace tq ((rho:(Q->Q)->X^2^2) g))))
               2)
             (ring_matrix_det b ((rho0:(Q->Q)->B^2^2) g)) =
            ring_mul b (ring_pow b (ring_matrix_trace b (rho0 g)) 2)
             (hh (x (ring_matrix_det tq (rho g))))`
  (LABEL_TAC "cr") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v':Q->bool`; `m':Q->bool`; `g:Q->Q`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides L) /\ ~(l = p)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~(l divides L * p)` THEN REWRITE_TAC[] THENL
       [MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l divides M)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l divides L)` THEN REWRITE_TAC[] THEN
      USE_THEN "ml" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ft" (MP_TAC o SPECL
     [`l:num`; `v':Q->bool`; `m':Q->bool`; `g:Q->Q`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN
     `ring_matrix_trace tq ((rho:(Q->Q)->X^2^2) g) = tl l /\
      ring_matrix_det tq (rho g) =
      ring_mul tq (ring_of_num tq l) (dm (&l rem &L))`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "tr" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v':Q->bool`; `m':Q->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(tl:num->X) l IN ring_carrier tq` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER];
      ALL_TAC] THEN
    ML_IA_ST_INST_TAC "tw" [`l:num`] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
    ML_IA_ST_INST_TAC "io"
     [`l:num`; `d:int`]
     [] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(&l:int) rem &L IN group_carrier(unit_group(integer_mod_ring L)) /\
      ring_mul (integer_mod_ring L) d d IN
      group_carrier(unit_group(integer_mod_ring L))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ML_IA_ST_REDUCED_INDEX_UNIT THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `(d:int) IN group_carrier(unit_group(integer_mod_ring L))` THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[RING_UNIT_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(dm:int->X) d IN ring_carrier tq /\ dm (&l rem &L) IN ring_carrier tq`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "dmc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul tq (ring_mul tq ((dm:int->X) d) (dm d)) (dm (&l rem &L)) =
      ring_1 tq`
    MP_TAC THENL
     [REMOVE_THEN "dmm" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      USE_THEN "dmh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tq:X ring`; `a:B ring`; `x:X->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`a:B ring`; `b:B ring`; `hh:B->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`tq:X ring`; `a:B ring`; `x:X->B`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`a:B ring`; `b:B ring`; `hh:B->B`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`tq:X ring`; `a:B ring`; `x:X->B`]
      RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`a:B ring`; `b:B ring`; `hh:B->B`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:X->B) ((dm:int->X) d) IN ring_carrier a /\
      x (dm (&l rem &L)) IN ring_carrier a /\
      x ((tl:num->X) l) IN ring_carrier a`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tq:X ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(hh:B->B) ((x:X->B) ((dm:int->X) d)) IN ring_carrier b /\
      hh (x (dm (&l rem &L))) IN ring_carrier b /\
      hh (x ((tl:num->X) l)) IN ring_carrier b`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul tq (ring_mul tq ((dm:int->X) d) (dm d)) (dm (&l rem &L)) =
      ring_1 tq` THEN
    DISCH_THEN(MP_TAC o AP_TERM `x:X->B`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `hh:B->B`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN DISCH_TAC THEN
    MATCH_MP_TAC ML_IA_ST_TWIST_ALG THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:Q->Q) IN
    group_carrier (galois_group(subfield_generated (k:Q ring) {},k) I)`
  ASSUME_TAC THENL
   [USE_THEN "fg" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v0:num`; `v:Q->bool`; `m:Q->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:D ring`; `tq:X ring`; `hT:D->X`; `jT:X->bool`;
    `rho:(Q->Q)->X^2^2`; `b:B ring`; `jb:B->bool`; `rho0:(Q->Q)->B^2^2`;
    `(hh:B->B) o (x:X->B)`; `(hh:B->B) o (hi:D->B)`;
    `sp UNION {lq:num | lq divides L * p}`; `P:B^2^2`; `ep:B`; `v0:num`;
    `f:Q->Q`] ML_IA_ST_POINT_STEINBERG) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `tq:X ring` THEN
  ASM_REWRITE_TAC[] THEN ML_IA_ST_CARRIER_TAC);;

(* ========================================================================= *)
(* Section 5. The core of the argument in terms of an abstract datum: a      *)
(* ring A acting on a module G (the character quotient), its image tq (the   *)
(* Hecke ring) with an adic representation rho whose Frobenius traces and    *)
(* determinants are the operators tl l and l dm(l), a subring s of tq that   *)
(* contains them and acts on G without nilpotents, and at every point of tq  *)
(* that is trivial on the diamonds of DT a newform new at v0.                *)
(* ========================================================================= *)

let ML_IA_ST_CORE = prove
 (`!(k:Q ring) (O:D ring) (kf:K ring) (pl:D->K) (A:P ring) (tq:U ring)
        (ph:P->U) (hA:D->P) (G:B group) (e:P->B->B) jT
        (rho:(Q->Q)->U^2^2) p L (H:int->bool) (DT:int->bool)
        (sp:num->bool) (tl:num->U) (dm:int->U) (s:U->bool) v0 v m f lam.
        qbar_setting k /\ prime p /\ FINITE sp /\ ~(L = 0) /\
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ~ring_unit O (ring_of_num O p) /\
        module A (G,e) /\ ring_epimorphism (A,tq) ph /\
        (!a a' x. a IN ring_carrier A /\ a' IN ring_carrier A /\
                  ph a = ph a' /\ x IN group_carrier G
                  ==> e a x = e a' x) /\
        ring_homomorphism (O,A) hA /\ finite_algebra (O,tq) (ph o hA) /\
        (!c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
               x IN group_carrier G /\ e (hA c) x = group_id G
               ==> x = group_id G) /\
        ~trivial_group G /\
        (!c u. c IN ring_carrier O /\ u IN ring_carrier tq /\
               ring_mul tq (ph (hA c)) u = ring_0 tq
               ==> c = ring_0 O \/ u = ring_0 tq) /\
        local_ring tq /\ noetherian_ring tq /\ maximal_ideal tq jT /\
        galois_rep_adic (subfield_generated k {},k) I tq jT rho /\
        (!l v m g.
            prime l /\ ~(l IN sp) /\ ~(l divides L * p) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l g
            ==> ring_matrix_trace tq (rho g) = tl l /\
                ring_matrix_det tq (rho g) =
                ring_mul tq (ring_of_num tq l) (dm (&l rem &L))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> dm d IN ring_carrier tq) /\
        (!d d'. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                d' IN group_carrier(unit_group(integer_mod_ring L))
                ==> dm (ring_mul (integer_mod_ring L) d d') =
                    ring_mul tq (dm d) (dm d')) /\
        (!d. d IN H ==> dm d = ring_1 tq) /\
        (!l. prime l /\ ~(l divides L)
             ==> ?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                     ring_mul (integer_mod_ring L)
                       (ring_mul (integer_mod_ring L) d d) (&l rem &L) IN H) /\
        (!d. d IN DT
             ==> dm d IN ring_carrier tq /\
                 ?a. a IN ring_carrier A /\
                     ph a = ring_sub tq (dm d) (ring_1 tq) /\
                     !x. x IN group_carrier G ==> e a x = group_id G) /\
        s subring_of tq /\
        (!c. c IN ring_carrier O ==> ph (hA c) IN s) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides L * p) ==> tl l IN s) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> dm d IN s) /\
        (!a. a IN ring_carrier A /\ ph a IN s /\
             (?n. ~(n = 0) /\
                  !x. x IN group_carrier G
                      ==> e (ring_pow A a n) x = group_id G)
             ==> !x. x IN group_carrier G ==> e a x = group_id G) /\
        (!(a:(((U->bool)->bool)#((U->bool)->bool)->bool) ring) ja x.
            DVR a /\ maximal_ideal a ja /\ adically_complete a ja /\
            FINITE(ring_carrier(quotient_ring a ja)) /\ ring_char a = 0 /\
            ring_of_num a p IN ja /\ ring_homomorphism (tq,a) x /\
            (!d. d IN DT ==> x (dm d) = ring_1 a)
            ==> ?M (f0:complex->complex) io.
                  ~(M = 0) /\ newform M 2 f0 /\
                      qcoefficient (&1) f0 1 = Cx(&1) /\
                  v0 divides M /\ ~(v0 EXP 2 divides M) /\
                  (!q. prime q /\ q divides M ==> q divides L) /\
                  ring_homomorphism
                   (subring_generated complex_ring
                     {qcoefficient (&1) f0 qg | qg |
                      prime qg /\ ~(qg divides M) /\
                      ~(qg IN sp UNION {qd | prime qd /\ qd divides L})},a)
                   io /\
                  (!l d. prime l /\ ~(l IN sp) /\ ~(l divides L) /\
                         d IN group_carrier(unit_group(integer_mod_ring L)) /\
                         ring_mul (integer_mod_ring L)
                           (ring_mul (integer_mod_ring L) d d) (&l rem &L)
                         IN H
                         ==> io (qcoefficient (&1) f0 l) =
                             ring_mul a (x (dm d)) (x (tl l)))) /\
        prime v0 /\ ~(v0 = p) /\ valuation_lies_over k (v,m) v0 /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) v0 f /\
        lam IN ring_carrier O /\ ring_divides O lam (ring_of_num O (v0 - 1))
        ==> !P x. P IN ring_carrier A /\
                  ph P =
                  ring_sub tq (ring_pow tq (ring_matrix_trace tq (rho f)) 2)
                    (ring_mul tq (ring_of_num tq 4)
                       (ring_matrix_det tq (rho f))) /\
                  x IN group_carrier G
                  ==> ?y. y IN group_carrier G /\ e P x = e (hA lam) y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"";"";"";"";"";"cong";"";"";"tf";"";"tft";
           "";"";"";"";"tr";"dmc";"dmm";"dmh";"tw";"dt";"";"sc";"stl";"sdm";
           "red";"newat";"";"";"";"";"";""] (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN `local_ring (O:D ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:D ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (O,tq) ((ph:P->U) o (hA:D->P)) /\
    integral_extension (O,tq) (ph o hA)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:Q->Q) IN
    group_carrier (galois_group(subfield_generated (k:Q ring) {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) v0 (f:Q->Q)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (tq,tq) (I:U->U)` ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:D ring`; `tq:U ring`; `(ph:P->U) o (hA:D->P)`]
    MLREP_FREE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN USE_THEN "tft" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nb:num` (X_CHOOSE_TAC `w:num->U`)) THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:D ring`; `kf:K ring`; `pl:D->K`; `tq:U ring`;
    `(ph:P->U) o (hA:D->P)`; `nb:num`; `w:num->U`; `jT:U->bool`;
    `rho:(Q->Q)->U^2^2`; `tq:U ring`; `I:U->U`; `s:U->bool`;
    `sp UNION {lq:num | lq divides L * p}`] ML_IA_ST_TRACE_DET_CLOSED) THEN
  REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; FINITE_UNION] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v':Q->bool`; `m':Q->bool`; `g:Q->Q`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    ML_IA_ST_INST_TAC "tr"
     [`l:num`; `v':Q->bool`; `m':Q->bool`; `g:Q->Q`]
     [] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL
     [USE_THEN "stl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_NUM] THEN
      USE_THEN "sdm" MATCH_MP_TAC THEN
      MATCH_MP_TAC ML_IA_ST_REDUCED_INDEX_UNIT THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `~(l divides L * p)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cl") THEN
  SUBGOAL_THEN
   `ring_sub tq
     (ring_mul tq (ring_of_num tq v0)
        (ring_pow tq (ring_matrix_trace tq ((rho:(Q->Q)->U^2^2) f)) 2))
     (ring_mul tq (ring_pow tq (ring_add tq (ring_1 tq) (ring_of_num tq v0)) 2)
        (ring_matrix_det tq (rho f))) IN s`
  ASSUME_TAC THENL
   [ML_IA_ST_INST_TAC "cl" [`f:Q->Q`] [] THEN
    STRIP_TAC THEN ML_IA_ST_SUBRING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `es = ring_sub tq
          (ring_mul tq (ring_of_num tq v0)
             (ring_pow tq (ring_matrix_trace tq ((rho:(Q->Q)->U^2^2) f)) 2))
          (ring_mul tq
             (ring_pow tq (ring_add tq (ring_1 tq) (ring_of_num tq v0)) 2)
             (ring_matrix_det tq (rho f)))` THEN
  SUBGOAL_THEN `?PE. PE IN ring_carrier A /\ (ph:P->U) PE = es`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(es:U) IN ring_carrier tq` MP_TAC THENL
     [MP_TAC(ISPECL [`tq:U ring`; `s:U->bool`] SUBRING_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(es:U) IN s` THEN SET_TAC[];
      UNDISCH_TAC `IMAGE (ph:P->U) (ring_carrier A) = ring_carrier tq` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:D ring`; `kf:K ring`; `pl:D->K`; `A:P ring`; `tq:U ring`; `ph:P->U`;
    `hA:D->P`; `G:B group`; `e:P->B->B`] ML_IA_ST_ANN_POINTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `Ai:num->mlst_pu ring`; `hi:num->D->mlst_pu`;
    `chi:num->U->mlst_pu`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pt") (LABEL_TAC "pw")) THEN
  SUBGOAL_THEN
   `!i. i < n ==> (chi:num->U->mlst_pu) i es = ring_0 (Ai i)`
  (LABEL_TAC "ze") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ML_IA_ST_INST_TAC "pt" [`i:num`] [] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
       (zip ["";"mi";"";"";"";"ui";"";"ci";"ai"] (CONJUNCTS th))) THEN
    REMOVE_THEN "mi"
     (X_CHOOSE_THEN `Mi:mlst_pu->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_of_num ((Ai:num->mlst_pu ring) i) p IN Mi`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `local_ring ((Ai:num->mlst_pu ring) i)` ASSUME_TAC THENL
       [UNDISCH_TAC `DVR ((Ai:num->mlst_pu ring) i)` THEN SIMP_TAC[DVR];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(Ai:num->mlst_pu ring) i`; `Mi:mlst_pu->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN DISCH_TAC THEN
      UNDISCH_TAC `~ring_unit O (ring_of_num (O:D ring) p)` THEN
      REWRITE_TAC[] THEN USE_THEN "ui" MATCH_MP_TAC THEN
      REWRITE_TAC[RING_OF_NUM] THEN
      MP_TAC(ISPECL [`O:D ring`; `(Ai:num->mlst_pu ring) i`;
                     `(hi:num->D->mlst_pu) i`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "newat" (MP_TAC o SPECL
     [`(Ai:num->mlst_pu ring) i`; `Mi:mlst_pu->bool`;
      `(chi:num->U->mlst_pu) i`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:int` THEN DISCH_TAC THEN
      ML_IA_ST_INST_TAC "dt" [`d:int`] [] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:P` STRIP_ASSUME_TAC)) THEN
      ML_IA_ST_INST_TAC "ai" [`a:P`] [] THEN
      MP_TAC(ISPECL [`tq:U ring`; `(Ai:num->mlst_pu ring) i`;
                     `(chi:num->U->mlst_pu) i`] RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1]) THEN
      MP_TAC(ISPECL [`tq:U ring`; `(Ai:num->mlst_pu ring) i`;
                     `(chi:num->U->mlst_pu) i`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
      MATCH_MP_TAC RING_SUB_EQ_0 THEN REWRITE_TAC[RING_1] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tq:U ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `f0:complex->complex`
     (X_CHOOSE_THEN `io:complex->mlst_pu` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL
     [`k:Q ring`; `O:D ring`; `tq:U ring`; `(ph:P->U) o (hA:D->P)`;
      `jT:U->bool`; `rho:(Q->Q)->U^2^2`; `(Ai:num->mlst_pu ring) i`;
      `Mi:mlst_pu->bool`; `(chi:num->U->mlst_pu) i`;
      `(hi:num->D->mlst_pu) i`; `p:num`; `L:num`; `H:int->bool`;
      `sp:num->bool`; `tl:num->U`; `dm:int->U`; `v0:num`; `v:Q->bool`;
      `m:Q->bool`; `f:Q->Q`; `M:num`; `f0:complex->complex`;
      `io:complex->mlst_pu`] ML_IA_ST_POINT_NEWFORM) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "pw" (MP_TAC o SPEC `PE:P`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "red" (MP_TAC o SPEC `PE:P`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:P`; `x:B`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`A:P ring`; `tq:U ring`; `ph:P->U`; `G:B group`; `e:P->B->B`;
    `ring_matrix_trace tq ((rho:(Q->Q)->U^2^2) f)`;
    `ring_matrix_det tq ((rho:(Q->Q)->U^2^2) f)`; `v0:num`; `PE:P`; `P:P`;
    `(hA:D->P) lam`; `x:B`] ML_IA_ST_FINAL_ALG) THEN
  ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `O:D ring` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`O:D ring`; `A:P ring`; `hA:D->P`; `lam:D`;
      `ring_of_num (O:D ring) (v0 - 1)`] RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:D ring`; `A:P ring`; `hA:D->P`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ========================================================================= *)
(* Section 6. The Taylor-Wiles side.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The system of an absolutely irreducible residual representation is not    *)
(* Eisenstein.                                                               *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_NON_EISENSTEIN = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (k:K ring) p (sp:num->bool)
    (thetabar:num+int->K).
        qbar_setting qb /\ prime p /\ ring_char k = p /\ FINITE sp /\
        residual_galois_rep (subfield_generated qb {},qb) I k rb /\
        galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
          I k rb /\
        ia_theta_frob qb rb k sp thetabar
        ==> ml_non_eisenstein k sp thetabar`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting; ml_non_eisenstein] THEN
  STRIP_TAC THEN X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `p:num`;
                 `m0:num`; `sp:num->bool`]
    GALOIS_REP_FROBENIUS_CONG_1_TRACE_NE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ia_theta_frob (qb:A ring) (rb:(A->A)->K^2^2) k sp thetabar` THEN
  REWRITE_TAC[ia_theta_frob] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1]);;

(* ------------------------------------------------------------------------- *)
(* The primes of Tp and of Q divide the Taylor-Wiles level exactly once.     *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_PRIME_DIVIDES_NPRODUCT = prove
 (`!s. FINITE s
       ==> (!v. v IN s ==> prime v)
           ==> !q. prime q /\ q divides nproduct s (\v. v) ==> q IN s`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; DIVIDES_ONE] THEN
    MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; PRIME_DIVPROD_EQ] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(SPECL [`q:num`; `x:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_SIMP_TAC[];
    DISJ2_TAC THEN USE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ML_IA_ST_LEVEL_SQFREE = prove
 (`!N (Tp:num->bool) (Q:num->bool).
        FINITE Q /\ DISJOINT Tp Q /\
        (!q. q IN Q ==> prime q /\ ~(q divides N)) /\
        (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N))
        ==> !v. v IN Tp UNION Q
                ==> prime v /\ v divides cohcarrier_tw_level N Q /\
                    ~(v EXP 2 divides cohcarrier_tw_level N Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "qp") (LABEL_TAC "tp")))) THEN
  REWRITE_TAC[cohcarrier_tw_level; I_DEF; EXP_2] THEN
  SUBGOAL_THEN `!q. q IN Q ==> prime q` (LABEL_TAC "qr") THENL
   [USE_THEN "qp" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN Q ==> q * nproduct (Q DELETE q) (\x. x) = nproduct Q (\x. x)`
  (LABEL_TAC "del") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:num. x`; `Q:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s q. s SUBSET Q /\ prime q /\ q divides nproduct s (\x. x) ==> q IN s`
  (LABEL_TAC "pd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `s:num->bool` ML_IA_ST_PRIME_DIVIDES_NPRODUCT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Q:num->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN USE_THEN "qr" MATCH_MP_TAC THEN
      UNDISCH_TAC `(v:num) IN s` THEN
      UNDISCH_TAC `(s:num->bool) SUBSET Q` THEN SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
   [ML_IA_ST_INST_TAC "tp" [`v:num`] [] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `coprime(v,nproduct Q (\x. x))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
      ML_IA_ST_INST_TAC "pd"
     [`Q:num->bool`; `v:num`]
     [SUBSET_REFL] THEN
      UNDISCH_TAC `DISJOINT (Tp:num->bool) Q` THEN
      UNDISCH_TAC `(v:num) IN Tp` THEN SET_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((v * v) divides N)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(v * v) divides N * nproduct Q (\x. x)` THEN
    UNDISCH_TAC `coprime(v,nproduct Q (\x. x))` THEN
    SPEC_TAC(`nproduct Q (\x. x)`,`mq:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ML_IA_ST_INST_TAC "qp" [`v:num`] [] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ML_IA_ST_INST_TAC "del" [`v:num`] [] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [SPEC_TAC(`nproduct (Q DELETE v) (\x. x)`,`mq:num`) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `v divides N * nproduct (Q DELETE v) (\x. x)` MP_TAC THENL
   [MP_TAC(SPECL [`v:num`; `N * nproduct (Q DELETE v) (\x. x)`; `v:num`]
      DIVIDES_LMUL2_EQ) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `(v * v) divides N * v * nproduct (Q DELETE v) (\x. x)` THEN
    REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PRIME_DIVPROD_EQ th]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ML_IA_ST_INST_TAC "pd"
     [`Q DELETE (v:num)`; `v:num`]
     [IN_DELETE] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Taylor-Wiles level, the group H of the level, the values of the       *)
(* system, the residue map of r (as MLREP_SETTING_BASIC of                   *)
(* FLT/ml_aut_repchi_ring.ml, from fewer hypotheses, with the primes of      *)
(* Tp and Q dividing the level exactly once).                                *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_SETUP = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K) n
    (Q:num->bool) (al:num->K).
        prime p /\ field k /\ ring_homomorphism (r,k) alg /\
        IMAGE alg (ring_carrier r) = ring_carrier k /\ ia2_ca_hyp r /\
        (!t. thetabar t IN ring_carrier k) /\ ~(N = 0) /\
        (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
        (!l. prime l /\ l divides N * p
             ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb l} IN Sg) /\
        tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al
        ==> DISJOINT Tp Q /\ ~(cohcarrier_tw_level N Q = 0) /\
            (!v. v IN Tp UNION Q
                 ==> prime v /\ v divides cohcarrier_tw_level N Q /\
                     ~(v EXP 2 divides cohcarrier_tw_level N Q)) /\
            cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
            subgroup_of
            unit_group(integer_mod_ring(cohcarrier_tw_level N Q)) /\
            (!t. ia_tw_theta thetabar Q al t IN ring_carrier k) /\
            residue_map (r,k) alg /\ local_ring r /\ noetherian_ring r /\
            adically_complete r (ring_kernel (r,k) alg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`; `N:num`; `Tp:num->bool`]
   ML_IAC_RA82_TW_SIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`p:num`; `cohcarrier_tw_level N Q`; `(Tp:num->bool) UNION Q`]
    COHCARRIER_TW_UNITS_SUBGROUP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `thetabar:num+int->K`; `Q:num->bool`;
                 `al:num->K`] ML_IAC_RA82_THETA_CARRIER) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
  SUBGOAL_THEN `residue_map (r:R ring,k:K ring) alg` ASSUME_TAC THENL
   [MATCH_MP_TAC MLREP_RESIDUE_MAP_LOCAL THEN
    ASM_REWRITE_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel (r:R ring,k:K ring) alg =
    {a | a | a IN ring_carrier r /\ ~ring_unit r a}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (r:R ring,k:K ring) alg` THEN
    SIMP_TAC[residue_map];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ML_IA_ST_LEVEL_SQFREE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`] ML_IAC_RA107_QN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "cq")] THEN
  UNDISCH_TAC `tw_set (qb:A ring) k (rb:(A->A)->K^2^2) Sg p n Q` THEN
  REWRITE_TAC[tw_set] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qq")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  ML_IA_ST_INST_TAC "qq" [`q:num`] [] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "cq" (MP_TAC o SPEC `q:num`) THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Three general facts: an element of the ring that maps the module into a   *)
(* submodule kills the quotient; a module isomorphic to a module with a      *)
(* finite basis over an integral domain O has no O-torsion; the polynomials  *)
(* in a subset of the variables form a subring.                              *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_QUOTIENT_KILL = prove
 (`!(A:P ring) (G:B group) (e:P->B->B) n a.
        module A (G,e) /\ submodule A (G,e) n /\ a IN ring_carrier A /\
        (!x. x IN group_carrier G ==> e a x IN n)
        ==> !c. c IN group_carrier (FST (quotient_module (G,e) n))
                ==> SND (quotient_module (G,e) n) a c =
                    group_id (FST (quotient_module (G,e) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`A:P ring`; `(G:B group),(e:P->B->B)`; `n:B->bool`]
    MODULE_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  REWRITE_TAC[quotient_module; module_annihilator; FST; SND; EXTENSION;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `a:P`) THEN ASM_REWRITE_TAC[]);;

let ML_IA_ST_TORSION_FREE_TRANSFER = prove
 (`!(A:P ring) (O:D ring) (hA:D->P) (G:B group) (e:P->B->B) (G':C group)
    (e':P->C->C) b.
        isomorphic_module A ((G,e),(G',e')) /\ ring_homomorphism (O,A) hA /\
        integral_domain O /\ module O (G',(\c. e' (hA c))) /\
        FINITE b /\ module_basis O (G',(\c. e' (hA c))) b
        ==> !c x. c IN ring_carrier O /\ ~(c = ring_0 O) /\
                  x IN group_carrier G /\ e (hA c) x = group_id G
                  ==> x = group_id G`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f:B->C` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`O:D ring`; `G':C group`;
                 `\c:D. (e':P->C->C) ((hA:D->P) c)`; `b:C->bool`]
    MODULE_BASIS_TORSION_FREE) THEN
  ASM_REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(LABEL_TAC "tor") THEN
  MAP_EVERY X_GEN_TAC [`c:D`; `x:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:B->C) x IN group_carrier G' /\ f (group_id G) = group_id G'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G') (f:B->C)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tor" (MP_TAC o SPEC `(f:B->C) x`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `c:D` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(hA:D->P) c`; `x:B`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let ML_IA_ST_POLY_SUBRING = prove
 (`!(r:A ring) (s:V->bool) t.
        s SUBSET t ==> ring_carrier (poly_ring r s) subring_of poly_ring r t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subring_of] THEN
  MP_TAC(ISPEC `poly_ring (r:A ring) (s:V->bool)` RING_0) THEN
  MP_TAC(ISPEC `poly_ring (r:A ring) (s:V->bool)` RING_1) THEN
  MP_TAC(ISPEC `poly_ring (r:A ring) (s:V->bool)` RING_NEG) THEN
  MP_TAC(ISPEC `poly_ring (r:A ring) (s:V->bool)` RING_ADD) THEN
  MP_TAC(ISPEC `poly_ring (r:A ring) (s:V->bool)` RING_MUL) THEN
  REWRITE_TAC[POLY_RING] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(s:V->bool) SUBSET t` THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The generators away from the level; the non-Eisenstein prime for the      *)
(* system of a Taylor-Wiles set; a number = 1 modulo a prime p is not p.     *)
(* ------------------------------------------------------------------------- *)

let ML_IA_ST_IN_GENS = prove
 (`!L (sp:num->bool).
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> INR d IN cohcarrier_gens L sp) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides L)
             ==> INL l IN cohcarrier_gens L sp)`,
  SIMP_TAC[MLREP_IN_GENS]);;

let ML_IA_ST_GS_SUBSET = prove
 (`!L (sp:num->bool).
        {(INL lg:num+int) | prime lg /\ ~(lg IN sp) /\ ~(lg divides L)} UNION
        {INR dg | dg IN group_carrier(unit_group(integer_mod_ring L))}
        SUBSET cohcarrier_gens L sp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_REWRITE_TAC[MLREP_IN_GENS]);;

let ML_IA_ST_GS_CASES = prove
 (`!L (sp:num->bool) (k:K ring) (th:num+int->K) t.
        t IN {(INL lg:num+int) | prime lg /\ ~(lg IN sp) /\ ~(lg divides L)}
             UNION
             {INR dg | dg IN group_carrier(unit_group(integer_mod_ring L))}
        ==> (?l. t = INL l /\ prime l /\ ~(l IN sp) /\ ~(l divides L)) \/
            (?d. t = INR d /\
                 d IN group_carrier(unit_group(integer_mod_ring L))) \/
            (?q. t = INL q /\ prime q /\ q divides L /\
                 ~(q EXP 2 divides L) /\
                 ~(ring_pow k (th (INL q)) 2 = ring_of_num k q))`,
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let ML_IA_ST_CONG_1_NE = prove
 (`!p v. prime p /\ (v == 1) (mod p) ==> ~(v = p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ONCE_REWRITE_TAC[TAUT `a ==> ~b <=> b ==> ~a`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NUMBER_RULE `(p == 1) (mod p) <=> p divides 1`;
              DIVIDES_ONE] THEN
  DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 1` THEN
  REWRITE_TAC[PRIME_1]);;

let ML_IA_ST_NON_EISENSTEIN_TW = prove
 (`!(k:K ring) (sp:num->bool) (thetabar:num+int->K) (Q:num->bool) al L.
        ml_non_eisenstein k sp thetabar /\ ~(L = 0) /\
        (!q. q IN Q ==> q divides L)
        ==> ?l. prime l /\ ~(l IN sp) /\ (l == 1) (mod L) /\
                ~(ia_tw_theta thetabar Q al (INL l) = ring_of_num k (l + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_non_eisenstein] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `L:num`) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(l IN (Q:num->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `l divides 1` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(l == 1) (mod L)` THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`thetabar:num+int->K`; `Q:num->bool`; `al:num->K`]
    MLREP_TW_THETA) THEN
  DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 7. The Steinberg hypothesis of the level-lowering head, from      *)
(* MG_G5_ORDQ_SELF and a statement of the automorphic side: the operators of *)
(* the Hecke algebra away from the level act on a character quotient         *)
(* without torsion without nilpotents (MLCAR_REDUCED_POINTWISE_CHAR of       *)
(* FLT/ml_aut_eigenspan_transport.ml). The proof uses the theorem            *)
(* ML_TW_POINT_NEW_AT (FLT/ml_aut_newat.ml) at the type of the points        *)
(* of a quotient of the Hecke ring: in the Taylor-Wiles setting, when the    *)
(* module of the level N DIV v0 is zero, every point of the Hecke ring of    *)
(* the level N that is trivial on the diamonds at Tp carries a newform new   *)
(* at v0.                                                                    *)
(* ========================================================================= *)

let ML_IA_STEINBERG = prove
 (`(!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
   (Tp:num->bool) (Sp:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K)
   v0 (lam:R). prime p /\ ~(p = 2) /\ field k /\ FINITE(ring_carrier k) /\
   ring_char k = p /\ ring_homomorphism (r,k) alg /\ IMAGE alg (ring_carrier
   r) = ring_carrier k /\ ia2_ca_hyp r /\ DVR r /\ ring_char r = 0 /\
   ~ring_unit r (ring_of_num r p) /\ (!x:num+int. thetabar x IN ring_carrier
   k) /\ (!d:int. thetabar (INR d) = ring_1 k) /\ qbar_setting qb /\ FINITE
   Sg /\ FINITE Sp /\ residual_galois_rep (subfield_generated qb {},qb) I k
   rb /\ galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
   rb /\ (!x. x IN group_carrier(galois_group (subfield_generated qb {},qb)
   I) ==> ?c d. c IN ring_carrier k /\ d IN ring_carrier k /\
   ring_matrix_trace k (rb x) = ring_add k c d /\ ring_matrix_det k (rb x) =
   ring_mul k c d) /\ (!u. u subgroup_of galois_group (subfield_generated qb
   {},qb) I /\ {left_coset (galois_group (subfield_generated qb {},qb) I) x u
   | x | x IN group_carrier(galois_group (subfield_generated qb {},qb) I)}
   HAS_SIZE 2 ==> absolutely_irreducible_group_module k (subgroup_generated
   (galois_group (subfield_generated qb {},qb) I) u) (free_module k {i | i <
   dimindex(:2)}) (matrix_action k rb)) /\ ~(N = 0) /\ (!v. v IN Tp ==> prime
   v /\ v divides N /\ ~((v * v) divides N)) /\ (!l. prime l /\ l divides N *
   p ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
   {ring_of_num qb l} IN Sg) /\ ia_theta_frob qb rb k Sp thetabar /\ (!l.
   prime l /\ l IN Sp ==> ideal_generated (ring_of_integers
   (subfield_generated qb {})) {ring_of_num qb l} IN Sg) /\ v0 IN Tp /\ v0 IN
   Sp /\ (v0 == 1) (mod p) /\ lam IN ring_carrier r /\ ring_divides r lam
   (ring_of_num r (v0 - 1)) ==> ml_ia_steinberg_hyp qb rb Sg r p N Tp Sp k
   alg thetabar v0 lam)`,
  MP_TAC MLCAR_REDUCED_POINTWISE_CHAR THEN
  MP_TAC(INST_TYPE [`:mlst_pt`,`:P`] ML_TW_POINT_NEW_AT) THEN
  DISCH_THEN(LABEL_TAC "newat") THEN
  DISCH_THEN(LABEL_TAC "char") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";
           "tpc";"";"";"";"";"";"";"";""] (CONJUNCTS th))) THEN
  REWRITE_TAC[ml_ia_steinberg_hyp] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `Q:num->bool`; `al:num->K`; `j:mlst_tq->bool`;
    `rho:(A->A)->mlst_tq^2^2`] THEN
  STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[cohcarrier_tw_hecke_ring; cohcarrier_tw_char_quotient;
              cohcarrier_tw_ml] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
    `p:num`; `N:num`; `Tp:num->bool`; `k:K ring`; `alg:R->K`;
    `thetabar:num+int->K`; `n:num`; `Q:num->bool`; `al:num->K`]
   ML_IA_ST_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `L = cohcarrier_tw_level N Q` THEN
  ABBREV_TAC `th = ia_tw_theta (thetabar:num+int->K) Q al` THEN
  ABBREV_TAC `H = cohcarrier_tw_units p L (Tp UNION Q)` THEN
  ABBREV_TAC `ML = cohcarrier_ml_at (r:R ring) L H Sp (k:K ring) alg th` THEN
  ABBREV_TAC
   `AQ = cohcarrier_ml_at_ring (r:R ring) L Sp (k:K ring) alg th` THEN
  ABBREV_TAC
   `frc = cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th` THEN
  ABBREV_TAC `gens = cohcarrier_gens L Sp` THEN
  ABBREV_TAC
   `TQ = cohcarrier_heckedata_op_subalgebra (AQ:mlst_ar ring)
          (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))
          (gens:num+int->bool)
          (\g. SND ML ((frc:((num+int->num)->R)->mlst_ar)
                         (poly_var (r:R ring) g)))` THEN
  ABBREV_TAC `DT = cohcarrier_tw_diamonds_at L Tp` THEN
  ABBREV_TAC
   `n0 = cohcarrier_tw_char_span (r:R ring) p N Tp Q Sp (k:K ring) alg th
           DT (\d. ring_1 r)` THEN
  ABBREV_TAC
   `M0 = quotient_module (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))
           n0` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `!v. v IN Tp UNION Q ==> v divides L` (LABEL_TAC "vl") THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `L:num`; `H:int->bool`; `Sp:num->bool`; `k:K ring`;
    `alg:R->K`; `th:num+int->K`] MLREP_ML_AT_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `submodule (AQ:mlst_ar ring)
      (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml)) n0`
  ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN
    REWRITE_TAC[cohcarrier_tw_char_span; cohcarrier_tw_ml] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (AQ:mlst_ar ring)
      (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)) /\
    module AQ (FST M0,SND M0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN EXPAND_TAC "M0" THEN
    MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> (frc:((num+int->num)->R)->mlst_ar) (poly_const (r:R ring) c) IN
            ring_carrier AQ`
  (LABEL_TAC "fc") THENL
   [X_GEN_TAC `c:R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `AQ:mlst_ar ring`;
      `\c:R. (frc:((num+int->num)->R)->mlst_ar) (poly_const r c)`; `c:R`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `trivial_group (FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)))`
  THENL
   [DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC
     [`v:A->bool`; `m:A->bool`; `f:A->A`; `P:mlst_ar`; `x:mlst_mq`] THEN
    STRIP_TAC THEN EXISTS_TAC `x:mlst_mq` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SMUL) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`P:mlst_ar`; `x:mlst_mq`] th) THEN
      MP_TAC(SPECL
       [`(frc:((num+int->num)->R)->mlst_ar) (poly_const (r:R ring) lam)`;
        `x:mlst_mq`] th)) THEN
    USE_THEN "fc" (fun th -> ASM_SIMP_TAC[th]) THEN
    UNDISCH_TAC
     `trivial_group
       (FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)))` THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"fro";"m1"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `~trivial_group (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~trivial_group
        (FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)))` THEN
    REWRITE_TAC[] THEN EXPAND_TAC "M0" THEN
    MATCH_MP_TAC ML_IAC_RA81_QUOTIENT_TRIVIAL THEN
    EXISTS_TAC `AQ:mlst_ar ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ia_tw_free_hyp (qb:A ring) (rb:(A->A)->K^2^2) Sg (r:R ring) p N Tp Sp
      k alg thetabar /\
    ia_tw_coinv_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
    ia_tw_qold_hyp qb rb Sg r p N Tp Sp k alg thetabar`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IA_TW_FREE_HYP_DISCHARGE;
      MATCH_MP_TAC IA_TW_COINV_HYP_DISCHARGE;
      MATCH_MP_TAC IA_TW_QOLD_HYP_DISCHARGE] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ia_modular_level (r:R ring) N Sp (k:K ring) alg thetabar`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~trivial_group
        (FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
      `p:num`; `N:num`; `Tp:num->bool`; `Sp:num->bool`; `k:K ring`;
      `alg:R->K`; `thetabar:num+int->K`; `n:num`; `Q:num->bool`;
      `al:num->K`] ML_IAC_RA82_STEPC_M1) THEN
    REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_ml] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ml_non_eisenstein (k:K ring) Sp (thetabar:num+int->K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`qb:A ring`; `rb:(A->A)->K^2^2`; `k:K ring`; `p:num`; `Sp:num->bool`;
      `thetabar:num+int->K`] ML_IA_ST_NON_EISENSTEIN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `L:num`; `H:int->bool`; `Sp:num->bool`; `k:K ring`;
    `alg:R->K`; `th:num+int->K`] MLREP_RING_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c4")))) THEN
  USE_THEN "c2" (fun c2 -> REMOVE_THEN "c4"
   (MP_TAC o SPEC (rand(rand(snd(dest_forall(concl c2))))))) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `pT:mlst_tq->K` (ASSUME_TAC o CONJUNCT1))
     (K ALL_TAC))) THEN
  SUBGOAL_THEN `local_ring (TQ:mlst_tq ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`TQ:mlst_tq ring`; `k:K ring`; `pT:mlst_tq->K`]
      RESIDUE_MAP_IMP_LOCAL_RING) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`AQ:mlst_ar ring`;
    `FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
    `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
    `gens:num+int->bool`;
    `\g. SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))
           ((frc:((num+int->num)->R)->mlst_ar) (poly_var (r:R ring) g))`;
    `\g. (frc:((num+int->num)->R)->mlst_ar) (poly_var (r:R ring) g)`]
   ML_IAC_RA83_OP_SUB_PHI) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[GSYM ring_epimorphism] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `!a a' x.
        a IN ring_carrier AQ /\ a' IN ring_carrier AQ /\
        RESTRICTION
         (group_carrier
           (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
         (SND ML a) =
        RESTRICTION (group_carrier (FST ML)) (SND ML a') /\
        x IN group_carrier
              (FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)))
        ==> SND M0 a x = SND M0 a' x`
  (LABEL_TAC "cong") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "M0" THEN
    MP_TAC(ISPECL
     [`AQ:mlst_ar ring`;
      `FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
      `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
      `n0:mlst_ml->bool`; `a:mlst_ar`; `a':mlst_ar`; `x:mlst_mq`]
     ML_IAC_RA83_QUOTIENT_CONG) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:mlst_ml` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `RESTRICTION
       (group_carrier
         (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
       (SND ML (a:mlst_ar)) =
      RESTRICTION (group_carrier (FST ML)) (SND ML a')` THEN
    DISCH_THEN(MP_TAC o C AP_THM `y:mlst_ml`) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  ABBREV_TAC
   `ML1 = cohcarrier_ml_at (r:R ring) L
            (cohcarrier_tw_units p L ((Tp UNION Q) DIFF Tp)) Sp (k:K ring)
            alg th` THEN
  SUBGOAL_THEN
   `isomorphic_module (AQ:mlst_ar ring)
      (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq),
       ML1:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`n:num`; `Q:num->bool`; `al:num->K`; `Tp:num->bool`] o
     GEN_REWRITE_RULE I [ia_tw_coinv_hyp]) THEN
    ASM_REWRITE_TAC[SUBSET_UNION] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_ml] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `cohcarrier_tw_units p L ((Tp UNION Q) DIFF Tp)`;
    `Sp:num->bool`; `r:R ring`; `k:K ring`; `alg:R->K`; `th:num+int->K`]
   MLREP_ML_AT_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
    REWRITE_TAC[IN_DIFF] THEN USE_THEN "vl" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `bs:mlst_ml->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`AQ:mlst_ar ring`; `r:R ring`;
    `\c:R. (frc:((num+int->num)->R)->mlst_ar) (poly_const r c)`;
    `FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq))`;
    `SND (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq))`;
    `FST (ML1:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
    `SND (ML1:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
    `bs:mlst_ml->bool`] ML_IA_ST_TORSION_FREE_TRANSFER) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `DVR (r:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    DISCH_THEN(LABEL_TAC "tf")] THEN
  SUBGOAL_THEN `integral_domain (r:R ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (r:R ring)` THEN SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `L:num`; `Sp:num->bool`; `k:K ring`; `alg:R->K`;
    `th:num+int->K`] ML_IAC_RA81_FRAC_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(SPECL [`L:num`; `Sp:num->bool`] ML_IA_ST_IN_GENS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier AQ
        ==> RESTRICTION
             (group_carrier
               (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
             (SND ML a) IN ring_carrier (TQ:mlst_tq ring)`
  (LABEL_TAC "phc") THENL
   [X_GEN_TAC `a:mlst_ar` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`AQ:mlst_ar ring`; `TQ:mlst_tq ring`;
      `\a. RESTRICTION
            (group_carrier
              (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
            (SND ML a)`; `a:mlst_ar`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `L:num`; `H:int->bool`; `Sp:num->bool`; `k:K ring`;
    `alg:R->K`; `th:num+int->K`] MLREP_DIAMONDS_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dmm") (LABEL_TAC "dmh")) THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(unit_group(integer_mod_ring L))
        ==> (frc:((num+int->num)->R)->mlst_ar) (poly_var (r:R ring) (INR d))
            IN ring_carrier AQ /\
            RESTRICTION
             (group_carrier
               (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
             (SND ML (frc (poly_var r (INR d)))) IN
            ring_carrier (TQ:mlst_tq ring)`
  (LABEL_TAC "dmc") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "phc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides L)
        ==> ?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                ring_mul (integer_mod_ring L)
                  (ring_mul (integer_mod_ring L) d d) (&l rem &L) IN H`
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `L:num`; `(Tp:num->bool) UNION Q`; `(&l:int) rem &L`]
     MLREP_TWIST_CLASS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ML_IA_ST_REDUCED_INDEX_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN DT
        ==> RESTRICTION
             (group_carrier
               (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
             (SND ML ((frc:((num+int->num)->R)->mlst_ar)
                        (poly_var (r:R ring) (INR d)))) IN
            ring_carrier (TQ:mlst_tq ring) /\
            ?a. a IN ring_carrier AQ /\
                RESTRICTION (group_carrier (FST ML)) (SND ML a) =
                ring_sub TQ
                 (RESTRICTION (group_carrier (FST ML))
                   (SND ML (frc (poly_var r (INR d)))))
                 (ring_1 TQ) /\
                !x. x IN group_carrier
                          (FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)))
                    ==> SND M0 a x = group_id (FST M0)`
  (LABEL_TAC "dt") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `d IN group_carrier(unit_group(integer_mod_ring L))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(d:int) IN DT` THEN EXPAND_TAC "DT" THEN
      REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ML_IA_ST_INST_TAC "dmc" [`d:int`] [] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `ring_sub AQ
       ((frc:((num+int->num)->R)->mlst_ar) (poly_var (r:R ring) (INR d)))
       (ring_1 AQ)` THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`AQ:mlst_ar ring`; `TQ:mlst_tq ring`;
        `\a. RESTRICTION
              (group_carrier
                (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
              (SND ML a)`] RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL
       [`AQ:mlst_ar ring`; `TQ:mlst_tq ring`;
        `\a. RESTRICTION
              (group_carrier
                (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
              (SND ML a)`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(frc:((num+int->num)->R)->mlst_ar) (poly_var (r:R ring) (INR d))`;
        `ring_1 (AQ:mlst_ar ring)`]) THEN
      ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`AQ:mlst_ar ring`;
      `FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
      `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
      `n0:mlst_ml->bool`;
      `ring_sub AQ
        ((frc:((num+int->num)->R)->mlst_ar) (poly_var (r:R ring) (INR d)))
        (ring_1 AQ)`] ML_IA_ST_QUOTIENT_KILL) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    X_GEN_TAC `y:mlst_ml` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`AQ:mlst_ar ring`;
      `FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
      `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`]
     MODULE_SMUL) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "sm") THEN
    SUBGOAL_THEN
     `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))
       (ring_sub AQ
         ((frc:((num+int->num)->R)->mlst_ar) (poly_var (r:R ring) (INR d)))
         (ring_1 AQ)) y =
      group_mul (FST ML) (SND ML (frc (poly_var r (INR d))) y)
       (group_inv (FST ML) (SND ML (ring_1 AQ) y))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`AQ:mlst_ar ring`;
        `FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
        `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`]
       MODULE_ADD_SMUL) THEN
      MP_TAC(ISPECL
       [`AQ:mlst_ar ring`;
        `FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
        `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`]
       MODULE_NEG_SMUL) THEN
      REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun neg -> DISCH_THEN(fun add ->
        ASM_SIMP_TAC[ring_sub; add; neg; RING_NEG; RING_1]));
      ALL_TAC] THEN
    EXPAND_TAC "n0" THEN
    REWRITE_TAC[cohcarrier_tw_char_span; cohcarrier_tw_ml] THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`AQ:mlst_ar ring`;
      `FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
      `SND (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))`;
      rand(rand w)] MODULE_SPAN_SUPERSET_GEN)) THEN
    REWRITE_TAC[PAIR; SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "sm" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV; RING_1]);
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`d:int`; `y:mlst_ml`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `Sp:num->bool`] ML_IA_ST_GS_SUBSET) THEN
  MP_TAC(ISPECL [`L:num`; `Sp:num->bool`; `k:K ring`; `th:num+int->K`]
    ML_IA_ST_GS_CASES) THEN
  ABBREV_TAC
   `gs = {(INL lg:num+int) | prime lg /\ ~(lg IN Sp) /\ ~(lg divides L)}
         UNION
         {INR dg | dg IN group_carrier(unit_group(integer_mod_ring L))}` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gsc") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!l. prime l /\ ~(l IN Sp) /\ ~(l divides L)
         ==> (INL l:num+int) IN gs) /\
    (!d. d IN group_carrier(unit_group(integer_mod_ring L))
         ==> (INR d:num+int) IN gs)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gs" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN DISJ1_TAC THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `d:int` THEN DISCH_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:R ring) gens,TQ:mlst_tq ring)
      (\P. RESTRICTION
            (group_carrier
              (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
            (SND ML ((frc:((num+int->num)->R)->mlst_ar) P)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:R ring) (gens:num+int->bool)`; `AQ:mlst_ar ring`;
      `TQ:mlst_tq ring`; `frc:((num+int->num)->R)->mlst_ar`;
      `\a. RESTRICTION
            (group_carrier
              (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
            (SND ML a)`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  ABBREV_TAC
   `sim = IMAGE
           (\P. RESTRICTION
                 (group_carrier
                   (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
                 (SND ML ((frc:((num+int->num)->R)->mlst_ar) P)))
           (ring_carrier (poly_ring (r:R ring) gs))` THEN
  SUBGOAL_THEN `(sim:mlst_tq->bool) subring_of TQ` ASSUME_TAC THENL
   [EXPAND_TAC "sim" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `poly_ring (r:R ring) (gens:num+int->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ML_IA_ST_POLY_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ring_carrier (poly_ring (r:R ring) gs)
        ==> RESTRICTION
             (group_carrier
               (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
             (SND ML ((frc:((num+int->num)->R)->mlst_ar) P)) IN sim`
  (LABEL_TAC "ins") THENL
   [X_GEN_TAC `P0:(num+int->num)->R` THEN DISCH_TAC THEN
    EXPAND_TAC "sim" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `P0:(num+int->num)->R` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r
         ==> RESTRICTION
              (group_carrier
                (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
              (SND ML ((frc:((num+int->num)->R)->mlst_ar)
                         (poly_const (r:R ring) c))) IN sim) /\
    (!l. prime l /\ ~(l IN Sp) /\ ~(l divides L * p)
         ==> RESTRICTION (group_carrier (FST ML))
              (SND ML (frc (poly_var r (INL l)))) IN sim) /\
    (!d. d IN group_carrier(unit_group(integer_mod_ring L))
         ==> RESTRICTION (group_carrier (FST ML))
              (SND ML (frc (poly_var r (INR d)))) IN sim)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "ins" MATCH_MP_TAC THEN
    REWRITE_TAC[POLY_CONST; POLY_VAR] THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(l divides L * p)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `Sp:num->bool`; `thetabar:num+int->K`; `Q:num->bool`;
    `al:num->K`; `L:num`] ML_IA_ST_NON_EISENSTEIN_TW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "vl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!d. (th:num+int->K) (INR d) = ring_1 k` ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN REWRITE_TAC[MLREP_TW_THETA] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(DT:int->bool) SUBSET
    group_carrier(unit_group(integer_mod_ring L)) /\
    ring_1 (integer_mod_ring L) IN DT /\
    (!d d'. d IN DT /\ d' IN DT
            ==> ring_mul (integer_mod_ring L) d d' IN DT)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:num`; `Tp:num->bool`]
      COHCARRIER_TW_DIAMONDS_AT_SUBGROUP) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`N:num`; `Tp:num->bool`] ML_IAC_RA107_TP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "tpc" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      EXPAND_TAC "L" THEN REWRITE_TAC[cohcarrier_tw_level] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[subgroup_of; el 1 (CONJUNCTS UNIT_GROUP);
                    el 3 (CONJUNCTS UNIT_GROUP)] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "char" (MP_TAC o SPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`;
    `gs:num+int->bool`; `l0:num`; `DT:int->bool`; `\d:int. ring_1 (r:R ring)`])
  THEN
  REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_ml] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "chr") THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier AQ /\
        RESTRICTION
         (group_carrier
           (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
         (SND ML a) IN sim /\
        (?nn. ~(nn = 0) /\
              !x. x IN group_carrier
                        (FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)))
                  ==> SND M0 (ring_pow AQ a nn) x = group_id (FST M0))
        ==> !x. x IN group_carrier (FST M0)
                ==> SND M0 a x = group_id (FST M0)`
  (LABEL_TAC "red") THENL
   [X_GEN_TAC `a:mlst_ar` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `nn:num` STRIP_ASSUME_TAC))) THEN
    EXPAND_TAC "sim" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:(num+int->num)->R` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `P0 IN ring_carrier (poly_ring (r:R ring) (gens:num+int->bool))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`; `gs:num+int->bool`; `gens:num+int->bool`]
       ML_IA_ST_POLY_SUBRING) THEN
      ASM_REWRITE_TAC[subring_of] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      UNDISCH_TAC
       `P0 IN ring_carrier (poly_ring (r:R ring) (gs:num+int->bool))` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(frc:((num+int->num)->R)->mlst_ar) P0 IN ring_carrier AQ`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:R ring) (gens:num+int->bool)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:mlst_mq` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `SND (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq)) a x =
      SND M0 ((frc:((num+int->num)->R)->mlst_ar) P0) x`
    SUBST1_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "chr" MATCH_MP_TAC THEN EXISTS_TAC `nn:num` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(frc:((num+int->num)->R)->mlst_ar)
        (ring_pow (poly_ring (r:R ring) gs) P0 nn) =
      ring_pow AQ (frc P0) nn`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES] THEN
      MP_TAC(ISPECL
       [`poly_ring (r:R ring) (gens:num+int->bool)`; `AQ:mlst_ar ring`;
        `frc:((num+int->num)->R)->mlst_ar`] RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC
       `P0 IN ring_carrier (poly_ring (r:R ring) (gens:num+int->bool))` THEN
      REWRITE_TAC[POLY_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq))
        (ring_pow AQ ((frc:((num+int->num)->R)->mlst_ar) P0) nn) x =
      SND M0 (ring_pow AQ a nn) x`
    SUBST1_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
      MP_TAC(ISPECL
       [`AQ:mlst_ar ring`; `TQ:mlst_tq ring`;
        `\a. RESTRICTION
              (group_carrier
                (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
              (SND ML a)`] RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "newat" (MP_TAC o SPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
    `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`; `Sp:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`; `al:num->K`;
    `v0:num`]) THEN
  REWRITE_TAC[cohcarrier_tw_hecke_ring; cohcarrier_tw_char_quotient;
              cohcarrier_tw_ml] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nw") THEN
  ML_IA_ST_INST_TAC "tpc" [`v0:num`] [] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `v0:num`] ML_IA_ST_CONG_1_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_algebra (r:R ring,TQ:mlst_tq ring)
     ((\a. RESTRICTION
            (group_carrier
              (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
            (SND ML a)) o
      (\c:R. (frc:((num+int->num)->R)->mlst_ar) (poly_const r c)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_DEF] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(unit_group(integer_mod_ring L))
        ==> RESTRICTION
             (group_carrier
               (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
             (SND ML ((frc:((num+int->num)->R)->mlst_ar)
                        (poly_var (r:R ring) (INR d)))) IN
            ring_carrier (TQ:mlst_tq ring)`
  ASSUME_TAC THENL
   [USE_THEN "dmc" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `f:A->A`; `P:mlst_ar`; `x:mlst_mq`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `r:R ring`; `k:K ring`; `alg:R->K`; `AQ:mlst_ar ring`;
    `TQ:mlst_tq ring`;
    `\a. RESTRICTION
          (group_carrier
            (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
          (SND ML a)`;
    `\c:R. (frc:((num+int->num)->R)->mlst_ar) (poly_const r c)`;
    `FST (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq))`;
    `SND (M0:mlst_mq group#(mlst_ar->mlst_mq->mlst_mq))`;
    `j:mlst_tq->bool`; `rho:(A->A)->mlst_tq^2^2`; `p:num`; `L:num`;
    `H:int->bool`; `DT:int->bool`; `Sp:num->bool`;
    `\l:num. RESTRICTION
              (group_carrier
                (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
              (SND ML ((frc:((num+int->num)->R)->mlst_ar)
                         (poly_var (r:R ring) (INL l))))`;
    `\d:int. RESTRICTION
              (group_carrier
                (FST (ML:mlst_ml group#(mlst_ar->mlst_ml->mlst_ml))))
              (SND ML ((frc:((num+int->num)->R)->mlst_ar)
                         (poly_var (r:R ring) (INR d))))`;
    `sim:mlst_tq->bool`; `v0:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
    `lam:R`] ML_IA_ST_CORE) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`P:mlst_ar`; `x:mlst_mq`]) THEN
  ASM_REWRITE_TAC[]);;

remove_type_abbrev "mlst_ml";;
remove_type_abbrev "mlst_mq";;
remove_type_abbrev "mlst_ar";;
remove_type_abbrev "mlst_tq";;
remove_type_abbrev "mlst_pu";;
remove_type_abbrev "mlst_pt";;
the_interface := ml_q_steinberg_saved_interface;;
type_invention_error := ml_q_steinberg_saved_tie;;
