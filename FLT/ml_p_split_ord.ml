(* ========================================================================= *)
(* Modularity lifting at p: THE SPLIT AT p IN ITS ORDINARY FORM. A           *)
(* representation over a local ring is ordinary at p as soon as each of      *)
(* finitely many jointly injective points of the ring is new at p or is flat *)
(* at p with an ordinary residual representation.                            *)
(*                                                                           *)
(*   ML_ATP_SPLIT_ORD   Tr a local ring whose maximal ideal mT contains      *)
(*      exactly the integers divisible by the odd prime p, rT an adic        *)
(*      representation over Tr with cyclotomic determinant, and finitely     *)
(*      many jointly injective points chi i : Tr -> R i into complete        *)
(*      discrete valuation rings of characteristic 0 with finite residue     *)
(*      fields, each chi i o rT residually absolutely irreducible. At every  *)
(*      point EITHER chi i o rT carries the Frobenius traces and             *)
(*      determinants of a normalized newform of weight 2 whose level is      *)
(*      divisible by p exactly once (the point is new at p; the clause of    *)
(*      ML_ATP_SPLIT_STRICT of FLT/ml_p_split.ml as it stands) OR            *)
(*      chi i o rT is flat at p and its residual representation is ordinary  *)
(*      at p. Then rT is ordinary at p (galois_rep_ordinary_at). No newform  *)
(*      is asked at a point of the second kind, and nothing on the           *)
(*      eigenvalue of U_p or T_p at any point.                               *)
(*                                                                           *)
(* The line at p of a newform whose level is divisible by p exactly once     *)
(* enters through ML_NEWFORM_STRICT_ORDINARY_AT of FLT/ml_p_split.ml;        *)
(* it is used at the points of the first kind only.                          *)
(*                                                                           *)
(* How the proof goes. The gluing GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC   *)
(* (FLT/ordinarypoints.ml) reduces the statement to: every chi i o rT        *)
(* is ordinary at p; its side condition holds for an algebraic closure k of  *)
(* Q (MLSO_ORDINARY_AT_POINTS: at every place over p some inertia element    *)
(* raises the p-th roots of unity to a power a with a <> 1 modulo p,         *)
(* MLSP_INERTIA_CYCLOTOMIC_EXPONENT of FLT/ml_p_split.ml, p odd). At         *)
(* each point the base change chi i o rT is adic over R i (the image of mT   *)
(* lies in J i) with cyclotomic determinant (the base change theorems of     *)
(* FLT/galrep.ml). At a point that is new at p it is strictly ordinary       *)
(* at p by ML_NEWFORM_STRICT_ORDINARY_AT, hence ordinary                     *)
(* (GALOIS_REP_STRICT_ORDINARY_AT_IMP_ORDINARY_AT of                         *)
(* FLT/galrepcond.ml). At a point that is flat at p and residually           *)
(* ordinary at p it is ordinary by GALOIS_REP_ORDINARY_AT_OF_FLAT_AT         *)
(* (FLT/flatordline.ml: a flat representation with cyclotomic                *)
(* determinant over a complete local noetherian ring whose residual          *)
(* representation is ordinary is ordinary; MLSO_ORDINARY_AT_OF_FLAT_AT is    *)
(* that theorem for a discrete valuation ring and an algebraic closure of    *)
(* Q).                                                                       *)
(*                                                                           *)
(* The needs line, with the reason. FLT/ml_p_split.ml: MLSP_INERTIA_         *)
(* CYCLOTOMIC_EXPONENT, ML_NEWFORM_STRICT_ORDINARY_AT; it brings every other *)
(* file that the text cites: FLT/ordinarypoints.ml, FLT/                     *)
(* flatordline.ml, FLT/galrepcond.ml, FLT/galrep.ml, FLT/                    *)
(* qbarclosure.ml (qbar_setting). A fresh load of this file reads that file  *)
(* first, so every file of the closure is read as in a fresh load of it.     *)
(*                                                                           *)
(* The first section holds the two general lemmas. No new constant. The file *)
(* pins the numeral priorities after its needs line and restores the         *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let ml_p_split_ord_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_p_split.ml";;

type_invention_error := true;;
let ml_p_split_ord_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The gluing of ordinarity over an algebraic closure k of Q: a              *)
(* representation over a local ring Tr with cyclotomic determinant whose     *)
(* points are jointly injective and ordinary at the odd prime p is ordinary  *)
(* at p. This is GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC of FLT/            *)
(* ordinarypoints.ml with its side condition discharged for such a k: the    *)
(* inertia element of MLSP_INERTIA_CYCLOTOMIC_EXPONENT. (The ordinary twin   *)
(* of MLSP_STRICT_ORDINARY_AT_POINTS of FLT/ml_p_split.ml; nothing is        *)
(* asked of the rings of the points.)                                        *)
(* ------------------------------------------------------------------------- *)

let MLSO_ORDINARY_AT_POINTS = prove
 (`!(k:A ring) (Tr:E ring) mT (R:num->X ring) (chi:num->E->X) n
    (rT:(A->A)->E^2^2) p.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        local_ring Tr /\ maximal_ideal Tr mT /\
        (!d. ring_of_num Tr d IN mT <=> p divides d) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group Tr) rT /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I Tr mT rT p /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        (!i. i < n
             ==> ring_homomorphism(Tr,R i) (chi i) /\
                 galois_rep_ordinary_at (subfield_generated k {},k) I
                   (R i) (\sg. ring_matrix_map (chi i) (rT sg)) p)
        ==> galois_rep_ordinary_at (subfield_generated k {},k) I Tr rT p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `Tr:E ring`;
    `mT:E->bool`; `R:num->X ring`; `chi:num->E->X`; `n:num`;
    `rT:(A->A)->E^2^2`; `p:num`]
   GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    MATCH_MP_TAC MLSP_INERTIA_CYCLOTOMIC_EXPONENT THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Flat and residually ordinary gives ordinary, at a point: a representation *)
(* over a complete discrete valuation ring O with cyclotomic determinant     *)
(* that is flat at the odd prime p and whose residual representation is      *)
(* ordinary at p is ordinary at p. This is GALOIS_REP_ORDINARY_AT_OF_FLAT_AT *)
(* of FLT/flatordline.ml for an algebraic closure k of Q and a discrete      *)
(* valuation ring (local and noetherian).                                    *)
(* ------------------------------------------------------------------------- *)

let MLSO_ORDINARY_AT_OF_FLAT_AT = prove
 (`!(k:A ring) (O:X ring) j (rho:(A->A)->X^2^2) p.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        DVR O /\ maximal_ideal O j /\ adically_complete O j /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group O) rho /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I O j rho p /\
        galois_rep_flat_at (subfield_generated k {},k) I O j rho p /\
        galois_rep_ordinary_at (subfield_generated k {},k) I
          (quotient_ring O j)
          (\sg. ring_matrix_map (ring_coset O j) (rho sg)) p
        ==> galois_rep_ordinary_at (subfield_generated k {},k) I O rho p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_OF_FLAT_AT THEN
  EXISTS_TAC `j:X->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ASSUME `DVR (O:X ring)`) THEN REWRITE_TAC[DVR] THEN
  SIMP_TAC[PID_IMP_NOETHERIAN_RING]);;

(* ========================================================================= *)
(* THE SPLIT AT p, ORDINARY FORM.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_ATP_SPLIT_ORD. At each point the base change chi i o rT is adic over   *)
(* R i (the image of mT lies in J i) with cyclotomic determinant             *)
(* (GALOIS_REP_ADIC_BASE_CHANGE, GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE of    *)
(* FLT/galrep.ml). A point that carries a newform whose level is             *)
(* divisible by p exactly once is strictly ordinary at p by                  *)
(* ML_NEWFORM_STRICT_ORDINARY_AT, hence ordinary; a point                    *)
(* that is flat at p and residually ordinary at p is ordinary by             *)
(* MLSO_ORDINARY_AT_OF_FLAT_AT; the gluing MLSO_ORDINARY_AT_POINTS gives the *)
(* statement over Tr.                                                        *)
(* ------------------------------------------------------------------------- *)

let ML_ATP_SPLIT_ORD = prove
 (`!(k:A ring) (Tr:E ring) mT (R:num->X ring) (J:num->X->bool)
    (chi:num->E->X) n (rT:(A->A)->E^2^2) p Sp.
   qbar_setting k /\ prime p /\ ~(p = 2) /\ FINITE Sp /\ p IN Sp /\
   local_ring Tr /\ maximal_ideal Tr mT /\
   (!d. ring_of_num Tr d IN mT <=> p divides d) /\
   galois_rep_adic (subfield_generated k {},k) I Tr mT rT /\
   galois_rep_det_cyclotomic (subfield_generated k {},k) I Tr mT rT p /\
   (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
        ==> x = ring_0 Tr) /\
   (!i. i < n
        ==> ring_homomorphism(Tr,R i) (chi i) /\ IMAGE (chi i) mT SUBSET J i /\
            DVR (R i) /\ maximal_ideal (R i) (J i) /\
            adically_complete (R i) (J i) /\
            FINITE(ring_carrier(quotient_ring (R i) (J i))) /\
            ring_char (R i) = 0 /\
            galois_rep_absolutely_irreducible (subfield_generated k {},k) I
              (quotient_ring (R i) (J i))
              (\sg. ring_matrix_map (ring_coset (R i) (J i))
                (ring_matrix_map (chi i) (rT sg))) /\
            ((?M (f:complex->complex) iota.
                ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
                p divides M /\ ~(p EXP 2 divides M) /\
                (!q. prime q /\ q divides M ==> q IN Sp) /\
                ring_homomorphism
                 (subring_generated complex_ring
                    {qcoefficient (&1) f q | q | prime q /\ ~(q divides M) /\
                                           ~(q IN Sp DIFF {p})},R i) iota /\
                (!q v m sg.
                    prime q /\ ~(q divides M) /\ ~(q IN Sp) /\
                    valuation_lies_over k (v,m) q /\
                    is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
                    ==> ring_matrix_trace (R i)
                          (ring_matrix_map (chi i) (rT sg)) =
                        iota(qcoefficient (&1) f q) /\
                        ring_matrix_det (R i)
                          (ring_matrix_map (chi i) (rT sg)) =
                        ring_of_num (R i) q)) \/
             galois_rep_flat_at (subfield_generated k {},k) I
               (R i) (J i) (\sg. ring_matrix_map (chi i) (rT sg)) p /\
             galois_rep_ordinary_at (subfield_generated k {},k) I
               (quotient_ring (R i) (J i))
               (\sg. ring_matrix_map (ring_coset (R i) (J i))
                 (ring_matrix_map (chi i) (rT sg))) p))
   ==> galois_rep_ordinary_at (subfield_generated k {},k) I Tr rT p`,
  LABEL_TAC "nf" (INST_TYPE [`:X`,`:B`] ML_NEWFORM_STRICT_ORDINARY_AT) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `Tr:E ring`; `mT:E->bool`; `R:num->X ring`;
    `chi:num->E->X`; `n:num`; `rT:(A->A)->E^2^2`; `p:num`]
   MLSO_ORDINARY_AT_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "DVR")) (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "cases" (last cs)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `local_ring ((R:num->X ring) i) /\ noetherian_ring (R i) /\
    proper_ideal (R i) (J i)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR ((R:num->X ring) i)`) THEN REWRITE_TAC[DVR] THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  (* p lies in the maximal ideal of the point *)
  SUBGOAL_THEN `ring_of_num ((R:num->X ring) i) p IN (J i:X->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num ((R:num->X ring) i) p:X =
      chi i (ring_of_num (Tr:E ring) p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
        `ring_homomorphism(Tr,R i) ((chi:num->E->X) i)`)];
      UNDISCH_TAC `IMAGE ((chi:num->E->X) i) mT SUBSET J i` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  (* the point is adic with cyclotomic determinant *)
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `Tr:E ring`; `mT:E->bool`; `(R:num->X ring) i`;
    `(J:num->X->bool) i`; `(chi:num->E->X) i`; `rT:(A->A)->E^2^2`]
   GALOIS_REP_ADIC_BASE_CHANGE) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [galois_rep_adic] th))) THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `Tr:E ring`; `mT:E->bool`; `(R:num->X ring) i`;
    `(J:num->X->bool) i`; `(chi:num->E->X) i`; `rT:(A->A)->E^2^2`;
    `p:num`] GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "cases" (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `iota:complex->X` STRIP_ASSUME_TAC)))
   STRIP_ASSUME_TAC) THENL
   [(* the newform of the point: strictly ordinary at p, hence ordinary *)
    MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_IMP_ORDINARY_AT THEN
    EXISTS_TAC `(J:num->X->bool) i` THEN
    REMOVE_THEN "nf" (MP_TAC o ISPECL
     [`k:A ring`; `M:num`; `f:complex->complex`; `p:num`;
      `Sp:num->bool`; `(R:num->X ring) i`; `(J:num->X->bool) i`;
      `iota:complex->X`;
      `\sg:A->A. ring_matrix_map ((chi:num->E->X) i)
                   ((rT:(A->A)->E^2^2) sg)`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    (* the point is flat at p and residually ordinary at p *)
    MATCH_MP_TAC MLSO_ORDINARY_AT_OF_FLAT_AT THEN
    EXISTS_TAC `(J:num->X->bool) i` THEN
    ASM_REWRITE_TAC[]]);;

the_interface := ml_p_split_ord_saved_interface;;
type_invention_error := ml_p_split_ord_saved_tie;;
