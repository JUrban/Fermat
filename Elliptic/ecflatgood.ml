(* ========================================================================= *)
(* E[p] at p finite flat at good reduction, through the criterion            *)
(* FLAT_GALOIS_MODULE_COORDINATE_LAWS:                                       *)
(*                                                                           *)
(*   reduction over a valuation subring is a group homomorphism when Delta   *)
(*   is a unit (EC_VREDUCE_VALUATION_HOM); for a1 = a3 = 0 the Y-chart       *)
(*   coordinates (x/y, 1/y) of the points of E[n], n odd, are integral, each *)
(*   addition law in the Y-chart is its Y-coordinate times the Y-chart       *)
(*   coordinates of the sum, and one of the laws has a unit Y-coordinate     *)
(*   (EC_YCHART_TORSION_INTEGRAL, EC_YCHART_LAWS, EC_YCHART_COVERING)        *)
(*   for E over Z_p with Delta a unit and p odd, E[p](c) is a flat Galois    *)
(*   module over Z_p, for a1 = a3 = 0 and then for any model                 *)
(*   (EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION, _ODD)                            *)
(*   the transfer to the matrix module of rho_{E,p} along an embedding of    *)
(*   Qbar into c (EC_FLAT_GALOIS_MODULE_MATRIX), and for a curve over Q with *)
(*   good reduction at an odd prime p, rho_{E,p} is flat at p                *)
(*   (EC_GALOIS_REP_FLAT_AT_GOOD, in the galois_rep_flat_at form)            *)
(*                                                                           *)
(* FLT/flatcoords.ml is loaded with the term constants V, Z, PI and FV       *)
(* hidden, if they exist, and type_invention_error off; both are restored.   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecaddlocal.ml";;
needs "Elliptic/eclocalglobal.ml";;
needs "Elliptic/ecgalq2.ml";;
needs "Elliptic/ecgalq3.ml";;
needs "Elliptic/ecveluzero.ml";;
needs "Elliptic/ectorsval.ml";;
needs "Elliptic/ecmultline.ml";;
needs "Elliptic/frobtate.ml";;
let ecflatgood_tie = !type_invention_error;;
let ecflatgood_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ecflatgood_hide;;
needs "FLT/flatcoords.ml";;
do_list unhide_constant ecflatgood_hide;;
type_invention_error := ecflatgood_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecflatgood_iface = !the_interface;;
let ellport_ecflatgood_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reduction over a valuation subring is a homomorphism.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Over a valuation subring v of K with maximal ideal m: the laws over the   *)
(* subring are the laws over K, y is integral when x is, the reduction of    *)
(* the point of a primitive triple (coordinates in v, one of them a unit),   *)
(* and primitive representatives of curve points.                            *)
(* ------------------------------------------------------------------------- *)

let RVH_SUBRING_LAWS = prove
 (`!(K:A ring) s a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2.
        ec_disc(subring_generated K s,a1,a2,a3,a4,a6) =
        ec_disc(K,a1,a2,a3,a4,a6) /\
        ec_padd (subring_generated K s,a1,a2,a3,a4,a6) (X1,Y1,Z1)
                (X2,Y2,Z2) =
        ec_padd (K,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) /\
        ec_padd3 (subring_generated K s,a1,a2,a3,a4,a6) (X1,Y1,Z1)
                 (X2,Y2,Z2) =
        ec_padd3 (K,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; ec_padd; ec_ppolar;
              ec_padd3; CONJUNCT2 SUBRING_GENERATED;
              RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED; RING_OF_INT_SUBRING_GENERATED]);;

(* On the curve, x IN v forces y IN v: y is a root of a monic quadratic.     *)

let RVH_INTEGRAL = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 x y.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ec_curve(K,a1,a2,a3,a4,a6) (SOME(x,y)) /\ x IN v
        ==> y IN v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier K /\ a2 IN ring_carrier K /\
    a3 IN ring_carrier K /\ a4 IN ring_carrier K /\ a6 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`K:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_add K (ring_mul K a1 x) a3:A`;
    `ring_neg K (ring_add K (ring_pow K x 3)
       (ring_add K (ring_mul K a2 (ring_pow K x 2))
                   (ring_add K (ring_mul K a4 x) a6))):A`; `y:A`]
   ZCC_VAL_MONIC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MRA_MEM_TAC; MRA_MEM_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `y:A`)) (concl th))) THEN
  ZCC_PURE_RING_TAC);;

(* Reduction of a curve point: SOME of the residues if x IN v, else O.       *)

let RVH_VREDUCE_SOME = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 x y.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ec_curve(K,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_vreduce K v m (SOME(x,y)) =
            if x IN v
            then SOME(ring_coset (subring_generated K v) m x,
                      ring_coset (subring_generated K v) m y)
            else NONE`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_vreduce] THEN
  ASM_CASES_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] RVH_INTEGRAL) THEN
  ASM_SIMP_TAC[]);;

(* The point of a primitive triple over K reduces to the point of the        *)
(* reduced triple over the residue field.                                    *)

let RVH_REDUCE_TRIPLE = prove
 (`!(K:A ring) v m X0 Y0 Z0.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        X0 IN v /\ Y0 IN v /\ Z0 IN v /\
        (ring_unit (subring_generated K v) X0 \/
         ring_unit (subring_generated K v) Y0 \/
         ring_unit (subring_generated K v) Z0)
        ==> ec_vreduce K v m
             (if Z0 = ring_0 K then NONE
              else SOME(ring_div K X0 Z0,ring_div K Y0 Z0)) =
            (if ring_coset (subring_generated K v) m Z0 =
                ring_0(quotient_ring (subring_generated K v) m)
             then NONE
             else SOME(ring_div (quotient_ring (subring_generated K v) m)
                         (ring_coset (subring_generated K v) m X0)
                         (ring_coset (subring_generated K v) m Z0),
                       ring_div (quotient_ring (subring_generated K v) m)
                         (ring_coset (subring_generated K v) m Y0)
                         (ring_coset (subring_generated K v) m Z0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[TWS_VAL_UNIT_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Z0:A` o el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(Z0:A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(Z0:A) IN m` THENL
   [ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ec_vreduce] THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!w:A. w IN ring_carrier K /\ ring_div K w Z0 IN v ==> w IN m`
    (fun th -> ASM_MESON_TAC[th; SUBSET]) THEN
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `w = ring_mul K (ring_div K w Z0) (Z0:A)` SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`K:A ring`; `Z0:A`] FIELD_MUL_LINV) THEN
      MP_TAC(ISPECL [`K:A ring`; `Z0:A`] RING_INV) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`ring_inv K Z0:A`,`i:A`) THEN GEN_TAC THEN DISCH_TAC THEN
      ZCC_PURE_RING_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Z0 = ring_0 (K:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[ec_vreduce]] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `X0:A`; `Z0:A`]
    VZC_RES_DIV) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `Y0:A`; `Z0:A`]
    VZC_RES_DIV) THEN
  ASM_SIMP_TAC[]);;

(* Every curve point has a primitive representative: ec_proj K P is a        *)
(* nonzero multiple of a triple in v with a unit coordinate ((x,y,1) when x  *)
(* is in v, else (x/y,1,1/y)).                                               *)

let RVH_REP = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 P.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ec_curve(K,a1,a2,a3,a4,a6) P
        ==> ?X0 Y0 Z0 l.
              X0 IN v /\ Y0 IN v /\ Z0 IN v /\
              (ring_unit (subring_generated K v) X0 \/
               ring_unit (subring_generated K v) Y0 \/
               ring_unit (subring_generated K v) Z0) /\
              l IN ring_carrier K /\ ~(l = ring_0 K) /\
              ec_proj K P =
              (ring_mul K l X0,ring_mul K l Y0,ring_mul K l Z0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[TWS_VAL_UNIT_EQ] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0 K IN (v:A->bool) /\ ring_1 K IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_0; IN_SUBRING_1]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(rator(concl th))))) = "ec_curve"
    with Failure _ -> false)) THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_proj; PAIR_EQ] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 K:A`; `ring_1 K:A`; `ring_0 K:A`; `ring_1 K:A`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  ASM_CASES_TAC `(x:A) IN v` THENL
   [MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] RVH_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `ring_1 K:A`; `ring_1 K:A`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] TVR_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_div K x y IN (v:A->bool) /\ ring_inv K y IN v`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K y (ring_div K x y) = x /\ ring_mul K y (ring_1 K) = y /\
    ring_mul K y (ring_inv K y:A) = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`K:A ring`; `y:A`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`K:A ring`; `y:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv K y:A`,`i:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `i:A`)) (concl th)))) THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div K x y:A`; `ring_1 K:A`; `ring_inv K y:A`; `y:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over a field: the point (X0/Z0,Y0/Z0) or O of a nonzero triple, its       *)
(* invariance under scaling, nonzero solutions of the projective cubic, and  *)
(* the two laws at scaled representatives of P and Q.                        *)
(* ------------------------------------------------------------------------- *)

let RVH_PT_SCALE = prove
 (`!(f:A ring) s X0 Y0 Z0.
        field f /\ s IN ring_carrier f /\ ~(s = ring_0 f) /\
        X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\ Z0 IN ring_carrier f
        ==> (if ring_mul f s Z0 = ring_0 f then NONE
             else SOME(ring_div f (ring_mul f s X0) (ring_mul f s Z0),
                       ring_div f (ring_mul f s Y0) (ring_mul f s Z0))) =
            (if Z0 = ring_0 f then NONE
             else SOME(ring_div f X0 Z0,ring_div f Y0 Z0))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_DIV; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  CONJ_TAC THEN RING_TAC);;

let RVH_PT_PROJ_SCALE = prove
 (`!(f:A ring) P l X0 Y0 Z0.
        field f /\ l IN ring_carrier f /\ ~(l = ring_0 f) /\
        X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\ Z0 IN ring_carrier f /\
        ec_proj f P = (ring_mul f l X0,ring_mul f l Y0,ring_mul f l Z0)
        ==> P = (if Z0 = ring_0 f then NONE
                 else SOME(ring_div f X0 Z0,ring_div f Y0 Z0))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_proj; PAIR_EQ] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th ->
    ASSUME_TAC(if is_eq(concl th) && not(is_var(lhs(concl th)))
               then SYM th else th))) THENL
   [SUBGOAL_THEN `Z0 = ring_0 (f:A ring)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `l:A`; `Z0:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Z0 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul f l Z0 = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f Z0 = (l:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ; ring_div] THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]);;

let RVH_PT_PROJ = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 X0 Y0 Z0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\ Z0 IN ring_carrier f /\
        ~(X0 = ring_0 f /\ Y0 = ring_0 f /\ Z0 = ring_0 f) /\
        ring_add f (ring_add f (ring_mul f (ring_pow f Y0 2) Z0)
                       (ring_mul f a1 (ring_mul f X0 (ring_mul f Y0 Z0))))
          (ring_mul f a3 (ring_mul f Y0 (ring_pow f Z0 2))) =
        ring_add f (ring_pow f X0 3)
          (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X0 2) Z0))
            (ring_add f (ring_mul f a4 (ring_mul f X0 (ring_pow f Z0 2)))
                      (ring_mul f a6 (ring_pow f Z0 3))))
        ==> (if Z0 = ring_0 f then NONE
             else SOME(ring_div f X0 Z0,ring_div f Y0 Z0)) IN
            ec_points(f,a1,a2,a3,a4,a6) /\
            ?l. l IN ring_carrier f /\ ~(l = ring_0 f) /\
                ec_proj f (if Z0 = ring_0 f then NONE
                           else SOME(ring_div f X0 Z0,ring_div f Y0 Z0)) =
                (ring_mul f l X0,ring_mul f l Y0,ring_mul f l Z0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    MP_TAC(MATCH_MP PLD_PCURVE_PROJ_MUL th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_THEN `l:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(l = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `P:(A#A)option`] PFD_PROJ_NONZERO) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `P:(A#A)option`; `l:A`; `X0:A`; `Y0:A`;
                 `Z0:A`] RVH_PT_PROJ_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `l:A` THEN ASM_REWRITE_TAC[]);;

(* The laws at representatives l1 c of P and l2 d of Q: a nonzero value at   *)
(* (c,d) represents P + Q.                                                   *)

let rvh_is_proj_eq th =
  try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ec_proj"
  with Failure _ -> false;;

let RVH_SUM_SCALED_TAC hom sum carrier =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] carrier) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `l1:A`; `l2:A`; `X3:A`; `Y3:A`; `Z3:A`] hom) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check rvh_is_proj_eq)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `Q:(A#A)option`;
                 `ring_mul f (ring_pow f (ring_mul f l1 l2) 2) X3:A`;
                 `ring_mul f (ring_pow f (ring_mul f l1 l2) 2) Y3:A`;
                 `ring_mul f (ring_pow f (ring_mul f l1 l2) 2) Z3:A`] sum) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_MUL; ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RVH_PT_SCALE THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_MUL; ARITH_EQ];;

let RVH_PADD_SUM_SCALED = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q l1 X1 Y1 Z1 l2 X2 Y2 Z2 X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6) /\
        l1 IN ring_carrier f /\ ~(l1 = ring_0 f) /\
        X1 IN ring_carrier f /\ Y1 IN ring_carrier f /\ Z1 IN ring_carrier f /\
        l2 IN ring_carrier f /\ ~(l2 = ring_0 f) /\
        X2 IN ring_carrier f /\ Y2 IN ring_carrier f /\ Z2 IN ring_carrier f /\
        ec_proj f P = (ring_mul f l1 X1,ring_mul f l1 Y1,ring_mul f l1 Z1) /\
        ec_proj f Q = (ring_mul f l2 X2,ring_mul f l2 Y2,ring_mul f l2 Z2) /\
        ec_padd (f,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f)
        ==> ec_add(f,a1,a2,a3,a4,a6) P Q =
            (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3))`,
  RVH_SUM_SCALED_TAC EC_PADD_HOMOGENEOUS EC_PADD_SUM PLC_PADD_CARRIER);;

let RVH_PADD3_SUM_SCALED = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q l1 X1 Y1 Z1 l2 X2 Y2 Z2 X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6) /\
        l1 IN ring_carrier f /\ ~(l1 = ring_0 f) /\
        X1 IN ring_carrier f /\ Y1 IN ring_carrier f /\ Z1 IN ring_carrier f /\
        l2 IN ring_carrier f /\ ~(l2 = ring_0 f) /\
        X2 IN ring_carrier f /\ Y2 IN ring_carrier f /\ Z2 IN ring_carrier f /\
        ec_proj f P = (ring_mul f l1 X1,ring_mul f l1 Y1,ring_mul f l1 Z1) /\
        ec_proj f Q = (ring_mul f l2 X2,ring_mul f l2 Y2,ring_mul f l2 Z2) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f)
        ==> ec_add(f,a1,a2,a3,a4,a6) P Q =
            (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3))`,
  RVH_SUM_SCALED_TAC EC_PADD3_HOMOGENEOUS EC_PADD3_SUM PLC_PADD3_CARRIER);;

let RVH_LAW_SUM_SCALED = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q l1 X1 Y1 Z1 l2 X2 Y2 Z2 X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6) /\
        l1 IN ring_carrier f /\ ~(l1 = ring_0 f) /\
        X1 IN ring_carrier f /\ Y1 IN ring_carrier f /\ Z1 IN ring_carrier f /\
        l2 IN ring_carrier f /\ ~(l2 = ring_0 f) /\
        X2 IN ring_carrier f /\ Y2 IN ring_carrier f /\ Z2 IN ring_carrier f /\
        ec_proj f P = (ring_mul f l1 X1,ring_mul f l1 Y1,ring_mul f l1 Z1) /\
        ec_proj f Q = (ring_mul f l2 X2,ring_mul f l2 Y2,ring_mul f l2 Z2) /\
        (ec_padd (f,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) \/
         ec_padd3 (f,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)) /\
        ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f)
        ==> ec_add(f,a1,a2,a3,a4,a6) P Q =
            (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `P:(A#A)option`; `Q:(A#A)option`; `l1:A`; `X1:A`;
                   `Y1:A`; `Z1:A`; `l2:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X3:A`; `Y3:A`; `Z3:A`] RVH_PADD_SUM_SCALED);
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `P:(A#A)option`; `Q:(A#A)option`; `l1:A`; `X1:A`;
                   `Y1:A`; `Z1:A`; `l2:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X3:A`; `Y3:A`; `Z3:A`] RVH_PADD3_SUM_SCALED)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reduction map: primitive representatives with their reductions, the   *)
(* reduced points, the sum, and the homomorphism.                            *)
(* ------------------------------------------------------------------------- *)

(* The facts used below, for coefficients in v and Delta a unit of v.        *)

let RVH_SETUP = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6))
        ==> field K /\ v SUBSET ring_carrier K /\ m SUBSET v /\
            ring_0 K IN m /\
            ring_carrier(subring_generated K v) = v /\
            local_ring(subring_generated K v) /\
            field(quotient_ring (subring_generated K v) m) /\
            ring_homomorphism
             (subring_generated K v,quotient_ring (subring_generated K v) m)
             (ring_coset (subring_generated K v) m) /\
            (!z. z IN v
                 ==> ring_coset (subring_generated K v) m z IN
                     ring_carrier(quotient_ring (subring_generated K v) m)) /\
            (!z. z IN v
                 ==> (ring_coset (subring_generated K v) m z =
                      ring_0(quotient_ring (subring_generated K v) m) <=>
                      z IN m)) /\
            a1 IN ring_carrier K /\ a2 IN ring_carrier K /\
            a3 IN ring_carrier K /\ a4 IN ring_carrier K /\
            a6 IN ring_carrier K /\
            ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
            ~(ec_disc(quotient_ring (subring_generated K v) m,
                      ring_coset (subring_generated K v) m a1,
                      ring_coset (subring_generated K v) m a2,
                      ring_coset (subring_generated K v) m a3,
                      ring_coset (subring_generated K v) m a4,
                      ring_coset (subring_generated K v) m a6) =
              ring_0(quotient_ring (subring_generated K v) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL] THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier K /\ a2 IN ring_carrier K /\
    a3 IN ring_carrier K /\ a4 IN ring_carrier K /\ a6 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC
   `ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6):A)` THEN
  ASM_SIMP_TAC[TWS_VAL_UNIT_EQ] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated K (v:A->bool)`;
                 `quotient_ring (subring_generated K v) (m:A->bool)`;
                 `ring_coset (subring_generated K v) (m:A->bool)`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
  ASM_REWRITE_TAC[RVH_SUBRING_LAWS] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[]);;

(* A point of E(K): a primitive representative (X0,Y0,Z0) on the cubic,      *)
(* with ec_proj K P = l (X0,Y0,Z0); its reduction is a point of the reduced  *)
(* curve with ec_proj = l' (X0~,Y0~,Z0~).                                    *)

let RVH_REP_RED = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 P.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
        P IN ec_points(K,a1,a2,a3,a4,a6)
        ==> ?X0 Y0 Z0 l l'.
              X0 IN v /\ Y0 IN v /\ Z0 IN v /\
              (ring_unit (subring_generated K v) X0 \/
               ring_unit (subring_generated K v) Y0 \/
               ring_unit (subring_generated K v) Z0) /\
              ring_add K (ring_add K (ring_mul K (ring_pow K Y0 2) Z0)
                (ring_mul K a1 (ring_mul K X0 (ring_mul K Y0 Z0))))
                (ring_mul K a3 (ring_mul K Y0 (ring_pow K Z0 2))) =
              ring_add K (ring_pow K X0 3)
                (ring_add K (ring_mul K a2 (ring_mul K (ring_pow K X0 2) Z0))
                  (ring_add K (ring_mul K a4 (ring_mul K X0 (ring_pow K Z0 2)))
                    (ring_mul K a6 (ring_pow K Z0 3)))) /\
              l IN ring_carrier K /\ ~(l = ring_0 K) /\
              ec_proj K P =
              (ring_mul K l X0,ring_mul K l Y0,ring_mul K l Z0) /\
              ec_vreduce K v m P IN
              ec_points(quotient_ring (subring_generated K v) m,
                        ring_coset (subring_generated K v) m a1,
                        ring_coset (subring_generated K v) m a2,
                        ring_coset (subring_generated K v) m a3,
                        ring_coset (subring_generated K v) m a4,
                        ring_coset (subring_generated K v) m a6) /\
              l' IN ring_carrier(quotient_ring (subring_generated K v) m) /\
              ~(l' = ring_0(quotient_ring (subring_generated K v) m)) /\
              ec_proj (quotient_ring (subring_generated K v) m)
                      (ec_vreduce K v m P) =
              (ring_mul (quotient_ring (subring_generated K v) m) l'
                 (ring_coset (subring_generated K v) m X0),
               ring_mul (quotient_ring (subring_generated K v) m) l'
                 (ring_coset (subring_generated K v) m Y0),
               ring_mul (quotient_ring (subring_generated K v) m) l'
                 (ring_coset (subring_generated K v) m Z0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(K,a1,a2,a3,a4,a6) (P:(A#A)option)` ASSUME_TAC THENL
   [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    ONCE_REWRITE_TAC[GSYM IN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `P:(A#A)option`] RVH_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X0:A`; `Y0:A`; `Z0:A`; `l:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(X0:A) IN ring_carrier K /\ Y0 IN ring_carrier K /\ Z0 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add K (ring_add K (ring_mul K (ring_pow K Y0 2) Z0)
      (ring_mul K a1 (ring_mul K X0 (ring_mul K Y0 Z0))))
      (ring_mul K a3 (ring_mul K Y0 (ring_pow K Z0 2))) =
    ring_add K (ring_pow K X0 3)
      (ring_add K (ring_mul K a2 (ring_mul K (ring_pow K X0 2) Z0))
        (ring_add K (ring_mul K a4 (ring_mul K X0 (ring_pow K Z0 2)))
          (ring_mul K a6 (ring_pow K (Z0:A) 3))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `l:A`; `X0:A`; `Y0:A`; `Z0:A`] PFD_PCURVE_SCALE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`K:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `P:(A#A)option`; `ring_mul K l X0:A`;
                   `ring_mul K l Y0:A`; `ring_mul K l Z0:A`]
      PLC_PROJ_CURVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_vreduce K v m P =
    (if ring_coset (subring_generated K v) m Z0 =
        ring_0(quotient_ring (subring_generated K v) m)
     then NONE
     else SOME(ring_div (quotient_ring (subring_generated K v) m)
                 (ring_coset (subring_generated K v) m X0)
                 (ring_coset (subring_generated K v) m Z0),
               ring_div (quotient_ring (subring_generated K v) m)
                 (ring_coset (subring_generated K v) m Y0)
                 (ring_coset (subring_generated K v) m (Z0:A))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `P:(A#A)option`; `l:A`; `X0:A`; `Y0:A`;
                   `Z0:A`] RVH_PT_PROJ_SCALE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RVH_REDUCE_TRIPLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated K v) (m:A->bool)`;
    `ring_coset (subring_generated K v) m (a1:A)`;
    `ring_coset (subring_generated K v) m (a2:A)`;
    `ring_coset (subring_generated K v) m (a3:A)`;
    `ring_coset (subring_generated K v) m (a4:A)`;
    `ring_coset (subring_generated K v) m (a6:A)`;
    `ring_coset (subring_generated K v) m (X0:A)`;
    `ring_coset (subring_generated K v) m (Y0:A)`;
    `ring_coset (subring_generated K v) m (Z0:A)`] RVH_PT_PROJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      ASM_SIMP_TAC[TWS_VAL_UNIT_EQ] THEN CONV_TAC TAUT;
      MP_TAC(ISPECL [`subring_generated K (v:A->bool)`;
                     `quotient_ring (subring_generated K v) (m:A->bool)`;
                     `ring_coset (subring_generated K v) (m:A->bool)`;
                     `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `X0:A`; `Y0:A`; `Z0:A`] PLD_PCURVE_HOM) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED;
                      RING_POW_SUBRING_GENERATED]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `l':A->bool` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`X0:A`; `Y0:A`; `Z0:A`; `l:A`; `l':A->bool`] THEN
  ASM_REWRITE_TAC[]);;

let RVH_VREDUCE_POINTS = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 P.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
        P IN ec_points(K,a1,a2,a3,a4,a6)
        ==> ec_vreduce K v m P IN
            ec_points(quotient_ring (subring_generated K v) m,
                      ring_coset (subring_generated K v) m a1,
                      ring_coset (subring_generated K v) m a2,
                      ring_coset (subring_generated K v) m a3,
                      ring_coset (subring_generated K v) m a4,
                      ring_coset (subring_generated K v) m a6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RVH_REP_RED) THEN SMT_TAC[]);;

(* Reduction commutes with the sum: one of the two laws at the primitive     *)
(* representatives has a unit coordinate (EC_PADD_LOCAL over v); over K it   *)
(* represents P + Q, and its reduction represents the sum of the             *)
(* reductions.                                                               *)

let RVH_VREDUCE_ADD = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 P Q.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
        P IN ec_points(K,a1,a2,a3,a4,a6) /\ Q IN ec_points(K,a1,a2,a3,a4,a6)
        ==> ec_vreduce K v m (ec_add(K,a1,a2,a3,a4,a6) P Q) =
            ec_add(quotient_ring (subring_generated K v) m,
                   ring_coset (subring_generated K v) m a1,
                   ring_coset (subring_generated K v) m a2,
                   ring_coset (subring_generated K v) m a3,
                   ring_coset (subring_generated K v) m a4,
                   ring_coset (subring_generated K v) m a6)
                  (ec_vreduce K v m P) (ec_vreduce K v m Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `P:(A#A)option`] RVH_REP_RED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X1:A`; `Y1:A`; `Z1:A`; `l1:A`; `l1':A->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `Q:(A#A)option`] RVH_REP_RED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X2:A`; `Y2:A`; `Z2:A`; `l2:A`; `l2':A->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(X1:A) IN ring_carrier K /\ Y1 IN ring_carrier K /\
    Z1 IN ring_carrier K /\ X2 IN ring_carrier K /\
    Y2 IN ring_carrier K /\ Z2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?X5 Y5 Z5.
      X5 IN v /\ Y5 IN v /\ Z5 IN v /\
      (ring_unit (subring_generated K v) X5 \/
       ring_unit (subring_generated K v) Y5 \/
       ring_unit (subring_generated K v) Z5) /\
      (ec_padd (K,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X5,Y5,Z5) \/
       ec_padd3 (K,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X5,Y5,Z5)) /\
      (ec_padd (quotient_ring (subring_generated K v) m,
                ring_coset (subring_generated K v) m a1,
                ring_coset (subring_generated K v) m a2,
                ring_coset (subring_generated K v) m a3,
                ring_coset (subring_generated K v) m a4,
                ring_coset (subring_generated K v) m a6)
               (ring_coset (subring_generated K v) m X1,
                ring_coset (subring_generated K v) m Y1,
                ring_coset (subring_generated K v) m Z1)
               (ring_coset (subring_generated K v) m X2,
                ring_coset (subring_generated K v) m Y2,
                ring_coset (subring_generated K v) m Z2) =
       (ring_coset (subring_generated K v) m X5,
        ring_coset (subring_generated K v) m Y5,
        ring_coset (subring_generated K v) m Z5) \/
       ec_padd3 (quotient_ring (subring_generated K v) m,
                 ring_coset (subring_generated K v) m a1,
                 ring_coset (subring_generated K v) m a2,
                 ring_coset (subring_generated K v) m a3,
                 ring_coset (subring_generated K v) m a4,
                 ring_coset (subring_generated K v) m a6)
                (ring_coset (subring_generated K v) m X1,
                 ring_coset (subring_generated K v) m Y1,
                 ring_coset (subring_generated K v) m Z1)
                (ring_coset (subring_generated K v) m X2,
                 ring_coset (subring_generated K v) m Y2,
                 ring_coset (subring_generated K v) m Z2) =
       (ring_coset (subring_generated K v) m X5,
        ring_coset (subring_generated K v) m Y5,
        ring_coset (subring_generated K v) (m:A->bool) Z5))`
  (X_CHOOSE_THEN `X5:A` (X_CHOOSE_THEN `Y5:A` (X_CHOOSE_THEN `Z5:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "u5")
       (CONJUNCTS_THEN2 (LABEL_TAC "K5") (LABEL_TAC "k5")))))))))
  THENL
   [X_CHOOSE_THEN `X3:A` (X_CHOOSE_THEN `Y3:A` (X_CHOOSE_TAC `Z3:A`))
     (ISPEC `ec_padd (K:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2)`
        PLC_TRIPLE) THEN
    X_CHOOSE_THEN `X4:A` (X_CHOOSE_THEN `Y4:A` (X_CHOOSE_TAC `Z4:A`))
     (ISPEC `ec_padd3 (K:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2)`
        PLC_TRIPLE) THEN
    MP_TAC(ISPECL [`subring_generated K (v:A->bool)`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `X1:A`; `Y1:A`; `Z1:A`;
                   `X2:A`; `Y2:A`; `Z2:A`; `X3:A`; `Y3:A`; `Z3:A`]
      PLC_PADD_CARRIER) THEN
    MP_TAC(ISPECL [`subring_generated K (v:A->bool)`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `X1:A`; `Y1:A`; `Z1:A`;
                   `X2:A`; `Y2:A`; `Z2:A`; `X4:A`; `Y4:A`; `Z4:A`]
      PLC_PADD3_CARRIER) THEN
    ASM_REWRITE_TAC[RVH_SUBRING_LAWS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`subring_generated K (v:A->bool)`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `X1:A`; `Y1:A`; `Z1:A`;
                   `X2:A`; `Y2:A`; `Z2:A`; `X3:A`; `Y3:A`; `Z3:A`;
                   `X4:A`; `Y4:A`; `Z4:A`] EC_PADD_LOCAL) THEN
    ASM_REWRITE_TAC[RVH_SUBRING_LAWS; CONJUNCT2 SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`subring_generated K (v:A->bool)`;
                   `quotient_ring (subring_generated K v) (m:A->bool)`;
                   `ring_coset (subring_generated K v) (m:A->bool)`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X3:A`; `Y3:A`; `Z3:A`] EC_PADD_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`subring_generated K (v:A->bool)`;
                   `quotient_ring (subring_generated K v) (m:A->bool)`;
                   `ring_coset (subring_generated K v) (m:A->bool)`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X4:A`; `Y4:A`; `Z4:A`] EC_PADD3_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[RVH_SUBRING_LAWS] THEN DISCH_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT
     `((a \/ b \/ c) ==> g) /\ ((d \/ e \/ f) ==> g)
      ==> (a \/ b \/ c \/ d \/ e \/ f ==> g)`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`X3:A`; `Y3:A`; `Z3:A`];
      MAP_EVERY EXISTS_TAC [`X4:A`; `Y4:A`; `Z4:A`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(X5 IN m /\ Y5 IN m /\ (Z5:A) IN m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`]
      TWS_VAL_UNIT_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> USE_THEN "u5" (MP_TAC o REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(X5 = ring_0 K /\ Y5 = ring_0 K /\ Z5 = ring_0 (K:A ring))`
  ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `~(X5 IN m /\ Y5 IN m /\ (Z5:A) IN m)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `Q:(A#A)option`; `l1:A`; `X1:A`; `Y1:A`;
                 `Z1:A`; `l2:A`; `X2:A`; `Y2:A`; `Z2:A`; `X5:A`; `Y5:A`;
                 `Z5:A`] RVH_LAW_SUM_SCALED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `X5:A`; `Y5:A`;
                 `Z5:A`] RVH_REDUCE_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RVH_LAW_SUM_SCALED THEN
  MAP_EVERY EXISTS_TAC
   [`l1':A->bool`; `ring_coset (subring_generated K v) m (X1:A)`;
    `ring_coset (subring_generated K v) m (Y1:A)`;
    `ring_coset (subring_generated K v) m (Z1:A)`;
    `l2':A->bool`; `ring_coset (subring_generated K v) m (X2:A)`;
    `ring_coset (subring_generated K v) m (Y2:A)`;
    `ring_coset (subring_generated K v) m (Z2:A)`] THEN
  ASM_SIMP_TAC[]);;

(* The target.                                                               *)

let EC_VREDUCE_VALUATION_HOM = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6))
        ==> group_homomorphism
             (ec_group(K,a1,a2,a3,a4,a6),
              ec_group(quotient_ring (subring_generated K v) m,
                       ring_coset (subring_generated K v) m a1,
                       ring_coset (subring_generated K v) m a2,
                       ring_coset (subring_generated K v) m a3,
                       ring_coset (subring_generated K v) m a4,
                       ring_coset (subring_generated K v) m a6))
             (ec_vreduce K v m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  MP_TAC(ISPECL [`K:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated K v) (m:A->bool)`;
    `ring_coset (subring_generated K v) m (a1:A)`;
    `ring_coset (subring_generated K v) m (a2:A)`;
    `ring_coset (subring_generated K v) m (a3:A)`;
    `ring_coset (subring_generated K v) m (a4:A)`;
    `ring_coset (subring_generated K v) m (a6:A)`] EC_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RVH_VREDUCE_POINTS; MATCH_MP_TAC RVH_VREDUCE_ADD] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The addition laws in the Y-chart over a field.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Torsion points: on the group, not 2-torsion for n odd.                    *)
(* ------------------------------------------------------------------------- *)

(* Points of E[n] lie on the group, and the Y-chart coordinates (e0,e2) of   *)
(* a point of E[n] are in the field.                                         *)

let RVL_TORS_POINTS = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n P.
        field K /\
        a1 IN ring_carrier K /\ a2 IN ring_carrier K /\ a3 IN ring_carrier K /\
        a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
        ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
        P IN ec_tors(K,a1,a2,a3,a4,a6) n
        ==> P IN ec_points(K,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `P IN ec_tors(K:A ring,a1,a2,a3,a4,a6) n` THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM; EC_GROUP]);;

let RVL_YCHART_CARRIER = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n R e0 e2.
        R IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        (R = NONE /\ e0 = ring_0 K /\ e2 = ring_0 K \/
         ?x y. R = SOME(x,y) /\ e0 = ring_mul K x (ring_inv K y) /\
               e2 = ring_inv K y)
        ==> e0 IN ring_carrier K /\ e2 IN ring_carrier K`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve; RING_MUL; RING_INV; RING_0]);;

(* A point of E[2] and E[n] with n odd is O.                                 *)

let RVL_TORS_TWO_ODD = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n P.
        field K /\
        a1 IN ring_carrier K /\ a2 IN ring_carrier K /\ a3 IN ring_carrier K /\
        a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
        ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\ ODD n /\
        P IN ec_tors(K,a1,a2,a3,a4,a6) 2 /\ P IN ec_tors(K,a1,a2,a3,a4,a6) n
        ==> P = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_TORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
  MP_TAC(ISPECL [`ec_group(K:A ring,a1,a2,a3,a4,a6)`; `P:(A#A)option`;
                 `2`; `n:num`] GROUP_POW_COPRIME_EQ_ID) THEN
  ASM_REWRITE_TAC[COPRIME_2] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_SIMP_TAC[]);;

(* For a1 = a3 = 0, a point SOME(x,y) of E[n] with n odd has y <> 0.         *)

let RVL_TORS_Y_NONZERO = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n x y.
        field K /\ a1 = ring_0 K /\ a3 = ring_0 K /\
        a2 IN ring_carrier K /\ a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
        ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
        ODD n /\ SOME(x,y) IN ec_tors(K,a1,a2,a3,a4,a6) n
        ==> ~(y = ring_0 K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier (K:A ring) /\
                ec_curve(K,ring_0 K,a2,ring_0 K,a4,a6) (SOME(x,ring_0 K))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,ring_0 K) IN
      ec_tors(K:A ring,ring_0 K,a2,ring_0 K,a4,a6) n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`; `SOME(x:A,ring_0(K:A ring))`]
         RVL_TORS_TWO_ODD) THEN
  ASM_REWRITE_TAC[RING_0; option_DISTINCT] THEN
  MATCH_MP_TAC FPC_TORS2_POINT THEN ASM_REWRITE_TAC[RING_0] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO; RING_0;
               RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The Y-chart triples and the Y-chart coordinates of a sum.                 *)
(* ------------------------------------------------------------------------- *)

(* The Y-chart triple of a point of E[n] (n odd, a1 = a3 = 0) is a scalar    *)
(* multiple of its projective coordinates ec_proj.                           *)

let RVL_YCHART_PROJ = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n P c0 c2 X1 Y1 Z1.
        field K /\ a1 = ring_0 K /\ a3 = ring_0 K /\
        a2 IN ring_carrier K /\ a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
        ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
        ODD n /\ P IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        (P = NONE /\ c0 = ring_0 K /\ c2 = ring_0 K \/
         ?x y. P = SOME(x,y) /\ c0 = ring_mul K x (ring_inv K y) /\
               c2 = ring_inv K y) /\
        ec_proj K P = (X1,Y1,Z1)
        ==> ?l. l IN ring_carrier K /\
                (c0,ring_1 K,c2) =
                (ring_mul K l X1,ring_mul K l Y1,ring_mul K l Z1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_proj; PAIR_EQ]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)))
  THENL
   [EXISTS_TAC `ring_1 K:A` THEN
    SIMP_TAC[RING_1; RING_0; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN ring_carrier (K:A ring) /\ y IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y) IN ec_tors(K:A ring,ring_0 K,a2,ring_0 K,a4,a6) n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`; `x:A`; `y:A`] RVL_TORS_Y_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `ring_inv K y:A` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; RING_MUL_RID; PAIR_EQ] THEN
  ASM_MESON_TAC[RING_MUL_SYM; RING_INV]);;

(* Division identities behind the Y-chart coordinates of a sum.              *)

let RVL_DIV_YCHART = prove
 (`!(K:A ring) X0 Y0 Z0.
        field K /\
        X0 IN ring_carrier K /\ Y0 IN ring_carrier K /\ Z0 IN ring_carrier K /\
        ~(Z0 = ring_0 K) /\ ~(ring_div K Y0 Z0 = ring_0 K)
        ==> X0 = ring_mul K Y0 (ring_mul K (ring_div K X0 Z0)
                                        (ring_inv K (ring_div K Y0 Z0))) /\
            Z0 = ring_mul K Y0 (ring_inv K (ring_div K Y0 Z0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_div K Y0 Z0:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`K:A ring`; `Z0:A`] FIELD_MUL_RINV) THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  SUBGOAL_THEN `ring_inv K (ring_div K Y0 Z0) IN ring_carrier K /\
                ring_inv K Z0 IN ring_carrier (K:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_DIV]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  SPEC_TAC(`ring_inv K (ring_mul K Y0 (ring_inv K Z0)):A`,`w:A`) THEN
  SPEC_TAC(`ring_inv K Z0:A`,`u:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The Y-chart coordinates of a sum R = P + Q in E[n] (n odd, a1 = a3 = 0)   *)
(* from a value (X0,Y0,Z0) of an addition law on the curve: the law is its   *)
(* Y-coordinate times (e0,1,e2).                                             *)

let RVL_SUM_YCHART = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n R e0 e2 X0 Y0 Z0.
        field K /\ a1 = ring_0 K /\ a3 = ring_0 K /\
        a2 IN ring_carrier K /\ a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
        ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
        ODD n /\ R IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        (R = NONE /\ e0 = ring_0 K /\ e2 = ring_0 K \/
         ?x y. R = SOME(x,y) /\ e0 = ring_mul K x (ring_inv K y) /\
               e2 = ring_inv K y) /\
        X0 IN ring_carrier K /\ Y0 IN ring_carrier K /\ Z0 IN ring_carrier K /\
        ring_add K (ring_add K (ring_mul K (ring_pow K Y0 2) Z0)
                       (ring_mul K a1 (ring_mul K X0 (ring_mul K Y0 Z0))))
          (ring_mul K a3 (ring_mul K Y0 (ring_pow K Z0 2))) =
        ring_add K (ring_pow K X0 3)
          (ring_add K (ring_mul K a2 (ring_mul K (ring_pow K X0 2) Z0))
            (ring_add K (ring_mul K a4 (ring_mul K X0 (ring_pow K Z0 2)))
                      (ring_mul K a6 (ring_pow K Z0 3)))) /\
        (~(X0 = ring_0 K /\ Y0 = ring_0 K /\ Z0 = ring_0 K)
         ==> R = (if Z0 = ring_0 K then NONE
                  else SOME(ring_div K X0 Z0,ring_div K Y0 Z0)))
        ==> X0 = ring_mul K Y0 e0 /\ Z0 = ring_mul K Y0 e2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`; `R:(A#A)option`; `e0:A`; `e2:A`]
         RVL_YCHART_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `X0 = ring_0 K /\ Y0 = ring_0 K /\ Z0 = ring_0 (K:A ring)`
  THENL [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `Z0 = ring_0 (K:A ring)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)))
  THENL
   [SUBGOAL_THEN `X0 = ring_0 (K:A ring)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`K:A ring`; `X0:A`; `3`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    MATCH_MP_TAC RVL_DIV_YCHART THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RVL_TORS_Y_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`; `a6:A`; `n:num`;
      `ring_div K X0 Z0:A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Any bihomogeneous law representing the sum, then the two laws.            *)
(* ------------------------------------------------------------------------- *)

(* A law of bidegree (2,2) whose value at (ec_proj P, ec_proj Q) is on the   *)
(* curve and represents P + Q where nonzero is, at the Y-chart triples of    *)
(* P, Q in E[n] (n odd, a1 = a3 = 0), its Y-coordinate times the Y-chart     *)
(* coordinates (e0,1,e2) of P + Q.                                           *)

let RVL_LAW_GEN = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n (law:A#A#A->A#A#A->A#A#A)
    P Q c0 c2 d0 d2 e0 e2 X3 Y3 Z3.
        field K /\ a1 = ring_0 K /\ a3 = ring_0 K /\
        a2 IN ring_carrier K /\ a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
        ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
        ODD n /\ P IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        Q IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        (P = NONE /\ c0 = ring_0 K /\ c2 = ring_0 K \/
         ?x y. P = SOME(x,y) /\ c0 = ring_mul K x (ring_inv K y) /\
               c2 = ring_inv K y) /\
        (Q = NONE /\ d0 = ring_0 K /\ d2 = ring_0 K \/
         ?x y. Q = SOME(x,y) /\ d0 = ring_mul K x (ring_inv K y) /\
               d2 = ring_inv K y) /\
        (ec_add(K,a1,a2,a3,a4,a6) P Q = NONE /\
         e0 = ring_0 K /\ e2 = ring_0 K \/
         ?x y. ec_add(K,a1,a2,a3,a4,a6) P Q = SOME(x,y) /\
               e0 = ring_mul K x (ring_inv K y) /\ e2 = ring_inv K y) /\
        (!X1 Y1 Z1 X2 Y2 Z2 l m X0 Y0 Z0.
           X1 IN ring_carrier K /\ Y1 IN ring_carrier K /\
           Z1 IN ring_carrier K /\ X2 IN ring_carrier K /\
           Y2 IN ring_carrier K /\ Z2 IN ring_carrier K /\
           l IN ring_carrier K /\ m IN ring_carrier K /\
           law (X1,Y1,Z1) (X2,Y2,Z2) = (X0,Y0,Z0)
           ==> law (ring_mul K l X1,ring_mul K l Y1,ring_mul K l Z1)
                   (ring_mul K m X2,ring_mul K m Y2,ring_mul K m Z2) =
               (ring_mul K (ring_pow K (ring_mul K l m) 2) X0,
                ring_mul K (ring_pow K (ring_mul K l m) 2) Y0,
                ring_mul K (ring_pow K (ring_mul K l m) 2) Z0)) /\
        (!X0 Y0 Z0.
           law (ec_proj K P) (ec_proj K Q) = (X0,Y0,Z0)
           ==> X0 IN ring_carrier K /\ Y0 IN ring_carrier K /\
               Z0 IN ring_carrier K /\
               ring_add K
                (ring_add K (ring_mul K (ring_pow K Y0 2) Z0)
                  (ring_mul K a1 (ring_mul K X0 (ring_mul K Y0 Z0))))
                (ring_mul K a3 (ring_mul K Y0 (ring_pow K Z0 2))) =
               ring_add K (ring_pow K X0 3)
                (ring_add K (ring_mul K a2 (ring_mul K (ring_pow K X0 2) Z0))
                  (ring_add K
                    (ring_mul K a4 (ring_mul K X0 (ring_pow K Z0 2)))
                    (ring_mul K a6 (ring_pow K Z0 3)))) /\
               (~(X0 = ring_0 K /\ Y0 = ring_0 K /\ Z0 = ring_0 K)
                ==> ec_add(K,a1,a2,a3,a4,a6) P Q =
                    (if Z0 = ring_0 K then NONE
                     else SOME(ring_div K X0 Z0,ring_div K Y0 Z0)))) /\
        law (c0,ring_1 K,c2) (d0,ring_1 K,d2) = (X3,Y3,Z3)
        ==> X3 = ring_mul K Y3 e0 /\ Z3 = ring_mul K Y3 e2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  FIRST_X_ASSUM(LABEL_TAC "val" o
    check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
  FIRST_X_ASSUM(LABEL_TAC "hom" o
    check (fun th -> length(fst(strip_forall(concl th))) = 11)) THEN
  FIRST_X_ASSUM(LABEL_TAC "law" o
    check (fun th -> rand(concl th) = `(X3:A,Y3:A,Z3:A)`)) THEN
  SUBGOAL_THEN `ring_0 K IN ring_carrier (K:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(K,ring_0 K,a2,ring_0 K,a4,a6) P Q IN
    ec_tors(K:A ring,ring_0 K,a2,ring_0 K,a4,a6) n /\
    P IN ec_points(K,ring_0 K,a2,ring_0 K,a4,a6) /\
    Q IN ec_points(K,ring_0 K,a2,ring_0 K,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC STL_TORS_ADD; MATCH_MP_TAC RVL_TORS_POINTS THEN
      EXISTS_TAC `n:num`; MATCH_MP_TAC RVL_TORS_POINTS THEN
      EXISTS_TAC `n:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`;
                 `ec_add(K:A ring,ring_0 K,a2,ring_0 K,a4,a6) P Q`;
                 `e0:A`; `e2:A`] RVL_YCHART_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_CHOOSE_THEN `X1:A` (X_CHOOSE_THEN `Y1:A` (X_CHOOSE_THEN `Z1:A`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
   (ISPEC `ec_proj K (P:(A#A)option)` PLC_TRIPLE) THEN
  X_CHOOSE_THEN `X2:A` (X_CHOOSE_THEN `Y2:A` (X_CHOOSE_THEN `Z2:A`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
   (ISPEC `ec_proj K (Q:(A#A)option)` PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `P:(A#A)option`; `X1:A`; `Y1:A`; `Z1:A`]
         PLC_PROJ_CURVE) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `Q:(A#A)option`; `X2:A`; `Y2:A`; `Z2:A`]
         PLC_PROJ_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`; `P:(A#A)option`; `c0:A`; `c2:A`;
                 `X1:A`; `Y1:A`; `Z1:A`] RVL_YCHART_PROJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`; `Q:(A#A)option`; `d0:A`; `d2:A`;
                 `X2:A`; `Y2:A`; `Z2:A`] RVL_YCHART_PROJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
  X_CHOOSE_THEN `X0:A` (X_CHOOSE_THEN `Y0:A` (X_CHOOSE_TAC `Z0:A`))
   (ISPEC `(law:A#A#A->A#A#A->A#A#A) (X1,Y1,Z1) (X2,Y2,Z2)` PLC_TRIPLE) THEN
  SUBGOAL_THEN
   `(X3:A,Y3:A,Z3:A) =
    (ring_mul K (ring_pow K (ring_mul K l m) 2) X0,
     ring_mul K (ring_pow K (ring_mul K l m) 2) Y0,
     ring_mul K (ring_pow K (ring_mul K l m) 2) Z0)`
  MP_TAC THENL
   [REMOVE_THEN "law" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "hom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)] THEN
  REMOVE_THEN "val" (MP_TAC o SPECL [`X0:A`; `Y0:A`; `Z0:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`;
                 `ec_add(K:A ring,ring_0 K,a2,ring_0 K,a4,a6) P Q`;
                 `e0:A`; `e2:A`; `X0:A`; `Y0:A`; `Z0:A`] RVL_SUM_YCHART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  CONJ_TAC THEN RING_TAC);;

(* The target: both laws at the Y-chart triples.                             *)

let EC_YCHART_LAWS = prove
 (`!(K:A ring) a1 a2 a3 a4 a6 n P Q c0 c2 d0 d2 e0 e2 X3 Y3 Z3 X4 Y4 Z4.
        field K /\ a1 = ring_0 K /\ a3 = ring_0 K /\
        a2 IN ring_carrier K /\ a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
        ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
        ODD n /\ P IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        Q IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        (P = NONE /\ c0 = ring_0 K /\ c2 = ring_0 K \/
         ?x y. P = SOME(x,y) /\ c0 = ring_mul K x (ring_inv K y) /\
               c2 = ring_inv K y) /\
        (Q = NONE /\ d0 = ring_0 K /\ d2 = ring_0 K \/
         ?x y. Q = SOME(x,y) /\ d0 = ring_mul K x (ring_inv K y) /\
               d2 = ring_inv K y) /\
        (ec_add(K,a1,a2,a3,a4,a6) P Q = NONE /\
         e0 = ring_0 K /\ e2 = ring_0 K \/
         ?x y. ec_add(K,a1,a2,a3,a4,a6) P Q = SOME(x,y) /\
               e0 = ring_mul K x (ring_inv K y) /\ e2 = ring_inv K y) /\
        ec_padd (K,a1,a2,a3,a4,a6) (c0,ring_1 K,c2) (d0,ring_1 K,d2) =
        (X3,Y3,Z3) /\
        ec_padd3 (K,a1,a2,a3,a4,a6) (c0,ring_1 K,c2) (d0,ring_1 K,d2) =
        (X4,Y4,Z4)
        ==> X3 = ring_mul K Y3 e0 /\ Z3 = ring_mul K Y3 e2 /\
            X4 = ring_mul K Y4 e0 /\ Z4 = ring_mul K Y4 e2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `ring_0 K IN ring_carrier (K:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `P IN ec_points(K:A ring,ring_0 K,a2,ring_0 K,a4,a6) /\
    Q IN ec_points(K,ring_0 K,a2,ring_0 K,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RVL_TORS_POINTS THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `n:num`;
                   `ec_padd(K:A ring,ring_0 K,a2,ring_0 K,a4,a6)`;
                   `P:(A#A)option`; `Q:(A#A)option`; `c0:A`; `c2:A`;
                   `d0:A`; `d2:A`; `e0:A`; `e2:A`; `X3:A`; `Y3:A`; `Z3:A`]
           RVL_LAW_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_PADD_HOMOGENEOUS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`X0:A`; `Y0:A`; `Z0:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `P:(A#A)option`; `Q:(A#A)option`;
                   `X0:A`; `Y0:A`; `Z0:A`] EC_PADD_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_CHOOSE_THEN `X1:A` (X_CHOOSE_THEN `Y1:A` (X_CHOOSE_THEN `Z1:A`
     (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
     (ISPEC `ec_proj K (P:(A#A)option)` PLC_TRIPLE) THEN
    X_CHOOSE_THEN `X2:A` (X_CHOOSE_THEN `Y2:A` (X_CHOOSE_THEN `Z2:A`
     (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
     (ISPEC `ec_proj K (Q:(A#A)option)` PLC_TRIPLE) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `P:(A#A)option`; `X1:A`; `Y1:A`; `Z1:A`]
           PLC_PROJ_CURVE) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `Q:(A#A)option`; `X2:A`; `Y2:A`; `Z2:A`]
           PLC_PROJ_CURVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X0:A`; `Y0:A`; `Z0:A`] PLC_PADD_CARRIER) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X0:A`; `Y0:A`; `Z0:A`] EC_PADD_PCURVE) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `n:num`;
                   `ec_padd3(K:A ring,ring_0 K,a2,ring_0 K,a4,a6)`;
                   `P:(A#A)option`; `Q:(A#A)option`; `c0:A`; `c2:A`;
                   `d0:A`; `d2:A`; `e0:A`; `e2:A`; `X4:A`; `Y4:A`; `Z4:A`]
           RVL_LAW_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_PADD3_HOMOGENEOUS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`X0:A`; `Y0:A`; `Z0:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `P:(A#A)option`; `Q:(A#A)option`;
                   `X0:A`; `Y0:A`; `Z0:A`] EC_PADD3_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_CHOOSE_THEN `X1:A` (X_CHOOSE_THEN `Y1:A` (X_CHOOSE_THEN `Z1:A`
     (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
     (ISPEC `ec_proj K (P:(A#A)option)` PLC_TRIPLE) THEN
    X_CHOOSE_THEN `X2:A` (X_CHOOSE_THEN `Y2:A` (X_CHOOSE_THEN `Z2:A`
     (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
     (ISPEC `ec_proj K (Q:(A#A)option)` PLC_TRIPLE) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `P:(A#A)option`; `X1:A`; `Y1:A`; `Z1:A`]
           PLC_PROJ_CURVE) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `Q:(A#A)option`; `X2:A`; `Y2:A`; `Z2:A`]
           PLC_PROJ_CURVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X0:A`; `Y0:A`; `Z0:A`] PLC_PADD3_CARRIER) THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                   `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X0:A`; `Y0:A`; `Z0:A`] EC_PADD3_PCURVE_FIELD) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality of the Y-chart coordinates; the covering.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Odd torsion is not 2-torsion, the two cases of a curve point at a         *)
(* valuation subring, and the laws over subring_generated.                   *)
(* ------------------------------------------------------------------------- *)

let RVT_GROUP_POW_ODD = prove
 (`!G (x:A) k.
        x IN group_carrier G /\ group_mul G x x = group_id G
        ==> group_pow G x (SUC(2 * k)) = x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_pow; GROUP_POW_MUL; GROUP_POW_2; GROUP_POW_ID;
               GROUP_MUL_RID]);;

let RVT_CURVE_CASES = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 x y.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        a1 = ring_0 K /\ a3 = ring_0 K /\ a2 IN v /\ a4 IN v /\ a6 IN v /\
        ec_curve(K,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> x IN v /\ y IN v \/
            ~(x IN v) /\ ~(y = ring_0 K) /\
            ring_mul K x (ring_inv K y) IN m /\ ring_inv K y IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0 K IN (v:A->bool)` ASSUME_TAC THENL
   [MRA_MEM_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
    MATCH_MP_TAC MRA_VAL_SQ THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL;
                 RING_POW; RING_0] THEN
    DISCH_THEN SUBST1_TAC THEN MRA_MEM_TAC;
    MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 K:A`;
                   `a2:A`; `ring_0 K:A`; `a4:A`; `a6:A`; `x:A`; `y:A`]
      TVR_SMALL) THEN
    ASM_REWRITE_TAC[ring_div] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let RVT_LAWS_SUBRING = prove
 (`!(K:A ring) s a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2.
        ec_padd (subring_generated K s,a1,a2,a3,a4,a6)
                (X1,Y1,Z1) (X2,Y2,Z2) =
        ec_padd (K,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) /\
        ec_padd3 (subring_generated K s,a1,a2,a3,a4,a6)
                 (X1,Y1,Z1) (X2,Y2,Z2) =
        ec_padd3 (K,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) /\
        ec_disc(subring_generated K s,a1,a2,a3,a4,a6) =
        ec_disc(K,a1,a2,a3,a4,a6)`,
  REWRITE_TAC[ec_padd; ec_ppolar; ec_padd3; ec_disc; ec_b2; ec_b4; ec_b6;
              ec_b8; CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              RING_OF_INT_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The reduced curve, reduction of torsion, and integrality.                 *)
(* ------------------------------------------------------------------------- *)

let RVT_TORS_POINTS = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 n P.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_tors(f,a1,a2,a3,a4,a6) n
        ==> P IN ec_points(f,a1,a2,a3,a4,a6) /\
            ec_curve(f,a1,a2,a3,a4,a6) P /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) P n = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[IN] THEN
  ASM_SIMP_TAC[EC_POINTS_NONSINGULAR; ec_nonsingular]);;

(* The residue field and the reduced curve. *)

let RVT_RESIDUE = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6))
        ==> a1 IN ring_carrier K /\ a2 IN ring_carrier K /\
            a3 IN ring_carrier K /\ a4 IN ring_carrier K /\
            a6 IN ring_carrier K /\
            ~(ec_disc(K,a1,a2,a3,a4,a6) = ring_0 K) /\
            field(quotient_ring (subring_generated K v) m) /\
            ring_homomorphism
             (subring_generated K v,quotient_ring (subring_generated K v) m)
             (ring_coset (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m (ring_0 K) =
            ring_0(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m (ring_1 K) =
            ring_1(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a1 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a2 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a3 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a4 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a6 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ~(ec_disc(quotient_ring (subring_generated K v) m,
                      ring_coset (subring_generated K v) m a1,
                      ring_coset (subring_generated K v) m a2,
                      ring_coset (subring_generated K v) m a3,
                      ring_coset (subring_generated K v) m a4,
                      ring_coset (subring_generated K v) m a6) =
              ring_0(quotient_ring (subring_generated K v) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_unit (subring_generated K v) (ec_disc(K:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier K /\ a2 IN ring_carrier K /\ a3 IN ring_carrier K /\
    a4 IN ring_carrier K /\ (a6:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 K IN (v:A->bool) /\ ring_1 K IN v` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated K v) m (ring_1 K) =
    ring_1(quotient_ring (subring_generated K v) (m:A->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(quotient_ring (subring_generated K v) m,
            ring_coset (subring_generated K v) m a1,
            ring_coset (subring_generated K v) m a2,
            ring_coset (subring_generated K v) m a3,
            ring_coset (subring_generated K v) m a4,
            ring_coset (subring_generated K v) m a6) =
    ring_coset (subring_generated K v) m (ec_disc(K:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (K:A ring) v`;
                   `quotient_ring (subring_generated (K:A ring) v) m`;
                   `ring_coset (subring_generated (K:A ring) v) m`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[RVT_LAWS_SUBRING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* Reduction maps E[n] to E~[n] (from the homomorphism). *)

let RVT_VREDUCE_TORS = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 n P.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
        P IN ec_tors(K,a1,a2,a3,a4,a6) n
        ==> ec_vreduce K v m P IN
            ec_tors(quotient_ring (subring_generated K v) m,
                    ring_coset (subring_generated K v) m a1,
                    ring_coset (subring_generated K v) m a2,
                    ring_coset (subring_generated K v) m a3,
                    ring_coset (subring_generated K v) m a4,
                    ring_coset (subring_generated K v) m a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] EC_VREDUCE_VALUATION_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] RVT_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(P:(A#A)option) IN ec_tors(K,a1,a2,a3,a4,a6) n` THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN(MP_TAC o SPECL [`P:(A#A)option`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[]]);;

(* The same for a1 = a3 = 0, with the reduced coefficients normalized. *)

let RVT_RESIDUE0 = prove
 (`!(K:A ring) v m a2 a4 a6.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a2 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v)
                  (ec_disc(K,ring_0 K,a2,ring_0 K,a4,a6))
        ==> ring_0 K IN v /\ ring_1 K IN v /\
            a2 IN ring_carrier K /\ a4 IN ring_carrier K /\
            a6 IN ring_carrier K /\
            ~(ec_disc(K,ring_0 K,a2,ring_0 K,a4,a6) = ring_0 K) /\
            field(quotient_ring (subring_generated K v) m) /\
            ring_homomorphism
             (subring_generated K v,quotient_ring (subring_generated K v) m)
             (ring_coset (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m (ring_0 K) =
            ring_0(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m (ring_1 K) =
            ring_1(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a2 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a4 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ring_coset (subring_generated K v) m a6 IN
            ring_carrier(quotient_ring (subring_generated K v) m) /\
            ~(ec_disc(quotient_ring (subring_generated K v) m,
                      ring_0(quotient_ring (subring_generated K v) m),
                      ring_coset (subring_generated K v) m a2,
                      ring_0(quotient_ring (subring_generated K v) m),
                      ring_coset (subring_generated K v) m a4,
                      ring_coset (subring_generated K v) m a6) =
              ring_0(quotient_ring (subring_generated K v) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0 K IN (v:A->bool) /\ ring_1 K IN v` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[valuation_subring; IN_SUBRING_0; IN_SUBRING_1];
         ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 K:A`; `a2:A`;
                 `ring_0 K:A`; `a4:A`; `a6:A`] RVT_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && free_in `ring_0(K:A ring)` (lhs(concl th)))) THEN
  ASM_REWRITE_TAC[]);;

let RVT_VREDUCE_TORS0 = prove
 (`!(K:A ring) v m a2 a4 a6 n P.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a2 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v)
                  (ec_disc(K,ring_0 K,a2,ring_0 K,a4,a6)) /\
        P IN ec_tors(K,ring_0 K,a2,ring_0 K,a4,a6) n
        ==> ec_vreduce K v m P IN
            ec_tors(quotient_ring (subring_generated K v) m,
                    ring_0(quotient_ring (subring_generated K v) m),
                    ring_coset (subring_generated K v) m a2,
                    ring_0(quotient_ring (subring_generated K v) m),
                    ring_coset (subring_generated K v) m a4,
                    ring_coset (subring_generated K v) m a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a2:A`; `a4:A`;
                 `a6:A`] RVT_RESIDUE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && free_in `ring_0(K:A ring)` (lhs(concl th)))) THEN
  MATCH_MP_TAC RVT_VREDUCE_TORS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The first target: the Y-chart coordinates of a point of E[n] are         *)
(* integral.                                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_YCHART_TORSION_INTEGRAL = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 n x y.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a1 = ring_0 K /\ a3 = ring_0 K /\ a2 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
        ODD n /\ SOME(x,y) IN ec_tors(K,a1,a2,a3,a4,a6) n
        ==> ~(y = ring_0 K) /\ ring_mul K x (ring_inv K y) IN v /\
            ring_inv K y IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a2:A`; `a4:A`;
                 `a6:A`] RVT_RESIDUE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`;
                 `a6:A`; `n:num`; `x:A`; `y:A`] RVL_TORS_Y_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 K:A`; `a2:A`;
                 `ring_0 K:A`; `a4:A`; `a6:A`; `x:A`; `y:A`]
    RVT_CURVE_CASES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `SOME(x:A,y:A) IN ec_tors(K,ring_0 K,a2,ring_0 K,a4,a6) n` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL [ALL_TAC; CONJ_TAC THEN MRA_MEM_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a2:A`; `a4:A`;
                 `a6:A`; `n:num`; `SOME(x:A,y:A)`] RVT_VREDUCE_TORS0) THEN
  ASM_REWRITE_TAC[ec_vreduce] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated K v) (m:A->bool)`;
    `ring_0(quotient_ring (subring_generated K v) (m:A->bool))`;
    `ring_coset (subring_generated K v) (m:A->bool) a2`;
    `ring_0(quotient_ring (subring_generated K v) (m:A->bool))`;
    `ring_coset (subring_generated K v) (m:A->bool) a4`;
    `ring_coset (subring_generated K v) (m:A->bool) a6`; `n:num`;
    `ring_coset (subring_generated K v) (m:A->bool) x`;
    `ring_coset (subring_generated K v) (m:A->bool) y`]
    RVL_TORS_Y_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `y:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MRA_MEM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a Y-chart triple is a unit multiple of the projective    *)
(* coordinates of the reduced point.                                         *)
(* ------------------------------------------------------------------------- *)

let RVT_YCHART_REP = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 n P c0 c2 X0 Y0 Z0.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a1 = ring_0 K /\ a3 = ring_0 K /\ a2 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
        ODD n /\ P IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        (P = NONE /\ c0 = ring_0 K /\ c2 = ring_0 K \/
         ?x y. P = SOME(x,y) /\ c0 = ring_mul K x (ring_inv K y) /\
               c2 = ring_inv K y) /\
        ec_proj (quotient_ring (subring_generated K v) m)
                (ec_vreduce K v m P) = (X0,Y0,Z0)
        ==> c0 IN v /\ c2 IN v /\
            ?l. l IN ring_carrier(quotient_ring (subring_generated K v) m) /\
                ~(l = ring_0(quotient_ring (subring_generated K v) m)) /\
                (ring_coset (subring_generated K v) m c0,
                 ring_coset (subring_generated K v) m (ring_1 K),
                 ring_coset (subring_generated K v) m c2) =
                (ring_mul (quotient_ring (subring_generated K v) m) l X0,
                 ring_mul (quotient_ring (subring_generated K v) m) l Y0,
                 ring_mul (quotient_ring (subring_generated K v) m) l Z0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a2:A`; `a4:A`;
                 `a6:A`] RVT_RESIDUE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o butlast o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!x y. x IN v /\ y IN v
          ==> ring_coset (subring_generated K v) m (ring_mul K x y) =
              ring_mul (quotient_ring (subring_generated K v) m)
               (ring_coset (subring_generated K v) m x)
               (ring_coset (subring_generated K v) (m:A->bool) y)`
  (LABEL_TAC "hmul") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `k = quotient_ring (subring_generated K v) (m:A->bool)` THEN
  ABBREV_TAC `h = ring_coset (subring_generated K v) (m:A->bool)` THEN
  REWRITE_TAC[PAIR_EQ] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (is_disj o concl)) THENL
   [DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_pair(rhs(concl th)))) THEN
    REWRITE_TAC[ec_vreduce; ec_proj; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1 k:A->bool` THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_0; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
    (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC))) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 K:A`; `a2:A`;
                 `ring_0 K:A`; `a4:A`; `a6:A`; `n:num`; `x:A`; `y:A`]
    EC_YCHART_TORSION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve(K,ring_0 K,a2,ring_0 K,a4,a6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN ec_tors(K,ring_0 K,a2,ring_0 K,a4,a6) n` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier K /\ y IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(K,ring_0 K,a2,ring_0 K,a4,a6) (SOME(x:A,y:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 K:A`; `a2:A`;
                 `ring_0 K:A`; `a4:A`; `a6:A`; `x:A`; `y:A`]
    RVT_CURVE_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_pair(rhs(concl th)))) THEN
  ASM_REWRITE_TAC[ec_vreduce; ec_proj; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THENL
   [ALL_TAC;
    EXISTS_TAC `ring_1 k:A->bool` THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_0; RING_1; FIELD_NONTRIVIAL]] THEN
  SUBGOAL_THEN `~(ring_inv K y IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 K IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:A ring`; `y:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MRA_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((h:A->A->bool) (ring_inv K y)) (h y) = ring_1 k`
  ASSUME_TAC THENL
   [USE_THEN "hmul" (MP_TAC o SPECL [`ring_inv K y:A`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`K:A ring`; `y:A`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(h:A->A->bool) (ring_inv K y)` THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN
  USE_THEN "hmul" (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over a field, a nonzero value of either law at two points of E[n]         *)
(* (n odd) has a nonzero Y-coordinate.                                       *)
(* ------------------------------------------------------------------------- *)

let RVT_TRIPLE_Y = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 n X0 Y0 Z0.
        field f /\ a1 = ring_0 f /\ a3 = ring_0 f /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ODD n /\
        X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\ Z0 IN ring_carrier f /\
        ~(X0 = ring_0 f /\ Y0 = ring_0 f /\ Z0 = ring_0 f) /\
        ring_add f (ring_add f (ring_mul f (ring_pow f Y0 2) Z0)
                       (ring_mul f a1 (ring_mul f X0 (ring_mul f Y0 Z0))))
          (ring_mul f a3 (ring_mul f Y0 (ring_pow f Z0 2))) =
        ring_add f (ring_pow f X0 3)
          (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X0 2) Z0))
            (ring_add f (ring_mul f a4 (ring_mul f X0 (ring_pow f Z0 2)))
                      (ring_mul f a6 (ring_pow f Z0 3)))) /\
        (if Z0 = ring_0 f then NONE
         else SOME(ring_div f X0 Z0,ring_div f Y0 Z0)) IN
        ec_tors(f,a1,a2,a3,a4,a6) n
        ==> ~(Y0 = ring_0 f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  ASM_CASES_TAC `Z0:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `X0:A = ring_0 f` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `X0:A`; `3`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      UNDISCH_TAC
       `~(ring_0 f = ring_0 f /\ Y0 = ring_0 (f:A ring) /\
          ring_0 f = ring_0 f)` THEN
      REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(lhand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                   `a6:A`; `n:num`; `ring_div f X0 Z0:A`;
                   `ring_div f Y0 Z0:A`] RVL_TORS_Y_NONZERO) THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0]]);;

let RVT_LAWS_Y = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 n P Q X3 Y3 Z3 X4 Y4 Z4.
        field f /\ a1 = ring_0 f /\ a3 = ring_0 f /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ODD n /\ P IN ec_tors(f,a1,a2,a3,a4,a6) n /\
        Q IN ec_tors(f,a1,a2,a3,a4,a6) n /\
        ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) =
        (X3,Y3,Z3) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) =
        (X4,Y4,Z4)
        ==> ~(Y3 = ring_0 f) \/ ~(Y4 = ring_0 f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN `ring_0 f IN ring_carrier(f:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `n:num`; `P:(A#A)option`] RVT_TORS_POINTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `n:num`; `Q:(A#A)option`] RVT_TORS_POINTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
    EC_TORSION_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_CHOOSE_THEN `X1:A` (X_CHOOSE_THEN `Y1:A` (X_CHOOSE_THEN `Z1:A`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
   (ISPEC `ec_proj f (P:(A#A)option)` PLC_TRIPLE) THEN
  X_CHOOSE_THEN `X2:A` (X_CHOOSE_THEN `Y2:A` (X_CHOOSE_THEN `Z2:A`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
   (ISPEC `ec_proj f (Q:(A#A)option)` PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `P:(A#A)option`; `X1:A`; `Y1:A`; `Z1:A`]
    PLC_PROJ_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `Q:(A#A)option`; `X2:A`; `Y2:A`; `Z2:A`]
    PLC_PROJ_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] PLC_PADD3_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] EC_PADD_PCURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] EC_PADD3_PCURVE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `P:(A#A)option`; `Q:(A#A)option`]
    EC_PADD_COMPLETE) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                   `a6:A`; `P:(A#A)option`; `Q:(A#A)option`; `X3:A`; `Y3:A`;
                   `Z3:A`] EC_PADD_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RVT_TRIPLE_Y THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`; `a6:A`; `n:num`;
      `X3:A`; `Z3:A`];
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                   `a6:A`; `P:(A#A)option`; `Q:(A#A)option`; `X4:A`; `Y4:A`;
                   `Z4:A`] EC_PADD3_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RVT_TRIPLE_Y THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`; `a6:A`; `n:num`;
      `X4:A`; `Z4:A`]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_cond(rhs(concl th)))) THEN
  ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Units from the residue field, and the covering.                           *)
(* ------------------------------------------------------------------------- *)

let RVT_UNIT_RESIDUE = prove
 (`!(K:A ring) v m z.
        valuation_subring K v /\ maximal_ideal (subring_generated K v) m /\
        z IN v /\
        ~(ring_coset (subring_generated K v) m z =
          ring_0(quotient_ring (subring_generated K v) m))
        ==> ring_unit (subring_generated K v) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(z IN (m:A->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN
  MATCH_MP_TAC ZCC_VAL_UNIT THEN EXISTS_TAC `m:A->bool` THEN
  ASM_REWRITE_TAC[]);;

let RVT_SCALE_NZ = prove
 (`!(f:A ring) l1 l2 w.
        field f /\ l1 IN ring_carrier f /\ l2 IN ring_carrier f /\
        w IN ring_carrier f /\ ~(l1 = ring_0 f) /\ ~(l2 = ring_0 f) /\
        ~(w = ring_0 f)
        ==> ~(ring_mul f (ring_pow f (ring_mul f l1 l2) 2) w = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_mul f l1 l2 IN ring_carrier(f:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f (ring_mul f l1 l2) 2 IN ring_carrier(f:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The second target: the covering.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_YCHART_COVERING = prove
 (`!(K:A ring) v m a1 a2 a3 a4 a6 n P Q c0 c2 d0 d2 X3 Y3 Z3 X4 Y4 Z4.
        field K /\ valuation_subring K v /\
        maximal_ideal (subring_generated K v) m /\
        a1 = ring_0 K /\ a3 = ring_0 K /\ a2 IN v /\ a4 IN v /\ a6 IN v /\
        ring_unit (subring_generated K v) (ec_disc(K,a1,a2,a3,a4,a6)) /\
        ODD n /\ P IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        Q IN ec_tors(K,a1,a2,a3,a4,a6) n /\
        (P = NONE /\ c0 = ring_0 K /\ c2 = ring_0 K \/
         ?x y. P = SOME(x,y) /\ c0 = ring_mul K x (ring_inv K y) /\
               c2 = ring_inv K y) /\
        (Q = NONE /\ d0 = ring_0 K /\ d2 = ring_0 K \/
         ?x y. Q = SOME(x,y) /\ d0 = ring_mul K x (ring_inv K y) /\
               d2 = ring_inv K y) /\
        ec_padd (K,a1,a2,a3,a4,a6) (c0,ring_1 K,c2) (d0,ring_1 K,d2) =
        (X3,Y3,Z3) /\
        ec_padd3 (K,a1,a2,a3,a4,a6) (c0,ring_1 K,c2) (d0,ring_1 K,d2) =
        (X4,Y4,Z4)
        ==> ring_unit (subring_generated K v) Y3 \/
            ring_unit (subring_generated K v) Y4`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a2:A`; `a4:A`;
                 `a6:A`] RVT_RESIDUE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_CHOOSE_THEN `X1:A->bool` (X_CHOOSE_THEN `Y1:A->bool`
    (X_CHOOSE_TAC `Z1:A->bool`))
   (ISPEC `ec_proj (quotient_ring (subring_generated K v) m)
             (ec_vreduce K v m (P:(A#A)option))` PLC_TRIPLE) THEN
  X_CHOOSE_THEN `X2:A->bool` (X_CHOOSE_THEN `Y2:A->bool`
    (X_CHOOSE_TAC `Z2:A->bool`))
   (ISPEC `ec_proj (quotient_ring (subring_generated K v) m)
             (ec_vreduce K v m (Q:(A#A)option))` PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 K:A`; `a2:A`;
                 `ring_0 K:A`; `a4:A`; `a6:A`; `n:num`; `P:(A#A)option`;
                 `c0:A`; `c2:A`; `X1:A->bool`; `Y1:A->bool`; `Z1:A->bool`]
    RVT_YCHART_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `l1:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r1")))))) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 K:A`; `a2:A`;
                 `ring_0 K:A`; `a4:A`; `a6:A`; `n:num`; `Q:(A#A)option`;
                 `d0:A`; `d2:A`; `X2:A->bool`; `Y2:A->bool`; `Z2:A->bool`]
    RVT_YCHART_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `l2:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r2")))))) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a2:A`; `a4:A`;
                 `a6:A`; `n:num`; `P:(A#A)option`] RVT_VREDUCE_TORS0) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->bool`; `m:A->bool`; `a2:A`; `a4:A`;
                 `a6:A`; `n:num`; `Q:(A#A)option`] RVT_VREDUCE_TORS0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_padd (subring_generated (K:A ring) v,ring_0 K,a2,ring_0 K,a4,a6)
      (c0,ring_1 K,c2) (d0,ring_1 K,d2) = (X3,Y3,Z3) /\
    ec_padd3 (subring_generated (K:A ring) v,ring_0 K,a2,ring_0 K,a4,a6)
      (c0,ring_1 K,c2) (d0,ring_1 K,d2) = (X4,Y4,Z4)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[RVT_LAWS_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `X3 IN v /\ Y3 IN v /\ Z3 IN v /\ X4 IN v /\ Y4 IN v /\ (Z4:A) IN v`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (K:A ring) v`; `ring_0 K:A`; `a2:A`;
                   `ring_0 K:A`; `a4:A`; `a6:A`; `c0:A`; `ring_1 K:A`;
                   `c2:A`; `d0:A`; `ring_1 K:A`; `d2:A`;
                   `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD_CARRIER) THEN
    MP_TAC(ISPECL [`subring_generated (K:A ring) v`; `ring_0 K:A`; `a2:A`;
                   `ring_0 K:A`; `a4:A`; `a6:A`; `c0:A`; `ring_1 K:A`;
                   `c2:A`; `d0:A`; `ring_1 K:A`; `d2:A`;
                   `X4:A`; `Y4:A`; `Z4:A`] PLC_PADD3_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (K:A ring) v`;
                 `quotient_ring (subring_generated (K:A ring) v) m`;
                 `ring_coset (subring_generated (K:A ring) v) m`;
                 `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`; `a6:A`;
                 `c0:A`; `ring_1 K:A`; `c2:A`; `d0:A`; `ring_1 K:A`; `d2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] EC_PADD_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "h1")] THEN
  MP_TAC(ISPECL [`subring_generated (K:A ring) v`;
                 `quotient_ring (subring_generated (K:A ring) v) m`;
                 `ring_coset (subring_generated (K:A ring) v) m`;
                 `ring_0 K:A`; `a2:A`; `ring_0 K:A`; `a4:A`; `a6:A`;
                 `c0:A`; `ring_1 K:A`; `c2:A`; `d0:A`; `ring_1 K:A`; `d2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] EC_PADD3_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "h2")] THEN
  ABBREV_TAC `k = quotient_ring (subring_generated K v) (m:A->bool)` THEN
  ABBREV_TAC `h = ring_coset (subring_generated K v) (m:A->bool)` THEN
  X_CHOOSE_THEN `U3:A->bool` (X_CHOOSE_THEN `V3:A->bool`
    (X_CHOOSE_TAC `W3:A->bool`))
   (ISPEC `ec_padd (k:(A->bool)ring,ring_0 k,(h:A->A->bool) a2,ring_0 k,
                    h a4,h a6) (X1,Y1,Z1) (X2,Y2,Z2)` PLC_TRIPLE) THEN
  X_CHOOSE_THEN `U4:A->bool` (X_CHOOSE_THEN `V4:A->bool`
    (X_CHOOSE_TAC `W4:A->bool`))
   (ISPEC `ec_padd3 (k:(A->bool)ring,ring_0 k,(h:A->A->bool) a2,ring_0 k,
                     h a4,h a6) (X1,Y1,Z1) (X2,Y2,Z2)` PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`; `n:num`;
                 `ec_vreduce K v m (P:(A#A)option)`] RVT_TORS_POINTS) THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`; `n:num`;
                 `ec_vreduce K v m (Q:(A#A)option)`] RVT_TORS_POINTS) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`; `ec_vreduce K v m (P:(A#A)option)`;
                 `X1:A->bool`; `Y1:A->bool`; `Z1:A->bool`] PLC_PROJ_CURVE) THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`; `ec_vreduce K v m (Q:(A#A)option)`;
                 `X2:A->bool`; `Y2:A->bool`; `Z2:A->bool`] PLC_PROJ_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`;
                 `X1:A->bool`; `Y1:A->bool`; `Z1:A->bool`;
                 `X2:A->bool`; `Y2:A->bool`; `Z2:A->bool`;
                 `U3:A->bool`; `V3:A->bool`; `W3:A->bool`]
    PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`;
                 `X1:A->bool`; `Y1:A->bool`; `Z1:A->bool`;
                 `X2:A->bool`; `Y2:A->bool`; `Z2:A->bool`;
                 `U4:A->bool`; `V4:A->bool`; `W4:A->bool`]
    PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`;
                 `X1:A->bool`; `Y1:A->bool`; `Z1:A->bool`;
                 `X2:A->bool`; `Y2:A->bool`; `Z2:A->bool`;
                 `l1:A->bool`; `l2:A->bool`;
                 `U3:A->bool`; `V3:A->bool`; `W3:A->bool`]
    EC_PADD_HOMOGENEOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; DISCH_THEN(LABEL_TAC "g1")] THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`;
                 `X1:A->bool`; `Y1:A->bool`; `Z1:A->bool`;
                 `X2:A->bool`; `Y2:A->bool`; `Z2:A->bool`;
                 `l1:A->bool`; `l2:A->bool`;
                 `U4:A->bool`; `V4:A->bool`; `W4:A->bool`]
    EC_PADD3_HOMOGENEOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; DISCH_THEN(LABEL_TAC "g2")] THEN
  SUBGOAL_THEN
   `(h:A->A->bool) Y3 =
    ring_mul k (ring_pow k (ring_mul k l1 l2) 2) V3 /\
    h Y4 = ring_mul k (ring_pow k (ring_mul k l1 l2) 2) V4`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "h1" MP_TAC THEN USE_THEN "h2" MP_TAC THEN
    USE_THEN "r1" (fun r1 -> USE_THEN "r2" (fun r2 ->
      REWRITE_TAC[r1; r2])) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "g1" (fun g1 -> USE_THEN "g2" (fun g2 ->
      REWRITE_TAC[g1; g2])) THEN
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:(A->bool)ring`; `ring_0 k:A->bool`; `(h:A->A->bool) a2`;
                 `ring_0 k:A->bool`; `(h:A->A->bool) a4`;
                 `(h:A->A->bool) a6`; `n:num`;
                 `ec_vreduce K v m (P:(A#A)option)`;
                 `ec_vreduce K v m (Q:(A#A)option)`;
                 `U3:A->bool`; `V3:A->bool`; `W3:A->bool`;
                 `U4:A->bool`; `V4:A->bool`; `W4:A->bool`] RVT_LAWS_Y) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [DISJ1_TAC; DISJ2_TAC] THEN
  MATCH_MP_TAC RVT_UNIT_RESIDUE THEN EXISTS_TAC `m:A->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RVT_SCALE_NZ THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E[p](c) is flat over Z_p (a1 = a3 = 0).                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* RVF part 1: the module E[n](c) and the Y-chart coordinates over a field c *)
(* with a valuation subring v (a1 = a3 = 0, Delta a unit of v, n odd).       *)
(* ------------------------------------------------------------------------- *)

(* The coefficients u(a_i) of a model over r lie in v and Delta stays a      *)
(* unit of v when v is the integral closure of r.                            *)

let RVF_COEFFS = prove
 (`!(r:A ring) (c:C ring) u v a2 a4 a6.
        ring_homomorphism(r,c) u /\ valuation_subring c v /\
        (!x. x IN ring_carrier c
             ==> (x IN v <=> integral_element (r,c) u x)) /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,ring_0 r,a2,ring_0 r,a4,a6))
        ==> (!x. x IN ring_carrier r ==> u x IN v) /\
            u a2 IN v /\ u a4 IN v /\ u a6 IN v /\
            ring_unit (subring_generated c v)
                      (ec_disc(c,ring_0 c,u a2,ring_0 c,u a4,u a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (u:A->C) x IN v` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->C) x IN ring_carrier c` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE];
    ASM_SIMP_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `ring_0 r:A`; `a2:A`;
                 `ring_0 r:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `d = ec_disc(r:A ring,ring_0 r,a2,ring_0 r,a4,a6)` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:A` o MATCH_MP RING_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* The field-level facts behind the valuation hypotheses.                    *)

let RVF_CSETTING = prove
 (`!(c:C ring) v b2 b4 b6.
        valuation_subring c v /\ b2 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated c v)
                  (ec_disc(c,ring_0 c,b2,ring_0 c,b4,b6))
        ==> field c /\ v subring_of c /\ ring_0 c IN v /\
            ring_0 c IN ring_carrier c /\
            b2 IN ring_carrier c /\ b4 IN ring_carrier c /\
            b6 IN ring_carrier c /\
            ~(ec_disc(c,ring_0 c,b2,ring_0 c,b4,b6) = ring_0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]; ASM SET_TAC[];
                         ALL_TAC] THEN
  UNDISCH_TAC
   `ring_unit (subring_generated c v)
              (ec_disc(c,ring_0 c,b2,ring_0 c,b4,(b6:C)))` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT]);;

(* E[n] as a subgroup: carrier, operations, finiteness, commutativity.       *)

let RVF_MODULE = prove
 (`!(c:C ring) b1 b2 b3 b4 b6 n.
        field c /\
        b1 IN ring_carrier c /\ b2 IN ring_carrier c /\ b3 IN ring_carrier c /\
        b4 IN ring_carrier c /\ b6 IN ring_carrier c /\
        ~(ec_disc(c,b1,b2,b3,b4,b6) = ring_0 c) /\ ~(n = 0)
        ==> group_carrier(subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                            (ec_tors(c,b1,b2,b3,b4,b6) n)) =
            ec_tors(c,b1,b2,b3,b4,b6) n /\
            group_mul(subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                        (ec_tors(c,b1,b2,b3,b4,b6) n)) =
            ec_add(c,b1,b2,b3,b4,b6) /\
            group_inv(subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                        (ec_tors(c,b1,b2,b3,b4,b6) n)) =
            ec_neg(c,b1,b2,b3,b4,b6) /\
            abelian_group(subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                            (ec_tors(c,b1,b2,b3,b4,b6) n)) /\
            FINITE(ec_tors(c,b1,b2,b3,b4,b6) n) /\
            (!P Q. P IN ec_tors(c,b1,b2,b3,b4,b6) n /\
                   Q IN ec_tors(c,b1,b2,b3,b4,b6) n
                   ==> ec_add(c,b1,b2,b3,b4,b6) P Q IN
                       ec_tors(c,b1,b2,b3,b4,b6) n) /\
            (!x y. SOME(x,y) IN ec_tors(c,b1,b2,b3,b4,b6) n
                   ==> x IN ring_carrier c /\ y IN ring_carrier c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `b1:C`; `b2:C`; `b3:C`; `b4:C`; `b6:C`;
                 `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[EC_GROUP; ABELIAN_SUBGROUP_GENERATED; ABELIAN_EC_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `b1:C`; `b2:C`; `b3:C`; `b4:C`; `b6:C`;
                   `n:num`] EC_TORSION_CARD_LE) THEN
    ASM_SIMP_TAC[ec_tors];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_SIMP_TAC[EC_GROUP];
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve]]);;

(* The Y-chart coordinates of a point, as a disjunction.                     *)

let RVF_CHART = prove
 (`!(c:C ring) (f:num->(C#C)option->C) P.
        (!i. f i NONE = ring_0 c) /\
        (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
               f 1 (SOME(x,y)) = ring_inv c y)
        ==> P = NONE /\ f 0 P = ring_0 c /\ f 1 P = ring_0 c \/
            ?x y. P = SOME(x,y) /\ f 0 P = ring_mul c x (ring_inv c y) /\
                  f 1 P = ring_inv c y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`P:(C#C)option`,`P:(C#C)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT; option_INJ;
                  PAIR_EQ] THEN
  MESON_TAC[]);;

(* On E[n] the coordinates lie in v and y <> 0 (EC_YCHART_TORSION_INTEGRAL). *)

let RVF_INTEGRAL = prove
 (`!(c:C ring) v m b2 b4 b6 n (f:num->(C#C)option->C) P.
        valuation_subring c v /\ maximal_ideal (subring_generated c v) m /\
        b2 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated c v)
                  (ec_disc(c,ring_0 c,b2,ring_0 c,b4,b6)) /\
        ODD n /\
        (!i. f i NONE = ring_0 c) /\
        (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
               f 1 (SOME(x,y)) = ring_inv c y) /\
        P IN ec_tors(c,ring_0 c,b2,ring_0 c,b4,b6) n
        ==> f 0 P IN v /\ f 1 P IN v /\
            !x y. P = SOME(x,y) ==> ~(y = ring_0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `b2:C`; `b4:C`; `b6:C`]
    RVF_CSETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `P IN ec_tors(c:C ring,ring_0 c,b2,ring_0 c,b4,b6) n` THEN
  SPEC_TAC(`P:(C#C)option`,`P:(C#C)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT; option_INJ;
                  PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`; `ring_0 c:C`;
                 `b2:C`; `ring_0 c:C`; `b4:C`; `b6:C`; `n:num`; `x:C`;
                 `y:C`] EC_YCHART_TORSION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* Separation: a point with y <> 0 is recovered from its two coordinates.    *)

let RVF_RECONSTRUCT = prove
 (`!(c:C ring) (f:num->(C#C)option->C) P.
        field c /\
        (!i. f i NONE = ring_0 c) /\
        (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
               f 1 (SOME(x,y)) = ring_inv c y) /\
        (!x y. P = SOME(x,y)
               ==> x IN ring_carrier c /\ y IN ring_carrier c /\
                   ~(y = ring_0 c))
        ==> P = if f 1 P = ring_0 c then NONE
                else SOME(ring_mul c (f 0 P) (ring_inv c (f 1 P)),
                          ring_inv c (f 1 P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`P:(C#C)option`,`P:(C#C)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT; option_INJ;
                  PAIR_EQ] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN X_GEN_TAC `y:C` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit c (y:C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv c y = ring_0 (c:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `y:C`] RING_MUL_RINV) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10];
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ]] THEN
  ASM_SIMP_TAC[RING_INV_INV] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RID]);;

let RVF_SEPARATE = prove
 (`!(c:C ring) (f:num->(C#C)option->C) P Q.
        field c /\
        (!i. f i NONE = ring_0 c) /\
        (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
               f 1 (SOME(x,y)) = ring_inv c y) /\
        (!x y. P = SOME(x,y)
               ==> x IN ring_carrier c /\ y IN ring_carrier c /\
                   ~(y = ring_0 c)) /\
        (!x y. Q = SOME(x,y)
               ==> x IN ring_carrier c /\ y IN ring_carrier c /\
                   ~(y = ring_0 c)) /\
        f 0 P = f 0 Q /\ f 1 P = f 1 Q
        ==> P = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `f:num->(C#C)option->C`; `Q:(C#C)option`]
    RVF_RECONSTRUCT) THEN
  MP_TAC(ISPECL [`c:C ring`; `f:num->(C#C)option->C`; `P:(C#C)option`]
    RVF_RECONSTRUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The inverse: -SOME(x,y) = SOME(x,-y) for a1 = a3 = 0.                     *)

let RVF_NEG_FIELD = prove
 (`!(c:C ring) x y.
        field c /\ x IN ring_carrier c /\ y IN ring_carrier c
        ==> ring_mul c x (ring_inv c (ring_neg c (ring_add c y
              (ring_add c (ring_mul c (ring_0 c) x) (ring_0 c))))) =
            ring_neg c (ring_mul c x (ring_inv c y)) /\
            ring_inv c (ring_neg c (ring_add c y
              (ring_add c (ring_mul c (ring_0 c) x) (ring_0 c)))) =
            ring_neg c (ring_inv c y)`,
  FIELD_TAC);;

let RVF_INVERSE = prove
 (`!(c:C ring) b2 b4 b6 (f:num->(C#C)option->C) P i.
        field c /\
        (!i. f i NONE = ring_0 c) /\
        (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
               f 1 (SOME(x,y)) = ring_inv c y) /\
        (!x y. P = SOME(x,y) ==> x IN ring_carrier c /\ y IN ring_carrier c) /\
        i < 2
        ==> f i (ec_neg(c,ring_0 c,b2,ring_0 c,b4,b6) P) =
            ring_neg c (f i P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `i < 2` THEN
  REWRITE_TAC[ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`] THEN
  UNDISCH_TAC
   `!x y. P = SOME(x,y) ==> x IN ring_carrier c /\
                            (y:C) IN ring_carrier c` THEN
  SPEC_TAC(`P:(C#C)option`,`P:(C#C)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg] THEN
  ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT; option_INJ;
                  PAIR_EQ; RING_NEG_0] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RVF_NEG_FIELD]);;

(* Equivariance: f_i(g P) = g(f_i P) for g in the Galois group.              *)

let RVF_EQUIVARIANT = prove
 (`!(r:A ring) (c:C ring) u (f:num->(C#C)option->C) g P i.
        field c /\ g IN group_carrier(galois_group(r,c) u) /\
        (!i. f i NONE = ring_0 c) /\
        (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
               f 1 (SOME(x,y)) = ring_inv c y) /\
        (!x y. P = SOME(x,y) ==> x IN ring_carrier c /\ y IN ring_carrier c) /\
        i < 2
        ==> f i (ec_map g P) = g (f i P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `g:C->C`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `g:C->C`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  UNDISCH_TAC `i < 2` THEN
  REWRITE_TAC[ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`] THEN
  UNDISCH_TAC
   `!x y. P = SOME(x,y) ==> x IN ring_carrier c /\
                            (y:C) IN ring_carrier c` THEN
  SPEC_TAC(`P:(C#C)option`,`P:(C#C)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
  ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT; option_INJ;
                  PAIR_EQ] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_INV]);;

(* The Galois action by ec_map is an endomorphism of E[n].                   *)

let RVF_GALOIS_HOM = prove
 (`!(c:C ring) b1 b2 b3 b4 b6 n g.
        field c /\
        b1 IN ring_carrier c /\ b2 IN ring_carrier c /\ b3 IN ring_carrier c /\
        b4 IN ring_carrier c /\ b6 IN ring_carrier c /\
        ~(ec_disc(c,b1,b2,b3,b4,b6) = ring_0 c) /\
        ring_automorphism c g /\
        g b1 = b1 /\ g b2 = b2 /\ g b3 = b3 /\ g b4 = b4 /\ g b6 = b6
        ==> group_homomorphism
             (subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                                 (ec_tors(c,b1,b2,b3,b4,b6) n),
              subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                                 (ec_tors(c,b1,b2,b3,b4,b6) n))
             (ec_map g)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
  MP_TAC(ISPECL [`c:C ring`; `b1:C`; `b2:C`; `b3:C`; `b4:C`; `b6:C`;
                 `g:C->C`] TMC_EC_MAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GRA_HOM_TORSION THEN
  EXISTS_TAC `ec_group(c:C ring,b1,b2,b3,b4,b6)` THEN ASM_REWRITE_TAC[]);;

(* A unit of v is nonzero with integral inverse.                             *)

let RVF_UNIT_INTEGRAL = prove
 (`!(r:A ring) (c:C ring) u v z.
        valuation_subring c v /\
        (!x. x IN ring_carrier c
             ==> (x IN v <=> integral_element (r,c) u x)) /\
        ring_unit (subring_generated c v) z
        ==> ~(z = ring_0 c) /\ integral_element (r,c) u (ring_inv c z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  UNDISCH_TAC `ring_unit (subring_generated c v) (z:C)` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
  ASM_MESON_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* RVF part 2: the two addition laws in the Y-chart as polynomials over r in *)
(* four variables (x1/y1, 1/y1, x2/y2, 1/y2), their values under             *)
(* poly_extend, and the law and covering hypotheses of the criterion.        *)
(* ------------------------------------------------------------------------- *)

(* The laws at (X_0 : 1 : X_1), (X_2 : 1 : X_3) are polynomials.             *)

let RVF_POLY_CARRIER = prove
 (`!(r:A ring) a2 a4 a6 X3 Y3 Z3 X4 Y4 Z4.
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ec_padd (poly_ring r {l:num | l < 4},
                 ring_0(poly_ring r {l:num | l < 4}),poly_const r a2,
                 ring_0(poly_ring r {l:num | l < 4}),poly_const r a4,
                 poly_const r a6)
                (poly_var r (0:num),ring_1(poly_ring r {l:num | l < 4}),
                 poly_var r (1:num))
                (poly_var r (2:num),ring_1(poly_ring r {l:num | l < 4}),
                 poly_var r (3:num)) = (X3,Y3,Z3) /\
        ec_padd3 (poly_ring r {l:num | l < 4},
                  ring_0(poly_ring r {l:num | l < 4}),poly_const r a2,
                  ring_0(poly_ring r {l:num | l < 4}),poly_const r a4,
                  poly_const r a6)
                 (poly_var r (0:num),ring_1(poly_ring r {l:num | l < 4}),
                  poly_var r (1:num))
                 (poly_var r (2:num),ring_1(poly_ring r {l:num | l < 4}),
                  poly_var r (3:num)) = (X4,Y4,Z4)
        ==> X3 IN ring_carrier(poly_ring r {l:num | l < 4}) /\
            Y3 IN ring_carrier(poly_ring r {l:num | l < 4}) /\
            Z3 IN ring_carrier(poly_ring r {l:num | l < 4}) /\
            X4 IN ring_carrier(poly_ring r {l:num | l < 4}) /\
            Y4 IN ring_carrier(poly_ring r {l:num | l < 4}) /\
            Z4 IN ring_carrier(poly_ring r {l:num | l < 4})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_var r (0:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    poly_var r (1:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    poly_var r (2:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    poly_var r (3:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_VAR; IN_ELIM_THM; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(poly_const r a2:(num->num)->A) IN
    ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    (poly_const r a4:(num->num)->A) IN
    ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    (poly_const r a6:(num->num)->A) IN
    ring_carrier(poly_ring (r:A ring) {l | l < 4})`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) {l:num | l < 4}`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a2:(num->num)->A`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a4:(num->num)->A`; `poly_const r a6:(num->num)->A`;
    `poly_var (r:A ring) (0:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (1:num)`; `poly_var (r:A ring) (2:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (3:num)`;
    `X3:(num->num)->A`; `Y3:(num->num)->A`; `Z3:(num->num)->A`]
   PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) {l:num | l < 4}`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a2:(num->num)->A`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a4:(num->num)->A`; `poly_const r a6:(num->num)->A`;
    `poly_var (r:A ring) (0:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (1:num)`; `poly_var (r:A ring) (2:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (3:num)`;
    `X4:(num->num)->A`; `Y4:(num->num)->A`; `Z4:(num->num)->A`]
   PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN SIMP_TAC[]);;

(* Their values under poly_extend at z are the laws at (z0 : 1 : z1),        *)
(* (z2 : 1 : z3) over c.                                                     *)

let RVF_POLY_EVAL = prove
 (`!(r:A ring) (c:C ring) u a2 a4 a6 (z:num->C) X3 Y3 Z3 X4 Y4 Z4.
        ring_homomorphism(r,c) u /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        (!l. l < 4 ==> z l IN ring_carrier c) /\
        ec_padd (poly_ring r {l:num | l < 4},
                 ring_0(poly_ring r {l:num | l < 4}),poly_const r a2,
                 ring_0(poly_ring r {l:num | l < 4}),poly_const r a4,
                 poly_const r a6)
                (poly_var r (0:num),ring_1(poly_ring r {l:num | l < 4}),
                 poly_var r (1:num))
                (poly_var r (2:num),ring_1(poly_ring r {l:num | l < 4}),
                 poly_var r (3:num)) = (X3,Y3,Z3) /\
        ec_padd3 (poly_ring r {l:num | l < 4},
                  ring_0(poly_ring r {l:num | l < 4}),poly_const r a2,
                  ring_0(poly_ring r {l:num | l < 4}),poly_const r a4,
                  poly_const r a6)
                 (poly_var r (0:num),ring_1(poly_ring r {l:num | l < 4}),
                  poly_var r (1:num))
                 (poly_var r (2:num),ring_1(poly_ring r {l:num | l < 4}),
                  poly_var r (3:num)) = (X4,Y4,Z4)
        ==> ec_padd (c,ring_0 c,u a2,ring_0 c,u a4,u a6)
                    (z 0,ring_1 c,z 1) (z 2,ring_1 c,z 3) =
            (poly_extend (r,c) u z X3,poly_extend (r,c) u z Y3,
             poly_extend (r,c) u z Z3) /\
            ec_padd3 (c,ring_0 c,u a2,ring_0 c,u a4,u a6)
                     (z 0,ring_1 c,z 1) (z 2,ring_1 c,z 3) =
            (poly_extend (r,c) u z X4,poly_extend (r,c) u z Y4,
             poly_extend (r,c) u z Z4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:num->C) 0 IN ring_carrier c /\ z 1 IN ring_carrier c /\
    z 2 IN ring_carrier c /\ z 3 IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r {l:num | l < 4},c)
                     (poly_extend (r,c) (u:A->C) (z:num->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var r (0:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    poly_var r (1:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    poly_var r (2:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    poly_var r (3:num) IN ring_carrier(poly_ring (r:A ring) {l | l < 4})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_VAR; IN_ELIM_THM; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(poly_const r a2:(num->num)->A) IN
    ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    (poly_const r a4:(num->num)->A) IN
    ring_carrier(poly_ring (r:A ring) {l | l < 4}) /\
    (poly_const r a6:(num->num)->A) IN
    ring_carrier(poly_ring (r:A ring) {l | l < 4})`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) {l:num | l < 4}`; `c:C ring`;
    `poly_extend (r,c) (u:A->C) (z:num->C)`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a2:(num->num)->A`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a4:(num->num)->A`; `poly_const r a6:(num->num)->A`;
    `poly_var (r:A ring) (0:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (1:num)`; `poly_var (r:A ring) (2:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (3:num)`;
    `X3:(num->num)->A`; `Y3:(num->num)->A`; `Z3:(num->num)->A`]
   EC_PADD_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) {l:num | l < 4}`; `c:C ring`;
    `poly_extend (r,c) (u:A->C) (z:num->C)`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a2:(num->num)->A`;
    `ring_0(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_const r a4:(num->num)->A`; `poly_const r a6:(num->num)->A`;
    `poly_var (r:A ring) (0:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (1:num)`; `poly_var (r:A ring) (2:num)`;
    `ring_1(poly_ring (r:A ring) {l:num | l < 4})`;
    `poly_var (r:A ring) (3:num)`;
    `X4:(num->num)->A`; `Y4:(num->num)->A`; `Z4:(num->num)->A`]
   EC_PADD3_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) {l:num | l < 4}`; `c:C ring`;
                 `poly_extend (r,c) (u:A->C) (z:num->C)`]
    RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) {l:num | l < 4}`; `c:C ring`;
                 `poly_extend (r,c) (u:A->C) (z:num->C)`]
    RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR] THEN
  SIMP_TAC[]);;

(* The law and covering hypotheses over c, from EC_YCHART_LAWS and           *)
(* EC_YCHART_COVERING.                                                       *)

let RVF_LAWS_COVER = prove
 (`!(c:C ring) v m b2 b4 b6 n (f:num->(C#C)option->C) P Q
    X3 Y3 Z3 X4 Y4 Z4.
        valuation_subring c v /\ maximal_ideal (subring_generated c v) m /\
        b2 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated c v)
                  (ec_disc(c,ring_0 c,b2,ring_0 c,b4,b6)) /\
        ODD n /\
        (!i. f i NONE = ring_0 c) /\
        (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
               f 1 (SOME(x,y)) = ring_inv c y) /\
        P IN ec_tors(c,ring_0 c,b2,ring_0 c,b4,b6) n /\
        Q IN ec_tors(c,ring_0 c,b2,ring_0 c,b4,b6) n /\
        ec_padd (c,ring_0 c,b2,ring_0 c,b4,b6)
                (f 0 P,ring_1 c,f 1 P) (f 0 Q,ring_1 c,f 1 Q) = (X3,Y3,Z3) /\
        ec_padd3 (c,ring_0 c,b2,ring_0 c,b4,b6)
                 (f 0 P,ring_1 c,f 1 P) (f 0 Q,ring_1 c,f 1 Q) = (X4,Y4,Z4)
        ==> X3 = ring_mul c Y3
                   (f 0 (ec_add(c,ring_0 c,b2,ring_0 c,b4,b6) P Q)) /\
            Z3 = ring_mul c Y3
                   (f 1 (ec_add(c,ring_0 c,b2,ring_0 c,b4,b6) P Q)) /\
            X4 = ring_mul c Y4
                   (f 0 (ec_add(c,ring_0 c,b2,ring_0 c,b4,b6) P Q)) /\
            Z4 = ring_mul c Y4
                   (f 1 (ec_add(c,ring_0 c,b2,ring_0 c,b4,b6) P Q)) /\
            (ring_unit (subring_generated c v) Y3 \/
             ring_unit (subring_generated c v) Y4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `b2:C`; `b4:C`; `b6:C`]
    RVF_CSETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `f:num->(C#C)option->C`; `P:(C#C)option`]
    RVF_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `f:num->(C#C)option->C`; `Q:(C#C)option`]
    RVF_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `f:num->(C#C)option->C`;
                 `ec_add(c:C ring,ring_0 c,b2,ring_0 c,b4,b6) P Q`]
    RVF_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `ring_0 c:C`; `b2:C`; `ring_0 c:C`; `b4:C`; `b6:C`;
    `n:num`; `P:(C#C)option`; `Q:(C#C)option`;
    `(f:num->(C#C)option->C) 0 P`; `(f:num->(C#C)option->C) 1 P`;
    `(f:num->(C#C)option->C) 0 Q`; `(f:num->(C#C)option->C) 1 Q`;
    `(f:num->(C#C)option->C) 0
       (ec_add(c,ring_0 c,b2,ring_0 c,b4,b6) P Q)`;
    `(f:num->(C#C)option->C) 1
       (ec_add(c,ring_0 c,b2,ring_0 c,b4,b6) P Q)`;
    `X3:C`; `Y3:C`; `Z3:C`; `X4:C`; `Y4:C`; `Z4:C`]
   EC_YCHART_LAWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `v:C->bool`; `m:C->bool`;
    `ring_0 c:C`; `b2:C`; `ring_0 c:C`; `b4:C`; `b6:C`;
    `n:num`; `P:(C#C)option`; `Q:(C#C)option`;
    `(f:num->(C#C)option->C) 0 P`; `(f:num->(C#C)option->C) 1 P`;
    `(f:num->(C#C)option->C) 0 Q`; `(f:num->(C#C)option->C) 1 Q`;
    `X3:C`; `Y3:C`; `Z3:C`; `X4:C`; `Y4:C`; `Z4:C`]
   EC_YCHART_COVERING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* RVF part 3: the criterion over a PID r inside c, then Z_p.                *)
(* ------------------------------------------------------------------------- *)

(* E[n] (n odd) is flat over a PID r inside c when v, the integral closure   *)
(* of r in c, is a valuation subring and Galois descent holds from c to r:   *)
(* the criterion with the Y-chart coordinates and laws of parts 1 and 2.     *)

let RVF_FLAT_GENERIC = prove
 (`!(r:A ring) (c:C ring) u v a2 a4 a6 n.
        PID r /\ field c /\ ring_monomorphism(r,c) u /\
        (!y. y IN ring_carrier c /\
             (!g. g IN group_carrier(galois_group(r,c) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul c (u q) y = u p) /\
        valuation_subring c v /\
        (!x. x IN ring_carrier c
             ==> (x IN v <=> integral_element (r,c) u x)) /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,ring_0 r,a2,ring_0 r,a4,a6)) /\ ODD n
        ==> flat_galois_module (r,c) u
             (subgroup_generated
               (ec_group(c,ring_0 c,u a2,ring_0 c,u a4,u a6))
               (ec_tors(c,ring_0 c,u a2,ring_0 c,u a4,u a6) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `v:C->bool`; `a2:A`;
                 `a4:A`; `a6:A`] RVF_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `(u:A->C) a2`; `(u:A->C) a4`;
                 `(u:A->C) a6`] RVF_CSETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v SUBSET ring_carrier(c:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD n` THEN ASM_REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_0 c:C`; `(u:A->C) a2`; `ring_0 c:C`;
                 `(u:A->C) a4`; `(u:A->C) a6`; `n:num`] RVF_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2
   (LABEL_TAC "ab") (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
   (LABEL_TAC "add") (LABEL_TAC "coords"))))))) THEN
  SUBGOAL_THEN `?m. maximal_ideal (subring_generated c v) (m:C->bool)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `{x:C | x IN v /\ (x = ring_0 c \/ ~(ring_inv c x IN v))}` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?f:num->(C#C)option->C.
     (!i. f i NONE = ring_0 c) /\
     (!x y. f 0 (SOME(x,y)) = ring_mul c x (ring_inv c y) /\
            f 1 (SOME(x,y)) = ring_inv c y)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\(i:num) (P:(C#C)option).
        match P with
          NONE -> ring_0 (c:C ring)
        | SOME(x,y) -> if i = 0 then ring_mul c x (ring_inv c y)
                       else ring_inv c y` THEN
    REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i P. i < 2 /\ P IN ec_tors(c,ring_0 c,(u:A->C) a2,ring_0 c,u a4,u a6) n
           ==> (f:num->(C#C)option->C) i P IN v) /\
    (!i P. i < 2 /\ P IN ec_tors(c,ring_0 c,(u:A->C) a2,ring_0 c,u a4,u a6) n
           ==> (f:num->(C#C)option->C) i P IN ring_carrier (c:C ring))`
  (CONJUNCTS_THEN2 (LABEL_TAC "fv") (LABEL_TAC "fc")) THENL
   [REWRITE_TAC[AND_FORALL_THM] THEN
    REWRITE_TAC[ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`] THEN
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> q /\ r) ==> (p ==> q) /\ (p ==> r)`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST1_TAC) ASSUME_TAC) THEN
    MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`; `(u:A->C) a2`;
                   `(u:A->C) a4`; `(u:A->C) a6`; `n:num`;
                   `f:num->(C#C)option->C`; `P:(C#C)option`]
      RVF_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. SOME(x,y) IN ec_tors(c,ring_0 c,(u:A->C) a2,ring_0 c,u a4,u a6) n
          ==> x IN ring_carrier c /\ y IN ring_carrier c /\
              ~(y = ring_0 (c:C ring))`
  (LABEL_TAC "ynz") THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`; `(u:A->C) a2`;
                   `(u:A->C) a4`; `(u:A->C) a6`; `n:num`;
                   `f:num->(C#C)option->C`; `SOME(x:C,y:C)`]
      RVF_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:C`; `y:C`] o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "coords" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `ec_padd (poly_ring (r:A ring) {l:num | l < 4},
             ring_0(poly_ring r {l:num | l < 4}),poly_const r a2,
             ring_0(poly_ring r {l:num | l < 4}),poly_const r a4,
             poly_const r a6)
            (poly_var r (0:num),ring_1(poly_ring r {l:num | l < 4}),
             poly_var r (1:num))
            (poly_var r (2:num),ring_1(poly_ring r {l:num | l < 4}),
             poly_var r (3:num))` PLC_TRIPLE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`X3:(num->num)->A`; `Y3:(num->num)->A`; `Z3:(num->num)->A`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `ec_padd3 (poly_ring (r:A ring) {l:num | l < 4},
              ring_0(poly_ring r {l:num | l < 4}),poly_const r a2,
              ring_0(poly_ring r {l:num | l < 4}),poly_const r a4,
              poly_const r a6)
             (poly_var r (0:num),ring_1(poly_ring r {l:num | l < 4}),
              poly_var r (1:num))
             (poly_var r (2:num),ring_1(poly_ring r {l:num | l < 4}),
              poly_var r (3:num))` PLC_TRIPLE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`X4:(num->num)->A`; `Y4:(num->num)->A`; `Z4:(num->num)->A`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a2:A`; `a4:A`; `a6:A`;
                 `X3:(num->num)->A`; `Y3:(num->num)->A`; `Z3:(num->num)->A`;
                 `X4:(num->num)->A`; `Y4:(num->num)->A`; `Z4:(num->num)->A`]
    RVF_POLY_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P Q. P IN ec_tors(c,ring_0 c,(u:A->C) a2,ring_0 c,u a4,u a6) n /\
          Q IN ec_tors(c,ring_0 c,u a2,ring_0 c,u a4,u a6) n
          ==> poly_extend (r,c) u
                (\l. if l < 2 then (f:num->(C#C)option->C) l P
                     else f (l - 2) Q) X3 =
              ring_mul c
                (poly_extend (r,c) u
                  (\l. if l < 2 then f l P else f (l - 2) Q) Y3)
                (f 0 (ec_add(c,ring_0 c,u a2,ring_0 c,u a4,u a6) P Q)) /\
              poly_extend (r,c) u
                (\l. if l < 2 then f l P else f (l - 2) Q) Z3 =
              ring_mul c
                (poly_extend (r,c) u
                  (\l. if l < 2 then f l P else f (l - 2) Q) Y3)
                (f 1 (ec_add(c,ring_0 c,u a2,ring_0 c,u a4,u a6) P Q)) /\
              poly_extend (r,c) u
                (\l. if l < 2 then f l P else f (l - 2) Q) X4 =
              ring_mul c
                (poly_extend (r,c) u
                  (\l. if l < 2 then f l P else f (l - 2) Q) Y4)
                (f 0 (ec_add(c,ring_0 c,u a2,ring_0 c,u a4,u a6) P Q)) /\
              poly_extend (r,c) u
                (\l. if l < 2 then f l P else f (l - 2) Q) Z4 =
              ring_mul c
                (poly_extend (r,c) u
                  (\l. if l < 2 then f l P else f (l - 2) Q) Y4)
                (f 1 (ec_add(c,ring_0 c,u a2,ring_0 c,u a4,u a6) P Q)) /\
              (ring_unit (subring_generated c v)
                 (poly_extend (r,c) u
                   (\l. if l < 2 then f l P else f (l - 2) Q) Y3) \/
               ring_unit (subring_generated c v)
                 (poly_extend (r,c) u
                   (\l. if l < 2 then f l P else f (l - 2) Q) Y4))`
  (LABEL_TAC "laws") THENL
   [MAP_EVERY X_GEN_TAC [`P:(C#C)option`; `Q:(C#C)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `a2:A`; `a4:A`; `a6:A`;
                   `\l:num. if l < 2 then (f:num->(C#C)option->C) l P
                            else f (l - 2) Q`;
                   `X3:(num->num)->A`; `Y3:(num->num)->A`;
                   `Z3:(num->num)->A`; `X4:(num->num)->A`;
                   `Y4:(num->num)->A`; `Z4:(num->num)->A`]
      RVF_POLY_EVAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN USE_THEN "fc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`; `(u:A->C) a2`;
                   `(u:A->C) a4`; `(u:A->C) a6`; `n:num`;
                   `f:num->(C#C)option->C`; `P:(C#C)option`;
                   `Q:(C#C)option`;
                   `poly_extend (r,c) (u:A->C)
                     (\l. if l < 2 then (f:num->(C#C)option->C) l P
                          else f (l - 2) Q) X3`;
                   `poly_extend (r,c) (u:A->C)
                     (\l. if l < 2 then (f:num->(C#C)option->C) l P
                          else f (l - 2) Q) Y3`;
                   `poly_extend (r,c) (u:A->C)
                     (\l. if l < 2 then (f:num->(C#C)option->C) l P
                          else f (l - 2) Q) Z3`;
                   `poly_extend (r,c) (u:A->C)
                     (\l. if l < 2 then (f:num->(C#C)option->C) l P
                          else f (l - 2) Q) X4`;
                   `poly_extend (r,c) (u:A->C)
                     (\l. if l < 2 then (f:num->(C#C)option->C) l P
                          else f (l - 2) Q) Y4`;
                   `poly_extend (r,c) (u:A->C)
                     (\l. if l < 2 then (f:num->(C#C)option->C) l P
                          else f (l - 2) Q) Z4`]
      RVF_LAWS_COVER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `c:C ring`; `u:A->C`;
    `subgroup_generated
      (ec_group(c:C ring,ring_0 c,(u:A->C) a2,ring_0 c,u a4,u a6))
      (ec_tors(c,ring_0 c,u a2,ring_0 c,u a4,u a6) n)`;
    `\g:C->C. ec_map g`; `f:num->(C#C)option->C`; `2:num`;
    `\j:num. if j = 0 then (Y3:(num->num)->A) else Y4`;
    `\j:num i:num. if j = 0 then (if i = 0 then (X3:(num->num)->A) else Z3)
                   else (if i = 0 then X4 else Z4)`;
    `2:num`] FLAT_GALOIS_MODULE_COORDINATE_LAWS) THEN
  BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REMOVE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "mul" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "inv" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC RVF_GALOIS_HOM THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`u:A->C`; `g:C->C`; `r:A ring`; `c:C ring`]
      GALOIS_GROUP_FIXES) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    USE_THEN "fc" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`P:(C#C)option`; `Q:(C#C)option`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`c:C ring`; `f:num->(C#C)option->C`]
      RVF_SEPARATE) THEN
    ASM_SIMP_TAC[ARITH] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`x1:C`; `y1:C`] THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ynz" (MP_TAC o SPECL [`x1:C`; `y1:C`]) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:C->C`; `i:num`; `P:(C#C)option`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`;
                         `f:num->(C#C)option->C`] RVF_EQUIVARIANT) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x1:C`; `y1:C`] THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ynz" (MP_TAC o SPECL [`x1:C`; `y1:C`]) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `P:(C#C)option`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:num->(C#C)option->C) i P IN v /\ f i P IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "fv" MATCH_MP_TAC; USE_THEN "fc" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_neg (poly_ring (r:A ring) {l:num | l < 2})
                         (poly_var r (i:num))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_NEG THEN ASM_REWRITE_TAC[POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `P:(C#C)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring r {l:num | l < 2},c)
        (poly_extend (r,c) (u:A->C) (\l. (f:num->(C#C)option->C) l P))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN USE_THEN "fc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) {l:num | l < 2}`; `c:C ring`;
                   `poly_extend (r,c) (u:A->C)
                      (\l. (f:num->(C#C)option->C) l P)`]
      RING_HOMOMORPHISM_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `poly_var (r:A ring) (i:num)`) THEN
    ASM_REWRITE_TAC[POLY_VAR; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `poly_extend (r,c) (u:A->C) (\l. (f:num->(C#C)option->C) l P)
        (poly_var r i) = f i P`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`;
                     `\l. (f:num->(C#C)option->C) l P`; `i:num`]
        POLY_EXTEND_VAR) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RVF_INVERSE THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x1:C`; `y1:C`] THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ynz" (MP_TAC o SPECL [`x1:C`; `y1:C`]) THEN ASM_SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `i:num`; `P:(C#C)option`;
                         `Q:(C#C)option`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "laws" (MP_TAC o SPECL [`P:(C#C)option`; `Q:(C#C)option`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MAP_EVERY (fun t -> UNDISCH_TAC t THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o
        REWRITE_RULE[ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`]))
     [`i < 2`; `j < 2`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    MAP_EVERY X_GEN_TAC [`P:(C#C)option`; `Q:(C#C)option`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "laws" (MP_TAC o SPECL [`P:(C#C)option`; `Q:(C#C)option`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_TAC o last o CONJUNCTS) THENL
     [EXISTS_TAC `0:num`; EXISTS_TAC `1:num`] THEN
    REWRITE_TAC[ARITH] THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `v:C->bool`]
      RVF_UNIT_INTEGRAL) THEN
    ASM_REWRITE_TAC[]]);;

(* For Z_p: a DVR, a monomorphism into c (PADIC_INTEGER_RING_EMBEDDED),      *)
(* descent by FIELD_OF_FRACTIONS_GALOIS_DESCENT (c is Galois over Q_p) and   *)
(* v the unit ball of the absolute value.                                    *)

let EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION = prove
 (`!p (c:C ring) h a1 a2 a3 a4 a6.
        prime p /\ ~(p = 2) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        a1 = ring_0(padic_integer_ring p) /\
        a3 = ring_0(padic_integer_ring p) /\
        a2 IN ring_carrier(padic_integer_ring p) /\
        a4 IN ring_carrier(padic_integer_ring p) /\
        a6 IN ring_carrier(padic_integer_ring p) /\
        ring_unit (padic_integer_ring p)
                  (ec_disc(padic_integer_ring p,a1,a2,a3,a4,a6))
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,(h o padic_integer_inclusion p) a1,
                           (h o padic_integer_inclusion p) a2,
                           (h o padic_integer_inclusion p) a3,
                           (h o padic_integer_inclusion p) a4,
                           (h o padic_integer_inclusion p) a6))
               (ec_tors(c,(h o padic_integer_inclusion p) a1,
                          (h o padic_integer_inclusion p) a2,
                          (h o padic_integer_inclusion p) a3,
                          (h o padic_integer_inclusion p) a4,
                          (h o padic_integer_inclusion p) a6) p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p) (ring_0(padic_integer_ring p)) =
    ring_0 c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `{x | x IN ring_carrier c /\ (g:C->real) x <= &1}`]
   RVF_FLAT_GENERIC) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `y:C`] FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    MATCH_MP_TAC NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SMT_TAC[PRIME_ODD]]);;

(* ------------------------------------------------------------------------- *)
(* Any model over Z_p, p odd.                                                *)
(* ------------------------------------------------------------------------- *)

(* 2 is a unit of Z_p for p odd: otherwise 2 and p lie in the maximal        *)
(* ideal of the local ring Z_p, and so does 1 = p - 2 k (p = 2 k + 1).       *)

let GMC_TWO_UNIT = prove
 (`!p. prime p /\ ~(p = 2)
       ==> ring_unit (padic_integer_ring p)
                     (ring_of_num (padic_integer_ring p) 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  REWRITE_TAC[DVR] THEN STRIP_TAC THEN
  ABBREV_TAC
   `m = ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}` THEN
  SUBGOAL_THEN `ring_ideal (padic_integer_ring p) m` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN m <=>
        x IN ring_carrier(padic_integer_ring p) /\
        ~ring_unit (padic_integer_ring p) x`
  (LABEL_TAC "mem") THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `m:(num->int->bool)->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (padic_integer_ring p) p IN m` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    SUBGOAL_THEN
     `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                     `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING_OF_NUM];
      REWRITE_TAC[SING_SUBSET; IN_SING; RING_OF_NUM]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_num (padic_integer_ring p) 2 IN m` ASSUME_TAC THENL
   [USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD p` MP_TAC THENL [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  REWRITE_TAC[ODD_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  SUBGOAL_THEN
   `ring_1 (padic_integer_ring p) =
    ring_sub (padic_integer_ring p) (ring_of_num (padic_integer_ring p) p)
     (ring_mul (padic_integer_ring p) (ring_of_num (padic_integer_ring p) 2)
       (ring_of_num (padic_integer_ring p) k))`
  (LABEL_TAC "one") THENL
   [SUBGOAL_THEN
     `ring_of_num (padic_integer_ring p) p =
      ring_of_num (padic_integer_ring p) (2 * k + 1)`
    SUBST1_TAC THENL [AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
    SPEC_TAC(`padic_integer_ring p`,`r:(num->int->bool)ring`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN GEN_TAC THEN
    MP_TAC(ISPEC `r:(num->int->bool)ring` RING_OF_NUM) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `k:num` th)) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 (padic_integer_ring p) IN m` MP_TAC THENL
   [USE_THEN "one" SUBST1_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[RING_OF_NUM];
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_UNIT_1]]);;

(* Halves exist when 2 is a unit.                                            *)

let GMC_HALF = prove
 (`!(r:A ring) x.
        ring_unit r (ring_of_num r 2) /\ x IN ring_carrier r
        ==> ?e. e IN ring_carrier r /\ ring_mul r (ring_of_num r 2) e = x`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul r (ring_inv r (ring_of_num r 2)) x:A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_NUM; RING_MUL_ASSOC;
               RING_MUL_RINV; RING_MUL_LID]);;

(* The model y^2 + 2 e1 x y + 2 e3 y = x^3 + a2 x^2 + a4 x + a6 and the      *)
(* model with a1 = a3 = 0 obtained by completing the square have the same    *)
(* discriminant (over any ring).                                             *)

let GMC_DISC = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 e1 e3.
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\
        a6 IN ring_carrier r /\ e1 IN ring_carrier r /\
        e3 IN ring_carrier r /\
        ring_mul r (ring_of_num r 2) e1 = a1 /\
        ring_mul r (ring_of_num r 2) e3 = a3
        ==> ec_disc(r,ring_0 r,ring_add r a2 (ring_pow r e1 2),ring_0 r,
                    ring_add r a4
                     (ring_mul r (ring_of_num r 2) (ring_mul r e1 e3)),
                    ring_add r a6 (ring_pow r e3 2)) =
            ec_disc(r,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

(* The change of variables (1,0,e1,e3) maps the completed-square model back  *)
(* to the original one (over any ring).                                      *)

let GMC_COV = prove
 (`!(c:C ring) a1 a2 a3 a4 a6 e1 e3.
        a2 IN ring_carrier c /\ a4 IN ring_carrier c /\
        a6 IN ring_carrier c /\ e1 IN ring_carrier c /\
        e3 IN ring_carrier c /\
        ring_mul c (ring_of_num c 2) e1 = a1 /\
        ring_mul c (ring_of_num c 2) e3 = a3
        ==> ec_cov(c,ring_0 c,ring_add c a2 (ring_pow c e1 2),ring_0 c,
                   ring_add c a4
                    (ring_mul c (ring_of_num c 2) (ring_mul c e1 e3)),
                   ring_add c a6 (ring_pow c e3 2))
                  (ring_1 c,ring_0 c,e1,e3) =
            (c,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  REWRITE_TAC[ec_cov; PAIR_EQ; ring_div; RING_POW_ONE; RING_INV_1] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* Flatness of E[n] transfers from the completed-square model to the         *)
(* original model, for coefficients in any ring r with a homomorphism u      *)
(* into a field c: ec_cov_point with the u-images of the parameters is an    *)
(* isomorphism of the two groups E[n] commuting with the Galois action.      *)

let GMC_FLAT_TRANSFER = prove
 (`!(r:A ring) (c:C ring) u a1 a2 a3 a4 a6 e1 e3 b2 b4 b6 n.
        field c /\ ring_homomorphism(r,c) u /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a3 IN ring_carrier r /\ a4 IN ring_carrier r /\
        a6 IN ring_carrier r /\ e1 IN ring_carrier r /\
        e3 IN ring_carrier r /\
        ring_mul r (ring_of_num r 2) e1 = a1 /\
        ring_mul r (ring_of_num r 2) e3 = a3 /\
        ring_add r a2 (ring_pow r e1 2) = b2 /\
        ring_add r a4 (ring_mul r (ring_of_num r 2) (ring_mul r e1 e3)) = b4 /\
        ring_add r a6 (ring_pow r e3 2) = b6 /\
        ~(ec_disc(c,u a1,u a2,u a3,u a4,u a6) = ring_0 c) /\
        flat_galois_module (r,c) u
         (subgroup_generated
           (ec_group(c,u(ring_0 r),u b2,u(ring_0 r),u b4,u b6))
           (ec_tors(c,u(ring_0 r),u b2,u(ring_0 r),u b4,u b6) n))
         (\g. ec_map g)
        ==> flat_galois_module (r,c) u
             (subgroup_generated (ec_group(c,u a1,u a2,u a3,u a4,u a6))
                                 (ec_tors(c,u a1,u a2,u a3,u a4,u a6) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `b2 IN ring_carrier r /\ b4 IN ring_carrier r /\ (b6:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b2"; "b4"; "b6"] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r ==> (u:A->C) x IN ring_carrier c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov(c,(u:A->C)(ring_0 r),u b2,u(ring_0 r),u b4,u b6)
          (u(ring_1 r),u(ring_0 r),u e1,u e3) =
    (c,u a1,u a2,u a3,u a4,u a6)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                                      MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    SUBGOAL_THEN
     `(u:A->C) b2 = ring_add c (u a2) (ring_pow c (u e1) 2) /\
      u b4 = ring_add c (u a4)
              (ring_mul c (ring_of_num c 2) (ring_mul c (u e1) (u e3))) /\
      u b6 = ring_add c (u a6) (ring_pow c (u e3) 2) /\
      u a1 = ring_mul c (ring_of_num c 2) (u e1) /\
      u a3 = ring_mul c (ring_of_num c 2) (u e3)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["b2"; "b4"; "b6"; "a1"; "a3"] THEN
      REPEAT CONJ_TAC THEN
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GMC_COV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((u:A->C)(ring_1 r) = ring_0 c)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(c,(u:A->C)(ring_0 r),u b2,u(ring_0 r),u b4,u b6) =
    ec_disc(c,u a1,u a2,u a3,u a4,u a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `ring_0 r:A`; `b2:A`;
                   `ring_0 r:A`; `b4:A`; `b6:A`] EC_DISC_MAP) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN
    MAP_EVERY EXPAND_TAC ["b2"; "b4"; "b6"] THEN
    MATCH_MP_TAC GMC_DISC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_tors(c,(u:A->C)(ring_0 r),u b2,u(ring_0 r),u b4,u b6) n subgroup_of
    ec_group(c,u(ring_0 r),u b2,u(ring_0 r),u b4,u b6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `c:C ring`; `u:A->C`;
    `subgroup_generated
      (ec_group(c,(u:A->C)(ring_0 r),u b2,u(ring_0 r),u b4,u b6))
      (ec_tors(c,(u:A->C)(ring_0 r),u b2,u(ring_0 r),u b4,u b6) n)`;
    `\g:C->C. ec_map g`;
    `subgroup_generated (ec_group(c,(u:A->C) a1,u a2,u a3,u a4,u a6))
                        (ec_tors(c,(u:A->C) a1,u a2,u a3,u a4,u a6) n)`;
    `\g:C->C. ec_map g`;
    `ec_cov_point c ((u:A->C)(ring_1 r),u(ring_0 r),u e1,u e3)`]
   FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `(u:A->C)(ring_0 r)`; `(u:A->C) b2`;
                     `(u:A->C)(ring_0 r)`; `(u:A->C) b4`; `(u:A->C) b6`;
                     `(u:A->C)(ring_1 r)`; `(u:A->C)(ring_0 r)`;
                     `(u:A->C) e1`; `(u:A->C) e3`]
        EC_COV_GROUP_ISOMORPHISM) THEN
      ASM_SIMP_TAC[RING_0; RING_1];
      ASM_SMT_TAC[subgroup_of];
      MATCH_MP_TAC QGB_EC_COV_TORS THEN ASM_SIMP_TAC[RING_0; RING_1]];
    MAP_EVERY X_GEN_TAC [`g:C->C`; `x:(C#C)option`] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `c:C ring`; `u:A->C`; `ring_1 r:A`; `ring_0 r:A`;
      `e1:A`; `e3:A`; `g:C->C`; `(u:A->C)(ring_0 r)`; `(u:A->C) b2`;
      `(u:A->C)(ring_0 r)`; `(u:A->C) b4`; `(u:A->C) b6`; `x:(C#C)option`]
     QGB_COV_POINT_GALOIS) THEN
    ASM_REWRITE_TAC[RING_0; RING_1]]);;

(* F5 section 2.2 for any model over Z_p (p odd): change to a1 = a3 = 0.     *)

let EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_ODD = prove
 (`!p (c:C ring) h a1 a2 a3 a4 a6.
        prime p /\ ~(p = 2) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        a1 IN ring_carrier(padic_integer_ring p) /\
        a2 IN ring_carrier(padic_integer_ring p) /\
        a3 IN ring_carrier(padic_integer_ring p) /\
        a4 IN ring_carrier(padic_integer_ring p) /\
        a6 IN ring_carrier(padic_integer_ring p) /\
        ring_unit (padic_integer_ring p)
                  (ec_disc(padic_integer_ring p,a1,a2,a3,a4,a6))
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,(h o padic_integer_inclusion p) a1,
                           (h o padic_integer_inclusion p) a2,
                           (h o padic_integer_inclusion p) a3,
                           (h o padic_integer_inclusion p) a4,
                           (h o padic_integer_inclusion p) a6))
               (ec_tors(c,(h o padic_integer_inclusion p) a1,
                          (h o padic_integer_inclusion p) a2,
                          (h o padic_integer_inclusion p) a3,
                          (h o padic_integer_inclusion p) a4,
                          (h o padic_integer_inclusion p) a6) p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` GMC_TWO_UNIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `a1:num->int->bool`] GMC_HALF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:num->int->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `a3:num->int->bool`] GMC_HALF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:num->int->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `a1:num->int->bool`; `a2:num->int->bool`; `a3:num->int->bool`;
    `a4:num->int->bool`; `a6:num->int->bool`;
    `e1:num->int->bool`; `e3:num->int->bool`;
    `ring_add (padic_integer_ring p) a2
      (ring_pow (padic_integer_ring p) e1 2)`;
    `ring_add (padic_integer_ring p) a4
      (ring_mul (padic_integer_ring p)
        (ring_of_num (padic_integer_ring p) 2)
        (ring_mul (padic_integer_ring p) e1 e3))`;
    `ring_add (padic_integer_ring p) a6
      (ring_pow (padic_integer_ring p) e3 2)`;
    `p:num`] GMC_FLAT_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `c:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `a1:num->int->bool`; `a2:num->int->bool`; `a3:num->int->bool`;
      `a4:num->int->bool`; `a6:num->int->bool`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `c:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `ec_disc(padic_integer_ring p,a1,a2,a3,a4,a6)`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_UNIT_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `ring_0(padic_integer_ring p)`;
    `ring_add (padic_integer_ring p) a2
      (ring_pow (padic_integer_ring p) e1 2)`;
    `ring_0(padic_integer_ring p)`;
    `ring_add (padic_integer_ring p) a4
      (ring_mul (padic_integer_ring p)
        (ring_of_num (padic_integer_ring p) 2)
        (ring_mul (padic_integer_ring p) e1 e3))`;
    `ring_add (padic_integer_ring p) a6
      (ring_pow (padic_integer_ring p) e3 2)`]
   EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `a1:num->int->bool`;
                 `a2:num->int->bool`; `a3:num->int->bool`;
                 `a4:num->int->bool`; `a6:num->int->bool`;
                 `e1:num->int->bool`; `e3:num->int->bool`] GMC_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From E[p](c) to the matrix module of rho_{E,p}.                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* GMT part 1: the free module of rank 2 over the quotient F of Z/n by the   *)
(* zero ideal. Its elements are the vectors of cosets of (x,y), x, y < n,    *)
(* with componentwise addition and the matrix action of a matrix over Z/n    *)
(* mapped to F (MATRIX_ACTION_RESIDUE with QGD_FREE2_ACTION).                *)
(* ------------------------------------------------------------------------- *)

let GMT_COSET = prove
 (`!n. ~(n = 0)
       ==> ring_ideal (integer_mod_ring n) {ring_0(integer_mod_ring n)} /\
           ring_homomorphism
            (integer_mod_ring n,
             quotient_ring (integer_mod_ring n) {ring_0(integer_mod_ring n)})
            (ring_coset (integer_mod_ring n) {ring_0(integer_mod_ring n)}) /\
           (!x. x < n
                ==> ring_coset (integer_mod_ring n)
                      {ring_0(integer_mod_ring n)} (&x) = {&x}) /\
           (!s. s IN ring_carrier
                      (quotient_ring (integer_mod_ring n)
                                     {ring_0(integer_mod_ring n)}) <=>
                ?x. x < n /\
                    s = ring_coset (integer_mod_ring n)
                          {ring_0(integer_mod_ring n)} (&x)) /\
           (!x y. x < n /\ y < n
                  ==> ring_add (quotient_ring (integer_mod_ring n)
                                              {ring_0(integer_mod_ring n)})
                        (ring_coset (integer_mod_ring n)
                           {ring_0(integer_mod_ring n)} (&x))
                        (ring_coset (integer_mod_ring n)
                           {ring_0(integer_mod_ring n)} (&y)) =
                      ring_coset (integer_mod_ring n)
                        {ring_0(integer_mod_ring n)} (&((x + y) MOD n)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (integer_mod_ring n) {ring_0(integer_mod_ring n)}`
  ASSUME_TAC THENL [REWRITE_TAC[RING_IDEAL_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_COSET_TRIVIAL THEN
    ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT];
    ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM] THEN GEN_TAC THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `num_of_int a` THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
      DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `&x:int` THEN
      ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&x:int`; `&y:int`] o
      MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_ADD; INT_OF_NUM_REM]]);;

let GMT_FREE2_CARRIER = prove
 (`!n v. ~(n = 0)
         ==> (v IN group_carrier
                    (FST(free_module
                          (quotient_ring (integer_mod_ring n)
                                         {ring_0(integer_mod_ring n)})
                          {i | i < 2})) <=>
              ?x y. x < n /\ y < n /\
                    v = RESTRICTION {i | i < 2}
                          (\i. ring_coset (integer_mod_ring n)
                                 {ring_0(integer_mod_ring n)}
                                 (if i = 0 then &x else &y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GMT_COSET) THEN EQ_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
                 IN_EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ext")
     (CONJUNCTS_THEN2 (LABEL_TAC "car") (K ALL_TAC))) THEN
    REMOVE_THEN "car"
     (fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
    REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < 2` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
    ASM_REWRITE_TAC[ARITH];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

let GMT_FREE2_INJ = prove
 (`!n x y x' y'.
        x < n /\ y < n /\ x' < n /\ y' < n /\
        RESTRICTION {i | i < 2}
         (\i. ring_coset (integer_mod_ring n) {ring_0(integer_mod_ring n)}
                (if i = 0 then &x else &y)) =
        RESTRICTION {i | i < 2}
         (\i. ring_coset (integer_mod_ring n) {ring_0(integer_mod_ring n)}
                (if i = 0 then &x' else &y'))
        ==> x = x' /\ y = y'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN `~(n = 0)` (STRIP_ASSUME_TAC o MATCH_MP GMT_COSET) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)) THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[SET_RULE `{a:int} = {b} <=> a = b`; INT_OF_NUM_EQ] THEN
  MESON_TAC[]);;

let GMT_FREE2_MUL = prove
 (`!n x y x' y'.
        x < n /\ y < n /\ x' < n /\ y' < n
        ==> group_mul (FST(free_module
                            (quotient_ring (integer_mod_ring n)
                                           {ring_0(integer_mod_ring n)})
                            {i | i < 2}))
             (RESTRICTION {i | i < 2}
               (\i. ring_coset (integer_mod_ring n)
                      {ring_0(integer_mod_ring n)}
                      (if i = 0 then &x else &y)))
             (RESTRICTION {i | i < 2}
               (\i. ring_coset (integer_mod_ring n)
                      {ring_0(integer_mod_ring n)}
                      (if i = 0 then &x' else &y'))) =
            RESTRICTION {i | i < 2}
             (\i. ring_coset (integer_mod_ring n)
                    {ring_0(integer_mod_ring n)}
                    (if i = 0 then &((x + x') MOD n)
                     else &((y + y') MOD n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` (STRIP_ASSUME_TAC o MATCH_MP GMT_COSET) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; FST] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < 2` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
   (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
  REWRITE_TAC[ARITH] THEN ASM_SIMP_TAC[]);;

let GMT_FREE2_ACTION = prove
 (`!n (r:K->int^2^2) g a b c d x y.
        a < n /\ b < n /\ c < n /\ d < n /\ x < n /\ y < n /\
        r g = ring_mat2 (&a) (&b) (&c) (&d)
        ==> matrix_action
             (quotient_ring (integer_mod_ring n) {ring_0(integer_mod_ring n)})
             (\g. ring_matrix_map
                   (ring_coset (integer_mod_ring n)
                               {ring_0(integer_mod_ring n)})
                   (r g)) g
             (RESTRICTION {i | i < 2}
               (\i. ring_coset (integer_mod_ring n)
                      {ring_0(integer_mod_ring n)}
                      (if i = 0 then &x else &y))) =
            RESTRICTION {i | i < 2}
             (\i. ring_coset (integer_mod_ring n)
                    {ring_0(integer_mod_ring n)}
                    (if i = 0 then &((a * x + b * y) MOD n)
                     else &((c * x + d * y) MOD n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GMT_COSET) THEN
  SUBGOAL_THEN
   `!h. residue_vector 2
          (ring_coset (integer_mod_ring n) {ring_0(integer_mod_ring n)})
          (RESTRICTION {i | i < 2} h) =
        RESTRICTION {i | i < 2}
          (\i. ring_coset (integer_mod_ring n) {ring_0(integer_mod_ring n)}
                 ((h:num->int) i))`
  (LABEL_TAC "rv") THENL
   [GEN_TAC THEN REWRITE_TAC[residue_vector; FUN_EQ_THM; RESTRICTION;
                             o_THM; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring n`;
    `quotient_ring (integer_mod_ring n) {ring_0(integer_mod_ring n)}`;
    `ring_coset (integer_mod_ring n) {ring_0(integer_mod_ring n)}`;
    `r:K->int^2^2`; `g:K`;
    `RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y):num->int`]
   MATRIX_ACTION_RESIDUE) THEN
  REWRITE_TAC[DIMINDEX_2] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MAT2; IN_INTEGER_MOD_RING_CARRIER; INT_POS;
                    INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[QGD_FREE2_CARRIER] THEN
    MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `r:K->int^2^2`; `g:K`; `a:num`; `b:num`; `c:num`;
                 `d:num`; `x:num`; `y:num`] QGD_FREE2_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "rv" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* GMT part 2: coordinates for a basis P, Q of the n-torsion of an abelian   *)
(* group G (the abstract hypotheses of GRA_EC_SETTING) give an isomorphism   *)
(* of the n-torsion with the free module of rank 2 over F, carrying an       *)
(* endomorphism to the matrix of the coordinates of its values at P, Q.     *)
(* ------------------------------------------------------------------------- *)

let GMT_COORD_ISO = prove
 (`!G (P:A) Q n (cd:A->num#num).
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> FST(cd R) < n /\ SND(cd R) < n) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j))
        ==> group_isomorphism
             (subgroup_generated G
                {R | R IN group_carrier G /\ group_pow G R n = group_id G},
              FST(free_module
                   (quotient_ring (integer_mod_ring n)
                                  {ring_0(integer_mod_ring n)})
                   {i | i < 2}))
             (\R. RESTRICTION {i | i < 2}
                   (\i. ring_coset (integer_mod_ring n)
                          {ring_0(integer_mod_ring n)}
                          (if i = 0 then &(FST(cd R)) else &(SND(cd R)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["ab";"pc";"qc";"pn";"qn";"nz";"lt";"eq";"un"] (CONJUNCTS th))) THEN
  ABBREV_TAC
   `ts = {R:A | R IN group_carrier G /\ group_pow G R n = group_id G}` THEN
  SUBGOAL_THEN
   `!R:A. R IN ts <=> R IN group_carrier G /\ group_pow G R n = group_id G`
  (LABEL_TAC "tsx") THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ts subgroup_of (G:A group)` (LABEL_TAC "tsg") THENL
   [EXPAND_TAC "ts" THEN ASM_SIMP_TAC[SUBGROUP_OF_LOWER_ORDER_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. group_mul G (group_pow G (P:A) x) (group_pow G Q y) IN ts`
  (LABEL_TAC "pq") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    USE_THEN "tsg" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    USE_THEN "tsg" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R S. R IN ts /\ S IN ts
          ==> (cd:A->num#num)(group_mul G R S) =
              ((FST(cd R) + FST(cd S)) MOD n,
               (SND(cd R) + SND(cd S)) MOD n)`
  (LABEL_TAC "add") THENL
   [REPEAT GEN_TAC THEN USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `FST((cd:A->num#num) R)`;
                   `SND((cd:A->num#num) R)`; `FST((cd:A->num#num) S)`;
                   `SND((cd:A->num#num) S)`; `1`; `1`]
      GRC_GROUP_POW_LINEAR) THEN
    ASM_SIMP_TAC[GROUP_POW_1; MULT_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `n:num`;
                   `FST((cd:A->num#num) R) + FST((cd:A->num#num) S)`]
      FRC_POW_MOD) THEN
    MP_TAC(ISPECL [`G:A group`; `Q:A`; `n:num`;
                   `SND((cd:A->num#num) R) + SND((cd:A->num#num) S)`]
      FRC_POW_MOD) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  USE_THEN "tsg" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  SUBGOAL_THEN
   `IMAGE (\R. RESTRICTION {i | i < 2}
                (\i. ring_coset (integer_mod_ring n)
                       {ring_0(integer_mod_ring n)}
                       (if i = 0 then &(FST((cd:A->num#num) R))
                        else &(SND(cd R))))) ts =
    group_carrier(FST(free_module
                       (quotient_ring (integer_mod_ring n)
                                      {ring_0(integer_mod_ring n)})
                       {i | i < 2}))`
  (fun th -> REWRITE_TAC[th; SUBSET_REFL]) THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `v:num->int->bool` THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[MATCH_MP GMT_FREE2_CARRIER th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `R:A` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`FST((cd:A->num#num) R)`; `SND((cd:A->num#num) R)`] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `group_mul G (group_pow G (P:A) x) (group_pow G Q y)` THEN
      ASM_SIMP_TAC[FST; SND]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`R:A`; `S:A`] THEN STRIP_TAC THEN
    USE_THEN "add" (fun th -> ASM_SIMP_TAC[th; FST; SND]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GMT_FREE2_MUL THEN
    USE_THEN "tsx" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`R:A`; `S:A`] THEN
    USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`n:num`; `FST((cd:A->num#num) R)`;
                   `SND((cd:A->num#num) R)`; `FST((cd:A->num#num) S)`;
                   `SND((cd:A->num#num) S)`] GMT_FREE2_INJ) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(R:A) = group_mul G (group_pow G P (FST((cd:A->num#num) R)))
                          (group_pow G Q (SND(cd R))) /\
      (S:A) = group_mul G (group_pow G P (FST((cd:A->num#num) S)))
                          (group_pow G Q (SND(cd S)))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "eq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

let GMT_COORD_ACTION = prove
 (`!G (P:A) Q n (cd:A->num#num).
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> FST(cd R) < n /\ SND(cd R) < n) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j))
        ==> !fr (r:K->int^2^2) g R.
              group_homomorphism(G,G) fr /\
              r g = ring_mat2 (&(FST(cd(fr P)))) (&(FST(cd(fr Q))))
                              (&(SND(cd(fr P)))) (&(SND(cd(fr Q)))) /\
              R IN group_carrier G /\ group_pow G R n = group_id G
              ==> RESTRICTION {i | i < 2}
                   (\i. ring_coset (integer_mod_ring n)
                          {ring_0(integer_mod_ring n)}
                          (if i = 0 then &(FST(cd(fr R)))
                           else &(SND(cd(fr R))))) =
                  matrix_action
                   (quotient_ring (integer_mod_ring n)
                                  {ring_0(integer_mod_ring n)})
                   (\g. ring_matrix_map
                         (ring_coset (integer_mod_ring n)
                                     {ring_0(integer_mod_ring n)})
                         (r g)) g
                   (RESTRICTION {i | i < 2}
                     (\i. ring_coset (integer_mod_ring n)
                            {ring_0(integer_mod_ring n)}
                            (if i = 0 then &(FST(cd R))
                             else &(SND(cd R)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `cd:A->num#num`;
                 `fr:A->A`; `R:A`] GRA_COORDS_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr:A->A`; `P:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `fr:A->A`; `Q:A`; `n:num`]
    GRA_HOM_TORSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FST; SND] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GMT_FREE2_ACTION THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GMT part 3: the bijection e on torsion. For an integer curve and a field  *)
(* monomorphism e : k -> c of algebraically closed fields of characteristic  *)
(* 0, ec_map e maps E[n](k) onto E[n](c) (injective, and both have n^2       *)
(* points), so a basis (P,Q) of E[n](k) gives the basis (eP,eQ) of E[n](c)   *)
(* with the same coordinates, and the matrix of L2G t in (P,Q) is that of t  *)
(* in (eP,eQ) (e o L2G t = t o e).                                           *)
(* ------------------------------------------------------------------------- *)

let GMT_TORS_IMAGE = prove
 (`!(k:A ring) (c:C ring) e A1 A2 A3 A4 A6 n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0)
        ==> IMAGE (ec_map e)
              (ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) n) =
            ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                    ring_of_int c A4,ring_of_int c A6) n /\
            (!R1 R2. R1 IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) n /\
                     R2 IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) n
                     ==> ec_map e
                          (ec_add(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) R1 R2) =
                         ec_add(c,ring_of_int c A1,ring_of_int c A2,
                                ring_of_int c A3,ring_of_int c A4,
                                ring_of_int c A6)
                          (ec_map e R1) (ec_map e R2)) /\
            (!R1 R2. R1 IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) n /\
                     R2 IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) n /\
                     ec_map e R1 = ec_map e R2
                     ==> R1 = R2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (e:A->C)(ring_of_int k m) = ring_of_int c m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  MP_TAC(ISPECL [`c:C ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `n:num`] EC_TORSION_MAP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `n:num`] EC_TORSION_CARD) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `ring_of_int (c:C ring) A1`; `ring_of_int (c:C ring) A2`;
                 `ring_of_int (c:C ring) A3`; `ring_of_int (c:C ring) A4`;
                 `ring_of_int (c:C ring) A6`; `n:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[RING_OF_INT; DIVIDES_ZERO] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ec_tors] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`;
                   `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                   `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                   `ring_of_int (k:A ring) A6`; `R1:(A#A)option`;
                   `R2:(A#A)option`] EC_ADD_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GMT_TORS_TRANSFER = prove
 (`!(k:A ring) (c:C ring) e A1 A2 A3 A4 A6 n P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n (P,Q)
        ==> ec_torsion_basis (c,ring_of_int c A1,ring_of_int c A2,
                              ring_of_int c A3,ring_of_int c A4,
                              ring_of_int c A6) n (ec_map e P,ec_map e Q) /\
            !t. ring_automorphism c t
                ==> ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) n (P,Q)
                                  (local_galois_to_global (k,c) e t) =
                    ring_mat2
                     (&(FST(ec_torsion_coords
                             (c,ring_of_int c A1,ring_of_int c A2,
                              ring_of_int c A3,ring_of_int c A4,
                              ring_of_int c A6) n (ec_map e P,ec_map e Q)
                             (ec_map t (ec_map e P)))))
                     (&(FST(ec_torsion_coords
                             (c,ring_of_int c A1,ring_of_int c A2,
                              ring_of_int c A3,ring_of_int c A4,
                              ring_of_int c A6) n (ec_map e P,ec_map e Q)
                             (ec_map t (ec_map e Q)))))
                     (&(SND(ec_torsion_coords
                             (c,ring_of_int c A1,ring_of_int c A2,
                              ring_of_int c A3,ring_of_int c A4,
                              ring_of_int c A6) n (ec_map e P,ec_map e Q)
                             (ec_map t (ec_map e P)))))
                     (&(SND(ec_torsion_coords
                             (c,ring_of_int c A1,ring_of_int c A2,
                              ring_of_int c A3,ring_of_int c A4,
                              ring_of_int c A6) n (ec_map e P,ec_map e Q)
                             (ec_map t (ec_map e Q)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  MP_TAC(ISPECL [`c:C ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`; `n:num`] GMT_TORS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `c:C ring`;
                 `ring_of_int (c:C ring) A1`; `ring_of_int (c:C ring) A2`;
                 `ring_of_int (c:C ring) A3`; `ring_of_int (c:C ring) A4`;
                 `ring_of_int (c:C ring) A6`; `ec_map (e:A->C)`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`]
    GPC_EC_BASIS_TORS_ISO) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_automorphism k (local_galois_to_global (k:A ring,c:C ring) e t) /\
    ring_homomorphism(k,k) (local_galois_to_global (k:A ring,c:C ring) e t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM;
                  GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. local_galois_to_global (k:A ring,c:C ring) e t (ring_of_int k m) =
        ring_of_int k m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6),
      ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))
     (ec_map (local_galois_to_global (k:A ring,c:C ring) e t))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM group_endomorphism] THEN
    MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    MATCH_MP_TAC TMC_EC_MAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) n
        ==> ec_torsion_coords
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) n (P,Q)
             (ec_map (local_galois_to_global (k:A ring,c:C ring) e t) X) =
            ec_torsion_coords
             (c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
              ring_of_int c A4,ring_of_int c A6) n
             (ec_map (e:A->C) P,ec_map e Q) (ec_map t (ec_map e X))`
  (LABEL_TAC "lg") THENL
   [X_GEN_TAC `X:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`;
                   `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                   `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                   `ring_of_int (k:A ring) A6`; `X:(A#A)option`]
      EC_MAP_LOCAL_GALOIS_TO_GLOBAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC
       `(X:(A#A)option) IN
        ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) n` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "cd" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                   `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                   `ring_of_int (k:A ring) A6`; `n:num`]
      EC_TORS_GROUP_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC GRA_HOM_TORSION THEN
    EXISTS_TAC
     `ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_galois_rep] THEN
  USE_THEN "lg" (fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* GMT part 4: the coordinate isomorphism for a curve over a field c with a  *)
(* basis of E[n](c), equivariant for ring automorphisms of c fixing the      *)
(* coefficients, and the main theorem.                                       *)
(* ------------------------------------------------------------------------- *)

let GMT_EC_COORD_ISO = prove
 (`!(c:C ring) b1 b2 b3 b4 b6 n P Q.
        field c /\
        b1 IN ring_carrier c /\ b2 IN ring_carrier c /\ b3 IN ring_carrier c /\
        b4 IN ring_carrier c /\ b6 IN ring_carrier c /\
        ~(ec_disc(c,b1,b2,b3,b4,b6) = ring_0 c) /\ ~(n = 0) /\
        ec_torsion_basis (c,b1,b2,b3,b4,b6) n (P,Q)
        ==> ?j. group_isomorphism
                 (subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                                     (ec_tors(c,b1,b2,b3,b4,b6) n),
                  FST(free_module
                       (quotient_ring (integer_mod_ring n)
                                      {ring_0(integer_mod_ring n)})
                       {i | i < 2})) j /\
                !(r:K->int^2^2) g t R.
                  ring_automorphism c t /\
                  t b1 = b1 /\ t b2 = b2 /\ t b3 = b3 /\ t b4 = b4 /\
                  t b6 = b6 /\
                  r g = ring_mat2
                         (&(FST(ec_torsion_coords (c,b1,b2,b3,b4,b6) n (P,Q)
                                  (ec_map t P))))
                         (&(FST(ec_torsion_coords (c,b1,b2,b3,b4,b6) n (P,Q)
                                  (ec_map t Q))))
                         (&(SND(ec_torsion_coords (c,b1,b2,b3,b4,b6) n (P,Q)
                                  (ec_map t P))))
                         (&(SND(ec_torsion_coords (c,b1,b2,b3,b4,b6) n (P,Q)
                                  (ec_map t Q)))) /\
                  R IN ec_tors(c,b1,b2,b3,b4,b6) n
                  ==> j(ec_map t R) =
                      matrix_action
                       (quotient_ring (integer_mod_ring n)
                                      {ring_0(integer_mod_ring n)})
                       (\g. ring_matrix_map
                             (ring_coset (integer_mod_ring n)
                                         {ring_0(integer_mod_ring n)})
                             (r g)) g (j R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `b1:C`; `b2:C`; `b3:C`; `b4:C`; `b6:C`;
                 `n:num`; `P:(C#C)option`; `Q:(C#C)option`]
    GRA_EC_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP GMT_COORD_ACTION th) THEN
                       MP_TAC(MATCH_MP GMT_COORD_ISO th)) THEN
  MP_TAC(ISPECL [`c:C ring`; `b1:C`; `b2:C`; `b3:C`; `b4:C`; `b6:C`;
                 `n:num`] EC_TORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "act") THEN
  EXISTS_TAC
   `\R. RESTRICTION {i | i < 2}
         (\i. ring_coset (integer_mod_ring n) {ring_0(integer_mod_ring n)}
                (if i = 0
                 then &(FST(ec_torsion_coords (c:C ring,b1,b2,b3,b4,b6) n
                              (P,Q) R))
                 else &(SND(ec_torsion_coords (c,b1,b2,b3,b4,b6) n
                              (P,Q) R))))` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  USE_THEN "act" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ETA_AX; GSYM group_endomorphism] THEN
  MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
  MATCH_MP_TAC TMC_EC_MAP_AUTOMORPHISM THEN ASM_REWRITE_TAC[]);;

let EC_FLAT_GALOIS_MODULE_MATRIX = prove
 (`!(k:A ring) (c:C ring) hc e A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(k,c) e /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) /\
        flat_galois_module
         (padic_integer_ring p,c) (hc o padic_integer_inclusion p)
         (subgroup_generated
           (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                       ring_of_int c A4,ring_of_int c A6))
           (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                      ring_of_int c A4,ring_of_int c A6) p))
         (\g. ec_map g)
        ==> flat_galois_module
             (padic_integer_ring p,c) (hc o padic_integer_inclusion p)
             (FST(free_module
                   (quotient_ring (integer_mod_ring p)
                                  {ring_0(integer_mod_ring p)})
                   {i | i < dimindex(:2)}))
             (\t. matrix_action
                   (quotient_ring (integer_mod_ring p)
                                  {ring_0(integer_mod_ring p)})
                   (\g. ring_matrix_map
                         (ring_coset (integer_mod_ring p)
                                     {ring_0(integer_mod_ring p)})
                         (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6) p (P,Q) g))
                   (local_galois_to_global (k,c) e t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[DIMINDEX_2] THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] GMT_TORS_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rho")) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `ring_of_int (c:C ring) A1`; `ring_of_int (c:C ring) A2`;
                 `ring_of_int (c:C ring) A3`; `ring_of_int (c:C ring) A4`;
                 `ring_of_int (c:C ring) A6`; `p:num`;
                 `ec_map (e:A->C) P`; `ec_map (e:A->C) Q`]
    (INST_TYPE [`:A->A`,`:K`] GMT_EC_COORD_ISO)) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:(C#C)option->num->int->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act"))) THEN
  SUBGOAL_THEN
   `ring_monomorphism(padic_integer_ring p,c)
      ((hc:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `hc:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(hc:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `subgroup_generated
      (ec_group(c:C ring,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                ring_of_int c A4,ring_of_int c A6))
      (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
               ring_of_int c A4,ring_of_int c A6) p)`;
    `\g:C->C. ec_map g`] FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  EXISTS_TAC `j:(C#C)option->num->int->bool` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `R:(C#C)option`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(R:(C#C)option) IN
    ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
            ring_of_int c A4,ring_of_int c A6) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(R:(C#C)option) IN group_carrier
       (subgroup_generated
         (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                   ring_of_int c A4,ring_of_int c A6))
         (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                  ring_of_int c A4,ring_of_int c A6) p))` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism c (t:C->C) /\ ring_homomorphism(c,c) t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM;
                  GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (t:C->C)(ring_of_int c m) = ring_of_int c m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN USE_THEN "act" MATCH_MP_TAC THEN
  USE_THEN "rho" (fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* rho_{E,p} is flat at a good odd prime p.                                  *)
(* ------------------------------------------------------------------------- *)

(* An integer prime to p is a unit of Z_p: Z_p is local with maximal ideal   *)
(* (p), and d x = 1 + p y for some integers x, y.                            *)

let GFA_ZP_UNIT = prove
 (`!p d. prime p /\ ~((&p:int) divides d)
         ==> ring_unit (padic_integer_ring p)
                       (ring_of_int (padic_integer_ring p) d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN `local_ring(padic_integer_ring p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int (padic_integer_ring p) (&p) IN
    ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    REWRITE_TAC[RING_OF_INT; IN_SING] THEN
    MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING_OF_INT;
                 I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:int`; `&p:int`] INT_BEZOUT_PRIME) THEN
  ASM_REWRITE_TAC[INT_PRIME] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
  SUBGOAL_THEN
   `~ring_unit (padic_integer_ring p)
      (ring_mul (padic_integer_ring p)
        (ring_of_int (padic_integer_ring p) (&p))
        (ring_of_int (padic_integer_ring p) y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`;
      `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_mul (padic_integer_ring p)
        (ring_of_int (padic_integer_ring p) (&p))
        (ring_of_int (padic_integer_ring p) y)` o MATCH_MP (SET_RULE
       `s = {x:A | P x /\ ~Q x} ==> !a. a IN s ==> ~Q a`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (padic_integer_ring p)
     (ring_of_int (padic_integer_ring p) (&1 + &p * y))`
  MP_TAC THENL
   [REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_1] THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o ONCE_REWRITE_RULE[INT_ADD_SYM]) THEN
    SIMP_TAC[RING_OF_INT_MUL; RING_UNIT_MUL_EQ; RING_OF_INT]]);;

(* E[p](c) is flat over Z_p for an integer model with good reduction at an   *)
(* odd p: EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_ODD at the images of the A_i  *)
(* in Z_p, which h o padic_integer_inclusion p maps to ring_of_int c A_i.    *)

let GFA_TORS_FLAT = prove
 (`!p (c:C ring) h A1 A2 A3 A4 A6.
        prime p /\ ~(p = 2) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                           ring_of_int c A4,ring_of_int c A6))
               (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                          ring_of_int c A4,ring_of_int c A6) p))
             (\g. ec_map g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `ring_of_int (padic_integer_ring p) A1`;
                 `ring_of_int (padic_integer_ring p) A2`;
                 `ring_of_int (padic_integer_ring p) A3`;
                 `ring_of_int (padic_integer_ring p) A4`;
                 `ring_of_int (padic_integer_ring p) A6`]
    EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_ODD) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ] THEN
  MATCH_MP_TAC GFA_ZP_UNIT THEN ASM_REWRITE_TAC[]);;

(* Over a trivial ring q the free module q^N is trivial, so it is a flat     *)
(* Galois module for any matrix action (FLAT_GALOIS_MODULE_TRIVIAL).         *)

let GFA_FLAT_TRIVIAL = prove
 (`!(r:A ring) (w:D ring) u (q:R ring) (rho:H->R^N^N) (m:(D->D)->H).
        ring_homomorphism(r,w) u /\ trivial_ring q
        ==> flat_galois_module (r,w) u
              (FST(free_module q {i | i < dimindex(:N)}))
              (\t. matrix_action q rho (m t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_GALOIS_MODULE_TRIVIAL THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [trivial_ring]) THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; CARRIER_FREE_MODULE] THEN
  ASM_REWRITE_TAC[IN_SING] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; EXTENSIONAL] THEN
    X_GEN_TAC `v:num->R` THEN EQ_TAC THENL
     [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      SIMP_TAC[] THEN
      REWRITE_TAC[MESON[] `(p /\ ~((if p then a else b:R) = a)) <=> F`] THEN
      REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY]];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[matrix_action; unshift_vector; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `1 <= (i:num) + 1 /\ i + 1 <= dimindex(:N)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
    MATCH_MP_TAC(MESON[IN_SING] `!x s a:R. x IN s /\ s = {a} ==> x = a`) THEN
    EXISTS_TAC `ring_carrier(q:R ring)` THEN
    CONJ_TAC THENL [REWRITE_TAC[RING_SUM]; ASM_REWRITE_TAC[]]]);;

(* The target for a given algebraically closed c, algebraic over Q_p via     *)
(* hc, and an embedding e of k into c, at any type C.                        *)

let GFA_FLAT_AT_PADIC = prove
 (`!(k:A ring) (c:C ring) hc e A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(k,c) e /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
             (integer_mod_ring p) {ring_0(integer_mod_ring p)}
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,
                    ring_of_int (k:A ring) A6) p (P:(A#A)option,Q)`;
    `p:num`; `c:C ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `e:A->C`]
   GALOIS_REP_FLAT_AT_OF_PADIC) THEN
  ASM_SIMP_TAC[FIELD_IMP_LOCAL_RING; FIELD_IMP_NOETHERIAN_RING;
               PROPER_IDEAL_0; FIELD_IMP_NONTRIVIAL_RING] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] GXB_QBAR_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_RESIDUAL) THEN
    ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[RESIDUAL_GALOIS_REP_ADIC];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_flat_at_padic] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`ring_carrier(quotient_ring (integer_mod_ring p)
                     {ring_0(integer_mod_ring p)})`;
      `ring_carrier(integer_mod_ring p)`] CARD_LE_FINITE) THEN
    ASM_SIMP_TAC[CARD_LE_QUOTIENT_RING; RING_IDEAL_0;
                 FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `J:int->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `J:int->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [FIELD_EQ_TRIVIAL_IDEALS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `c:C ring`;
      `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `e:A->C`;
      `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
      `P:(A#A)option`; `Q:(A#A)option`] EC_FLAT_GALOIS_MODULE_MATRIX) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GFA_TORS_FLAT THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GFA_FLAT_TRIVIAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `hc:((num->int->bool)#(num->int->bool)->bool)->C`]
        PADIC_INTEGER_RING_EMBEDDED) THEN
      ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[TRIVIAL_QUOTIENT_RING; proper_ideal; PSUBSET_IRREFL]]]);;

(* ------------------------------------------------------------------------- *)
(* The target: c is an algebraic closure of Q_p at the type of Q_p's         *)
(* carrier paired with num, and e : k -> c is from PADIC_EMBEDDING_EXISTS.   *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_FLAT_AT_GOOD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
             (integer_mod_ring p) {ring_0(integer_mod_ring p)}
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `padic_number_field p` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`
   (X_CHOOSE_THEN
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`; `k:A ring`]
   PADIC_EMBEDDING_EXISTS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `e:A->((num->int->bool)#(num->int->bool)->bool)#num`) THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`;
    `e:A->((num->int->bool)#(num->int->bool)->bool)#num`]
   GFA_FLAT_AT_PADIC) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecflatgood_iface;;
type_invention_error := ellport_ecflatgood_tie;;
