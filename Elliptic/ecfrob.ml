(* ========================================================================= *)
(* Frobenius on an elliptic curve over a finite field, and the number of     *)
(* points over finite extensions.                                            *)
(*                                                                           *)
(* Let E have Delta <> 0 over the finite field F with q elements, and put a  *)
(* = q + 1 - #E(F). The Frobenius map phi is an endomorphism of degree q and *)
(* trace a (EC_FENDO_FROB, EC_FDEG_FROB), so the general characteristic      *)
(* equation in ecend.ml gives phi^2 - a phi + q = 0 (EC_FROB_CHAR_EQ); its   *)
(* dual is the Verschiebung a - phi (EC_FDUAL_FROB).                         *)
(*                                                                           *)
(* Iterating gives phi^n(xi) = A_n phi(xi) + B_n xi (EC_FROB_ITER). Base     *)
(* change to an extension K of F of degree n then gives #E(K) = q^n + 1 -    *)
(* s_n, where s_0 = 2, s_1 = a and s_(n+2) = a s_(n+1) - q s_n               *)
(* (EC_POINT_COUNT_EXTENSION). Since a^2 <= 4 q, also s_n^2 <= 4 q^n for     *)
(* every n (EC_HASSE_EXTENSION).                                             *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecend.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecfrob_iface = !the_interface;;
let ellport_ecfrob_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field L, removed at the    *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The trace of Frobenius, the trace sequence s_n and the coefficients       *)
(* (A_n,B_n) with phi^n = A_n phi + B_n.                                     *)
(* ------------------------------------------------------------------------- *)

let ec_trace = define
 `ec_trace(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        &(CARD(ring_carrier f)) + &1 -
        &(CARD(ec_curve(f,a1,a2,a3,a4,a6))):int`;;

let ec_trace_seq = define
 `(ec_trace_seq (q:int) (a:int) 0 = &2) /\
  (ec_trace_seq q a (SUC 0) = a) /\
  (ec_trace_seq q a (SUC(SUC n)) =
        a * ec_trace_seq q a (SUC n) - q * ec_trace_seq q a n)`;;

let ec_frob_coeffs = define
 `(ec_frob_coeffs (q:int) (a:int) 0 = (&0,&1)) /\
  (ec_frob_coeffs q a (SUC n) =
        (a * FST(ec_frob_coeffs q a n) + SND(ec_frob_coeffs q a n),
         --(q * FST(ec_frob_coeffs q a n))))`;;

let QF3_FROB_NORM = prove
 (`!q a n.
        q * FST(ec_frob_coeffs q a n) pow 2 +
        a * FST(ec_frob_coeffs q a n) * SND(ec_frob_coeffs q a n) +
        SND(ec_frob_coeffs q a n) pow 2 = q pow n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ec_frob_coeffs; INT_POW] THENL
   [INT_ARITH_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING]);;

let QF3_FROB_TRACE = prove
 (`!q a n.
        a * FST(ec_frob_coeffs q a n) + &2 * SND(ec_frob_coeffs q a n) =
        ec_trace_seq q a n /\
        a * FST(ec_frob_coeffs q a (SUC n)) +
        &2 * SND(ec_frob_coeffs q a (SUC n)) =
        ec_trace_seq q a (SUC n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ec_frob_coeffs; ec_trace_seq] THEN INT_ARITH_TAC;
    FIRST_X_ASSUM(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ec_trace_seq] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_frob_coeffs] THEN CONV_TAC INT_RING]);;

let EC_FROB_COEFFS = prove
 (`!q a n.
        q * FST(ec_frob_coeffs q a n) pow 2 +
        a * FST(ec_frob_coeffs q a n) * SND(ec_frob_coeffs q a n) +
        SND(ec_frob_coeffs q a n) pow 2 = q pow n /\
        a * FST(ec_frob_coeffs q a n) + &2 * SND(ec_frob_coeffs q a n) =
        ec_trace_seq q a n`,
  REWRITE_TAC[QF3_FROB_NORM; QF3_FROB_TRACE]);;

let EC_TRACE_SEQ_2 = prove
 (`!q a. ec_trace_seq q a 2 = a pow 2 - &2 * q`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV(TOP_DEPTH_CONV num_CONV))) THEN
  REWRITE_TAC[ec_trace_seq] THEN INT_ARITH_TAC);;

let EC_TRACE_SEQ_SQUARE = prove
 (`!q a n. ec_trace_seq q a n pow 2 =
           &4 * q pow n +
           (a pow 2 - &4 * q) * FST(ec_frob_coeffs q a n) pow 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`q:int`; `a:int`; `n:num`] EC_FROB_COEFFS) THEN
  CONV_TAC INT_RING);;

let EC_TRACE_SEQ_BOUND = prove
 (`!q a n. a pow 2 <= &4 * q ==> ec_trace_seq q a n pow 2 <= &4 * q pow n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EC_TRACE_SEQ_SQUARE] THEN
  MP_TAC(SPECL [`(&4 * q - a pow 2):int`; `FST(ec_frob_coeffs q a n) pow 2`]
    INT_LE_MUL) THEN
  REWRITE_TAC[INT_LE_POW_2] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Frobenius as an endomorphism.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_FROB_ODD = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fodd(f,a1,a2,a3,a4,a6) (ec_generic(f,a1,a2,a3,a4,a6)) /\
            ec_fodd(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) /\
            ec_fodd(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                        (ec_generic(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fodd(f,a1,a2,a3,a4,a6) (ec_generic(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FODD_SUBGROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_FODD_FROB THEN ASM_REWRITE_TAC[]);;

let EC_FROB_BASICS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> abelian_group(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map(ec_ffrob(f,a1,a2,a3,a4,a6))) /\
            ec_generic(f,a1,a2,a3,a4,a6) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                   (ec_generic(f,a1,a2,a3,a4,a6)) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_MAPS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_ODD) THEN
  ASM_SIMP_TAC[ec_fodd]);;

let EC_FROB_COMB_IN = prove
 (`!f a1 a2 a3 a4 a6:A m n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_frob_comb(f,a1,a2,a3,a4,a6) m n IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FROB_BASICS) THEN
  ASM_SIMP_TAC[ec_frob_comb; GROUP_MUL; GROUP_ZPOW]);;

let EC_FSUBST_FROB = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fsubst(f,a1,a2,a3,a4,a6)
              (ec_ffrob(f,a1,a2,a3,a4,a6)
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)),
               ec_ffrob(f,a1,a2,a3,a4,a6)
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) z =
            ec_ffrob(f,a1,a2,a3,a4,a6) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFROB) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFCOMPOSE_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
                 `ec_ffrob(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`]
    ECFCOMPOSE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC EC_FSUBST_GENERIC THEN
  ASM_REWRITE_TAC[]);;

let EC_FCOMP_FROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (!q. q = NONE \/
                 ec_fodd(f,a1,a2,a3,a4,a6) q /\
                 ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0)
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6)
                       (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                               (ec_generic(f,a1,a2,a3,a4,a6))) q =
                     ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) q) /\
            (!p. p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
                       (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                               (ec_generic(f,a1,a2,a3,a4,a6))) =
                     ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `q:(ecL#ecL)option` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ec_fcomp; ec_map] THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `q:(ecL#ecL)option`]
      EC_HEIGHT_POS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_fdeg]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FROB_BASICS) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:ecL`; `y:ecL`] EC_FODD_SUBST) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; ec_fcomp] THEN
    STRIP_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `p:(ecL#ecL)option` THEN DISCH_TAC THEN
    REWRITE_TAC[ec_generic; ec_map; ec_fcomp] THEN
    MATCH_MP_TAC EC_MAP_EQ_CURVE THEN
    MAP_EVERY EXISTS_TAC
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`] THEN
    ASM_SIMP_TAC[EC_FSUBST_FROB] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(p:(ecL#ecL)option) IN
                 group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))` THEN
    ASM_REWRITE_TAC[ec_fcurve; IN]]);;

let EC_FENDO_FROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fendo(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fendo] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_ODD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FODD_SUBGROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCOMP_FROB) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_BASICS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_SMT_TAC[ec_fodd]);;

let EC_FDEG_FROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fdeg(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            CARD(ring_carrier f) /\
            ec_ftrace(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            ec_trace(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FROB_BASICS) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `&1:int`; `&0:int`; `&0:int`; `&1:int`]
    EC_FROB_COMB_PARALLELOGRAM) THEN
  ASM_REWRITE_TAC[INT_ADD_LID; INT_ADD_RID; INT_SUB_RZERO; INT_SUB_LZERO] THEN
  ASM_SIMP_TAC[EC_HASSE_LOCAL_COUNT] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_COMB_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ec_frob_comb; GROUP_ZPOW_1; GROUP_ZPOW_0; GROUP_MUL_RID;
               GROUP_ZPOW] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ec_fdeg; ec_ftrace; ec_trace] THEN
  REWRITE_TAC[GSYM ec_fdeg] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_fdeg] THEN ASM_ARITH_TAC);;

let EC_FROB_COMB_HEIGHT = prove
 (`!f a1 a2 a3 a4 a6:A m n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> &(ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6))
                          (ec_frob_comb(f,a1,a2,a3,a4,a6) m n)):int =
            &(CARD(ring_carrier f)) * m pow 2 +
            ec_trace(f,a1,a2,a3,a4,a6) * m * n + n pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP EC_FDEG_FROB th)]) THEN
  REWRITE_TAC[ec_frob_comb; GSYM ec_fdeg] THEN
  MATCH_MP_TAC EC_FENDO_DEG_FORM THEN
  POP_ASSUM(STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[EC_FENDO_FROB]);;

let EC_FROB_CHAR_EQ = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            ec_frob_comb(f,a1,a2,a3,a4,a6) (ec_trace(f,a1,a2,a3,a4,a6))
                                           (--(&(CARD(ring_carrier f))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP EC_FDEG_FROB th)]) THEN
  REWRITE_TAC[ec_frob_comb] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `ec_map (ec_ffrob(f:A ring,a1,a2,a3,a4,a6))
             (ec_generic(f,a1,a2,a3,a4,a6))`] EC_FENDO_CHAR_EQ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCOMP_FROB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FROB_BASICS) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_FENDO_FROB]);;

let EC_FDUAL_FROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fdual(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_generic(f,a1,a2,a3,a4,a6)) (ec_trace(f,a1,a2,a3,a4,a6)))
              (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                         (ec_generic(f,a1,a2,a3,a4,a6)))) /\
            ec_fcomp(f,a1,a2,a3,a4,a6)
              (ec_fdual(f,a1,a2,a3,a4,a6)
                (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                        (ec_generic(f,a1,a2,a3,a4,a6))))
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_generic(f,a1,a2,a3,a4,a6)) (&(CARD(ring_carrier f))) /\
            ec_fcomp(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6)))
              (ec_fdual(f,a1,a2,a3,a4,a6)
                (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                        (ec_generic(f,a1,a2,a3,a4,a6)))) =
            group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_generic(f,a1,a2,a3,a4,a6)) (&(CARD(ring_carrier f)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP EC_FDEG_FROB th)]) THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_fdual]; ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `ec_map (ec_ffrob(f:A ring,a1,a2,a3,a4,a6))
             (ec_generic(f,a1,a2,a3,a4,a6))`] EC_FDUAL) THEN
  ASM_SIMP_TAC[EC_FENDO_FROB]);;

(* ------------------------------------------------------------------------- *)
(* Iterates of Frobenius and the number of points over finite extensions.    *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_ZPOW2_SUBST = prove
 (`!G (x:A) y a b m n.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G
              (group_zpow G (group_mul G (group_zpow G x a) (group_zpow G y b))
                          m)
              (group_zpow G x n) =
            group_mul G (group_zpow G x (a * m + n)) (group_zpow G y (b * m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GSYM GROUP_ZPOW_MUL;
               GROUP_ZPOW_ADD] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_ZPOW] THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[abelian_group; GROUP_ZPOW]);;

let EC_FROB_COMB_STEP = prove
 (`!f a1 a2 a3 a4 a6:A m n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                   (ec_frob_comb(f,a1,a2,a3,a4,a6) m n) =
            ec_frob_comb(f,a1,a2,a3,a4,a6)
              (ec_trace(f,a1,a2,a3,a4,a6) * m + n)
              (--(&(CARD(ring_carrier f)) * m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_FROB_CHAR_EQ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FROB_BASICS) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ec_frob_comb] THEN
  FIRST_ASSUM(fun hom -> ASM_SIMP_TAC[GROUP_ZPOW;
    MATCH_MP GROUP_HOMOMORPHISM_MUL hom;
    MATCH_MP GROUP_HOMOMORPHISM_ZPOW hom]) THEN
  REWRITE_TAC[ec_frob_comb] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_ZPOW2_SUBST; INT_MUL_LNEG]);;

let EC_FROB_ITER = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !n. ITER n (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)))
                       (ec_generic(f,a1,a2,a3,a4,a6)) =
                ec_frob_comb(f,a1,a2,a3,a4,a6)
                 (FST(ec_frob_coeffs (&(CARD(ring_carrier f)))
                                     (ec_trace(f,a1,a2,a3,a4,a6)) n))
                 (SND(ec_frob_coeffs (&(CARD(ring_carrier f)))
                                     (ec_trace(f,a1,a2,a3,a4,a6)) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FROB_BASICS) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ec_frob_coeffs] THENL
   [ASM_SIMP_TAC[ec_frob_comb; GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_MUL_LID];
    ASM_SIMP_TAC[EC_FROB_COMB_STEP; INT_MUL_LNEG]]);;

let EC_FROB_ITER_HEIGHT = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fodd(f,a1,a2,a3,a4,a6)
             (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
               (ITER n (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)))
                       (ec_generic(f,a1,a2,a3,a4,a6)))
               (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                          (ec_generic(f,a1,a2,a3,a4,a6)))) /\
            &(ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6))
               (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ITER n (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)))
                         (ec_generic(f,a1,a2,a3,a4,a6)))
                 (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                            (ec_generic(f,a1,a2,a3,a4,a6))))):int =
            &(CARD(ring_carrier f)) pow n + &1 -
            ec_trace_seq (&(CARD(ring_carrier f)))
                         (ec_trace(f,a1,a2,a3,a4,a6)) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EC_FROB_ITER th]) THEN
  ABBREV_TAC `A = FST(ec_frob_coeffs (&(CARD(ring_carrier(f:A ring))))
                                     (ec_trace(f,a1,a2,a3,a4,a6)) n)` THEN
  ABBREV_TAC `B = SND(ec_frob_coeffs (&(CARD(ring_carrier(f:A ring))))
                                     (ec_trace(f,a1,a2,a3,a4,a6)) n)` THEN
  SUBGOAL_THEN
   `group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
      (ec_frob_comb(f,a1,a2,a3,a4,a6) A B)
      (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_generic(f,a1,a2,a3,a4,a6))) =
    ec_frob_comb(f,a1,a2,a3,a4,a6) A (B - &1)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FROB_BASICS) THEN
    ASM_SIMP_TAC[ec_frob_comb; GSYM GROUP_MUL_ASSOC; GROUP_ZPOW; GROUP_INV;
                 GROUP_ZPOW_SUB; group_div; GROUP_ZPOW_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FODD_SUBGROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FROB_ODD) THEN
    ASM_SIMP_TAC[ec_frob_comb];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP EC_FROB_COMB_HEIGHT th]) THEN
    MP_TAC(SPECL [`&(CARD(ring_carrier(f:A ring))):int`;
                  `ec_trace(f:A ring,a1,a2,a3,a4,a6)`; `n:num`]
      EC_FROB_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING]);;

let EC_POINT_COUNT_EXTENSION = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n.
        field f /\ FINITE(ring_carrier f) /\
        field k /\ FINITE(ring_carrier k) /\ ring_monomorphism(f,k) h /\
        CARD(ring_carrier k) = CARD(ring_carrier f) EXP n /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> &(CARD(ec_curve(k,h a1,h a2,h a3,h a4,h a6))):int =
            &(CARD(ring_carrier f)) pow n + &1 -
            ec_trace_seq (&(CARD(ring_carrier f)))
                         (ec_trace(f,a1,a2,a3,a4,a6)) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\ h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_HASSE_LOCAL_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_FROB_ITER_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
      (ITER n (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)))
              (ec_generic(f,a1,a2,a3,a4,a6)))
      (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_generic(f,a1,a2,a3,a4,a6)))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC EC_FODD_RATIONAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "gen")
   (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_BASICS) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_FROB_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ITER n (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)))
           (ec_generic(f,a1,a2,a3,a4,a6)) IN
    group_carrier(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FROB_ITER; EC_FROB_COMB_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k)
      (ITER n (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)))
              (ec_generic(f,a1,a2,a3,a4,a6))) =
    ec_map (ec_ffrob(k,h a1,h a2,h a3,h a4,h a6))
           (ec_generic(k,h a1,h a2,h a3,h a4,h a6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[EC_MAP_ITER; EC_MAP_COMPOSE] THEN
    USE_THEN "gen" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[EC_MAP_COMPOSE] THEN MATCH_MP_TAC EC_MAP_EQ_CURVE THEN
    MAP_EVERY EXISTS_TAC
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `n:num`] EC_FBASE_FROB) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GENERIC_ODD) THEN
      ASM_SIMP_TAC[GSYM ec_fcurve]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun hom -> ASM_SIMP_TAC[GROUP_INV;
    MATCH_MP GROUP_HOMOMORPHISM_MUL hom;
    MATCH_MP GROUP_HOMOMORPHISM_INV hom]) THEN
  USE_THEN "gen" SUBST1_TAC THEN
  ASM_SIMP_TAC[ec_frob_comb; GROUP_ZPOW_1; GROUP_ZPOW_NEG]);;

let EC_POINT_COUNT_QUADRATIC = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\
        field k /\ FINITE(ring_carrier k) /\ ring_monomorphism(f,k) h /\
        CARD(ring_carrier k) = CARD(ring_carrier f) EXP 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> &(CARD(ec_curve(k,h a1,h a2,h a3,h a4,h a6))):int =
            &(CARD(ec_curve(f,a1,a2,a3,a4,a6))) *
            (&2 * &(CARD(ring_carrier f)) + &2 -
             &(CARD(ec_curve(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP EC_POINT_COUNT_EXTENSION) THEN
  REWRITE_TAC[EC_TRACE_SEQ_2; ec_trace] THEN INT_ARITH_TAC);;

let EC_TRACE_HASSE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_trace(f,a1,a2,a3,a4,a6) pow 2 <= &4 * &(CARD(ring_carrier f))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_HASSE_BOUND) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; ec_trace] THEN
  INT_ARITH_TAC);;

let EC_HASSE_EXTENSION = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_trace_seq (&(CARD(ring_carrier f)))
                         (ec_trace(f,a1,a2,a3,a4,a6)) n pow 2
            <= &4 * &(CARD(ring_carrier f)) pow n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC EC_TRACE_SEQ_BOUND THEN
  MATCH_MP_TAC EC_TRACE_HASSE THEN ASM_REWRITE_TAC[]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecfrob_iface;;
type_invention_error := ellport_ecfrob_tie;;
