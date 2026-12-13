(* ========================================================================= *)
(* The Tate parameter in a complete ring and at a prime of multiplicative    *)
(* reduction, from the formal half (ectatepar.ml); the q-series of the Tate  *)
(* curve's a4 and a6 are any S4, S6 with S4(0) = S6(0) = 0 and S6's          *)
(* q-coefficient -1, as in TATE_PARAMETER_SERIES:                            *)
(*                                                                           *)
(*   in a ring O complete for an ideal m, every x0 in m is 1/j of the curve  *)
(*   y^2 + x y = x^3 + S4(q0) x + S6(q0) for some q0 in m, x0 times a unit,  *)
(*   with c4 a unit and Delta q0 times a unit (TATE_PARAMETER_LOCAL)         *)
(*   for an integer model with multiplicative reduction at p there is q in   *)
(*   pZ_p, Delta times a unit, with j(E_q) = j(E)                            *)
(*   (EC_TATE_PARAMETER_MULTIPLICATIVE), and over Q_p such a curve is        *)
(*   isomorphic to the quadratic twist of E_q by a unit of Z_p               *)
(*   (EC_TATE_PARAMETER_TWIST)                                               *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecflatgood.ml";;
needs "Elliptic/ecgalq3.ml";;
needs "Elliptic/nftwist.ml";;
needs "Elliptic/ecmultvelu.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectateloc_iface = !the_interface;;
let ellport_ectateloc_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Tate parameter in a complete ring.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* c4, c6 and Delta of y^2 + xy = x^3 + S4(y) x + S6(y) are the series ones  *)
(* evaluated at y.                                                           *)
(* ------------------------------------------------------------------------- *)

let TPL_EVAL_INVARIANTS = prove
 (`!(O:A ring) m y S4 S6.
        ring_ideal O m /\ adically_complete O m /\ y IN m /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 IN ring_carrier(powser_ring integer_ring {0})
        ==> ec_c4(O,ring_1 O,ring_0 O,ring_0 O,
                  powser_extend (integer_ring,O) m (ring_of_int O)
                    (\i:num. y) S4,
                  powser_extend (integer_ring,O) m (ring_of_int O)
                    (\i:num. y) S6) =
            powser_extend (integer_ring,O) m (ring_of_int O) (\i:num. y)
             (ec_c4(powser_ring integer_ring {0},
                    ring_1(powser_ring integer_ring {0}),
                    ring_0(powser_ring integer_ring {0}),
                    ring_0(powser_ring integer_ring {0}),S4,S6)) /\
            ec_c6(O,ring_1 O,ring_0 O,ring_0 O,
                  powser_extend (integer_ring,O) m (ring_of_int O)
                    (\i:num. y) S4,
                  powser_extend (integer_ring,O) m (ring_of_int O)
                    (\i:num. y) S6) =
            powser_extend (integer_ring,O) m (ring_of_int O) (\i:num. y)
             (ec_c6(powser_ring integer_ring {0},
                    ring_1(powser_ring integer_ring {0}),
                    ring_0(powser_ring integer_ring {0}),
                    ring_0(powser_ring integer_ring {0}),S4,S6)) /\
            ec_disc(O,ring_1 O,ring_0 O,ring_0 O,
                    powser_extend (integer_ring,O) m (ring_of_int O)
                      (\i:num. y) S4,
                    powser_extend (integer_ring,O) m (ring_of_int O)
                      (\i:num. y) S6) =
            powser_extend (integer_ring,O) m (ring_of_int O) (\i:num. y)
             (ec_disc(powser_ring integer_ring {0},
                      ring_1(powser_ring integer_ring {0}),
                      ring_0(powser_ring integer_ring {0}),
                      ring_0(powser_ring integer_ring {0}),S4,S6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:A ring`; `m:A->bool`; `y:A`] TPC_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`powser_ring integer_ring {0:num}`; `O:A ring`;
                   `powser_extend (integer_ring,O) m (ring_of_int O)
                      (\i:num. y:A)`;
                   `ring_1(powser_ring integer_ring {0:num})`;
                   `ring_0(powser_ring integer_ring {0:num})`;
                   `ring_0(powser_ring integer_ring {0:num})`;
                   `S4:(num->num)->int`; `S6:(num->num)->int`] th))
   [NDV_INV_MAP; EC_DISC_MAP] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[RING_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The Tate parameter in a complete ring.                                    *)
(* ------------------------------------------------------------------------- *)

let TATE_PARAMETER_LOCAL = prove
 (`!(O:A ring) m x0 S4 S6.
        ring_ideal O m /\ adically_complete O m /\ x0 IN m /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S4 monomial_1 = &0 /\
        S6 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 monomial_1 = &0 /\ S6 (monomial_var 0) = --(&1)
        ==> ?q0 w w'.
              q0 IN m /\ ring_unit O w /\ q0 = ring_mul O x0 w /\
              ring_unit O
               (ec_c4(O,ring_1 O,ring_0 O,ring_0 O,
                      powser_extend (integer_ring,O) m (ring_of_int O)
                        (\i:num. q0) S4,
                      powser_extend (integer_ring,O) m (ring_of_int O)
                        (\i:num. q0) S6)) /\
              ec_disc(O,ring_1 O,ring_0 O,ring_0 O,
                      powser_extend (integer_ring,O) m (ring_of_int O)
                        (\i:num. q0) S4,
                      powser_extend (integer_ring,O) m (ring_of_int O)
                        (\i:num. q0) S6) =
              ring_mul O x0
               (ring_pow O
                 (ec_c4(O,ring_1 O,ring_0 O,ring_0 O,
                        powser_extend (integer_ring,O) m (ring_of_int O)
                          (\i:num. q0) S4,
                        powser_extend (integer_ring,O) m (ring_of_int O)
                          (\i:num. q0) S6)) 3) /\
              ring_unit O w' /\
              ec_disc(O,ring_1 O,ring_0 O,ring_0 O,
                      powser_extend (integer_ring,O) m (ring_of_int O)
                        (\i:num. q0) S4,
                      powser_extend (integer_ring,O) m (ring_of_int O)
                        (\i:num. q0) S6) =
              ring_mul O q0 w'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `c4s = ec_c4(powser_ring integer_ring {0:num},
                          ring_1(powser_ring integer_ring {0:num}),
                          ring_0(powser_ring integer_ring {0:num}),
                          ring_0(powser_ring integer_ring {0:num}),
                          S4:(num->num)->int,S6)` THEN
  ABBREV_TAC `dds = ec_disc(powser_ring integer_ring {0:num},
                            ring_1(powser_ring integer_ring {0:num}),
                            ring_0(powser_ring integer_ring {0:num}),
                            ring_0(powser_ring integer_ring {0:num}),
                            S4:(num->num)->int,S6)` THEN
  ABBREV_TAC `xq = ring_mul (powser_ring integer_ring {0:num}) dds
                     (ring_inv (powser_ring integer_ring {0:num})
                       (ring_pow (powser_ring integer_ring {0:num})
                         c4s 3))` THEN
  MP_TAC(SPECL [`S4:(num->num)->int`; `S6:(num->num)->int`;
                `xq:(num->num)->int`] TATE_PARAMETER_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g:(num->num)->int`
      STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`S4:(num->num)->int`; `S6:(num->num)->int`;
                `c4s:(num->num)->int`; `dds:(num->num)->int`]
    TATE_DISC_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `wd:(num->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o SYM))))) THEN
  MP_TAC(SPEC `xq:(num->num)->int` TPC_SHIFT_UNIT) THEN
  ASM_REWRITE_TAC[INTEGER_RING_UNIT] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:(num->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o SYM)))) THEN
  ABBREV_TAC `q0 = powser_extend (integer_ring,O) m (ring_of_int O)
                     (\i:num. x0:A) g` THEN
  SUBGOAL_THEN `(q0:A) IN m` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN MATCH_MP_TAC TPC_EVAL_IN_IDEAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `powser_extend (integer_ring,O) m (ring_of_int O)
                  (\i:num. q0:A) xq = x0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:A ring`; `m:A->bool`; `x0:A`; `g:(num->num)->int`;
                   `xq:(num->num)->int`] TPC_EVAL_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TPC_EVAL_VAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `q0:A` THEN
  MP_TAC(ISPECL [`O:A ring`; `m:A->bool`; `q0:A`; `S4:(num->num)->int`;
                 `S6:(num->num)->int`] TPL_EVAL_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`O:A ring`; `m:A->bool`; `q0:A`] TPC_EVAL_HOM) THEN
  MP_TAC(ISPECL [`O:A ring`; `m:A->bool`; `q0:A`] TPC_EVAL_VAR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = powser_extend (integer_ring,O) m (ring_of_int O)
                    (\i:num. q0:A)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit O ((h:((num->num)->int)->A) w1) /\
                ring_unit O (h wd) /\ ring_unit O (h c4s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `powser_ring integer_ring {0:num}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(dds:(num->num)->int) IN ring_carrier(powser_ring integer_ring {0})`
  ASSUME_TAC THENL
   [UNDISCH_THEN `ring_mul (powser_ring integer_ring {0:num})
                    (poly_var integer_ring 0) wd = dds` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL; TPC_VAR; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (powser_ring integer_ring {0:num})
      (ring_pow (powser_ring integer_ring {0:num}) c4s 3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (powser_ring integer_ring {0:num})
      (ring_pow (powser_ring integer_ring {0:num}) c4s 3) IN
    ring_carrier(powser_ring integer_ring {0:num}) /\
    (c4s:(num->num)->int) IN ring_carrier(powser_ring integer_ring {0:num})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
  SUBGOAL_THEN
   `ring_mul O q0 ((h:((num->num)->int)->A) w1) = x0 /\
    ring_mul O q0 (h wd) = h dds /\
    ring_mul O (h dds) (ring_inv O (ring_pow O (h c4s) 3)) = x0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_THEN `ring_mul (powser_ring integer_ring {0:num})
                      (poly_var integer_ring 0) w1 = xq`
        (MP_TAC o AP_TERM `h:((num->num)->int)->A`);
      UNDISCH_THEN `ring_mul (powser_ring integer_ring {0:num})
                      (poly_var integer_ring 0) wd = dds`
        (MP_TAC o AP_TERM `h:((num->num)->int)->A`);
      UNDISCH_THEN `ring_mul (powser_ring integer_ring {0:num}) dds
                      (ring_inv (powser_ring integer_ring {0:num})
                        (ring_pow (powser_ring integer_ring {0:num})
                          c4s 3)) = xq`
        (MP_TAC o AP_TERM `h:((num->num)->int)->A`)] THEN
    ASM_SIMP_TAC[TPC_VAR; RING_UNIT_IN_CARRIER; RING_POW; RING_INV;
                 RING_UNIT_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q0:A) IN ring_carrier O` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:((num->num)->int)->A) dds IN ring_carrier O`
  ASSUME_TAC THENL
   [UNDISCH_THEN `ring_mul O q0 ((h:((num->num)->int)->A) wd) = h dds`
     (fun th -> ASSUME_TAC th THEN SUBST1_TAC(SYM th)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv O ((h:((num->num)->int)->A) w1)` THEN
  EXISTS_TAC `(h:((num->num)->int)->A) wd` THEN
  ASM_SIMP_TAC[RING_UNIT_INV] THEN CONJ_TAC THENL
   [UNDISCH_THEN `ring_mul O q0 ((h:((num->num)->int)->A) w1) = x0`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_RID; RING_INV;
                 RING_UNIT_IN_CARRIER];
    UNDISCH_THEN `ring_mul O ((h:((num->num)->int)->A) dds)
                    (ring_inv O (ring_pow O (h c4s) 3)) = x0`
     (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_unit O (ring_pow O ((h:((num->num)->int)->A) c4s) 3)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID; RING_INV;
                 RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate parameter at a prime of multiplicative reduction.                *)
(* ------------------------------------------------------------------------- *)

(* An integer is zero in Z_p only if it is zero; a multiple of p lies in     *)
(* the maximal ideal (p).                                                    *)

let TPM_ZP_INT_EQ_0 = prove
 (`!p d. prime p
         ==> (ring_of_int (padic_integer_ring p) d =
              ring_0 (padic_integer_ring p) <=> d = &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                 `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING_OF_INT;
               I_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                 `padic_integer_map p`; `d:int`] RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV]);;

let TPM_ZP_INT_IN_IDEAL = prove
 (`!p d. prime p /\ (&p:int) divides d
         ==> ring_of_int (padic_integer_ring p) d IN
             ideal_generated (padic_integer_ring p)
              {padic_integer_map p (&p)}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
  REWRITE_TAC[RING_OF_INT_MUL] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_OF_INT] THEN
  MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
  REWRITE_TAC[RING_OF_INT; IN_SING] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                 `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING_OF_INT;
               I_THM]);;

(* The algebra over any ring: q = (d u^-1) w with d nonzero and u, w units   *)
(* is nonzero and d times a unit, and e = (d u^-1) e4^3 gives e4^3 d = u e.  *)

let TPM_ALGEBRA = prove
 (`!(r:A ring) d u w q e4.
        d IN ring_carrier r /\ ~(d = ring_0 r) /\ ring_unit r u /\
        ring_unit r w /\ e4 IN ring_carrier r /\
        ring_mul r (ring_mul r d (ring_inv r u)) w = q
        ==> ~(q = ring_0 r) /\
            ring_unit r (ring_mul r (ring_inv r u) w) /\
            q = ring_mul r d (ring_mul r (ring_inv r u) w) /\
            ring_mul r (ring_pow r e4 3) d =
            ring_mul r u
             (ring_mul r (ring_mul r d (ring_inv r u)) (ring_pow r e4 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:A`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`] RING_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:A`] RING_INV) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (w:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv r (w:A)`,`w':A`) THEN
  SPEC_TAC(`ring_inv r (u:A)`,`v:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(d:A = ring_0 r)` THEN REWRITE_TAC[] THEN
    RING_TAC;
    RING_TAC;
    RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Tate parameter at a prime of multiplicative reduction.                *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_PARAMETER_MULTIPLICATIVE = prove
 (`!A1 A2 A3 A4 A6 p S4 S6.
        prime p /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S4 monomial_1 = &0 /\
        S6 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 monomial_1 = &0 /\ S6 (monomial_var 0) = --(&1)
        ==> ?q w.
              q IN ideal_generated (padic_integer_ring p)
                     {padic_integer_map p (&p)} /\
              ~(q = ring_0(padic_integer_ring p)) /\
              ring_unit (padic_integer_ring p) w /\
              q = ring_mul (padic_integer_ring p)
                    (ring_of_int (padic_integer_ring p)
                      (ec_disc(integer_ring,A1,A2,A3,A4,A6))) w /\
              ring_mul (padic_integer_ring p)
               (ring_pow (padic_integer_ring p)
                 (ec_c4(padic_integer_ring p,ring_1(padic_integer_ring p),
                        ring_0(padic_integer_ring p),
                        ring_0(padic_integer_ring p),
                        powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S4,
                        powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6)) 3)
               (ring_of_int (padic_integer_ring p)
                 (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
              ring_mul (padic_integer_ring p)
               (ring_of_int (padic_integer_ring p)
                 (ec_c4(integer_ring,A1,A2,A3,A4,A6) pow 3))
               (ec_disc(padic_integer_ring p,ring_1(padic_integer_ring p),
                        ring_0(padic_integer_ring p),
                        ring_0(padic_integer_ring p),
                        powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S4,
                        powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `ec_c4(integer_ring,A1,A2,A3,A4,A6)`]
    GFA_ZP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`;
    `ring_mul (padic_integer_ring p)
      (ring_of_int (padic_integer_ring p)
        (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
      (ring_inv (padic_integer_ring p)
        (ring_pow (padic_integer_ring p)
          (ring_of_int (padic_integer_ring p)
            (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3))`;
    `S4:(num->num)->int`; `S6:(num->num)->int`] TATE_PARAMETER_LOCAL) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_INV; RING_POW;
                 RING_OF_INT; TPM_ZP_INT_IN_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`q:num->int->bool`; `w:num->int->bool`; `w':num->int->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY EXISTS_TAC
   [`q:num->int->bool`;
    `ring_mul (padic_integer_ring p)
      (ring_inv (padic_integer_ring p)
        (ring_pow (padic_integer_ring p)
          (ring_of_int (padic_integer_ring p)
            (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)) w`] THEN
  ASM_REWRITE_TAC[RING_OF_INT_POW] THEN MATCH_MP_TAC TPM_ALGEBRA THEN
  ASM_SIMP_TAC[RING_OF_INT; RING_UNIT_POW; RING_UNIT_IN_CARRIER;
               TPM_ZP_INT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The twist to the Tate curve over Q_p.                                     *)
(* ------------------------------------------------------------------------- *)

(* In a local ring r with maximal ideal m, the curve y^2 + x y = x^3 +      *)
(* x4 x + x6 with x4, x6 in m has c4 = 1 - 48 x4 and                        *)
(* c6 = -(1 + 864 x6 - 72 x4) units.                                        *)

let TPW_TATE_UNITS = prove
 (`!(r:A ring) m x4 x6.
        local_ring r /\ maximal_ideal r m /\ x4 IN m /\ x6 IN m
        ==> ring_unit r (ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6)) /\
            ring_unit r (ec_c6(r,ring_1 r,ring_0 r,ring_0 r,x4,x6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(x4:A) IN ring_carrier r /\ (x6:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN m ==> a IN ring_carrier r /\ ~ring_unit r a`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6) =
      ring_add r (ring_1 r)
       (ring_mul r (ring_neg r (ring_of_num r 48)) x4):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[RING_NEG; RING_OF_NUM];
    SUBGOAL_THEN
     `ec_c6(r,ring_1 r,ring_0 r,ring_0 r,x4,x6) =
      ring_neg r
       (ring_add r (ring_1 r)
         (ring_sub r (ring_mul r (ring_of_num r 864) x6)
                     (ring_mul r (ring_of_num r 72) x4))):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6] THEN RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_UNIT_NEG THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_REWRITE_TAC[RING_OF_NUM]]);;

(* For an integer model with p | Delta and p not dividing c4, p does not    *)
(* divide c6 either (c4^3 - c6^2 = 1728 Delta).                             *)

let TPW_INT_C6 = prove
 (`!p A1 A2 A3 A4 A6.
        prime p /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
        ==> ~((&p:int) divides ec_c6(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] EC_C_RELATION) THEN
  REWRITE_TAC[ring_sub; INTEGER_RING; IN_UNIV; INTEGER_RING_OF_NUM;
              INTEGER_RING_POW] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)`;
    `~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`] THEN
  SPEC_TAC(`ec_disc(integer_ring,A1,A2,A3,A4,A6)`,`D:int`) THEN
  SPEC_TAC(`ec_c4(integer_ring,A1,A2,A3,A4,A6)`,`c4:int`) THEN
  SPEC_TAC(`ec_c6(integer_ring,A1,A2,A3,A4,A6)`,`c6:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`3:num`; `&p:int`; `c4:int`] INT_PRIME_DIVPOW) THEN
  ASM_REWRITE_TAC[INT_PRIME] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&p:int) divides c6`; `(&p:int) divides D`;
    `&1728 * D:int = c4 pow 3 + --(c6 pow 2)`] THEN
  CONV_TAC INTEGER_RULE);;

(* The twist parameter in a ring: for units c4, c6, c4', c6' with           *)
(* 1728 D = c4^3 - c6^2, 1728 D' = c4'^3 - c6'^2 and c4'^3 D = c4^3 D', the *)
(* unit d = c6 c4' / (c6' c4) has d^2 c4' = c4 and d^3 c6' = c6.            *)

let TPW_PARAM = prove
 (`!(r:A ring) c4 c6 dl c4' c6' dl'.
        ring_unit r c4 /\ ring_unit r c6 /\
        ring_unit r c4' /\ ring_unit r c6' /\
        dl IN ring_carrier r /\ dl' IN ring_carrier r /\
        ring_mul r (ring_of_num r 1728) dl =
        ring_sub r (ring_pow r c4 3) (ring_pow r c6 2) /\
        ring_mul r (ring_of_num r 1728) dl' =
        ring_sub r (ring_pow r c4' 3) (ring_pow r c6' 2) /\
        ring_mul r (ring_pow r c4' 3) dl = ring_mul r (ring_pow r c4 3) dl'
        ==> ?d. ring_unit r d /\
                ring_mul r (ring_pow r d 2) c4' = c4 /\
                ring_mul r (ring_pow r d 3) c6' = c6`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c4:A) IN ring_carrier r /\ c6 IN ring_carrier r /\
    c4' IN ring_carrier r /\ c6' IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r c4' 3) (ring_pow r c6 2) =
    ring_mul r (ring_pow r c4 3) (ring_pow r c6' 2):A`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul r (ring_pow r c4' 3)
       (ring_sub r (ring_pow r c4 3) (ring_pow r c6 2)) =
      ring_mul r (ring_pow r c4 3)
       (ring_sub r (ring_pow r c4' 3) (ring_pow r c6' 2)):A`
    MP_TAC THENL
     [MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rhs(concl th) = t)))
       [`ring_sub r (ring_pow r c4 3) (ring_pow r c6 2):A`;
        `ring_sub r (ring_pow r c4' 3) (ring_pow r c6' 2):A`] THEN
      UNDISCH_TAC
       `ring_mul r (ring_pow r c4' 3) dl =
        ring_mul r (ring_pow r c4 3) (dl':A)` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      DISCH_TAC THEN RING_TAC;
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (ring_mul r c6' c4:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul r (ring_mul r c6 c4') (ring_inv r (ring_mul r c6' c4)):A` THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_mul r c6' c4:A`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_mul r c6' c4:A`] RING_INV) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SPEC_TAC(`ring_inv r (ring_mul r c6' c4):A`,`i:A`) THEN
  UNDISCH_TAC
   `ring_mul r (ring_pow r c4' 3) (ring_pow r c6 2) =
    ring_mul r (ring_pow r c4 3) (ring_pow r c6' 2):A` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The invariants of the twist (0, d b2, 0, 8 d^2 b4, 16 d^3 b6):            *)
(* c4 = 16 d^2 c4 and c6 = 64 d^3 c6.                                       *)

let TPW_TWIST_C4_C6 = prove
 (`!f d b1 b2 b3 b4 b6:A.
        d IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f
        ==> ec_c4(f,ec_twist f d (b1,b2,b3,b4,b6)) =
            ring_mul f (ring_of_num f 16)
             (ring_mul f (ring_pow f d 2) (ec_c4(f,b1,b2,b3,b4,b6))) /\
            ec_c6(f,ec_twist f d (b1,b2,b3,b4,b6)) =
            ring_mul f (ring_of_num f 64)
             (ring_mul f (ring_pow f d 3) (ec_c6(f,b1,b2,b3,b4,b6)))`,
  REWRITE_TAC[ec_twist; ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Over a field of characteristic not 2 or 3, a curve whose c4 and c6 are   *)
(* d^2 c4' and d^3 c6' for a curve (b1,...,b6) is isomorphic to the twist   *)
(* of (b1,...,b6) by d: both short forms (0,0,0,-27 c4,-54 c6) and          *)
(* (0,0,0,-27*16 c4,-54*64 c6) are related by the scaling u = 2.            *)

let TPW_TWIST_ISOMORPHIC = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 d:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\ d IN ring_carrier f /\
        ring_mul f (ring_pow f d 2) (ec_c4(f,b1,b2,b3,b4,b6)) =
        ec_c4(f,a1,a2,a3,a4,a6) /\
        ring_mul f (ring_pow f d 3) (ec_c6(f,b1,b2,b3,b4,b6)) =
        ec_c6(f,a1,a2,a3,a4,a6)
        ==> ec_isomorphic (f,a1,a2,a3,a4,a6)
                          (f,ec_twist f d (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?t2 t4 t6:A.
      ec_twist f d (b1,b2,b3,b4,b6) = (ring_0 f,t2,ring_0 f,t4,t6) /\
      t2 IN ring_carrier f /\ t4 IN ring_carrier f /\ t6 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_mul f d (ec_b2(f,b1,b2,b3,b4,b6)):A`;
      `ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_pow f d 2) (ec_b4(f,b1,b2,b3,b4,b6))):A`;
      `ring_mul f (ring_of_num f 16)
        (ring_mul f (ring_pow f d 3) (ec_b6(f,b1,b2,b3,b4,b6))):A`] THEN
    REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    TPW_TWIST_C4_C6) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
   (SPECL [`f:A ring`; `1:num`; `0:num`] FIELD_OF_NUM_NZ23)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c6(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
    `ring_neg f
      (ring_mul f (ring_of_num f 27) (ec_c4(f,a1,a2,a3,a4,a6))):A`;
    `ring_neg f
      (ring_mul f (ring_of_num f 54) (ec_c6(f,a1,a2,a3,a4,a6))):A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_isomorphic] THEN MATCH_MP_TAC TWS_SHORT_COV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN ASM_REWRITE_TAC[RING_0] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
    `ring_neg f
      (ring_mul f (ring_of_num f 27)
        (ring_mul f (ring_of_num f 16) (ec_c4(f,a1,a2,a3,a4,a6)))):A`;
    `ring_neg f
      (ring_mul f (ring_of_num f 54)
        (ring_mul f (ring_of_num f 64) (ec_c6(f,a1,a2,a3,a4,a6)))):A`] THEN
  ASM_REWRITE_TAC[RING_0] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_isomorphic] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `t2:A`; `ring_0 f:A`; `t4:A`;
                   `t6:A`] TWS_SHORT_COV) THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SCALE THEN
  EXISTS_TAC `ring_of_num f 2:A` THEN
  ASM_SIMP_TAC[RING_0; RING_OF_NUM; RING_NEG; RING_MUL; RING_MUL_LZERO;
               RING_POW] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

(* The twist in the abstract setting: r local with maximal ideal m, k a     *)
(* field of characteristic not 2 or 3 receiving r by h, x4 and x6 in m (the *)
(* Tate curve (1,0,0,x4,x6) over r), an integer model whose c4 and c6 are   *)
(* units of r, and j equal in the cross-multiplied form.                    *)

let TPW_TWIST_GEN = prove
 (`!(r:A ring) (k:B ring) (h:A->B) m A1 A2 A3 A4 A6 x4 x6.
        local_ring r /\ maximal_ideal r m /\
        field k /\ ~(ring_char k = 2) /\ ~(ring_char k = 3) /\
        ring_homomorphism(r,k) h /\ x4 IN m /\ x6 IN m /\
        ring_unit r (ring_of_int r (ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ring_unit r (ring_of_int r (ec_c6(integer_ring,A1,A2,A3,A4,A6))) /\
        ring_mul r
         (ring_pow r (ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6)) 3)
         (ring_of_int r (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
        ring_mul r
         (ring_of_int r (ec_c4(integer_ring,A1,A2,A3,A4,A6) pow 3))
         (ec_disc(r,ring_1 r,ring_0 r,ring_0 r,x4,x6))
        ==> ?d. ring_unit r d /\
                ec_isomorphic
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
                 (k,ec_twist k (h d)
                     (ring_1 k,ring_0 k,ring_0 k,h x4,h x6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `x4:A`; `x6:A`]
    TPW_TATE_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x4:A) IN ring_carrier r /\ (x6:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_of_num r 1728)
     (ring_of_int (r:A ring) (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
    ring_sub r
     (ring_pow r (ring_of_int r (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)
     (ring_pow r (ring_of_int r (ec_c6(integer_ring,A1,A2,A3,A4,A6))) 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_of_int r A1:A`; `ring_of_int r A2:A`;
                   `ring_of_int r A3:A`; `ring_of_int r A4:A`;
                   `ring_of_int r A6:A`] EC_C_RELATION) THEN
    REWRITE_TAC[RING_OF_INT] THEN
    MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `ring_of_int (r:A ring)`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
      NDV_INV_MAP) THEN
    MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `ring_of_int (r:A ring)`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
      EC_DISC_MAP) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o CONJUNCT1)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_1 r:A`; `ring_0 r:A`; `ring_0 r:A`;
                 `x4:A`; `x6:A`] EC_C_RELATION) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INT_POW]) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `ring_of_int r (ec_c4(integer_ring,A1,A2,A3,A4,A6)):A`;
    `ring_of_int r (ec_c6(integer_ring,A1,A2,A3,A4,A6)):A`;
    `ring_of_int r (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A`;
    `ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6):A`;
    `ec_c6(r,ring_1 r,ring_0 r,ring_0 r,x4,x6):A`;
    `ec_disc(r,ring_1 r,ring_0 r,ring_0 r,x4,x6):A`] TPW_PARAM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_CARRIER_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(d:A) IN ring_carrier r /\
    ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6) IN ring_carrier r /\
    ec_c6(r,ring_1 r,ring_0 r,ring_0 r,x4,x6) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k ((h:A->B) d) 2)
      (h(ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6))) =
    ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
    ring_mul k (ring_pow k (h d) 3)
      (h(ec_c6(r,ring_1 r,ring_0 r,ring_0 r,x4,x6))) =
    ring_of_int k (ec_c6(integer_ring,A1,A2,A3,A4,A6))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); RING_POW]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `ring_1 r:A`;
                 `ring_0 r:A`; `ring_0 r:A`; `x4:A`; `x6:A`]
    NDV_INV_MAP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                                    MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `k:B ring`; `ring_of_int (k:B ring)`;
                 `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    NDV_INV_MAP) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
              IN_UNIV] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC TPW_TWIST_ISOMORPHIC THEN
  ASM_REWRITE_TAC[RING_OF_INT; RING_0; RING_1] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;

(* The main theorem: Z_p is local with maximal ideal (p), Q_p is a field   *)
(* of characteristic 0 receiving Z_p, S4(q) and S6(q) lie in (p), and c4,   *)
(* c6 of the integer model are units of Z_p (p divides Delta, not c4).      *)

let EC_TATE_PARAMETER_TWIST = prove
 (`!A1 A2 A3 A4 A6 p S4 S6 q.
        prime p /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S4 monomial_1 = &0 /\
        S6 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 monomial_1 = &0 /\ S6 (monomial_var 0) = --(&1) /\
        q IN ideal_generated (padic_integer_ring p)
               {padic_integer_map p (&p)} /\
        ring_mul (padic_integer_ring p)
         (ring_pow (padic_integer_ring p)
           (ec_c4(padic_integer_ring p,ring_1(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S4,
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S6)) 3)
         (ring_of_int (padic_integer_ring p)
           (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
        ring_mul (padic_integer_ring p)
         (ring_of_int (padic_integer_ring p)
           (ec_c4(integer_ring,A1,A2,A3,A4,A6) pow 3))
         (ec_disc(padic_integer_ring p,ring_1(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S4,
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S6))
        ==> ?d. ring_unit (padic_integer_ring p) d /\
                ec_isomorphic
                 (padic_number_field p,
                  ring_of_int (padic_number_field p) A1,
                  ring_of_int (padic_number_field p) A2,
                  ring_of_int (padic_number_field p) A3,
                  ring_of_int (padic_number_field p) A4,
                  ring_of_int (padic_number_field p) A6)
                 (padic_number_field p,
                  ec_twist (padic_number_field p)
                   (padic_integer_inclusion p d)
                   (ring_1(padic_number_field p),
                    ring_0(padic_number_field p),
                    ring_0(padic_number_field p),
                    padic_integer_inclusion p
                     (powser_extend (integer_ring,padic_integer_ring p)
                       (ideal_generated (padic_integer_ring p)
                          {padic_integer_map p (&p)})
                       (ring_of_int (padic_integer_ring p))
                       (\i:num. q) S4),
                    padic_integer_inclusion p
                     (powser_extend (integer_ring,padic_integer_ring p)
                       (ideal_generated (padic_integer_ring p)
                          {padic_integer_map p (&p)})
                       (ring_of_int (padic_integer_ring p))
                       (\i:num. q) S6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_ring(padic_integer_ring p)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR(padic_integer_ring p)` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(padic_number_field p) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`] RING_CHAR_MONOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `padic_integer_inclusion p`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[INTEGER_RING_CHAR] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`;
    `padic_integer_inclusion p`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `powser_extend (integer_ring,padic_integer_ring p)
       (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
       (ring_of_int (padic_integer_ring p)) (\i:num. q) S4`;
    `powser_extend (integer_ring,padic_integer_ring p)
       (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
       (ring_of_int (padic_integer_ring p)) (\i:num. q) S6`]
   TPW_TWIST_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GFA_ZP_UNIT; TPW_INT_C6; TPC_EVAL_IN_IDEAL;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM; ARITH_EQ];
    DISCH_THEN ACCEPT_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectateloc_iface;;
type_invention_error := ellport_ectateloc_tie;;
