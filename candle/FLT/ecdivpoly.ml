(* ========================================================================= *)
(* Division polynomials of Weierstrass curves: the elliptic divisibility     *)
(* sequence preNormEDS' and the division polynomials prePsi, PsiSq and Phi,  *)
(* with psi and phi at points.                                               *)
(*                                                                           *)
(* Polynomials are elements of poly_ring r (:1) in the variable              *)
(* poly_var r one; a = (a1,a2,a3,a4,a6), ec_b2 .. ec_b8 are those of         *)
(* Elliptic/ecgroup.ml and ec_cov is the change of variables of              *)
(* Elliptic/ecmorph.ml. The constants:                                       *)
(*   ec_preeds r (b,c,d) n   preNormEDS' b c d n: 0, 1, 1, c, d, then the    *)
(*                           recursions at 2m+5 and 2m+6 (EC_PREEDS_STEP);   *)
(*   ec_prepsi (r,a) n       prePsi n for an integer n: the sign of n times  *)
(*                           ec_preeds at |n| of Psi2Sq^2, Psi3, prePsi4;    *)
(*   ec_psisq (r,a) n        PsiSq n = prePsi n ^ 2, times Psi2Sq if n is    *)
(*                           even;                                           *)
(*   ec_bigphi (r,a) n       Phi n = X PsiSq n - prePsi (n+1) prePsi (n-1),  *)
(*                           the product times Psi2Sq if n is odd;           *)
(*   ec_psi_at, ec_phi_at    psi n and phi n at a point (x,y).               *)
(* There are no bivariate polynomials: psi and phi appear only through their *)
(* values at points.                                                         *)
(*                                                                           *)
(* Main statements: EC_PSI_AT_SQ, EC_PHI_AT, EC_PREPSI_COV, EC_PSISQ_COV and *)
(* EC_BIGPHI_COV. Helpers: the evaluation of the division polynomials        *)
(* through ec_preeds (EC_PREPSI_EVAL, EC_PSISQ_EVAL, EC_BIGPHI_EVAL, and the *)
(* values EC_PREPSI_EVAL_012, EC_PSISQ_EVAL_2, EC_PREPSI_EVAL_3,             *)
(* EC_PREPSI_EVAL_4); (2y + a1 x + a3)^2 = Psi2Sq(x) on the curve            *)
(* (EC_CURVE_PSI2_SQ); psi n = prePsi n, times 2y + a1 x + a3 if n is even   *)
(* (EC_PSI_AT_PREPSI); ring homomorphisms commute with ec_preeds             *)
(* (EC_PREEDS_HOMOMORPHISM); its scaling with weights 12, 8, 12              *)
(* (EC_PREEDS_SCALE); the b-invariants under a change of variables           *)
(* (EC_COV_B, EC_COV_PSI_VALUES); and EC_PREPSI_COV with a unit u and no     *)
(* truncated exponent (EC_PREPSI_COV_UNIT). The multiplication formula and   *)
(* the rest of the block are in FLT/ecdivmul.ml.                             *)
(*                                                                           *)
(* Psi_3 is separable (EC_PSI3_COPRIME_DERIV): over a field k with nonzero   *)
(* discriminant and 3 <> 0 in k, Psi_3 = ec_prepsi 3 and its formal          *)
(* derivative (poly_deriv) are coprime in k[X], by the explicit Bezout       *)
(* identity (-144 X^2 - 24 b2 X + 3 (b2^2 - 32 b4)) Psi_3 + (36 X^3 + 9 b2   *)
(* X^2 + (42 b4 - b2^2) X + 27 b6 - b2 b4) Psi_3' = -3 Delta.                *)
(*                                                                           *)
(* At a singular affine point (x,y) of the curve, (PsiSq n)(x) = 0 for every *)
(* integer n with |n| > 1 (EC_PSISQ_EVAL_SINGULAR).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 35 theorems of this file are kept.  *)

needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/ecmorph.ml";;

(* ------------------------------------------------------------------------- *)
(* The elliptic divisibility sequence (preNormEDS').                         *)
(* ------------------------------------------------------------------------- *)

let ec_preeds = define
 `ec_preeds (r:A ring) (b:A,c:A,d:A) (n:num) =
    if n = 0 then ring_0 r
    else if n <= 2 then ring_1 r
    else if n = 3 then c
    else if n = 4 then d
    else let m = (n - 5) DIV 2 in
         if EVEN(n - 5) then
           ring_sub r
            (ring_mul r
              (ring_mul r (ec_preeds r (b,c,d) (m + 4))
                          (ring_pow r (ec_preeds r (b,c,d) (m + 2)) 3))
              (if EVEN m then b else ring_1 r))
            (ring_mul r
              (ring_mul r (ec_preeds r (b,c,d) (m + 1))
                          (ring_pow r (ec_preeds r (b,c,d) (m + 3)) 3))
              (if EVEN m then ring_1 r else b))
         else
           ring_sub r
            (ring_mul r
              (ring_mul r (ring_pow r (ec_preeds r (b,c,d) (m + 2)) 2)
                          (ec_preeds r (b,c,d) (m + 3)))
              (ec_preeds r (b,c,d) (m + 5)))
            (ring_mul r
              (ring_mul r (ec_preeds r (b,c,d) (m + 1))
                          (ec_preeds r (b,c,d) (m + 3)))
              (ring_pow r (ec_preeds r (b,c,d) (m + 4)) 2))`;;

let EC_PREEDS_SMALL = prove
 (`!(r:A ring) (b:A) (c:A) (d:A).
        ec_preeds r (b,c,d) 0 = ring_0 r /\
        ec_preeds r (b,c,d) 1 = ring_1 r /\
        ec_preeds r (b,c,d) 2 = ring_1 r /\
        ec_preeds r (b,c,d) 3 = c /\
        ec_preeds r (b,c,d) 4 = d`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ec_preeds] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let EC_PREEDS_STEP = prove
 (`!(r:A ring) (b:A) (c:A) (d:A) (m:num).
    ec_preeds r (b,c,d) (2 * m + 5) =
      ring_sub r
       (ring_mul r (ring_mul r (ec_preeds r (b,c,d) (m + 4))
                               (ring_pow r (ec_preeds r (b,c,d) (m + 2)) 3))
                   (if EVEN m then b else ring_1 r))
       (ring_mul r (ring_mul r (ec_preeds r (b,c,d) (m + 1))
                               (ring_pow r (ec_preeds r (b,c,d) (m + 3)) 3))
                   (if EVEN m then ring_1 r else b)) /\
    ec_preeds r (b,c,d) (2 * m + 6) =
      ring_sub r
       (ring_mul r (ring_mul r (ring_pow r (ec_preeds r (b,c,d) (m + 2)) 2)
                               (ec_preeds r (b,c,d) (m + 3)))
                   (ec_preeds r (b,c,d) (m + 5)))
       (ring_mul r (ring_mul r (ec_preeds r (b,c,d) (m + 1))
                               (ec_preeds r (b,c,d) (m + 3)))
                   (ring_pow r (ec_preeds r (b,c,d) (m + 4)) 2))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(2 * m) DIV 2 = m /\ (2 * m + 1) DIV 2 = m`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THENL
     [EXISTS_TAC `0`; EXISTS_TAC `1`] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [ec_preeds] THEN
  REWRITE_TAC[ARITH_RULE
   `~(2 * m + 5 = 0) /\ ~(2 * m + 5 <= 2) /\ ~(2 * m + 5 = 3) /\
    ~(2 * m + 5 = 4) /\ ~(2 * m + 6 = 0) /\ ~(2 * m + 6 <= 2) /\
    ~(2 * m + 6 = 3) /\ ~(2 * m + 6 = 4) /\
    (2 * m + 5) - 5 = 2 * m /\ (2 * m + 6) - 5 = 2 * m + 1`] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; EVEN_ADD; EVEN_MULT; ARITH_EVEN]);;

let EC_PREEDS_CASES = prove
 (`!n:num. n <= 4 \/ ?m:num. n = 2 * m + 5 \/ n = 2 * m + 6`,
  GEN_TAC THEN ASM_CASES_TAC `n <= 4` THEN ASM_REWRITE_TAC[] THEN
  DISJ_CASES_TAC(SPEC `n - 5` EVEN_OR_ODD) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EVEN_EXISTS; ODD_EXISTS]) THEN
  STRIP_TAC THEN EXISTS_TAC `m:num` THEN ASM_ARITH_TAC);;

let EC_PREEDS_IN_CARRIER = prove
 (`!(r:A ring) (b:A) (c:A) (d:A) (n:num).
        b IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r
        ==> ec_preeds r (b,c,d) n IN ring_carrier r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  DISJ_CASES_TAC(SPEC `n:num` EC_PREEDS_CASES) THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
     `(n:num) <= 4 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4`)) THEN
    ASM_REWRITE_TAC[EC_PREEDS_SMALL; RING_0; RING_1];
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    REWRITE_TAC[EC_PREEDS_STEP] THEN ASM_CASES_TAC `EVEN m` THEN
    ASM_REWRITE_TAC[] THEN
    RING_CARRIER_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let EC_PREEDS_HOMOMORPHISM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) (b:A) (c:A) (d:A) (n:num).
        ring_homomorphism(r,s) h /\
        b IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r
        ==> h (ec_preeds r (b,c,d) n) = ec_preeds s (h b,h c,h d) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  DISJ_CASES_TAC(SPEC `n:num` EC_PREEDS_CASES) THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
     `(n:num) <= 4 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4`)) THEN
    ASM_REWRITE_TAC[EC_PREEDS_SMALL] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                                      MATCH_MP RING_HOMOMORPHISM_1 th]);
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    REWRITE_TAC[EC_PREEDS_STEP] THEN ASM_CASES_TAC `EVEN m` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun ih ->
      SIMP_TAC[GSYM(check (is_forall o concl) ih); ARITH_RULE
     `(m:num) + 1 < 2 * m + 5 /\ m + 2 < 2 * m + 5 /\ m + 3 < 2 * m + 5 /\
      m + 4 < 2 * m + 5 /\ m + 1 < 2 * m + 6 /\ m + 2 < 2 * m + 6 /\
      m + 3 < 2 * m + 6 /\ m + 4 < 2 * m + 6 /\ m + 5 < 2 * m + 6`]) THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th
                            [EC_PREEDS_IN_CARRIER])]);;

(* ------------------------------------------------------------------------- *)
(* The division polynomials prePsi, PsiSq, Phi and psi, phi at points.       *)
(* ------------------------------------------------------------------------- *)

let ec_prepsi = define
 `ec_prepsi (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (n:int) =
    let p = poly_ring r (:1) in
    let x = poly_var r one in
    let b2 = poly_const r (ec_b2(r,a1,a2,a3,a4,a6)) in
    let b4 = poly_const r (ec_b4(r,a1,a2,a3,a4,a6)) in
    let b6 = poly_const r (ec_b6(r,a1,a2,a3,a4,a6)) in
    let b8 = poly_const r (ec_b8(r,a1,a2,a3,a4,a6)) in
    let s2 =
      ring_add p
       (ring_add p
         (ring_add p (ring_mul p (ring_of_num p 4) (ring_pow p x 3))
                     (ring_mul p b2 (ring_pow p x 2)))
         (ring_mul p (ring_mul p (ring_of_num p 2) b4) x))
       b6 in
    let s3 =
      ring_add p
       (ring_add p
         (ring_add p
           (ring_add p (ring_mul p (ring_of_num p 3) (ring_pow p x 4))
                       (ring_mul p b2 (ring_pow p x 3)))
           (ring_mul p (ring_mul p (ring_of_num p 3) b4) (ring_pow p x 2)))
         (ring_mul p (ring_mul p (ring_of_num p 3) b6) x))
       b8 in
    let s4 =
      ring_add p
       (ring_add p
         (ring_add p
           (ring_add p
             (ring_add p
               (ring_add p (ring_mul p (ring_of_num p 2) (ring_pow p x 6))
                           (ring_mul p b2 (ring_pow p x 5)))
               (ring_mul p (ring_mul p (ring_of_num p 5) b4)
                           (ring_pow p x 4)))
             (ring_mul p (ring_mul p (ring_of_num p 10) b6)
                         (ring_pow p x 3)))
           (ring_mul p (ring_mul p (ring_of_num p 10) b8) (ring_pow p x 2)))
         (ring_mul p (ring_sub p (ring_mul p b2 b8) (ring_mul p b4 b6)) x))
       (ring_sub p (ring_mul p b4 b8) (ring_pow p b6 2)) in
    ring_mul p (ring_of_int p (int_sgn n))
     (ec_preeds p (ring_pow p s2 2,s3,s4) (num_of_int(abs n)))`;;

let ec_psisq = define
 `ec_psisq (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (n:int) =
    let p = poly_ring r (:1) in
    let x = poly_var r one in
    let b2 = poly_const r (ec_b2(r,a1,a2,a3,a4,a6)) in
    let b4 = poly_const r (ec_b4(r,a1,a2,a3,a4,a6)) in
    let b6 = poly_const r (ec_b6(r,a1,a2,a3,a4,a6)) in
    let s2 =
      ring_add p
       (ring_add p
         (ring_add p (ring_mul p (ring_of_num p 4) (ring_pow p x 3))
                     (ring_mul p b2 (ring_pow p x 2)))
         (ring_mul p (ring_mul p (ring_of_num p 2) b4) x))
       b6 in
    ring_mul p (ring_pow p (ec_prepsi (r,a1,a2,a3,a4,a6) n) 2)
     (if EVEN(num_of_int(abs n)) then s2 else ring_1 p)`;;

let ec_bigphi = define
 `ec_bigphi (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (n:int) =
    let p = poly_ring r (:1) in
    ring_sub p
     (ring_mul p (poly_var r one) (ec_psisq (r,a1,a2,a3,a4,a6) n))
     (ring_mul p
       (ring_mul p (ec_prepsi (r,a1,a2,a3,a4,a6) (n + &1))
                   (ec_prepsi (r,a1,a2,a3,a4,a6) (n - &1)))
       (if EVEN(num_of_int(abs n)) then ring_1 p
        else ec_psisq (r,a1,a2,a3,a4,a6) (&2:int)))`;;

let ec_psi_at = define
 `ec_psi_at (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (n:int) (x:A,y:A) =
    let w =
      ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                             (ring_mul r a1 x)) a3 in
    ring_mul r (ring_of_int r (int_sgn n))
     (ring_mul r
       (ec_preeds r
         (ring_pow r w 4,
          poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&3:int)) x,
          poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&4:int)) x)
         (num_of_int(abs n)))
       (if EVEN(num_of_int(abs n)) then w else ring_1 r))`;;

let ec_phi_at = define
 `ec_phi_at (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (n:int) (x:A,y:A) =
    ring_sub r
     (ring_mul r x (ring_pow r (ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y)) 2))
     (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (n + &1) (x,y))
                 (ec_psi_at (r,a1,a2,a3,a4,a6) (n - &1) (x,y)))`;;

(* ------------------------------------------------------------------------- *)
(* Carrier facts, tactics, and evaluation through ec_preeds.                 *)
(* ------------------------------------------------------------------------- *)

let EC_B_IN_CARRIER = prove
 (`!(r:A ring) a1 a2 a3 a4 a6.
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_b2(r,a1,a2,a3,a4,a6) IN ring_carrier r /\
        ec_b4(r,a1,a2,a3,a4,a6) IN ring_carrier r /\
        ec_b6(r,a1,a2,a3,a4,a6) IN ring_carrier r /\
        ec_b8(r,a1,a2,a3,a4,a6) IN ring_carrier r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_CARRIER_TAC);;

let EC_POLY_ATOMS_TAC : tactic =
  fun (asl,w as g) ->
    let is_pc t =
      match t with
        Comb(Comb(Const("poly_const",_),_),_) -> true
      | _ -> false
    and is_pv t =
      match t with
        Comb(Comb(Const("poly_var",_),_),_) -> true
      | _ -> false in
    let pcs = setify Term.(<=) (find_terms is_pc w)
    and pvs = setify Term.(<=) (find_terms is_pv w) in
    let vtac t = ASSUME_TAC(ISPECL [rand(rator t); rand t] POLY_VAR_UNIV)
    and ctac t =
      let th = ISPECL [rand(rator t); `(:1)`; rand t] POLY_CONST in
      SUBGOAL_THEN (lhs(concl th)) ASSUME_TAC THENL
       [REWRITE_TAC[th] THEN ASM_SIMP_TAC[EC_B_IN_CARRIER]; ALL_TAC] in
    (MAP_EVERY vtac pvs THEN MAP_EVERY ctac pcs) g;;

let EC_PREPSI_IN_POLY = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_prepsi (r,a1,a2,a3,a4,a6) n IN ring_carrier(poly_ring r (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_prepsi] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN EC_POLY_ATOMS_TAC THEN
  RING_CARRIER_TAC THEN MATCH_MP_TAC EC_PREEDS_IN_CARRIER THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let EC_PSISQ_IN_POLY = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_psisq (r,a1,a2,a3,a4,a6) n IN ring_carrier(poly_ring r (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_psisq] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN EC_POLY_ATOMS_TAC THEN
  MP_TAC(SPEC_ALL EC_PREPSI_IN_POLY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN RING_CARRIER_TAC);;

let EC_POLY_ATOMS2_TAC : tactic =
  fun (asl,w as g) ->
    let is_ec t =
      match t with
        Comb(Comb(Const(("ec_prepsi"|"ec_psisq"|"ec_bigphi"),_),_),_) ->
          true
      | _ -> false in
    let ets = setify Term.(<=) (find_terms is_ec w) in
    let etac t =
      let th = tryfind (fun th -> PART_MATCH (lhand o rand) th t)
                [EC_PREPSI_IN_POLY; EC_PSISQ_IN_POLY] in
      MP_TAC th THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; DISCH_TAC] in
    (EC_POLY_ATOMS_TAC THEN MAP_EVERY etac ets) g;;

let EC_BIGPHI_IN_POLY = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_bigphi (r,a1,a2,a3,a4,a6) n IN ring_carrier(poly_ring r (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_bigphi] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN EC_POLY_ATOMS2_TAC THEN
  COND_CASES_TAC THEN RING_CARRIER_TAC);;

let EC_CARRIER_TAC : tactic =
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL; POLY_VAR_UNIV; POLY_CONST; EC_B_IN_CARRIER;
               EC_PREPSI_IN_POLY; EC_PSISQ_IN_POLY; EC_BIGPHI_IN_POLY;
               EC_PREEDS_IN_CARRIER; RING_OF_INT; RING_OF_NUM; RING_0;
               RING_1; RING_INV];;

let EC_ATOM_FACTS_TAC : tactic =
  fun (asl,w as g) ->
    let hd_is cs t =
      match strip_comb t with
        Const(c,_),args -> mem c cs && length args = 2
      | _ -> false in
    let pvs = setify Term.(<=) (find_terms (hd_is ["poly_var"]) w)
    and pcs = setify Term.(<=) (find_terms (hd_is ["poly_const"]) w)
    and ecs = setify Term.(<=) (find_terms (hd_is ["ec_prepsi"; "ec_psisq"; "ec_bigphi"])
                     w)
    and eds = setify Term.(<=) (find_terms (fun t ->
                match strip_comb t with
                  Const("ec_preeds",_),[_;_;_] -> true
                | _ -> false) w) in
    let vtac t = ASSUME_TAC(ISPECL [rand(rator t); rand t] POLY_VAR_UNIV)
    and ctac t =
      let th = ISPECL [rand(rator t); `(:1)`; rand t] POLY_CONST in
      TRY(SUBGOAL_THEN (lhs(concl th)) ASSUME_TAC THENL
           [REWRITE_TAC[th] THEN EC_CARRIER_TAC THEN NO_TAC; ALL_TAC])
    and etac ths t =
      TRY(let th = tryfind (fun th -> PART_MATCH (lhand o rand) th t) ths in
          MP_TAC th THEN ANTS_TAC THENL
           [EC_CARRIER_TAC THEN NO_TAC; DISCH_TAC]) in
    (MAP_EVERY vtac pvs THEN MAP_EVERY ctac pcs THEN
     MAP_EVERY (etac [EC_PREPSI_IN_POLY; EC_PSISQ_IN_POLY; EC_BIGPHI_IN_POLY])
               ecs THEN
     MAP_EVERY (etac [EC_PREEDS_IN_CARRIER]) eds) g;;

let EC_POLY_EVAL_PUSH_TAC : tactic =
  fun (asl,w as g) ->
    let is_pe t =
      match t with
        Comb(Comb(Comb(Const("poly_eval",_),_),_),_) -> true
      | _ -> false in
    let t = find_term is_pe w in
    let x = rand t and r = rand(rator(rator t)) in
    let hth0 = ISPECL [r; `(:1)`; x] RING_HOMOMORPHISM_POLY_EVAL in
    let htm = rand(concl hth0) in
    (SUBGOAL_THEN htm ASSUME_TAC THENL
      [MATCH_MP_TAC hth0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     RING_SUBTERMS_CARRIER_TAC THEN
     UNDISCH_THEN htm (fun hth ->
       let ths = map (fun th -> BETA_RULE(MATCH_MP th hth))
        [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
         RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
         RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM;
         RING_HOMOMORPHISM_RING_OF_INT;
         REWRITE_RULE[IMP_CONJ] EC_PREEDS_HOMOMORPHISM] in
       ASM_SIMP_TAC(POLY_EVAL_VAR :: POLY_EVAL_CONST :: EC_B_IN_CARRIER ::
                    RING_0 :: RING_1 :: RING_OF_NUM :: RING_OF_INT :: ths)))
    g;;

let EC_GEN_POW_TAC : tactic =
  let is_gp t =
    match t with
      Comb(Comb(Comb(Const("ring_pow",_),_),_),e) -> not(is_numeral e)
    | _ -> false in
  let gtac t =
    let rr = rand(rator(rator t)) and ty = type_of t in
    let mem = mk_comb(mk_comb(mk_const("IN",[ty,aty]),t),
                      mk_comb(mk_const("ring_carrier",[ty,aty]),rr)) in
    SUBGOAL_THEN mem MP_TAC THENL [EC_CARRIER_TAC; ALL_TAC] THEN
    SPEC_TAC(t,genvar ty) THEN GEN_TAC THEN DISCH_TAC in
  REPEAT(W(fun (asl,w) -> gtac(find_term is_gp w)));;

(* RING_TAC with the side conditions by EC_CARRIER_TAC; only the equations   *)
(* between ring elements (of a type variable) are pulled in.                 *)
let EC_RING_TAC : tactic =
  let is_req th =
    is_eq(concl th) && is_vartype(type_of(lhs(concl th))) in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check is_req)) THEN EC_GEN_POW_TAC THEN
  W(fun (asl,w) ->
     let th = RING_RULE w in
     MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN EC_CARRIER_TAC));;

(* Lets, signs, absolute values and the small values of ec_preeds.           *)
let EC_SMALL_REDUCE_TAC =
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_SGN; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EC_PREEDS_SMALL; RING_OF_INT_OF_NUM];;

let EC_PREPSI_EVAL_012 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
    ==> poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&0:int)) x = ring_0 r /\
        poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&1:int)) x = ring_1 r /\
        poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&2:int)) x = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_prepsi] THEN
  EC_SMALL_REDUCE_TAC THEN EC_POLY_EVAL_PUSH_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_PSISQ_EVAL_2 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
    ==> poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) (&2:int)) x =
        ring_add r
         (ring_add r
           (ring_add r (ring_mul r (ring_of_num r 4) (ring_pow r x 3))
             (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_pow r x 2)))
           (ring_mul r
             (ring_mul r (ring_of_num r 2) (ec_b4(r,a1,a2,a3,a4,a6))) x))
         (ec_b6(r,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_psisq; ec_prepsi] THEN
  EC_SMALL_REDUCE_TAC THEN EC_POLY_ATOMS_TAC THEN
  MP_TAC(SPEC_ALL EC_B_IN_CARRIER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EC_POLY_EVAL_PUSH_TAC THEN RING_TAC);;

let EC_PREPSI_EVAL_3 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
    ==> poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&3:int)) x =
        ring_add r
         (ring_add r
           (ring_add r
             (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 4))
               (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_pow r x 3)))
             (ring_mul r
               (ring_mul r (ring_of_num r 3) (ec_b4(r,a1,a2,a3,a4,a6)))
               (ring_pow r x 2)))
           (ring_mul r
             (ring_mul r (ring_of_num r 3) (ec_b6(r,a1,a2,a3,a4,a6))) x))
         (ec_b8(r,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_prepsi] THEN
  EC_SMALL_REDUCE_TAC THEN EC_POLY_ATOMS_TAC THEN
  MP_TAC(SPEC_ALL EC_B_IN_CARRIER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EC_POLY_EVAL_PUSH_TAC THEN RING_TAC);;

let EC_PREPSI_EVAL_4 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
    ==> poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&4:int)) x =
        ring_add r
         (ring_add r
           (ring_add r
             (ring_add r
               (ring_add r
                 (ring_add r (ring_mul r (ring_of_num r 2) (ring_pow r x 6))
                   (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_pow r x 5)))
                 (ring_mul r
                   (ring_mul r (ring_of_num r 5) (ec_b4(r,a1,a2,a3,a4,a6)))
                   (ring_pow r x 4)))
               (ring_mul r
                 (ring_mul r (ring_of_num r 10) (ec_b6(r,a1,a2,a3,a4,a6)))
                 (ring_pow r x 3)))
             (ring_mul r
               (ring_mul r (ring_of_num r 10) (ec_b8(r,a1,a2,a3,a4,a6)))
               (ring_pow r x 2)))
           (ring_mul r
             (ring_sub r
               (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
                           (ec_b8(r,a1,a2,a3,a4,a6)))
               (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
                           (ec_b6(r,a1,a2,a3,a4,a6))))
             x))
         (ring_sub r
           (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6)) (ec_b8(r,a1,a2,a3,a4,a6)))
           (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_prepsi] THEN
  EC_SMALL_REDUCE_TAC THEN EC_ATOM_FACTS_TAC THEN
  MP_TAC(SPEC_ALL EC_B_IN_CARRIER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EC_POLY_EVAL_PUSH_TAC THEN RING_TAC);;

let EC_PREPSI_EVAL = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int) (x:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
    ==> poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) n) x =
        ring_mul r (ring_of_int r (int_sgn n))
         (ec_preeds r
           (ring_pow r (poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) (&2:int)) x)
                       2,
            poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&3:int)) x,
            poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&4:int)) x)
           (num_of_int(abs n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_PSISQ_EVAL_2; EC_PREPSI_EVAL_3; EC_PREPSI_EVAL_4] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ec_prepsi] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  EC_ATOM_FACTS_TAC THEN EC_POLY_EVAL_PUSH_TAC);;

let EC_PSISQ_EVAL = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int) (x:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
    ==> poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) n) x =
        ring_mul r
         (ring_pow r (poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) n) x) 2)
         (if EVEN(num_of_int(abs n))
          then poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) (&2:int)) x
          else ring_1 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EC_PSISQ_EVAL_2] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ec_psisq] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `EVEN(num_of_int(abs(n:int)))` THEN ASM_REWRITE_TAC[] THEN
  EC_ATOM_FACTS_TAC THEN EC_POLY_EVAL_PUSH_TAC);;

let EC_BIGPHI_EVAL = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int) (x:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
    ==> poly_eval r (ec_bigphi (r,a1,a2,a3,a4,a6) n) x =
        ring_sub r
         (ring_mul r x (poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) n) x))
         (ring_mul r
           (ring_mul r
             (poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (n + &1)) x)
             (poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (n - &1)) x))
           (if EVEN(num_of_int(abs n)) then ring_1 r
            else poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) (&2:int)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_bigphi] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `EVEN(num_of_int(abs(n:int)))` THEN ASM_REWRITE_TAC[] THEN
  EC_ATOM_FACTS_TAC THEN EC_POLY_EVAL_PUSH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Values at points of the curve: EC_PSI_AT_SQ and EC_PHI_AT.                *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_PSI2_SQ = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
    ec_curve(r,a1,a2,a3,a4,a6) (SOME(x,y))
    ==> ring_pow r
         (ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                                 (ring_mul r a1 x)) a3) 2 =
        poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) (&2:int)) x`,
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_PSISQ_EVAL_2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN
  RING_TAC);;

let EC_ABS_PARITY = prove
 (`!n:int. (EVEN(num_of_int(abs(n + &1))) <=> ~EVEN(num_of_int(abs n))) /\
           (EVEN(num_of_int(abs(n - &1))) <=> ~EVEN(num_of_int(abs n)))`,
  SUBGOAL_THEN `!u v:num. (u = v + 1 \/ v = u + 1) ==> (EVEN u <=> ~EVEN v)`
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[EVEN_ADD; ARITH_EVEN];
    ALL_TAC] THEN
  GEN_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  MP_TAC(INT_ARITH `n:int = &0 \/ &1 <= n \/ n <= -- &1`) THEN INT_ARITH_TAC);;

let EC_PSI_AT_PREPSI = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int) (x:A) (y:A).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
    ec_curve(r,a1,a2,a3,a4,a6) (SOME(x,y))
    ==> ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y) =
        ring_mul r (poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) n) x)
         (if EVEN(num_of_int(abs n))
          then ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                                      (ring_mul r a1 x)) a3
          else ring_1 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(r:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL EC_CURVE_PSI2_SQ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL EC_PREPSI_EVAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_psi_at] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_pow r (ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                                      (ring_mul r a1 x)) (a3:A)) 4 =
    ring_pow r (poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) (&2:int)) x) 2`
   SUBST1_TAC THENL [EC_RING_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `EVEN(num_of_int(abs(n:int)))` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  EC_ATOM_FACTS_TAC THEN EC_RING_TAC);;

(* x, y IN ring_carrier r from the assumption ec_curve(..) (SOME(x,y)).      *)
let EC_XY_CARRIER_TAC : tactic =
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(r:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC];;

let EC_PSI_AT_SQ = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
    ec_curve(r,a1,a2,a3,a4,a6) (SOME(x,y))
    ==> ring_pow r (ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y)) 2 =
        poly_eval r (ec_psisq (r,a1,a2,a3,a4,a6) n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_XY_CARRIER_TAC THEN
  MP_TAC(SPEC_ALL EC_CURVE_PSI2_SQ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL EC_PSI_AT_PREPSI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL EC_PSISQ_EVAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `EVEN(num_of_int(abs(n:int)))` THEN ASM_REWRITE_TAC[] THEN
  EC_RING_TAC);;

let EC_PHI_AT = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
    ec_curve(r,a1,a2,a3,a4,a6) (SOME(x,y))
    ==> ec_phi_at (r,a1,a2,a3,a4,a6) n (x,y) =
        poly_eval r (ec_bigphi (r,a1,a2,a3,a4,a6) n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_XY_CARRIER_TAC THEN
  MP_TAC(SPEC_ALL EC_CURVE_PSI2_SQ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_phi_at] THEN
  MP_TAC(SPEC_ALL EC_PSI_AT_SQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `n + &1:int`; `x:A`; `y:A`] EC_PSI_AT_PREPSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `n - &1:int`; `x:A`; `y:A`] EC_PSI_AT_PREPSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL EC_BIGPHI_EVAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EC_ABS_PARITY] THEN
  ASM_CASES_TAC `EVEN(num_of_int(abs(n:int)))` THEN ASM_REWRITE_TAC[] THEN
  EC_RING_TAC);;
