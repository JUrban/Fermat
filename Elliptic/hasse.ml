(* ========================================================================= *)
(* The Hasse bound for elliptic curves over finite fields, via Manin's       *)
(* argument with the generic point.                                          *)
(*                                                                           *)
(* Let E have Delta <> 0 over the finite field F with q elements, and let    *)
(* L be the fraction field of the coordinate ring R. The generic point xi    *)
(* and its Frobenius image phi(xi) lie in the subgroup of points that are    *)
(* odd under the conjugation sigma of L over F(t), whose x-coordinates are   *)
(* rational functions. The degree height d satisfies the parallelogram law   *)
(* there, so Q(m,n) = d(m phi(xi) + n xi) is a binary quadratic form, with   *)
(* Q(1,0) = q, Q(0,1) = 1 and Q(1,-1) = #E(F) by counting poles. Since Q is  *)
(* nonnegative, (#E(F) - q - 1)^2 <= 4 q.                                    *)
(*                                                                           *)
(* The main results are EC_HASSE_BOUND and EC_HASSE_BOUND_SQRT at the end.   *)
(* They hold for every Weierstrass curve with Delta <> 0 over every finite   *)
(* field, including characteristics 2 and 3.                                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "FLT/laurentfield.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_hasse_iface = !the_interface;;
let ellport_hasse_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviations, removed at the end of the file: ecR for elements of   *)
(* the coordinate ring R and ecL for elements of the function field L.       *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecR",`:((1->num)->A)#((1->num)->A)`);;
new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* A function on Z^2 satisfying the parallelogram law is a quadratic form,   *)
(* and the Hasse inequality follows from nonnegativity.                      *)
(* ------------------------------------------------------------------------- *)

let LINEAR_RECURRENCE_ZERO = prove
 (`!g:int->int.
        g(&0) = &0 /\ g(&1) = &0 /\
        (!k. g(k + &1) + g(k - &1) = &2 * g k)
        ==> !k. g k = &0`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (g:int->int)(&n) = &0 /\ g(&n + &1) = &0` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[INT_ADD_LID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&n + &1:int`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `(x + &1) - &1:int = x`] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (g:int->int)(-- &n) = &0 /\ g(-- &n - &1) = &0`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[INT_NEG_0; INT_ARITH `&0 - &1:int = -- &1`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
      ASM_REWRITE_TAC[INT_ADD_LID; INT_ARITH `&0 - &1:int = -- &1`] THEN
      INT_ARITH_TAC;
      REWRITE_TAC[GSYM INT_OF_NUM_SUC;
                  INT_ARITH `--(x + &1):int = --x - &1`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `-- &n - &1:int`) THEN
      REWRITE_TAC[INT_ARITH `(x - &1) + &1:int = x`] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `k:int` THEN DISJ_CASES_TAC(SPEC `k:int` INT_IMAGE) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN ASM_REWRITE_TAC[]);;

let QUADRATIC_FORM_PARALLELOGRAM = prove
 (`!Q:int->int->int.
        (!m1 n1 m2 n2. Q (m1 + m2) (n1 + n2) + Q (m1 - m2) (n1 - n2) =
                       &2 * Q m1 n1 + &2 * Q m2 n2)
        ==> !m n. Q m n = Q (&1) (&0) * m pow 2 +
                          (Q (&1) (&1) - Q (&1) (&0) - Q (&0) (&1)) * m * n +
                          Q (&0) (&1) * n pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `f = \m n:int. Q m n - (Q (&1) (&0) * m pow 2 +
                    (Q (&1) (&1) - Q (&1) (&0) - Q (&0) (&1)) * m * n +
                    Q (&0) (&1) * n pow 2)` THEN
  SUBGOAL_THEN `!m n. (f:int->int->int) m n = &0` MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`]) THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
  SUBGOAL_THEN
   `!m1 n1 m2 n2.
        (f:int->int->int) (m1 + m2) (n1 + n2) + f (m1 - m2) (n1 - n2) =
        &2 * f m1 n1 + &2 * f m2 n2`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m1:int`; `n1:int`; `m2:int`; `n2:int`]) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:int->int->int) (&1) (&0) = &0 /\ f (&0) (&1) = &0 /\
                f (&1) (&1) = &0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:int->int->int) (&0) (&0) = &0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`&0:int`; `&0:int`; `&0:int`; `&0:int`]) THEN
    REWRITE_TAC[INT_ADD_LID; INT_SUB_REFL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (f:int->int->int) (&0) n = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_RECURRENCE_ZERO THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:int` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0:int`; `n:int`; `&0:int`; `&1:int`]) THEN
    ASM_REWRITE_TAC[INT_ADD_LID; INT_SUB_REFL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (f:int->int->int) (&1) n = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_RECURRENCE_ZERO THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:int` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&1:int`; `n:int`; `&0:int`; `&1:int`]) THEN
    ASM_REWRITE_TAC[INT_ADD_RID; INT_SUB_RZERO] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `m:int` THEN X_GEN_TAC `n:int` THEN SPEC_TAC(`m:int`,`m:int`) THEN
  MP_TAC(ISPEC `\m:int. (f:int->int->int) m n` LINEAR_RECURRENCE_ZERO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:int` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`; `&1:int`; `&0:int`]) THEN
  ASM_REWRITE_TAC[INT_ADD_RID; INT_SUB_RZERO] THEN INT_ARITH_TAC);;

let QUADRATIC_FORM_HASSE = prove
 (`!Q:int->int->int q n.
        (!m1 n1 m2 n2. Q (m1 + m2) (n1 + n2) + Q (m1 - m2) (n1 - n2) =
                       &2 * Q m1 n1 + &2 * Q m2 n2) /\
        (!m n. &0 <= Q m n) /\
        Q (&1) (&0) = q /\ Q (&0) (&1) = &1 /\ Q (&1) (-- &1) = n
        ==> (n - q - &1) pow 2 <= &4 * q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QUADRATIC_FORM_PARALLELOGRAM) THEN
  ABBREV_TAC `b = (Q:int->int->int) (&1) (&1) - q - &1` THEN
  SUBGOAL_THEN `n:int = q + &1 - b` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`&1:int`; `-- &1:int`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[INT_POW_2; INT_MUL_LID; INT_MUL_RID; INT_MUL_LNEG;
                INT_MUL_RNEG; INT_NEG_NEG] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&2:int`; `--b:int`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&2:int`; `--b:int`] o
    check (fun th ->
      can (term_match [] `!m n. &0 <= (Q:int->int->int) m n`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The function field L = Frac(R), with embeddings R -> L and F[t] -> L,     *)
(* and the generic point (t,s) of E over L.                                  *)
(* ------------------------------------------------------------------------- *)

(* FRACTION_RING_FRACTION is in FLT/laurentfield.ml. *)

let EC_EVAL_COORDS = prove
 (`(!f x0 y0:A.
        x0 IN ring_carrier f /\ y0 IN ring_carrier f
        ==> ec_eval f (x0,y0) (ec_X f) = x0) /\
   (!f x0 y0:A. y0 IN ring_carrier f ==> ec_eval f (x0,y0) (ec_Y f) = y0) /\
   (!f x0 y0 c:A.
        y0 IN ring_carrier f /\ c IN ring_carrier f
        ==> ec_eval f (x0,y0) (ec_const f c) = c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_eval; ec_X; ec_Y; ec_const] THEN
  ASM_SIMP_TAC[POLY_EVAL_VAR; POLY_EVAL_0; POLY_EVAL_1; POLY_EVAL_CONST;
               RING_MUL_LZERO; RING_MUL_LID; RING_ADD_RZERO; RING_ADD_LZERO]);;

let ec_ffield = define
 `ec_ffield (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        fraction_ring(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`;;

let ec_fembed = define
 `ec_fembed (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_fractionate (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
          {x | ring_regular (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) x}`;;

let ec_fpoly = define
 `ec_fpoly (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(1->num)->A) =
        ec_fembed(f,a1,a2,a3,a4,a6) (p,poly_0 f)`;;

let EC_FFIELD_BASICS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> field(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6)) /\
            ring_monomorphism(poly_ring f (:1),ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fpoly(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_ffield; ec_fembed; FRACTION_FIELD;
              RING_MONOMORPHISM_FRACTIONATE] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING] THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) =
    ring_fractionate (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
       {x | ring_regular (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) x} o
    (\p. p,ring_0(poly_ring f (:1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ec_fpoly; ec_fembed; POLY_RING_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[GSYM fraction_ring; RING_MONOMORPHISM_FRACTIONATE] THEN
  REWRITE_TAC[ec_coordinate_ring] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_QUADRATIC_RING THEN
  ASM_SIMP_TAC[EC_LINEAR_CUBIC]);;

let EC_FEMBED_PAIR = prove
 (`!f a1 a2 a3 a4 a6:A u v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1))
        ==> ec_fembed(f,a1,a2,a3,a4,a6) (u,v) =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) u)
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) v)
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`))
  THEN
  SUBGOAL_THEN
   `(u:(1->num)->A,poly_0 f) IN
    ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    (v:(1->num)->A,poly_0 f) IN
    ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_Y f IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_coordinate_ring; ec_Y] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_0_1_IN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:(1->num)->A,v) =
    ring_add (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (u,poly_0 f)
      (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (v,poly_0 f)
                (ec_Y f))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_coordinate_ring; ec_Y] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
    REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
                 (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)));
                GSYM(ISPECL [`f:A ring`; `(:1)`]
                 (CONJUNCT1(CONJUNCT2(CONJUNCT2 POLY_RING_CLAUSES))))] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_SUB_RZERO; RING_0; RING_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (v,poly_0 f) (ec_Y f)
    IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  REWRITE_TAC[ec_fpoly]);;

let EC_FPOLY_CONST = prove
 (`!f a1 a2 a3 a4 a6 (c:A).
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
        ec_fembed(f,a1,a2,a3,a4,a6) (ec_const f c)`,
  REWRITE_TAC[ec_fpoly; ec_const]);;

let EC_GENERIC_POINT = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_curve(ec_ffield(f,a1,a2,a3,a4,a6),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a2),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a4),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a6))
                    (SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
                          ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[EC_FPOLY_CONST] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[ec_curve] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ec_fembed(f:A ring,a1,a2,a3,a4,a6)` o
    check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `ec_const f a1 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f a2 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f a3 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f a4 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f a6 IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
      CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV th))) o
    check (fun th ->
      can (term_match [] `ring_homomorphism(r,r') (h:B->C)`) (concl th) &&
      rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  DISCH_THEN ACCEPT_TAC);;

let EC_FCONJ_EXISTS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ?g. ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                                  ec_ffield(f,a1,a2,a3,a4,a6)) g /\
                !x. x IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                    ==> g(ec_fembed(f,a1,a2,a3,a4,a6) x) =
                        ec_fembed(f,a1,a2,a3,a4,a6)
                          (quadratic_conj (poly_ring f (:1))
                             (ec_linear(f,a1,a2,a3,a4,a6),
                              ec_cubic(f,a1,a2,a3,a4,a6)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
    RING_AUTOMORPHISM_QUADRATIC_CONJ) THEN
  ASM_REWRITE_TAC[GSYM ec_coordinate_ring] THEN DISCH_TAC THEN
  ABBREV_TAC `R = ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `h = ec_fembed(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `c = quadratic_conj (poly_ring f (:1))
                   (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                    ec_cubic(f,a1,a2,a3,a4,a6))` THEN
  SUBGOAL_THEN `L = fraction_ring(R:(ecR)ring) /\
                h = ring_fractionate (R:(ecR)ring)
                      {x | ring_regular R x}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "h"; "R"] THEN
    REWRITE_TAC[ec_ffield; ec_fembed];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:(ecR)ring`; `L:ecL ring`;
                 `(h:ecR->ecL) o
                  (c:ecR->ecR)`]
    FRACTION_RING_UNIVERSAL) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `R:(ecR)ring` THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `x:ecR` THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain(R:(ecR)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:ecR) IN ring_carrier R /\
                ~(x = ring_0 R)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:ecR->ecR) x
                IN ring_carrier R /\ ~(c x = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `ring_automorphism r (k:B->B)`) (concl th))) THEN
    REWRITE_TAC[ring_automorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  UNDISCH_THEN `L = fraction_ring(R:(ecR)ring)`
   (SUBST_ALL_TAC o SYM) THEN
  UNDISCH_THEN `h = ring_fractionate (R:(ecR)ring)
                      {x | ring_regular R x}`
   (SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let ec_fconj = define
 `ec_fconj(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        @g. ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6)) g /\
            !x. x IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                ==> g(ec_fembed(f,a1,a2,a3,a4,a6) x) =
                    ec_fembed(f,a1,a2,a3,a4,a6)
                      (quadratic_conj (poly_ring f (:1))
                         (ec_linear(f,a1,a2,a3,a4,a6),
                          ec_cubic(f,a1,a2,a3,a4,a6)) x)`;;

let EC_FCONJ = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fconj(f,a1,a2,a3,a4,a6)) /\
            (!p. p IN ring_carrier(poly_ring f (:1))
                 ==> ec_fconj(f,a1,a2,a3,a4,a6)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) p) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) p) /\
            ec_fconj(f,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
            ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM ec_fconj] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [(MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fconj(f:A ring,a1,a2,a3,a4,a6)`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL]);
    (X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN REWRITE_TAC[ec_fpoly] THEN
  SUBGOAL_THEN
   `(p:(1->num)->A,poly_0 f) IN
    ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_coordinate_ring] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_0_1_IN_RING];
    ASM_SIMP_TAC[]] THEN
  AP_TERM_TAC THEN REWRITE_TAC[quadratic_conj; PAIR_EQ] THEN
  REWRITE_TAC[POLY_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0]);
    (REWRITE_TAC[EC_FPOLY_CONST] THEN
  SUBGOAL_THEN
   `ec_const f a1 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f a3 IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ec_fembed(f,a1,a2,a3,a4,a6)
     (ring_neg (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
       (ring_add (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_Y f)
         (ring_add (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
           (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
              (ec_const f a1) (ec_X f))
           (ec_const (f:A ring) a3))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN
    REWRITE_TAC[ec_coordinate_ring; ec_X; ec_Y; ec_const; quadratic_conj] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_0_1_IN_RING; POLY_VAR;
                 POLY_CONST; IN_UNIV; RING_SUB; RING_ADD; RING_MUL;
                 PAIR_EQ] THEN
    REWRITE_TAC[ec_linear] THEN REWRITE_TAC[POLY_CLAUSES] THEN
    CONJ_TAC THEN PURE_GEN_RING_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV];
    FIRST_ASSUM((fun th -> CONV_TAC(LAND_CONV(RING_HOMOMORPHISM_IMAGE_CONV
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)))) o
      check (fun th -> can (term_match [] `ring_monomorphism(r,r') (h:B->C)`)
                           (concl th) &&
                       rand(concl th) =
                       `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    REFL_TAC])]);;

(* ------------------------------------------------------------------------- *)
(* Elements of L fixed by the conjugation sigma lie in F(t). Over R, the     *)
(* fixed elements (u,v) have v = 0 (using Delta <> 0 in characteristic 2),  *)
(* and z = a / b gives z = a sigma(b) / N(b) with N(b) in F[t].              *)
(* ------------------------------------------------------------------------- *)

let EC_DISC_CHAR2_DEGENERATE = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\ a1 = ring_0 f /\ a3 = ring_0 f
        ==> ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN PURE_GEN_RING_TAC);;

let EC_LINEAR_EQ_0 = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        ec_linear(f,a1,a2,a3,a4,a6) = ring_0(poly_ring f (:1))
        ==> a1 = ring_0 f /\ a3 = ring_0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_linear] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(AP_TERM `\p. poly_eval f p (ring_0 f:A)` th) THEN
    MP_TAC(AP_TERM `\p. poly_eval f p (ring_1 f:A)` th)) THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_MUL; POLY_EVAL_CONST; POLY_EVAL_VAR;
               POLY_EVAL_0; RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_MUL;
               RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_ADD_LZERO] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_MESON_TAC[RING_ADD_RZERO]);;

let EC_CONJ_FIXED = prove
 (`!f a1 a2 a3 a4 a6 (u:(1->num)->A) v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1)) /\
        quadratic_conj (poly_ring f (:1))
          (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) (u,v) =
        (u,v)
        ==> v = ring_0(poly_ring f (:1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[quadratic_conj; PAIR_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) (ec_linear(f,a1,a2,a3,a4,a6)) v =
    ring_0(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_sub (poly_ring f (:1)) u
      (ring_mul (poly_ring f (:1)) (ec_linear (f,a1,a2,a3,a4,a6)) v) =
      (u:(1->num)->A)` THEN PURE_GEN_RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) (ring_of_num (poly_ring f (:1)) 2) v =
    ring_0(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_neg (poly_ring f (:1)) v = (v:(1->num)->A)` THEN
    PURE_GEN_RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_of_num f 2 = ring_0 (f:A ring)` THENL
   [SUBGOAL_THEN
     `~(ec_linear(f,a1,a2,a3,a4,a6) = ring_0(poly_ring (f:A ring) (:1)))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC EC_DISC_CHAR2_DEGENERATE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul (poly_ring f (:1)) (ec_linear(f,a1,a2,a3,a4,a6)) v =
      ring_0(poly_ring (f:A ring) (:1))` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    UNDISCH_TAC
     `ring_mul (poly_ring f (:1)) (ring_of_num (poly_ring f (:1)) 2) v =
      ring_0(poly_ring (f:A ring) (:1))` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM] THEN
    REWRITE_TAC[RING_OF_NUM_POLY_RING; POLY_RING_CLAUSES; poly_0] THEN
    ASM_REWRITE_TAC[POLY_CONST_EQ]]);;

let EC_FCONJ_FIXED_RATFUN = prove
 (`!f a1 a2 a3 a4 a6 (z:ecL).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ec_fconj(f,a1,a2,a3,a4,a6) z = z
        ==> ratfun f (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ_EXISTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM ec_fconj] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  STRIP_TAC THEN
  ABBREV_TAC `R = ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `h = ec_fembed(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `sg = ec_fconj(f:A ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN `integral_domain(R:(ecR)ring)` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:(ecR)ring`; `z:ecL`]
    FRACTION_RING_FRACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `z IN ring_carrier(L:ecL ring)` THEN
    MAP_EVERY EXPAND_TAC ["L"; "R"] THEN REWRITE_TAC[ec_ffield];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_fractionate R {x | ring_regular R x} = (h:ecR->ecL) /\
                fraction_ring R = (L:ecL ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["h"; "L"; "R"] THEN
    REWRITE_TAC[ec_ffield; ec_fembed];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:ecR`
   (X_CHOOSE_THEN `b:ecR` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `cj = quadratic_conj (poly_ring f (:1))
                (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                 ec_cubic(f,a1,a2,a3,a4,a6))` THEN
  SUBGOAL_THEN
   `(cj:ecR->ecR) b IN
    ring_carrier R /\
    ring_mul R b (cj b) =
    (quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) b,
     ring_0(poly_ring f (:1)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cj"; "R"] THEN
    REWRITE_TAC[ec_coordinate_ring] THEN
    UNDISCH_TAC `(b:ecR) IN ring_carrier R` THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[ec_coordinate_ring] THEN
    ASM_SIMP_TAC[QUADRATIC_CONJ_IN_CARRIER; QUADRATIC_MUL_CONJ];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = quadratic_norm (poly_ring f (:1))
         (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
         (b:ecR)` THEN
  SUBGOAL_THEN `(n:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
                ~(n = ring_0(poly_ring f (:1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC QUADRATIC_NORM_IN_CARRIER THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b:ecR) IN ring_carrier R` THEN
      EXPAND_TAC "R" THEN REWRITE_TAC[ec_coordinate_ring];
      DISCH_TAC THEN
      UNDISCH_TAC `ring_mul R b ((cj:ecR->ecR) b) =
                   (n,ring_0(poly_ring f (:1)))` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(ring_0(poly_ring f (:1)),ring_0(poly_ring f (:1))) =
                    ring_0(R:(ecR)ring)`
      SUBST1_TAC THENL
       [EXPAND_TAC "R" THEN REWRITE_TAC[ec_coordinate_ring] THEN
        ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
      DISCH_TAC THEN UNDISCH_TAC `~(b:ecR = ring_0 R)` THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `(cj:ecR->ecR)
        (cj b)` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "cj" THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC QUADRATIC_CONJ_CONJ THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(b:ecR) IN ring_carrier R` THEN
        EXPAND_TAC "R" THEN REWRITE_TAC[ec_coordinate_ring];
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "cj" THEN
        EXPAND_TAC "R" THEN REWRITE_TAC[ec_coordinate_ring] THEN
        MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                       `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                       `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
          QUADRATIC_RING_CLAUSES) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[quadratic_conj] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0; RING_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R,L) (h:ecR->ecL) /\
                ring_homomorphism(L,L) (sg:ecL->ecL)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]);
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_mul R a ((cj:ecR->ecR) b)` THEN
  SUBGOAL_THEN `(c:ecR) IN ring_carrier R /\
                (n:(1->num)->A,ring_0(poly_ring f (:1))) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[SYM(ASSUME `ring_mul R b ((cj:ecR->ecR) b) =
                            n,ring_0(poly_ring (f:A ring) (:1))`)] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul L z ((h:ecR->ecL) (n,ring_0(poly_ring f (:1)))) = h c`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[SYM(ASSUME `ring_mul R b ((cj:ecR->ecR) b) =
                            n,ring_0(poly_ring (f:A ring) (:1))`)] THEN
    CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV
     (ASSUME `ring_homomorphism(R,L) (h:ecR->ecL)`))) THEN
    REWRITE_TAC[SYM(ASSUME `ring_mul L z ((h:ecR->ecL) b) = h a`)] THEN
    SUBGOAL_THEN
     `(h:ecR->ecL) b IN ring_carrier L /\ h (cj b) IN ring_carrier L`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cj:ecR->ecR) (n,ring_0(poly_ring f (:1))) =
    (n,ring_0(poly_ring f (:1))) /\
    cj c IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "cj" THEN REWRITE_TAC[quadratic_conj] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0];
      EXPAND_TAC "cj" THEN UNDISCH_TAC `(c:ecR) IN ring_carrier R` THEN
      EXPAND_TAC "R" THEN REWRITE_TAC[ec_coordinate_ring] THEN
      ASM_SIMP_TAC[QUADRATIC_CONJ_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:ecR->ecL) (cj c) = h c` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(sg:ecL->ecL) ((h:ecR->ecL) c)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SYM(ASSUME
     `ring_mul L z ((h:ecR->ecL) (n,ring_0(poly_ring f (:1)))) = h c`)] THEN
    SUBGOAL_THEN `(h:ecR->ecL) (n,ring_0(poly_ring f (:1))) IN ring_carrier L`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(L,L) (sg:ecL->ecL)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cj:ecR->ecR) c = c` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_monomorphism(R,L) (h:ecR->ecL)`) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?u v. (c:ecR) = (u,v)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(u:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
                (v:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:(1->num)->A,v:(1->num)->A) IN ring_carrier R` THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[ec_coordinate_ring] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`; `v:(1->num)->A`] EC_CONJ_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[ratfun] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`u:(1->num)->A`; `n:(1->num)->A`] THEN
  ASM_REWRITE_TAC[ec_fpoly] THEN
  SUBGOAL_THEN `poly_0 (f:A ring) = ring_0(poly_ring f (:1))` SUBST1_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial and finite-field lemmas for the local count: degrees, the      *)
(* roots of b2 when c b1 b2 = (X^q - X)^2, the behaviour of S^q - S in       *)
(* F[y]/(y^2 + p y - r), and the count of points by x-coordinate.            *)
(* ------------------------------------------------------------------------- *)

let POLY_DEG_RING_MUL = prove
 (`!(f:A ring) p q.
        integral_domain f /\
        p IN ring_carrier(poly_ring f (:1)) /\
        q IN ring_carrier(poly_ring f (:1)) /\
        ~(p = ring_0(poly_ring f (:1))) /\ ~(q = ring_0(poly_ring f (:1)))
        ==> poly_deg f (ring_mul (poly_ring f (:1)) p q) =
            poly_deg f p + poly_deg f q`,
  REWRITE_TAC[IN_POLY_RING_UNIV; POLY_RING_CLAUSES] THEN
  SIMP_TAC[POLY_DEG_MUL]);;

let POLY_DEG_RING_ADD = prove
 (`!(f:A ring) p q.
        p IN ring_carrier(poly_ring f (:1)) /\
        q IN ring_carrier(poly_ring f (:1)) /\
        ~(poly_deg f p = poly_deg f q)
        ==> poly_deg f (ring_add (poly_ring f (:1)) p q) =
            MAX (poly_deg f p) (poly_deg f q)`,
  REWRITE_TAC[IN_POLY_RING_UNIV; POLY_RING_CLAUSES] THEN
  SIMP_TAC[POLY_DEG_ADD]);;

let POLY_DEG_GAUSS_NUMERATOR = prove
 (`!(f:A ring) a1 b1 a2 b2 n.
        field f /\
        a1 IN ring_carrier(poly_ring f (:1)) /\
        b1 IN ring_carrier(poly_ring f (:1)) /\
        a2 IN ring_carrier(poly_ring f (:1)) /\
        b2 IN ring_carrier(poly_ring f (:1)) /\
        ~(b1 = ring_0(poly_ring f (:1))) /\ ~(b2 = ring_0(poly_ring f (:1))) /\
        poly_deg f (ring_mul (poly_ring f (:1)) b1 b2) = 2 * n /\
        poly_deg f (ring_add (poly_ring f (:1))
                     (ring_mul (poly_ring f (:1)) a1 b2)
                     (ring_mul (poly_ring f (:1)) a2 b1)) <= 2 * n + 1 /\
        poly_deg f (ring_mul (poly_ring f (:1)) a1 a2) = 2 * n + 2
        ==> poly_deg f a2 = poly_deg f b2 + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(a1 = ring_0(poly_ring (f:A ring) (:1))) /\
                ~(a2 = ring_0(poly_ring (f:A ring) (:1)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `poly_deg (f:A ring) (ring_mul (poly_ring f (:1)) a1 a2) =
                 2 * n + 2` THEN
    ASM_REWRITE_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  SUBGOAL_THEN
   `poly_deg f (ring_mul (poly_ring f (:1)) a1 b2) =
    poly_deg f (ring_mul (poly_ring f (:1)) a2 (b1:(1->num)->A))`
  MP_TAC THENL
   [REFUTE_THEN(fun th ->
      UNDISCH_TAC `poly_deg (f:A ring) (ring_add (poly_ring f (:1))
                     (ring_mul (poly_ring f (:1)) a1 b2)
                     (ring_mul (poly_ring f (:1)) a2 b1)) <= 2 * n + 1` THEN
      MP_TAC th) THEN
    ASM_SIMP_TAC[POLY_DEG_RING_ADD; RING_MUL] THEN
    ASM_SIMP_TAC[POLY_DEG_RING_MUL] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
            `poly_deg (f:A ring) (ring_mul (poly_ring f (:1)) x y) = n`)
          (concl th)))) THEN
    ASM_SIMP_TAC[POLY_DEG_RING_MUL] THEN ARITH_TAC;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
            `poly_deg (f:A ring) (ring_mul (poly_ring f (:1)) x y) = n`)
          (concl th)))) THEN
    ASM_SIMP_TAC[POLY_DEG_RING_MUL] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A variant of POLY_LEAD_RULE that lifts summands of smaller degree, using  *)
(* an arithmetic hypothesis hyp (e.g. `2 <= q`) to compare degrees.          *)
(* ------------------------------------------------------------------------- *)

let POLY_LEAD_LIFT_RULE =
  let dest_poly_lead tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("poly_lead",_),f),n),p),a) -> f,n,p,a
    | _ -> failwith "dest_poly_lead" in
  let degree th = let _,n,_,_ = dest_poly_lead(concl th) in n
  and poly th = let _,_,p,_ = dest_poly_lead(concl th) in p in
  let lt_tm = `(<):num->num->bool` in
  fun hyp atoms ->
    let arith tm = MP (ARITH_RULE(mk_imp(hyp,tm))) (ASSUME hyp) in
    let align thx thy =
      let m = degree thx and n = degree thy in
      if m = n then thx,thy else
      try thx,CONV_RULE(RATOR_CONV(RATOR_CONV(RAND_CONV
                (K(arith(mk_eq(n,m))))))) thy with Failure _ ->
      try thx,MATCH_MP POLY_LEAD_LT
                (CONJ thy (arith(mk_comb(mk_comb(lt_tm,n),m))))
      with Failure _ ->
        MATCH_MP POLY_LEAD_LT (CONJ thx (arith(mk_comb(mk_comb(lt_tm,m),n)))),
        thy in
    let rec rule tm =
      try find (fun th -> poly th = tm) atoms with Failure _ ->
      match tm with
        Comb(Comb(Comb(Const("ring_add",_),_),x),y) -> binop POLY_LEAD_ADD x y
      | Comb(Comb(Comb(Const("ring_sub",_),_),x),y) -> binop POLY_LEAD_SUB x y
      | Comb(Comb(Comb(Const("ring_mul",_),_),x),y) ->
          MATCH_MP POLY_LEAD_MUL (CONJ (rule x) (rule y))
      | Comb(Comb(Const("ring_neg",_),_),x) -> MATCH_MP POLY_LEAD_NEG (rule x)
      | Comb(Comb(Comb(Const("ring_pow",_),r),x),k) ->
          MATCH_MP (SPEC k (ISPEC (rand(rator r)) POLY_LEAD_POW)) (rule x)
      | Comb(Comb(Const("poly_const",_),f),c) ->
          MP (ISPECL [f;c] POLY_LEAD_CONST)
             (ASSUME(mk_comb(mk_comb(mk_const("IN",[type_of c,aty]),c),
                       mk_comb(mk_const("ring_carrier",[type_of c,aty]),f))))
      | Comb(Comb(Const("ring_of_num",_),r),k) ->
          let f = rand(rator r) in ISPECL [f;k] POLY_LEAD_OF_NUM
      | Comb(Const("ring_1",_),r) -> ISPEC (rand(rator r)) POLY_LEAD_1
      | Comb(Const("ring_0",_),r) -> ISPECL [rand(rator r); `0`] POLY_LEAD_0
      | Comb(Comb(Const("poly_var",_),f),_) -> ISPEC f POLY_LEAD_VAR
      | _ -> failwith "POLY_LEAD_LIFT_RULE: unknown subterm"
    and binop pth x y =
      let thx,thy = align (rule x) (rule y) in
      MATCH_MP pth (CONJ thx thy) in
    rule;;

let POLY_LEAD_LIFT_TAC hyp : tactic =
  fun (asl,w as g) ->
    let p = rand(rator w) in
    let th = POLY_LEAD_LIFT_RULE hyp [] p in
    let n = rand(rator(rator(concl th))) and a = rand(concl th) in
    let th' = DISCH_ALL th in
    (MATCH_MP_TAC POLY_LEAD_EQ THEN MAP_EVERY EXISTS_TAC [n;a] THEN
     REPEAT CONJ_TAC THENL
      [MP_TAC th' THEN ASM_SIMP_TAC[];
       ASM_ARITH_TAC;
       REWRITE_TAC[RING_POW_ONE] THEN RING_TAC]) g;;

let RING_COPRIME_X_MINUS_NONROOT = prove
 (`!(f:A ring) a p.
        field f /\ a IN ring_carrier f /\
        p IN ring_carrier(poly_ring f (:1)) /\
        ~(poly_eval f p a = ring_0 f)
        ==> ring_coprime (poly_ring f (:1))
             (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f a),
              p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub (poly_ring f (:1)) = poly_sub (f:A ring)`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[ring_coprime] THEN
  ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER] THEN
  X_GEN_TAC `d:(1->num)->A` THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_UNIT_DIVISOR THEN
  EXISTS_TAC `poly_const f (poly_eval f p a):(1->num)->A` THEN
  ASM_SIMP_TAC[RING_UNIT_POLY_CONST; FIELD_UNIT; POLY_EVAL] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `p:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_const f (poly_eval f p a):(1->num)->A =
    ring_sub (poly_ring f (:1)) p
     (ring_sub (poly_ring f (:1)) p (poly_const f (poly_eval f p a)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
     `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                ==> ring_sub r x (ring_sub r x y) = y`) THEN
    ASM_REWRITE_TAC[POLY_CONST; POLY_EVAL];
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_MESON_TAC[RING_DIVIDES_TRANS]]);;

let PAIRWISE_COPRIME_X_MINUS_POW = prove
 (`!(f:A ring) k s.
        field f /\ s SUBSET ring_carrier f
        ==> pairwise
             (\a b. ring_coprime (poly_ring f (:1))
                     (ring_pow (poly_ring f (:1))
                       (ring_sub (poly_ring f (:1)) (poly_var f one)
                                 (poly_const f a)) (k a),
                      ring_pow (poly_ring f (:1))
                       (ring_sub (poly_ring f (:1)) (poly_var f one)
                                 (poly_const f b)) (k b))) s`,
  REWRITE_TAC[pairwise; SUBSET] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `UFD(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_UFD; PID_POLY_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f c)
            IN ring_carrier(poly_ring (f:A ring) (:1))`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  MATCH_MP_TAC RING_COPRIME_LPOW THEN ASM_SIMP_TAC[RING_POW] THEN
  MATCH_MP_TAC RING_COPRIME_RPOW THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_COPRIME_X_MINUS_NONROOT THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
               POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_EQ_0]);;

let POLY_PRODUCT_X_MINUS_POW_DIVIDES = prove
 (`!(f:A ring) k s p.
        field f /\ FINITE s /\ s SUBSET ring_carrier f /\
        p IN ring_carrier(poly_ring f (:1)) /\
        (!c. c IN s
             ==> ring_divides (poly_ring f (:1))
                  (ring_pow (poly_ring f (:1))
                    (ring_sub (poly_ring f (:1)) (poly_var f one)
                              (poly_const f c)) (k c)) p)
        ==> ring_divides (poly_ring f (:1))
             (ring_product (poly_ring f (:1)) s
               (\c. ring_pow (poly_ring f (:1))
                     (ring_sub (poly_ring f (:1)) (poly_var f one)
                               (poly_const f c)) (k c))) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_COPRIME_PRODUCT_DIVIDES o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_UFD; PID_POLY_RING; PAIRWISE_COPRIME_X_MINUS_POW] THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let POLY_LEAD_PRODUCT_X_MINUS_POW = prove
 (`!(f:A ring) k s.
        FINITE s /\ s SUBSET ring_carrier f
        ==> poly_lead f (nsum s k)
             (ring_product (poly_ring f (:1)) s
               (\c. ring_pow (poly_ring f (:1))
                     (ring_sub (poly_ring f (:1)) (poly_var f one)
                               (poly_const f c)) (k c)))
             (ring_1 f)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; POLY_LEAD_1] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring f (:1))
     (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f (x:A)))
     (k x) IN ring_carrier (poly_ring f (:1))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_POW; RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_1 f:A = ring_mul f (ring_1 f) (ring_1 f)` SUBST1_TAC THENL
   [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_MUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `(k:A->num) x`; `1`;
    `ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f (x:A))`;
    `ring_1 f:A`] POLY_LEAD_POW) THEN
  ASM_SIMP_TAC[POLY_LEAD_X_MINUS; MULT_CLAUSES; RING_POW_ONE]);;

let POLY_DEG_PRODUCT_X_MINUS_POW = prove
 (`!(f:A ring) k s.
        field f /\ FINITE s /\ s SUBSET ring_carrier f
        ==> poly_deg f
             (ring_product (poly_ring f (:1)) s
               (\c. ring_pow (poly_ring f (:1))
                     (ring_sub (poly_ring f (:1)) (poly_var f one)
                               (poly_const f c)) (k c))) =
            nsum s k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_LEAD_DEG THEN
  EXISTS_TAC `ring_1 f:A` THEN
  ASM_SIMP_TAC[POLY_LEAD_PRODUCT_X_MINUS_POW; FIELD_NONTRIVIAL]);;

let POLY_X_MINUS_DIVIDES_FROBENIUS = prove
 (`!(f:A ring) a.
        field f /\ FINITE(ring_carrier f) /\ a IN ring_carrier f
        ==> ring_divides (poly_ring f (:1))
             (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f a))
             (ring_sub (poly_ring f (:1))
               (ring_pow (poly_ring f (:1)) (poly_var f one)
                         (CARD(ring_carrier f)))
               (poly_var f one))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub (poly_ring f (:1)) = poly_sub (f:A ring)`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_DIVIDES_X_MINUS_ROOT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_POLY_RING_UNIV] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR;
               RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW;
               RING_POLYNOMIAL_SUB; FINITE_FIELD_ELEMENT_POW;
               RING_SUB_REFL]);;

let POLY_DEG_X_MINUS_POW_DIVIDES = prove
 (`!(f:A ring) k s p.
        field f /\ FINITE s /\ s SUBSET ring_carrier f /\
        p IN ring_carrier(poly_ring f (:1)) /\
        ~(p = ring_0(poly_ring f (:1))) /\
        (!c. c IN s
             ==> ring_divides (poly_ring f (:1))
                  (ring_pow (poly_ring f (:1))
                    (ring_sub (poly_ring f (:1)) (poly_var f one)
                              (poly_const f c)) (k c)) p)
        ==> nsum s k <= poly_deg f p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:A->num`; `s:A->bool`]
    POLY_DEG_PRODUCT_X_MINUS_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC POLY_DEG_DIVIDES_LE THEN EXISTS_TAC `(:1)` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
               POLY_PRODUCT_X_MINUS_POW_DIVIDES] THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES]);;

let POLY_DEG_ROOT_COUNT = prove
 (`!(f:A ring) (m:A->num) b1 b2 c.
        field f /\ FINITE(ring_carrier f) /\
        b1 IN ring_carrier(poly_ring f (:1)) /\
        b2 IN ring_carrier(poly_ring f (:1)) /\
        c IN ring_carrier f /\ ~(c = ring_0 f) /\
        ring_mul (poly_ring f (:1)) (poly_const f c)
                 (ring_mul (poly_ring f (:1)) b1 b2) =
        ring_pow (poly_ring f (:1))
         (ring_sub (poly_ring f (:1))
           (ring_pow (poly_ring f (:1)) (poly_var f one)
                     (CARD(ring_carrier f)))
           (poly_var f one)) 2 /\
        (!g. g IN ring_carrier f
             ==> m g <= 2 /\
                 (m g = 0 ==> ~(poly_eval f b2 g = ring_0 f)) /\
                 (m g = 1 ==> poly_eval f b1 g = ring_0 f /\
                              poly_eval f b2 g = ring_0 f) /\
                 (m g = 2 ==> ~(poly_eval f b1 g = ring_0 f)))
        ==> poly_deg f b2 = nsum (ring_carrier f) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier f
        ==> ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f g)
            IN ring_carrier(poly_ring (f:A ring) (:1))`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_lead f (2 * CARD(ring_carrier f))
     (ring_pow (poly_ring f (:1))
       (ring_sub (poly_ring f (:1))
         (ring_pow (poly_ring f (:1)) (poly_var f one)
                   (CARD(ring_carrier f)))
         (poly_var f one)) 2)
     (ring_1 f:A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM FINITE_FIELD_PRODUCT_X_MINUS] THEN
    MP_TAC(ISPECL
     [`f:A ring`; `2:num`; `CARD(ring_carrier(f:A ring))`;
      `ring_product (poly_ring f (:1)) (ring_carrier f)
        (\c. ring_sub (poly_ring f (:1)) (poly_var f one)
                      (poly_const f c)):(1->num)->A`;
      `ring_1 f:A`] POLY_LEAD_POW) THEN
    ASM_SIMP_TAC[POLY_LEAD_PRODUCT_X_MINUS; SUBSET_REFL; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier f
        ==> ring_divides (poly_ring f (:1))
             (ring_pow (poly_ring f (:1))
               (ring_sub (poly_ring f (:1)) (poly_var f one)
                         (poly_const f g)) 2)
             (ring_pow (poly_ring f (:1))
               (ring_sub (poly_ring f (:1))
                 (ring_pow (poly_ring f (:1)) (poly_var f one)
                           (CARD(ring_carrier f)))
                 (poly_var (f:A ring) one)) 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub (poly_ring f (:1))
       (ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)))
       (poly_var (f:A ring) one) IN ring_carrier(poly_ring f (:1))`
    ASSUME_TAC THENL
     [SIMP_TAC[RING_SUB; RING_POW; POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_2] THEN MATCH_MP_TAC RING_DIVIDES_MUL2 THEN
    ASM_SIMP_TAC[POLY_X_MINUS_DIVIDES_FROBENIUS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `~(b1 = ring_0(poly_ring (f:A ring) (:1))) /\
    ~(b2 = ring_0(poly_ring (f:A ring) (:1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `poly_lead (f:A ring) n p a`) o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; POLY_CONST; RING_0] THEN
    REWRITE_TAC[poly_lead; POLY_RING_CLAUSES; COEFF_POLY_0] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (b1:(1->num)->A) + poly_deg f (b2:(1->num)->A) =
    2 * CARD(ring_carrier(f:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:A ring`; `2 * CARD(ring_carrier(f:A ring))`;
      `ring_mul (poly_ring f (:1)) (poly_const f c)
        (ring_mul (poly_ring f (:1)) b1 b2):(1->num)->A`;
      `ring_1 f:A`] POLY_LEAD_DEG) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; POLY_DEG_CONST_MUL; RING_MUL;
                 POLY_DEG_RING_MUL; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier f
        ==> ring_divides (poly_ring f (:1))
             (ring_pow (poly_ring f (:1))
               (ring_sub (poly_ring f (:1)) (poly_var f one)
                         (poly_const f g)) (m g)) b2 /\
            ring_divides (poly_ring f (:1))
             (ring_pow (poly_ring f (:1))
               (ring_sub (poly_ring f (:1)) (poly_var f one)
                         (poly_const f g)) (2 - m g))
             (b1:(1->num)->A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `UFD(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PID_IMP_UFD; PID_POLY_RING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_divides (poly_ring f (:1))
       (ring_pow (poly_ring f (:1))
         (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f g)) 2)
       (ring_mul (poly_ring f (:1)) b1 (b2:(1->num)->A))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_COPRIME_DIVPROD_LEFT THEN
      EXISTS_TAC `poly_const f c:(1->num)->A` THEN
      ASM_SIMP_TAC[RING_MUL; POLY_CONST] THEN
      MATCH_MP_TAC(CONJUNCT1 RING_COPRIME_UNIT) THEN
      ASM_SIMP_TAC[RING_UNIT_POLY_CONST; FIELD_UNIT; RING_POW];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A` o
                  check (free_in `m:A->num` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP
     (ARITH_RULE `(n:num) <= 2 ==> n = 0 \/ n = 1 \/ n = 2`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[RING_POW_0; RING_POW_1; RING_DIVIDES_1] THENL
     [MATCH_MP_TAC RING_COPRIME_DIVPROD_RIGHT THEN
      EXISTS_TAC `b2:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_COPRIME_RPOW THEN ASM_SIMP_TAC[] THEN
      ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN
      MATCH_MP_TAC RING_COPRIME_X_MINUS_NONROOT THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ring_sub (poly_ring f (:1)) = poly_sub (f:A ring)`
      SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC POLY_DIVIDES_X_MINUS_ROOT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_COPRIME_DIVPROD_LEFT THEN
      EXISTS_TAC `b1:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_COPRIME_RPOW THEN ASM_SIMP_TAC[] THEN
      ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN
      MATCH_MP_TAC RING_COPRIME_X_MINUS_NONROOT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (ring_carrier f) (\g. 2 - (m:A->num) g) + nsum (ring_carrier f) m =
    2 * CARD(ring_carrier(f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM NSUM_ADD] THEN
    TRANS_TAC EQ_TRANS `nsum (ring_carrier f) (\g:A. (2:num))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN
      ASM_SIMP_TAC[ARITH_RULE `(n:num) <= 2 ==> (2 - n) + n = 2`];
      ASM_SIMP_TAC[NSUM_CONST; MULT_SYM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `m:A->num`; `ring_carrier f:A->bool`;
                 `b2:(1->num)->A`] POLY_DEG_X_MINUS_POW_DIVIDES) THEN
  MP_TAC(ISPECL [`f:A ring`; `\g. 2 - (m:A->num) g`; `ring_carrier f:A->bool`;
                 `b1:(1->num)->A`] POLY_DEG_X_MINUS_POW_DIVIDES) THEN
  ASM_SIMP_TAC[SUBSET_REFL] THEN
  UNDISCH_TAC
   `nsum (ring_carrier f) (\g. 2 - (m:A->num) g) + nsum (ring_carrier f) m =
    2 * CARD(ring_carrier(f:A ring))` THEN
  UNDISCH_TAC
   `poly_deg f (b1:(1->num)->A) + poly_deg f (b2:(1->num)->A) =
    2 * CARD(ring_carrier(f:A ring))` THEN
  ARITH_TAC);;

let QUADRATIC_RING_HOMOMORPHISM = prove
 (`!(r:A ring) (r':B ring) h p q.
        ring_homomorphism(r,r') h /\ p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_homomorphism(quadratic_ring r (p,q),
                              quadratic_ring r' (h p,h q))
                             (\(x,y). h x,h y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier r' /\ h q IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM((fun th -> CONV_TAC(ONCE_DEPTH_CONV
     (RING_HOMOMORPHISM_IMAGE_CONV th))) o
    check (can (term_match [] `ring_homomorphism(r,r') (h:A->B)`) o
           concl)) THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let INTEGRAL_DOMAIN_QUADRATIC_ROOTS = prove
 (`!(k:A ring) p r y0.
        integral_domain k /\ p IN ring_carrier k /\ r IN ring_carrier k /\
        y0 IN ring_carrier k /\
        ring_add k (ring_pow k y0 2) (ring_mul k p y0) = r
        ==> {y | y IN ring_carrier k /\
                 ring_add k (ring_pow k y 2) (ring_mul k p y) = r} =
            {y0, ring_sub k (ring_neg k p) y0}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `y:A` THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(INTEGRAL_DOMAIN_RULE
     `integral_domain (k:A ring) /\
      ring_add k (ring_pow k y0 2) (ring_mul k p y0) = r
      ==> (ring_add k (ring_pow k y 2) (ring_mul k p y) = r <=>
           y = y0 \/ y = ring_sub k (ring_neg k p) y0)`) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[RING_SUB; RING_NEG]]);;

let QUADRATIC_RING_FROBENIUS_PRODUCT = prove
 (`!(k:A ring) p r.
        field k /\ FINITE(ring_carrier k) /\
        p IN ring_carrier k /\ r IN ring_carrier k
        ==> ring_sub (quadratic_ring k (p,r))
              (ring_pow (quadratic_ring k (p,r)) (ring_0 k,ring_1 k)
                        (CARD(ring_carrier k)))
              (ring_0 k,ring_1 k) =
            ring_product (quadratic_ring k (p,r)) (ring_carrier k)
              (\c. ring_neg k c,ring_1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `quadratic_ring k (p,r):(A#A)ring`;
                 `\c:A. (c,ring_0 k:A)`; `(ring_0 k:A,ring_1 k)`]
    FINITE_FIELD_PRODUCT_SUB) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_QUADRATIC_RING;
               QUADRATIC_RING_CLAUSES; RING_0; RING_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_SUB_RZERO; RING_1]);;

let QUADRATIC_FROBENIUS_ROOTS = prove
 (`!(k:A ring) p r.
        field k /\ FINITE(ring_carrier k) /\
        p IN ring_carrier k /\ r IN ring_carrier k
        ==> CARD {y | y IN ring_carrier k /\
                      ring_add k (ring_pow k y 2) (ring_mul k p y) = r} <= 2 /\
            (CARD {y | y IN ring_carrier k /\
                       ring_add k (ring_pow k y 2) (ring_mul k p y) = r} = 0
             ==> ~(ring_pow (quadratic_ring k (p,r))
                     (ring_sub (quadratic_ring k (p,r))
                       (ring_pow (quadratic_ring k (p,r)) (ring_0 k,ring_1 k)
                                 (CARD(ring_carrier k)))
                       (ring_0 k,ring_1 k)) 2 =
                   ring_0(quadratic_ring k (p,r)))) /\
            (CARD {y | y IN ring_carrier k /\
                       ring_add k (ring_pow k y 2) (ring_mul k p y) = r} = 1
             ==> ring_add k (ring_pow k p 2) (ring_mul k (ring_of_num k 4) r) =
                 ring_0 k) /\
            (CARD {y | y IN ring_carrier k /\
                       ring_add k (ring_pow k y 2) (ring_mul k p y) = r} = 2
             ==> ring_pow (quadratic_ring k (p,r))
                   (ring_sub (quadratic_ring k (p,r))
                     (ring_pow (quadratic_ring k (p,r)) (ring_0 k,ring_1 k)
                               (CARD(ring_carrier k)))
                     (ring_0 k,ring_1 k)) 2 =
                 ring_0(quadratic_ring k (p,r)) /\
                 ~(ring_add k (ring_pow k p 2)
                             (ring_mul k (ring_of_num k 4) r) =
                   ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[QUADRATIC_RING_FROBENIUS_PRODUCT] THEN
  ASM_CASES_TAC
   `?y0:A. y0 IN ring_carrier k /\
           ring_add k (ring_pow k y0 2) (ring_mul k p y0) = r`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC);
    SUBGOAL_THEN
     `{y | y IN ring_carrier k /\
           ring_add k (ring_pow k y 2) (ring_mul k p y) = r} = {}:A->bool`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CARD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `field(quadratic_ring k (p,r):(A#A)ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_PRODUCT; FIELD_PRODUCT_EQ_0;
                 ARITH_EQ] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ; FIELD_NONTRIVIAL]] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A`; `r:A`; `y0:A`]
    INTEGRAL_DOMAIN_QUADRATIC_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `ring_sub k (ring_neg k p) y0 = y0:A` THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; NOT_IN_EMPTY;
           IN_SING] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THENL
   [RING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(INTEGRAL_DOMAIN_RULE
     `integral_domain (k:A ring) /\
      ring_add k (ring_pow k y0 2) (ring_mul k p y0) = r /\
      ~(ring_sub k (ring_neg k p) y0 = y0)
      ==> ~(ring_add k (ring_pow k p 2) (ring_mul k (ring_of_num k 4) r) =
            ring_0 k)`) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]] THEN
  ABBREV_TAC `y1:A = ring_sub k (ring_neg k p) y0` THEN
  SUBGOAL_THEN `(y1:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "y1" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`quadratic_ring k (p,r):(A#A)ring`;
                 `\c:A. ring_neg k c,ring_1 k`; `{y0:A,y1}`;
                 `ring_carrier k DIFF {y0:A,y1}`] RING_PRODUCT_UNION) THEN
  ASM_SIMP_TAC[FINITE_DIFF; FINITE_INSERT; FINITE_EMPTY;
               SET_RULE `DISJOINT (s:A->bool) (t DIFF s)`] THEN
  SUBGOAL_THEN
   `{y0:A,y1} UNION (ring_carrier k DIFF {y0,y1}) = ring_carrier k`
  SUBST1_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_product (quadratic_ring k (p,r)) {y0:A,y1}
      (\c. ring_neg k c,ring_1 k) = ring_0(quadratic_ring k (p,r))`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_PRODUCT; RING_POW_ZERO; ARITH_EQ]] THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  SUBGOAL_THEN
   `(ring_neg k y0:A,ring_1 k) IN ring_carrier(quadratic_ring k (p,r)) /\
    (ring_neg k y1:A,ring_1 k) IN ring_carrier(quadratic_ring k (p,r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_NEG; RING_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  CONJ_TAC THEN RING_TAC);;

let CARD_PRODUCT_DEPENDENT = prove
 (`!(s:A->bool) (t:A->B->bool).
        FINITE s /\ (!x. x IN s ==> FINITE(t x))
        ==> CARD {(x,y) | x IN s /\ y IN t x} = nsum s (\x. CARD(t x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{(x,y) | x IN s /\ y IN t x} =
    UNIONS (IMAGE (\x. IMAGE (\y. (x:A,y:B)) (t x)) s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; UNIONS_IMAGE;
                IN_ELIM_THM; IN_IMAGE; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNIONS_IMAGE o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY;
                FORALL_PAIR_THM; PAIR_EQ] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC NSUM_EQ THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[PAIR_EQ]]);;

let EC_CARD_FIBRES = prove
 (`!(f:A ring) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> FINITE(ec_curve(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_curve(f,a1,a2,a3,a4,a6)) =
            nsum (ring_carrier f)
             (\x. CARD
                   {y | y IN ring_carrier f /\
                        ring_add f (ring_pow f y 2)
                          (ring_mul f (ring_add f (ring_mul f a1 x) a3) y) =
                        ring_add f (ring_pow f x 3)
                          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                      (ring_add f (ring_mul f a4 x) a6))}) +
            1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) =
    NONE INSERT IMAGE SOME
     {(x,y) | x IN ring_carrier f /\
              y IN {y | y IN ring_carrier f /\
                        ring_add f (ring_pow f y 2)
                          (ring_mul f (ring_add f (ring_mul f a1 x) a3) y) =
                        ring_add f (ring_pow f x 3)
                          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                      (ring_add f (ring_mul f a4 x) a6))}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
                IN_IMAGE; option_INJ; option_DISTINCT; UNWIND_THM1] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[ISPEC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` IN; ec_curve] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    MATCH_MP_TAC(TAUT
     `(p /\ q ==> (r <=> s)) ==> (p /\ q /\ r <=> p /\ q /\ s)`) THEN
    STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    RING_TAC;
    SIMP_TAC[FINITE_INSERT; FINITE_IMAGE_INJ_EQ; option_INJ]] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_SIMP_TAC[FINITE_RESTRICT];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_IMAGE; CARD_IMAGE_INJ; option_INJ] THEN
  REWRITE_TAC[IN_IMAGE; option_DISTINCT; ADD1] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CARD_PRODUCT_DEPENDENT THEN ASM_SIMP_TAC[FINITE_RESTRICT]);;

let EC_LINEAR_CUBIC_EVAL = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
        ==> poly_eval f (ec_linear(f,a1,a2,a3,a4,a6)) x =
            ring_add f (ring_mul f a1 x) a3 /\
            poly_eval f (ec_cubic(f,a1,a2,a3,a4,a6)) x =
            ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a2 (ring_pow f x 2))
                          (ring_add f (ring_mul f a4 x) a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_linear; ec_cubic] THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_const f (a1:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (a2:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (a3:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (a4:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (a6:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_var (f:A ring) one IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; IN_UNIV]; ALL_TAC] THEN
  CONJ_TAC THEN
  CONV_TAC(LAND_CONV(fun t ->
    SYM(BETA_CONV(mk_comb(`\p:(1->num)->A. poly_eval (f:A ring) p x`,
                          rand(rator t)))))) THEN
  FIRST_ASSUM(fun th ->
    CONV_TAC(LAND_CONV(RING_HOMOMORPHISM_IMAGE_CONV th))) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_VAR]);;

let EC_PSI2_EVAL = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
        ==> ec_psi2(f,a1,a2,a3,a4,a6) (x,ring_1 f) =
            ring_add f (ring_pow f (ring_add f (ring_mul f a1 x) a3) 2)
             (ring_mul f (ring_of_num f 4)
               (ring_add f (ring_pow f x 3)
                 (ring_add f (ring_mul f a2 (ring_pow f x 2))
                             (ring_add f (ring_mul f a4 x) a6))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_psi2; ec_b2; ec_b4; ec_b6] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The curve over L, its generic point xi = (t,s) and the Frobenius map      *)
(* phi(z) = z^q of L. The points m phi(xi) + n xi are odd under sigma, so    *)
(* their x-coordinates are rational, and their heights satisfy the           *)
(* parallelogram law; also d(phi(xi)) = q and d(xi) = 1.                     *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_FFIELD = prove
 (`!(f:A ring) (l:B ring) iota.
        field f /\ FINITE(ring_carrier f) /\ field l /\
        ring_monomorphism(poly_ring f (:1),l) iota
        ==> ring_monomorphism(l,l) (\z. ring_pow l z (CARD(ring_carrier f))) /\
            !c. c IN ring_carrier f
                ==> ring_pow l (iota(poly_const f c)) (CARD(ring_carrier f)) =
                    iota(poly_const f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`;
                 `(iota:((1->num)->A)->B) o poly_const f`; `1`]
    RING_ENDOMORPHISM_POW_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[EXP_1; o_THM; ring_endomorphism] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FIELD_HOMOMORPHISM_IMP_MONOMORPHISM o
    C CONJ (ASSUME `field(l:B ring)`)) THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN
  ASM_SIMP_TAC[RING_1; RING_POW_ONE; FIELD_NONTRIVIAL]);;

let ec_fcurve = define
 `ec_fcurve(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ec_ffield(f,a1,a2,a3,a4,a6),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a2),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a4),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a6)`;;

let ec_generic = define
 `ec_generic(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
             ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`;;

let ec_ffrob = define
 `ec_ffrob(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        \z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z (CARD(ring_carrier f))`;;

let EC_FCURVE_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ~(ec_disc(ec_fcurve(f,a1,a2,a3,a4,a6)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            abelian_group(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) =
            ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) /\
            group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) = NONE /\
            group_inv(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) =
            ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) /\
            group_mul(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) =
            ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fcurve] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `poly_ring (f:A ring) (:1)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `poly_const (f:A ring):A->(1->num)->A`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`]
    RING_MONOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) o poly_const f`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism] o
    check (fun th -> rand(concl th) =
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) o poly_const f`)) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) o poly_const f`;
                   `c:A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  ASM_SIMP_TAC[EC_GROUP]);;

let EC_GENERIC_ODD = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6))
                    (ec_generic(f,a1,a2,a3,a4,a6)) /\
            ec_map (ec_fconj(f,a1,a2,a3,a4,a6))
                   (ec_generic(f,a1,a2,a3,a4,a6)) =
            ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6))
                  (ec_generic(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_fcurve; ec_generic; EC_GENERIC_POINT] THEN
  REWRITE_TAC[ec_map; ec_neg; option_INJ; PAIR_EQ] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[POLY_VAR_UNIV]);;

let EC_FFROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_ffrob(f,a1,a2,a3,a4,a6)) /\
            (!p. p IN ring_carrier(poly_ring f (:1))
                 ==> ec_ffrob(f,a1,a2,a3,a4,a6)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) p) =
                     ec_fpoly(f,a1,a2,a3,a4,a6)
                       (ring_pow (poly_ring f (:1)) p
                                 (CARD(ring_carrier f)))) /\
            (!c. c IN ring_carrier f
                 ==> ec_ffrob(f,a1,a2,a3,a4,a6)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> ec_fconj(f,a1,a2,a3,a4,a6)
                       (ec_ffrob(f,a1,a2,a3,a4,a6) z) =
                     ec_ffrob(f,a1,a2,a3,a4,a6)
                       (ec_fconj(f,a1,a2,a3,a4,a6) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`] FROBENIUS_FFIELD) THEN
  ASM_REWRITE_TAC[ec_ffrob] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
       (ASSUME `ring_monomorphism(poly_ring f (:1),
                                  ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6))`)))];
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
       (ASSUME `ring_monomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                                  ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fconj(f,a1,a2,a3,a4,a6))`))]]);;

let EC_ODD_RATIONAL = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) p /\
        ec_map (ec_fconj(f,a1,a2,a3,a4,a6)) p =
        ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) p
        ==> ec_rational f (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6)) p`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fcurve; ec_rational;
              ec_map; ec_neg; ec_curve; option_INJ; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_FCONJ_FIXED_RATFUN THEN
  ASM_REWRITE_TAC[]);;

let EC_FCURVE_MAPS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map(ec_fconj(f,a1,a2,a3,a4,a6))) /\
            group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map(ec_ffrob(f,a1,a2,a3,a4,a6))) /\
            ec_generic(f,a1,a2,a3,a4,a6) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_map(ec_fconj(f,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6)) =
            group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                      (ec_generic(f,a1,a2,a3,a4,a6)) /\
            ec_map(ec_fconj(f,a1,a2,a3,a4,a6))
              (ec_map(ec_ffrob(f,a1,a2,a3,a4,a6))
                (ec_generic(f,a1,a2,a3,a4,a6))) =
            group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_map(ec_ffrob(f,a1,a2,a3,a4,a6))
                (ec_generic(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFROB) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_generic] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `iota = ec_fpoly(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `sg = ec_fconj(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `ph = ec_ffrob(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `x = ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)` THEN
  ABBREV_TAC `y = ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x:ecL) IN ring_carrier L /\ (y:ecL) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      fst(strip_comb(concl th)) =
      `ec_curve:(ecL ring#ecL#ecL#ecL#ecL#ecL)->(ecL#ecL)option->bool`)) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> (iota:((1->num)->A)->ecL) (poly_const f c) IN ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> (sg:ecL->ecL) ((iota:((1->num)->A)->ecL) (poly_const f c)) =
            iota (poly_const f c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:ecL ring`; `L:ecL ring`; `sg:ecL->ecL`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a1)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a2)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a3)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a4)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a6)`]
    EC_MAP_GROUP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`L:ecL ring`; `L:ecL ring`; `ph:ecL->ecL`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a1)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a2)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a3)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a4)`;
                 `(iota:((1->num)->A)->ecL) (poly_const f a6)`]
    EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[IN] THEN
  TRANS_TAC EQ_TRANS
   `ec_map (ph:ecL->ecL) (ec_map (sg:ecL->ecL) (SOME(x:ecL,y)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:ecL ring`; `L:ecL ring`; `ph:ecL->ecL`;
                   `(iota:((1->num)->A)->ecL) (poly_const f a1)`;
                   `(iota:((1->num)->A)->ecL) (poly_const f a2)`;
                   `(iota:((1->num)->A)->ecL) (poly_const f a3)`;
                   `(iota:((1->num)->A)->ecL) (poly_const f a4)`;
                   `(iota:((1->num)->A)->ecL) (poly_const f a6)`;
                   `SOME(x:ecL,y:ecL)`] EC_NEG_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let ABELIAN_GROUP_ZPOW2_ADD_SUB = prove
 (`!G (x:A) y m1 n1 m2 n2.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_zpow G x (m1 + m2)) (group_zpow G y (n1 + n2)) =
            group_mul G
              (group_mul G (group_zpow G x m1) (group_zpow G y n1))
              (group_mul G (group_zpow G x m2) (group_zpow G y n2)) /\
            group_mul G (group_zpow G x (m1 - m2)) (group_zpow G y (n1 - n2)) =
            group_mul G
              (group_mul G (group_zpow G x m1) (group_zpow G y n1))
              (group_inv G
                (group_mul G (group_zpow G x m2) (group_zpow G y n2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_SUB; group_div] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier G /\ b IN group_carrier G
          ==> group_inv G (group_mul G a b) =
              group_mul G (group_inv G a) (group_inv G (b:A))`
  (fun th -> ASM_SIMP_TAC[th; GROUP_ZPOW]) THENL
   [MP_TAC(ISPECL [`G:A group`; `G:A group`; `group_inv(G:A group)`]
      GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_MUL_SWAP; GROUP_ZPOW; GROUP_INV]);;

let ec_frob_comb = define
 `ec_frob_comb(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) m n =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
           (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                   (ec_generic(f,a1,a2,a3,a4,a6))) m)
         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
           (ec_generic(f,a1,a2,a3,a4,a6)) n)`;;

let EC_FROB_COMB_ODD = prove
 (`!f a1 a2 a3 a4 a6:A m n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_map (ec_fconj(f,a1,a2,a3,a4,a6))
                   (ec_frob_comb(f,a1,a2,a3,a4,a6) m n) =
            group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                      (ec_frob_comb(f,a1,a2,a3,a4,a6) m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_MAPS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[ec_frob_comb] THEN
  ABBREV_TAC `G = ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))` THEN
  ABBREV_TAC `xi = ec_generic(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `ph = ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6))` THEN
  ABBREV_TAC `sg = ec_map(ec_fconj(f:A ring,a1,a2,a3,a4,a6))` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(ph:(ecL#ecL)option->(ecL#ecL)option) xi IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th ->
        rand(concl th) = `ph:(ecL#ecL)option->(ecL#ecL)option`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW; MATCH_MP GROUP_HOMOMORPHISM_MUL
    (ASSUME `group_homomorphism(G,G) (sg:(ecL#ecL)option->(ecL#ecL)option)`);
    MATCH_MP GROUP_HOMOMORPHISM_ZPOW
    (ASSUME
      `group_homomorphism(G,G) (sg:(ecL#ecL)option->(ecL#ecL)option)`)] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_INV; GROUP_ZPOW_NEG] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`G:((ecL#ecL)option)group`; `G:((ecL#ecL)option)group`;
                 `group_inv(G:((ecL#ecL)option)group)`]
    GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW]);;

let EC_FROB_COMB = prove
 (`!f a1 a2 a3 a4 a6:A m n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_frob_comb(f,a1,a2,a3,a4,a6) m n IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_rational f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
                        (ec_frob_comb(f,a1,a2,a3,a4,a6) m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_MAPS) THEN
    ASM_REWRITE_TAC[ec_frob_comb] THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> rand(concl th) =
        `ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6))`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC EC_ODD_RATIONAL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ec_frob_comb(f:A ring,a1,a2,a3,a4,a6) m n IN
                 group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
    lhs(concl th) =
    `group_inv(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))`)) THEN
  MATCH_MP_TAC EC_FROB_COMB_ODD THEN ASM_REWRITE_TAC[]);;

let EC_FROB_COMB_ADD_SUB = prove
 (`!f a1 a2 a3 a4 a6:A m1 n1 m2 n2.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_frob_comb(f,a1,a2,a3,a4,a6) (m1 + m2) (n1 + n2) =
            ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
              (ec_frob_comb(f,a1,a2,a3,a4,a6) m1 n1)
              (ec_frob_comb(f,a1,a2,a3,a4,a6) m2 n2) /\
            ec_frob_comb(f,a1,a2,a3,a4,a6) (m1 - m2) (n1 - n2) =
            ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
              (ec_frob_comb(f,a1,a2,a3,a4,a6) m1 n1)
              (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6))
                 (ec_frob_comb(f,a1,a2,a3,a4,a6) m2 n2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_MAPS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6)) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> rand(concl th) =
        `ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6))`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (rhs(concl th) = `ec_add(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))` ||
     rhs(concl th) = `ec_neg(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`)))) THEN
  REWRITE_TAC[ec_frob_comb] THEN
  MATCH_MP_TAC ABELIAN_GROUP_ZPOW2_ADD_SUB THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let EC_FROB_COMB_PARALLELOGRAM = prove
 (`!f a1 a2 a3 a4 a6:A m1 n1 m2 n2.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
                        (ec_frob_comb(f,a1,a2,a3,a4,a6) (m1 + m2) (n1 + n2)) +
            ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
                        (ec_frob_comb(f,a1,a2,a3,a4,a6) (m1 - m2) (n1 - n2)) =
            2 * ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6))
                            (ec_frob_comb(f,a1,a2,a3,a4,a6) m1 n1) +
            2 * ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6))
                            (ec_frob_comb(f,a1,a2,a3,a4,a6) m2 n2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (m,n) ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; m; n]
      EC_FROB_COMB))
   [`m1 + m2:int`,`n1 + n2:int`; `m1 - m2:int`,`n1 - n2:int`;
    `m1:int`,`n1:int`; `m2:int`,`n2:int`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m1:int`; `n1:int`; `m2:int`; `n2:int`]
    EC_FROB_COMB_ADD_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[IN; ec_fcurve] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EC_PARALLELOGRAM THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_REWRITE_TAC[]);;

let EC_FROB_COMB_BASIS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
                        (ec_frob_comb(f,a1,a2,a3,a4,a6) (&1) (&0)) =
            CARD(ring_carrier f) /\
            ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
                        (ec_frob_comb(f,a1,a2,a3,a4,a6) (&0) (&1)) = 1 /\
            ec_frob_comb(f,a1,a2,a3,a4,a6) (&1) (-- &1) =
            ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
              (ec_map(ec_ffrob(f,a1,a2,a3,a4,a6))
                (ec_generic(f,a1,a2,a3,a4,a6)))
              (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6))
                (ec_generic(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6)) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> rand(concl th) =
        `ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6))`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_frob_comb] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_ZPOW_NEG;
               GROUP_MUL_LID; GROUP_MUL_RID] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFROB) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ec_generic; ec_map; ec_height] THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_VAR_UNIV] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`] RATFUN_HEIGHT_POLY) THEN
  ASM_SIMP_TAC[POLY_VAR_UNIV; RING_POW] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[POLY_DEG_VAR; POLY_DEG_VAR_RING_POW; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The local count d(phi(xi) - xi) = #E(F). Write x(phi(xi) + xi) = a1/b1    *)
(* and x(phi(xi) - xi) = a2/b2 in lowest terms. W0 x(phi(xi) + xi) is an     *)
(* explicit element of R; reducing it at t = g for each g in F shows that    *)
(* (t - g)^m divides b2 and (t - g)^(2-m) divides b1, where m is the number  *)
(* of points of E(F) with x = g. As b1 b2 is (t^q - t)^2 up to a constant,   *)
(* deg b2 = #E(F) - 1, and deg a2 = deg b2 + 1 by comparing degrees.         *)
(* ------------------------------------------------------------------------- *)

let ec_frob_num = define
 `ec_frob_num(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        let R = ec_coordinate_ring(f,a1,a2,a3,a4,a6)
        and q = CARD(ring_carrier f) in
        let dx = ring_sub R (ring_pow R (ec_X f) q) (ec_X f)
        and dy = ring_sub R (ring_pow R (ec_Y f) q) (ec_Y f) in
        ring_sub R (ring_add R (ring_pow R dy 2)
                               (ring_mul R (ec_const f a1) (ring_mul R dy dx)))
                   (ring_mul R (ring_add R (ec_const f a2)
                                 (ring_add R (ring_pow R (ec_X f) q) (ec_X f)))
                               (ring_pow R dx 2))`;;

let EC_FROB_NUM_EVAL = prove
 (`!f a1 a2 a3 a4 a6 (g:A).
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ g IN ring_carrier f
        ==> (\(x,y). poly_eval f x g,poly_eval f y g)
              (ec_frob_num(f,a1,a2,a3,a4,a6)) =
            let Q = quadratic_ring f
                      (poly_eval f (ec_linear(f,a1,a2,a3,a4,a6)) g,
                       poly_eval f (ec_cubic(f,a1,a2,a3,a4,a6)) g) in
            ring_pow Q (ring_sub Q (ring_pow Q (ring_0 f,ring_1 f)
                                              (CARD(ring_carrier f)))
                                   (ring_0 f,ring_1 f)) 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_frob_num] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `f:A ring`;
                 `\p. poly_eval (f:A ring) p g`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
    QUADRATIC_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL; GSYM ec_coordinate_ring] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_const f (a1:A) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f (a2:A) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    CONV_TAC(LAND_CONV(RING_HOMOMORPHISM_IMAGE_CONV th))) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[ec_X; ec_Y; ec_const; POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POLY_EVAL_VAR; POLY_EVAL_CONST; POLY_EVAL_0; POLY_EVAL_1] THEN
  ABBREV_TAC `Q = quadratic_ring (f:A ring)
                   (poly_eval f (ec_linear(f,a1,a2,a3,a4,a6)) g,
                    poly_eval f (ec_cubic(f,a1,a2,a3,a4,a6)) g)` THEN
  SUBGOAL_THEN
   `ring_pow Q (g,ring_0 f) (CARD(ring_carrier f)) = (g:A,ring_0 (f:A ring))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`;
                   `poly_eval f (ec_linear(f:A ring,a1,a2,a3,a4,a6)) g`;
                   `poly_eval f (ec_cubic(f:A ring,a1,a2,a3,a4,a6)) g`]
      RING_MONOMORPHISM_QUADRATIC_RING) THEN
    ASM_REWRITE_TAC[POLY_EVAL] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:A`; `CARD(ring_carrier(f:A ring))`] o
      MATCH_MP RING_HOMOMORPHISM_POW o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FINITE_FIELD_POW_CARD] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A,ring_0 (f:A ring)) IN ring_carrier Q /\
    (ring_0 f,ring_1 f) IN ring_carrier Q /\
    (a1,ring_0 f) IN ring_carrier Q /\ (a2,ring_0 f) IN ring_carrier Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_EVAL; RING_0; RING_1];
    ALL_TAC] THEN
  PURE_GEN_RING_TAC);;

let EC_FROB_SUM_NUM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ?z1 w1 z2 w2.
              ec_frob_comb(f,a1,a2,a3,a4,a6) (&1) (&1) = SOME(z1,w1) /\
              ec_frob_comb(f,a1,a2,a3,a4,a6) (&1) (-- &1) = SOME(z2,w2) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                  (ec_kummer0 (poly_ring f (:1))
                    (ring_pow (poly_ring f (:1)) (poly_var f one)
                              (CARD(ring_carrier f)),
                     ring_1(poly_ring f (:1)),poly_var f one,
                     ring_1(poly_ring f (:1)))))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z1 z2) =
              ec_fpoly(f,a1,a2,a3,a4,a6)
                (ec_kummer2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                             poly_const f a3,poly_const f a4,poly_const f a6)
                  (ring_pow (poly_ring f (:1)) (poly_var f one)
                            (CARD(ring_carrier f)),
                   ring_1(poly_ring f (:1)),poly_var f one,
                   ring_1(poly_ring f (:1)))) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                  (ec_kummer0 (poly_ring f (:1))
                    (ring_pow (poly_ring f (:1)) (poly_var f one)
                              (CARD(ring_carrier f)),
                     ring_1(poly_ring f (:1)),poly_var f one,
                     ring_1(poly_ring f (:1)))))
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z1 z2) =
              ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6)
                (ec_kummer1 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                             poly_const f a3,poly_const f a4,poly_const f a6)
                  (ring_pow (poly_ring f (:1)) (poly_var f one)
                            (CARD(ring_carrier f)),
                   ring_1(poly_ring f (:1)),poly_var f one,
                   ring_1(poly_ring f (:1))))) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                  (ec_kummer0 (poly_ring f (:1))
                    (ring_pow (poly_ring f (:1)) (poly_var f one)
                              (CARD(ring_carrier f)),
                     ring_1(poly_ring f (:1)),poly_var f one,
                     ring_1(poly_ring f (:1)))))
                z1 =
              ec_fembed(f,a1,a2,a3,a4,a6) (ec_frob_num(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_COMB_BASIS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_MAPS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6)) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> rand(concl th) =
        `ec_map(ec_ffrob(f:A ring,a1,a2,a3,a4,a6))`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_frob_comb(f:A ring,a1,a2,a3,a4,a6) (&1) (&1) =
    ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
      (ec_map(ec_ffrob(f,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6)))
      (ec_generic(f,a1,a2,a3,a4,a6))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_frob_comb] THEN ASM_SIMP_TAC[GROUP_ZPOW_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_generic; ec_map; ec_ffrob; ec_fcurve; ec_neg] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `iota = ec_fpoly(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `h = ec_fembed(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `q = CARD(ring_carrier(f:A ring))` THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[FINITE_FIELD_CARD_GE_2]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `iota:((1->num)->A)->ecL`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `h:ecR->ecL`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x2 = (iota:((1->num)->A)->ecL) (poly_var f one)` THEN
  ABBREV_TAC `y2 = (h:ecR->ecL) (ec_Y f)` THEN
  ABBREV_TAC `x1 = ring_pow L (x2:ecL) q` THEN
  ABBREV_TAC `y1 = ring_pow L (y2:ecL) q` THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> (iota:((1->num)->A)->ecL) p IN ring_carrier L`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> (h:ecR->ecL) x IN ring_carrier L`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x1 = (iota:((1->num)->A)->ecL)
          (ring_pow (poly_ring f (:1)) (poly_var f one) q)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "x2"] THEN
    ASM_SIMP_TAC[POLY_VAR_UNIV; MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism(poly_ring f (:1),L)
                (iota:((1->num)->A)->ecL)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x2:ecL) IN ring_carrier L /\ (y2:ecL) IN ring_carrier L /\
    (x1:ecL) IN ring_carrier L /\ (y1:ecL) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "y1"; "x2"; "y2"] THEN
    ASM_SIMP_TAC[RING_POW; POLY_VAR_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((x1:ecL) = x2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "x2" THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow (poly_ring f (:1)) (poly_var f one) q = poly_var (f:A ring) one`
    MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism] o
        check (fun th -> rand(concl th) = `iota:((1->num)->A)->ecL`)) THEN
      ASM_SIMP_TAC[RING_POW; POLY_VAR_UNIV];
      DISCH_THEN(MP_TAC o
        AP_TERM `poly_deg (f:A ring):((1->num)->A)->num`) THEN
      ASM_SIMP_TAC[POLY_DEG_VAR; POLY_DEG_VAR_RING_POW; FIELD_NONTRIVIAL] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> (iota:((1->num)->A)->ecL) (poly_const f c) IN ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!p. p IN ring_carrier(poly_ring f (:1))
          ==> (iota:((1->num)->A)->ecL) p IN ring_carrier L`) (concl th))) THEN
    ASM_SIMP_TAC[POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC `e1 = (iota:((1->num)->A)->ecL) (poly_const f a1)` THEN
  ABBREV_TAC `e2 = (iota:((1->num)->A)->ecL) (poly_const f a2)` THEN
  ABBREV_TAC `e3 = (iota:((1->num)->A)->ecL) (poly_const f a3)` THEN
  ABBREV_TAC `e4 = (iota:((1->num)->A)->ecL) (poly_const f a4)` THEN
  ABBREV_TAC `e6 = (iota:((1->num)->A)->ecL) (poly_const f a6)` THEN
  SUBGOAL_THEN
   `(e1:ecL) IN ring_carrier L /\ (e2:ecL) IN ring_carrier L /\
    (e3:ecL) IN ring_carrier L /\ (e4:ecL) IN ring_carrier L /\
    (e6:ecL) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1"; "e2"; "e3"; "e4"; "e6"] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3:ecL. ec_add(L,e1,e2,e3,e4,e6) (SOME(x1,y1)) (SOME(x2,y2)) =
                SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x4 y4:ecL. ec_add(L,e1,e2,e3,e4,e6) (SOME(x1,y1))
                  (SOME(x2,ring_neg L (ring_add L y2
                     (ring_add L (ring_mul L e1 x2) e3)))) =
                SOME(x4,y4)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x3:ecL`; `y3:ecL`; `x4:ecL`; `y4:ecL`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x1:ecL`)) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `L:ecL ring`;
                 `iota:((1->num)->A)->ecL`;
                 `poly_const (f:A ring) a1:(1->num)->A`;
                 `poly_const (f:A ring) a2:(1->num)->A`;
                 `poly_const (f:A ring) a3:(1->num)->A`;
                 `poly_const (f:A ring) a4:(1->num)->A`;
                 `poly_const (f:A ring) a6:(1->num)->A`;
                 `ring_pow (poly_ring f (:1)) (poly_var (f:A ring) one) q`;
                 `ring_1(poly_ring (f:A ring) (:1))`;
                 `poly_var (f:A ring) one`;
                 `ring_1(poly_ring (f:A ring) (:1))`]
    EC_KUMMER_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[POLY_CONST; IN_UNIV; RING_POW; POLY_VAR_UNIV; RING_1;
               MATCH_MP RING_HOMOMORPHISM_1
                (ASSUME `ring_homomorphism(poly_ring f (:1),L)
                           (iota:((1->num)->A)->ecL)`)] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:ecR->ecL) (ec_X f) = x2` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "x2"; "iota"] THEN REWRITE_TAC[ec_fpoly; ec_X];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(L,e1,e2,e3,e4,e6) (SOME(x2:ecL,y2))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GENERIC_ODD) THEN
    ASM_REWRITE_TAC[ec_fcurve; ec_generic] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFROB) THEN
  ASM_REWRITE_TAC[ec_ffrob] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(L,e1,e2,e3,e4,e6) (SOME(x1:ecL,y1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:ecL ring`; `L:ecL ring`; `\z:ecL. ring_pow L z q`;
                   `e1:ecL`; `e2:ecL`; `e3:ecL`; `e4:ecL`; `e6:ecL`;
                   `SOME(x2:ecL,y2:ecL)`] EC_CURVE_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ec_map] THEN
    MAP_EVERY EXPAND_TAC ["e1"; "e2"; "e3"; "e4"; "e6"] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:ecL ring`; `e1:ecL`; `e2:ecL`; `e3:ecL`; `e4:ecL`;
                 `e6:ecL`; `x1:ecL`; `y1:ecL`; `x2:ecL`; `y2:ecL`;
                 `x3:ecL`; `y3:ecL`; `x4:ecL`; `y4:ecL`]
    EC_KUMMER_IDENTITY) THEN
  ASM_REWRITE_TAC[ec_neg] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `ec_add(L,e1,e2,e3,e4,e6) (SOME(x1:ecL,y1)) (SOME(x2,y2)) =
                SOME(x3,y3)` THEN
  ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  REWRITE_TAC[ec_frob_num] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ec_const f (a1:A) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f (a2:A) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
      CONV_TAC(RAND_CONV(RING_HOMOMORPHISM_IMAGE_CONV th))) o
    check (fun th -> concl th =
     `ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),L)
                       (h:ecR->ecL)`)) THEN
  SUBGOAL_THEN
   `(h:ecR->ecL) (ec_const f a1) = e1 /\ (h:ecR->ecL) (ec_const f a2) = e2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1"; "e2"; "iota"; "h"] THEN
    REWRITE_TAC[EC_FPOLY_CONST];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_kummer0] THEN
  SUBGOAL_THEN
   `ring_pow L (ring_sub L (ring_mul L x1 (ring_1 L))
                           (ring_mul L (ring_1 L) x2)) 2 =
    ring_pow L (ring_sub L x2 x1) 2:ecL`
  SUBST1_TAC THENL [PURE_GEN_RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:ecL ring`; `ring_sub L x2 (x1:ecL)`;
                 `ring_sub L y2 (y1:ecL)`; `e1:ecL`;
                 `ring_add L e2 (ring_add L x1 (x2:ecL))`]
    FIELD_SQUARE_DIV_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  PURE_GEN_RING_TAC);;

let POLY_EVAL_EC_KUMMER_FROBENIUS = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
        ==> poly_eval f
             (ec_kummer0 (poly_ring f (:1))
               (ring_pow (poly_ring f (:1)) (poly_var f one)
                         (CARD(ring_carrier f)),
                ring_1(poly_ring f (:1)),poly_var f one,
                ring_1(poly_ring f (:1)))) x = ring_0 f /\
            poly_eval f
             (ec_kummer1 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                          poly_const f a3,poly_const f a4,poly_const f a6)
               (ring_pow (poly_ring f (:1)) (poly_var f one)
                         (CARD(ring_carrier f)),
                ring_1(poly_ring f (:1)),poly_var f one,
                ring_1(poly_ring f (:1)))) x =
            ring_neg f (ec_psi2(f,a1,a2,a3,a4,a6) (x,ring_1 f)) /\
            poly_eval f
             (ec_kummer2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                          poly_const f a3,poly_const f a4,poly_const f a6)
               (ring_pow (poly_ring f (:1)) (poly_var f one)
                         (CARD(ring_carrier f)),
                ring_1(poly_ring f (:1)),poly_var f one,
                ring_1(poly_ring f (:1)))) x =
            ec_phi2(f,a1,a2,a3,a4,a6) (x,ring_1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`; `f:A ring`; `\p. poly_eval (f:A ring) p x`;
    `poly_const (f:A ring) a1:(1->num)->A`;
    `poly_const (f:A ring) a2:(1->num)->A`;
    `poly_const (f:A ring) a3:(1->num)->A`;
    `poly_const (f:A ring) a4:(1->num)->A`;
    `poly_const (f:A ring) a6:(1->num)->A`;
    `ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)):
     (1->num)->A`;
    `ring_1(poly_ring (f:A ring) (:1))`; `poly_var (f:A ring) one`;
    `ring_1(poly_ring (f:A ring) (:1))`] EC_KUMMER_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV; RING_1; RING_POW] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th);
                 POLY_VAR; IN_UNIV]) THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_VAR; FINITE_FIELD_POW_CARD] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `ring_1 f:A`; `x:A`; `ring_1 f:A`; `x:A`; `ring_1 f:A`;
                 `ring_1 f:A`; `ring_1 f:A`] EC_FORMS_HOMOGENEOUS) THEN
  ASM_SIMP_TAC[RING_1] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ec_kummer0] THEN RING_TAC);;

let EC_HASSE_LOCAL_ROOTS = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 u1 v1 u2 v2 c g m.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        u1 IN ring_carrier(poly_ring f (:1)) /\
        v1 IN ring_carrier(poly_ring f (:1)) /\
        u2 IN ring_carrier(poly_ring f (:1)) /\
        v2 IN ring_carrier(poly_ring f (:1)) /\
        c IN ring_carrier f /\ ~(c = ring_0 f) /\ g IN ring_carrier f /\
        ec_kummer0 (poly_ring f (:1))
          (ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)),
           ring_1(poly_ring f (:1)),poly_var f one,ring_1(poly_ring f (:1))) =
        ring_mul (poly_ring f (:1)) (poly_const f c)
                 (ring_mul (poly_ring f (:1)) v1 v2) /\
        ec_kummer1 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                    poly_const f a3,poly_const f a4,poly_const f a6)
          (ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)),
           ring_1(poly_ring f (:1)),poly_var f one,ring_1(poly_ring f (:1))) =
        ring_neg (poly_ring f (:1))
         (ring_mul (poly_ring f (:1)) (poly_const f c)
           (ring_add (poly_ring f (:1))
             (ring_mul (poly_ring f (:1)) u1 v2)
             (ring_mul (poly_ring f (:1)) u2 v1))) /\
        ec_kummer2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                    poly_const f a3,poly_const f a4,poly_const f a6)
          (ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)),
           ring_1(poly_ring f (:1)),poly_var f one,ring_1(poly_ring f (:1))) =
        ring_mul (poly_ring f (:1)) (poly_const f c)
                 (ring_mul (poly_ring f (:1)) u1 u2) /\
        m <= 2 /\
        (m = 0
         ==> ~(poly_eval f (ring_mul (poly_ring f (:1)) u1 v2) g =
               ring_0 f)) /\
        (m = 1 ==> ec_psi2(f,a1,a2,a3,a4,a6) (g,ring_1 f) = ring_0 f) /\
        (m = 2
         ==> poly_eval f (ring_mul (poly_ring f (:1)) u1 v2) g = ring_0 f /\
             ~(ec_psi2(f,a1,a2,a3,a4,a6) (g,ring_1 f) = ring_0 f))
        ==> (m = 0 ==> ~(poly_eval f v2 g = ring_0 f)) /\
            (m = 1 ==> poly_eval f v1 g = ring_0 f /\
                       poly_eval f v2 g = ring_0 f) /\
            (m = 2 ==> ~(poly_eval f v1 g = ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(f:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(ISPECL [`f:A ring`; t; `g:A`] POLY_EVAL))
   [`u1:(1->num)->A`; `v1:(1->num)->A`;
    `u2:(1->num)->A`; `v2:(1->num)->A`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:A`; `ring_1 f:A`; `g:A`; `ring_1 f:A`]
    EC_FORMS_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `g:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_eval f (ring_mul (poly_ring f (:1)) u1 v2) g =
    ring_mul f (poly_eval f u1 g) (poly_eval (f:A ring) v2 g)`
  SUBST_ALL_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f c (ring_mul f (poly_eval f v1 g) (poly_eval f v2 g)) =
    ring_0 f /\
    ring_mul f c
     (ring_add f (ring_mul f (poly_eval f u1 g) (poly_eval f v2 g))
                 (ring_mul f (poly_eval f u2 g) (poly_eval f v1 g))) =
    ec_psi2(f,a1,a2,a3,a4,a6) (g,ring_1 f) /\
    ring_mul f c (ring_mul f (poly_eval f u1 g) (poly_eval f u2 g)) =
    ec_phi2(f:A ring,a1,a2,a3,a4,a6) (g,ring_1 f)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `g:A`]
      POLY_EVAL_EC_KUMMER_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `poly_const f c IN ring_carrier(poly_ring (f:A ring) (:1))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    RING_SUBTERMS_CARRIER_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
                   BETA_RULE(MATCH_MP RING_HOMOMORPHISM_NEG th)]) THEN
    ASM_SIMP_TAC[POLY_EVAL_CONST] THEN
    RING_SUBTERMS_CARRIER_TAC THEN ASM_SIMP_TAC[RING_NEG_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP
   (ARITH_RULE `(m:num) <= 2 ==> m = 0 \/ m = 1 \/ m = 2`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ]) THEN REWRITE_TAC[ARITH_EQ] THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_mul f (poly_eval f u1 g) (poly_eval f v2 g) =
        ring_0 (f:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    SUBGOAL_THEN
     `~(ec_phi2(f,a1,a2,a3,a4,a6) (g,ring_1 f) = ring_0 (f:A ring))`
    MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:A`; `ring_1 f:A`] EC_DUPLICATION_NONDEGENERATE) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `ec_phi2(f,a1,a2,a3,a4,a6) (g,ring_1 f):A`)) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      rand(concl th) = `ec_psi2(f,a1,a2,a3,a4,a6) (g,ring_1 f):A`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
     `ring_mul f c (ring_mul f (poly_eval f v1 g) (poly_eval f v2 g)) =
      ring_0 (f:A ring)`)) THEN
    RING_SUBTERMS_CARRIER_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL;
                 INTEGRAL_DOMAIN_MUL_EQ_0];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      rand(concl th) = `ec_psi2(f,a1,a2,a3,a4,a6) (g,ring_1 f):A`)) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0]]);;

let EC_HASSE_FIBRE_COND = prove
 (`!f a1 a2 a3 a4 a6 u1 v2 c (g:A) m.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u1 IN ring_carrier(poly_ring f (:1)) /\
        v2 IN ring_carrier(poly_ring f (:1)) /\
        c IN ring_carrier f /\ ~(c = ring_0 f) /\ g IN ring_carrier f /\
        ec_frob_num(f,a1,a2,a3,a4,a6) =
        (ring_mul (poly_ring f (:1)) (poly_const f c)
                  (ring_mul (poly_ring f (:1)) u1 v2),poly_0 f) /\
        CARD {y | y IN ring_carrier f /\
                  ring_add f (ring_pow f y 2)
                    (ring_mul f (ring_add f (ring_mul f a1 g) a3) y) =
                  ring_add f (ring_pow f g 3)
                    (ring_add f (ring_mul f a2 (ring_pow f g 2))
                                (ring_add f (ring_mul f a4 g) a6))} = m
        ==> m <= 2 /\
            (m = 0
             ==> ~(poly_eval f (ring_mul (poly_ring f (:1)) u1 v2) g =
                   ring_0 f)) /\
            (m = 1 ==> ec_psi2(f,a1,a2,a3,a4,a6) (g,ring_1 f) = ring_0 f) /\
            (m = 2
             ==> poly_eval f (ring_mul (poly_ring f (:1)) u1 v2) g =
                 ring_0 f /\
                 ~(ec_psi2(f,a1,a2,a3,a4,a6) (g,ring_1 f) = ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `g:A`]
    EC_FROB_NUM_EVAL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[EC_LINEAR_CUBIC_EVAL] THEN
  ABBREV_TAC `w = ring_mul (poly_ring f (:1)) u1 (v2:(1->num)->A)` THEN
  SUBGOAL_THEN `(w:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval f (ring_mul (poly_ring f (:1)) (poly_const f c) w) g =
    ring_mul f c (poly_eval f w (g:A))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(w:(1->num)->A) IN ring_carrier(poly_ring f (:1))` THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_POLY_RING_UNIV] THEN
    ASM_SIMP_TAC[POLY_EVAL_MUL; RING_POLYNOMIAL_CONST; POLY_EVAL_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_EVAL_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f a1 g) (a3:A)`;
                 `ring_add f (ring_pow f g 3)
                    (ring_add f (ring_mul f a2 (ring_pow f g 2))
                                (ring_add f (ring_mul f a4 g) (a6:A)))`]
    QUADRATIC_FROBENIUS_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_pair(lhs(concl th)))) THEN
  ASM_SIMP_TAC[EC_PSI2_EVAL] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f a1 g) (a3:A)`;
                 `ring_add f (ring_pow f g 3)
                    (ring_add f (ring_mul f a2 (ring_pow f g 2))
                                (ring_add f (ring_mul f a4 g) (a6:A)))`]
    QUADRATIC_RING_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; PAIR_EQ]) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
               POLY_EVAL]);;

let EC_HASSE_LOCAL_COUNT = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
                        (ec_frob_comb(f,a1,a2,a3,a4,a6) (&1) (-- &1)) =
            CARD(ec_curve(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `&1:int`; `&1:int`] EC_FROB_COMB) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `&1:int`; `-- &1:int`] EC_FROB_COMB) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_SUM_NUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:ecL` (X_CHOOSE_THEN `w1:ecL`
   (X_CHOOSE_THEN `z2:ecL` (X_CHOOSE_THEN `w2:ecL` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[ec_rational; ec_height] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `W0 = ec_kummer0 (poly_ring (f:A ring) (:1))
          (ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)),
           ring_1(poly_ring f (:1)),poly_var f one,
           ring_1(poly_ring f (:1)))` THEN
  ABBREV_TAC `W1 = ec_kummer1 (poly_ring (f:A ring) (:1),poly_const f a1,
                    poly_const f a2,
                    poly_const f a3,poly_const f a4,poly_const f a6)
          (ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)),
           ring_1(poly_ring f (:1)),poly_var f one,
           ring_1(poly_ring f (:1)))` THEN
  ABBREV_TAC `W2 = ec_kummer2 (poly_ring (f:A ring) (:1),poly_const f a1,
                    poly_const f a2,
                    poly_const f a3,poly_const f a4,poly_const f a6)
          (ring_pow (poly_ring f (:1)) (poly_var f one) (CARD(ring_carrier f)),
           ring_1(poly_ring f (:1)),poly_var f one,
           ring_1(poly_ring f (:1)))` THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `iota = ec_fpoly(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `q = CARD(ring_carrier(f:A ring))` THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[FINITE_FIELD_CARD_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_lead f (2 * q) (W0:(1->num)->A) (ring_1 f) /\
    poly_lead f (2 * q + 1) (W1:(1->num)->A) (ring_neg f (ring_of_num f 2)) /\
    poly_lead f (2 * q + 2) (W2:(1->num)->A) (ring_1 f)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "W0"; EXPAND_TAC "W1"; EXPAND_TAC "W2"] THEN
    REWRITE_TAC[ec_kummer0; ec_kummer1; ec_kummer2;
                ec_b2; ec_b4; ec_b6; ec_b8] THEN
    POLY_LEAD_LIFT_TAC `2 <= q`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (W0:(1->num)->A) = 2 * q /\
    poly_deg f (W1:(1->num)->A) <= 2 * q + 1 /\
    poly_deg f (W2:(1->num)->A) = 2 * q + 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC POLY_LEAD_DEG THEN EXISTS_TAC `ring_1(f:A ring)` THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ASM_SMT_TAC[poly_lead];
      MATCH_MP_TAC POLY_LEAD_DEG THEN EXISTS_TAC `ring_1(f:A ring)` THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(W0:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (W1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (W2:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[poly_lead]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_pow (poly_ring f (:1)) (poly_var (f:A ring) one) q`;
                 `ring_1(poly_ring (f:A ring) (:1))`;
                 `poly_var (f:A ring) one`;
                 `ring_1(poly_ring (f:A ring) (:1))`] EC_KUMMER_COPRIME) THEN
  ASM_SIMP_TAC[RING_COPRIME_UNIT; RING_UNIT_1; RING_POW; POLY_VAR_UNIV] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `L:ecL ring`; `iota:((1->num)->A)->ecL`;
                 `z1:ecL`; `z2:ecL`; `W0:(1->num)->A`; `W1:(1->num)->A`;
                 `W2:(1->num)->A`] RATFUN_GAUSS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(1->num)->A` (X_CHOOSE_THEN `v1:(1->num)->A`
   (X_CHOOSE_THEN `u2:(1->num)->A` (X_CHOOSE_THEN `v2:(1->num)->A`
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `(u1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (v1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (u2:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (v2:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (z1:ecL) IN ring_carrier L /\ (z2:ecL) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_COPRIME_IN_CARRIER; ratfun]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `L:ecL ring`; `iota:((1->num)->A)->ecL`;
                 `z2:ecL`; `u2:(1->num)->A`; `v2:(1->num)->A`]
    RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `poly_const f (c:A) IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring (f:A ring) (:1)) v1 v2 IN
    ring_carrier(poly_ring f (:1)) /\
    ring_mul (poly_ring f (:1)) u1 u2 IN ring_carrier(poly_ring f (:1)) /\
    ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) u1 v2)
      (ring_mul (poly_ring f (:1)) u2 v1) IN ring_carrier(poly_ring f (:1)) /\
    ring_mul (poly_ring f (:1)) (poly_const f c)
     (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) u1 v2)
      (ring_mul (poly_ring f (:1)) u2 v1)) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (ring_mul (poly_ring f (:1)) v1 v2) = 2 * q /\
    poly_deg f (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) u1 v2)
                  (ring_mul (poly_ring f (:1)) u2 v1)) <= 2 * q + 1 /\
    poly_deg f (ring_mul (poly_ring (f:A ring) (:1)) u1 u2) = 2 * q + 2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `poly_deg f (W0:(1->num)->A) = 2 * q` THEN
    UNDISCH_TAC `poly_deg f (W1:(1->num)->A) <= 2 * q + 1` THEN
    UNDISCH_TAC `poly_deg f (W2:(1->num)->A) = 2 * q + 2` THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      mem (fst(dest_var(lhs(concl th)))) ["W0"; "W1"; "W2"]))) THEN
    ASM_SIMP_TAC[POLY_DEG_RING_NEG; POLY_DEG_CONST_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u1:(1->num)->A`; `v1:(1->num)->A`;
                 `u2:(1->num)->A`; `v2:(1->num)->A`; `q:num`]
    POLY_DEG_GAUSS_NUMERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ec_frob_num(f,a1,a2,a3,a4,a6) =
    (ring_mul (poly_ring f (:1)) (poly_const f c)
              (ring_mul (poly_ring f (:1)) u1 v2),poly_0 (f:A ring))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o
      check (fun th ->
        rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_COORDINATE_RING_ELEMENTS) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_LINEAR_CUBIC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ec_frob_num] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      SUBGOAL_THEN
       `ec_const f (a1:A) IN
        ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ec_const f (a2:A) IN
        ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      RING_CARRIER_TAC;
      REWRITE_TAC[ec_coordinate_ring] THEN
      ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_0_1_IN_RING; RING_MUL;
                   POLY_CONST; IN_UNIV];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rand(concl th)) &&
        rator(rand(concl th)) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
      REWRITE_TAC[GSYM ec_fpoly] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        check (fun th -> rand(concl th) = `iota:((1->num)->A)->ecL`)) THEN
      SUBGOAL_THEN `poly_const f (c:A) IN ring_carrier(poly_ring f (:1))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST; IN_UNIV]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> CONV_TAC(ONCE_DEPTH_CONV
        (RING_HOMOMORPHISM_IMAGE_CONV th))) o
        check (fun th -> rand(concl th) = `iota:((1->num)->A)->ecL`)) THEN
      REWRITE_TAC[SYM(ASSUME
       `ring_mul L z1 ((iota:((1->num)->A)->ecL) v1) = iota u1`)] THEN
      SUBGOAL_THEN
       `(iota:((1->num)->A)->ecL) (poly_const f c) IN ring_carrier L /\
        iota v1 IN ring_carrier L /\ iota v2 IN ring_carrier L`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      PURE_GEN_RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_CARD_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring f (:1)) (poly_var f one) q IN
    ring_carrier(poly_ring f (:1)) /\
    poly_var (f:A ring) one IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL [SIMP_TAC[RING_POW; POLY_VAR_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `\x:A. CARD {y | y IN ring_carrier f /\
                    ring_add f (ring_pow f y 2)
                      (ring_mul f (ring_add f (ring_mul f a1 x) a3) y) =
                    ring_add f (ring_pow f x 3)
                      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                  (ring_add f (ring_mul f a4 x) a6))}`;
                 `v1:(1->num)->A`; `v2:(1->num)->A`; `c:A`]
    POLY_DEG_ROOT_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `W0:(1->num)->A`)) THEN
      EXPAND_TAC "W0" THEN REWRITE_TAC[ec_kummer0] THEN PURE_GEN_RING_TAC;
      X_GEN_TAC `g:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `u1:(1->num)->A`; `v2:(1->num)->A`; `c:A`; `g:A`;
                     `CARD {y | y IN ring_carrier (f:A ring) /\
                        ring_add f (ring_pow f y 2)
                          (ring_mul f (ring_add f (ring_mul f a1 g) a3) y) =
                        ring_add f (ring_pow f g 3)
                          (ring_add f (ring_mul f a2 (ring_pow f g 2))
                                      (ring_add f (ring_mul f a4 g) a6))}`]
        EC_HASSE_FIBRE_COND) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `u1:(1->num)->A`; `v1:(1->num)->A`; `u2:(1->num)->A`;
                     `v2:(1->num)->A`; `c:A`; `g:A`;
                     `CARD {y | y IN ring_carrier (f:A ring) /\
                        ring_add f (ring_pow f y 2)
                          (ring_mul f (ring_add f (ring_mul f a1 g) a3) y) =
                        ring_add f (ring_pow f g 3)
                          (ring_add f (ring_mul f a2 (ring_pow f g 2))
                                      (ring_add f (ring_mul f a4 g) a6))}`]
        EC_HASSE_LOCAL_ROOTS) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Hasse bound (#E(F) - q - 1)^2 <= 4 q, or |#E(F) - q - 1| <= 2 sqrt q. *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_BOUND = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (&(CARD(group_carrier(ec_group(f,a1,a2,a3,a4,a6)))) -
             &(CARD(ring_carrier f)) - &1:int) pow 2
            <= &4 * &(CARD(ring_carrier f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  MATCH_MP_TAC QUADRATIC_FORM_HASSE THEN
  EXISTS_TAC
   `\m n. &(ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6))
                       (ec_frob_comb(f:A ring,a1,a2,a3,a4,a6) m n)):int` THEN
  ASM_SIMP_TAC[INT_POS; EC_FROB_COMB_BASIS; EC_HASSE_LOCAL_COUNT] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[EC_FROB_COMB_PARALLELOGRAM]);;

let EC_HASSE_BOUND_SQRT = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> abs(&(CARD(group_carrier(ec_group(f,a1,a2,a3,a4,a6)))) -
                &(CARD(ring_carrier f)) - &1)
            <= &2 * sqrt(&(CARD(ring_carrier f)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_HASSE_BOUND) THEN
  REWRITE_TAC[int_le; int_pow_th; int_sub_th; int_mul_th; int_of_num_th] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sqrt(&4 * &(CARD(ring_carrier(f:A ring))))` THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM POW_2_SQRT_ABS] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SQRT_MUL] THEN
    SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_UNIQUE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[REAL_LE_REFL]]]);;

remove_type_abbrev "ecR";;
remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_hasse_iface;;
type_invention_error := ellport_hasse_tie;;
