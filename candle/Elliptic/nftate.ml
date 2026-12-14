(* ========================================================================= *)
(* Tate's algorithm at a nonzero prime P of the ring of integers O of a      *)
(* number field k, including the primes over 2 and 3.                        *)
(*                                                                           *)
(* The normal forms of tate.ml with v_P in place of v_p (nf_pmult k P n:     *)
(* v_P >= n). The tests that tate.ml states after dividing by powers of p    *)
(* are multiplied through, so no uniformizer is needed: the cubic of step    *)
(* 6 has distinct roots mod P iff v_P(nf_tate_pdisc) = 6, and the            *)
(* quadratics of the I*_n subprocedure and of step 8 have a double root      *)
(* mod P iff their weighted discriminants reach the next level               *)
(* (nf_tate_istar_dbl, nf_tate_dbl8). The residue field O/P has q = p^f      *)
(* elements; at characteristic 2 and 3 the normalizations take p-th roots    *)
(* in it (NF_PTH_ROOT). nf_cubic_disc is the discriminant of the cubic, as   *)
(* poly_discriminant of the library (NF_CUBIC_DISC_POLY_DISCRIMINANT).       *)
(*                                                                           *)
(* P-minimal models exist (NF_PMINIMAL_EXISTS) and any two differ by a       *)
(* change of variables with u a P-unit and r, s, t P-integral                *)
(* (NF_PMINIMAL_COV). Every P-minimal model translates into the normal       *)
(* form where the algorithm stops (NF_TATE_MODEL_KODAIRA_EXISTS), such a     *)
(* model is P-minimal (NF_TATE_MODEL_MINIMAL), and P-integral changes of     *)
(* variables with a unit u preserve the type (NF_TATE_MODEL_KODAIRA_UNIQUE). *)
(* So nf_ec_tate_kodaira k P a is the Kodaira type of the curve at P         *)
(* (NF_EC_TATE_KODAIRA), an isomorphism invariant, and the conductor         *)
(* exponent nf_ec_conductor_exponent is given by Ogg's formula               *)
(* v_P(Delta_min) + 1 - m (a definition, as at 2 and 3 over Q)               *)
(* (NF_EC_CONDUCTOR_EXPONENT).                                               *)
(*                                                                           *)
(* For k = Q and P = pZ the notions of minimal.ml, frey.ml and kodaira.ml    *)
(* are those above at rational_field and rat_prime p (EC_RATIONAL_MODEL_NF,  *)
(* EC_GOOD_REDUCTION_NF, EC_MULTIPLICATIVE_REDUCTION_NF, EC_PMINIMAL_NF,     *)
(* EC_GOOD_AT_NF, EC_MINDISC_PORD_NF); tate.ml derives Tate's algorithm over *)
(* Q from this file.                                                         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfreduce.ml";;
needs "Elliptic/kodaira.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nftate_iface = !the_interface;;
let ellport_nftate_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Changes of variables with u a P-unit and r, s, t P-integral, and models   *)
(* isomorphic over k.                                                        *)

let nf_pcov = new_definition
 `nf_pcov (k:A ring) P (u,r,s,t) <=>
        nf_pint k P u /\ ~nf_pmult k P 1 u /\
        nf_pint k P r /\ nf_pint k P s /\ nf_pint k P t`;;

let nf_ec_model = new_definition
 `nf_ec_model (k:A ring) (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) <=>
        ?u r s t. u IN ring_carrier k /\ r IN ring_carrier k /\
                  s IN ring_carrier k /\ t IN ring_carrier k /\
                  ~(u = ring_0 k) /\
                  ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)`;;

(* P-minimal models: P-integral, with v_P(Delta) minimal among the           *)
(* P-integral models isomorphic over k.                                      *)

let nf_pminimal = new_definition
 `nf_pminimal (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        !u r s t b1 b2 b3 b4 b6.
            u IN ring_carrier k /\ r IN ring_carrier k /\
            s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
            ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
            nf_pint k P b1 /\ nf_pint k P b2 /\ nf_pint k P b3 /\
            nf_pint k P b4 /\ nf_pint k P b6
            ==> !n. nf_pmult k P n (ec_disc(k,a1,a2,a3,a4,a6))
                    ==> nf_pmult k P n (ec_disc(k,b1,b2,b3,b4,b6))`;;

(* Good and multiplicative reduction of a model.                             *)

let nf_good_reduction = new_definition
 `nf_good_reduction (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6))`;;

let nf_multiplicative_reduction = new_definition
 `nf_multiplicative_reduction (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
        ~nf_pmult k P 1 (ec_c4(k,a1,a2,a3,a4,a6))`;;

(* The normal forms of Tate's algorithm (Silverman, Advanced Topics IV.9).  *)

let nf_tate_nf2 = new_definition
 `nf_tate_nf2 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 a3 /\ nf_pmult k P 1 a4 /\ nf_pmult k P 1 a6`;;

let nf_tate_nf3 = new_definition
 `nf_tate_nf3 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_tate_nf2 k P (a1,a2,a3,a4,a6) /\
        nf_pmult k P 1 (ec_b2(k,a1,a2,a3,a4,a6))`;;

let nf_tate_nf4 = new_definition
 `nf_tate_nf4 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_tate_nf3 k P (a1,a2,a3,a4,a6) /\ nf_pmult k P 2 a6`;;

let nf_tate_nf5 = new_definition
 `nf_tate_nf5 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_tate_nf4 k P (a1,a2,a3,a4,a6) /\
        nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6))`;;

let nf_tate_nf6 = new_definition
 `nf_tate_nf6 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\
        nf_pmult k P 3 (ec_b6(k,a1,a2,a3,a4,a6))`;;

let nf_tate_sf6 = new_definition
 `nf_tate_sf6 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 a1 /\ nf_pmult k P 1 a2 /\ nf_pmult k P 2 a3 /\
        nf_pmult k P 2 a4 /\ nf_pmult k P 3 a6`;;

(* The discriminant of the monic cubic T^3 + b T^2 + c T + d over k; at      *)
(* step 6, nf_tate_pdisc is pi^6 times the discriminant of                   *)
(* T^3 + a2,1 T^2 + a4,2 T + a6,3 for a uniformizer pi.                      *)

let nf_cubic_disc = new_definition
 `nf_cubic_disc (k:A ring) b c d =
        ring_add k
         (ring_sub k
           (ring_sub k
             (ring_sub k (ring_mul k (ring_pow k b 2) (ring_pow k c 2))
                         (ring_mul k (ring_of_num k 4) (ring_pow k c 3)))
             (ring_mul k (ring_of_num k 4) (ring_mul k (ring_pow k b 3) d)))
           (ring_mul k (ring_of_num k 27) (ring_pow k d 2)))
         (ring_mul k (ring_of_num k 18) (ring_mul k b (ring_mul k c d)))`;;

let nf_tate_pdisc = new_definition
 `nf_tate_pdisc (k:A ring) (a1:A,a2:A,a3:A,a4:A,a6:A) =
        nf_cubic_disc k a2 a4 a6`;;

(* Level n >= 1 of the I*_n subprocedure, and its test: the final quadratic *)
(* has a double root mod P (for odd n Y^2 + a3,e3 Y - a6,n+3, for even n     *)
(* a2,1 X^2 + a4,e4 X + a6,n+3, with discriminants a3^2 + 4 a6 and           *)
(* a4^2 - 4 a2 a6 over pi^(n+3) and pi^(n+4)).                               *)

let nf_tate_istar = new_definition
 `nf_tate_istar (k:A ring) P n (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 a1 /\ nf_pmult k P 1 a2 /\ ~nf_pmult k P 2 a2 /\
        nf_pmult k P ((n + 4) DIV 2) a3 /\ nf_pmult k P ((n + 5) DIV 2) a4 /\
        nf_pmult k P (n + 3) a6`;;

let nf_tate_istar_dbl = new_definition
 `nf_tate_istar_dbl (k:A ring) P n (a1:A,a2:A,a3:A,a4:A,a6:A) <=>
        if ODD n
        then nf_pmult k P (n + 4)
               (ring_add k (ring_pow k a3 2) (ring_mul k (ring_of_num k 4) a6))
        else nf_pmult k P (n + 5)
               (ring_sub k (ring_pow k a4 2)
                  (ring_mul k (ring_of_num k 4) (ring_mul k a2 a6)))`;;

(* Steps 8-11: the cubic has a triple root, moved to 0; then the quadratic  *)
(* Y^2 + a3,2 Y - a6,4 (double root mod P iff v_P(a3^2 + 4 a6) >= 5).       *)

let nf_tate_sf8 = new_definition
 `nf_tate_sf8 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 a1 /\ nf_pmult k P 2 a2 /\ nf_pmult k P 2 a3 /\
        nf_pmult k P 3 a4 /\ nf_pmult k P 4 a6`;;

let nf_tate_dbl8 = new_definition
 `nf_tate_dbl8 (k:A ring) P (a1:A,a2:A,a3:A,a4:A,a6:A) <=>
        nf_pmult k P 5
          (ring_add k (ring_pow k a3 2) (ring_mul k (ring_of_num k 4) a6))`;;

let nf_tate_sf9 = new_definition
 `nf_tate_sf9 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
        nf_pmult k P 3 a3 /\ nf_pmult k P 5 a6`;;

let nf_tate_sf10 = new_definition
 `nf_tate_sf10 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_tate_sf9 k P (a1,a2,a3,a4,a6) /\ nf_pmult k P 4 a4`;;

let nf_tate_sf11 = new_definition
 `nf_tate_sf11 (k:A ring) P (a1,a2,a3,a4,a6) <=>
        nf_tate_sf10 k P (a1,a2,a3,a4,a6) /\ nf_pmult k P 6 a6`;;

(* The model is in the normal form where Tate's algorithm stops with type   *)
(* K; a curve has type K at P if some P-minimal model of it does.           *)

let nf_tate_model_kodaira = new_definition
 `nf_tate_model_kodaira (k:A ring) P (a1,a2,a3,a4,a6) K <=>
        (K = Kodaira_I 0 /\ nf_good_reduction k P (a1,a2,a3,a4,a6)) \/
        (?n. K = Kodaira_I n /\
             nf_multiplicative_reduction k P (a1,a2,a3,a4,a6) /\
             nf_pmult k P n (ec_disc(k,a1,a2,a3,a4,a6)) /\
             ~nf_pmult k P (n + 1) (ec_disc(k,a1,a2,a3,a4,a6))) \/
        (K = Kodaira_II /\ nf_tate_nf3 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 2 a6) \/
        (K = Kodaira_III /\ nf_tate_nf4 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6))) \/
        (K = Kodaira_IV /\ nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 3 (ec_b6(k,a1,a2,a3,a4,a6))) \/
        (K = Kodaira_Istar 0 /\ nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6))) \/
        (?n. K = Kodaira_Istar n /\ 1 <= n /\
             nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
             ~nf_tate_istar_dbl k P n (a1,a2,a3,a4,a6)) \/
        (K = Kodaira_IVstar /\ nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
         ~nf_tate_dbl8 k P (a1,a2,a3,a4,a6)) \/
        (K = Kodaira_IIIstar /\ nf_tate_sf9 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 4 a4) \/
        (K = Kodaira_IIstar /\ nf_tate_sf10 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 6 a6)`;;

let nf_ec_kodaira_type = new_definition
 `nf_ec_kodaira_type (k:A ring) P a K <=>
        ?b. nf_ec_model k a b /\ nf_pminimal k P b /\
            nf_tate_model_kodaira k P b K`;;

let nf_ec_tate_kodaira = new_definition
 `nf_ec_tate_kodaira (k:A ring) P a = @K. nf_ec_kodaira_type k P a K`;;

(* Good reduction of a curve at P, the valuation of its minimal             *)
(* discriminant, and the conductor exponent by Ogg's formula.               *)

let nf_ec_good_at = new_definition
 `nf_ec_good_at (k:A ring) P a <=>
        ?b. nf_ec_model k a b /\ nf_good_reduction k P b`;;

let nf_ec_mindisc_pord = new_definition
 `nf_ec_mindisc_pord (k:A ring) P a =
        @n. ?b1 b2 b3 b4 b6.
               nf_ec_model k a (b1,b2,b3,b4,b6) /\
               nf_pminimal k P (b1,b2,b3,b4,b6) /\
               nf_pmult k P n (ec_disc(k,b1,b2,b3,b4,b6)) /\
               ~nf_pmult k P (n + 1) (ec_disc(k,b1,b2,b3,b4,b6))`;;

let nf_ec_conductor_exponent = new_definition
 `nf_ec_conductor_exponent (k:A ring) P a =
        if nf_ec_good_at k P a then 0
        else (nf_ec_mindisc_pord k P a + 1) -
             kodaira_components (nf_ec_tate_kodaira k P a)`;;

(* ------------------------------------------------------------------------- *)
(* nf_cubic_disc k b c d is the discriminant poly_discriminant (Library/     *)
(* ring_det.ml) of the cubic T^3 + b T^2 + c T + d, over any ring            *)
(* (NF_CUBIC_DISC_POLY_DISCRIMINANT). The 5 x 5 Sylvester determinant is     *)
(* expanded by Laplace along its rows (NTD_DET_STEP, NTD_SUM_STEP) for an    *)
(* abstract matrix m; the swaps of columns are evaluated only at the end.    *)
(* ------------------------------------------------------------------------- *)

let NTD_DET_STEP = prove
 (`!r s (m:num->num->A) a.
        FINITE s /\ ~(a IN s) /\ (!i j. m i j IN ring_carrier r)
        ==> ring_det r (a INSERT s) m =
            ring_sum r (a INSERT s)
             (\b. ring_mul r (m a b)
                   (ring_mul r (ring_sign r (swap(a,b)))
                     (ring_det r s (\i j. m i (swap(a,b) j)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DET_LAPLACE_INSERT THEN
  ASM_REWRITE_TAC[]);;

let NTD_SUM_STEP = prove
 (`!r s (x:num->A) (p:num->num->num) t (w:num->num->num->A) a.
        FINITE s /\ ~(a IN s) /\ x a IN ring_carrier r
        ==> ring_sum r (a INSERT s)
             (\b. ring_mul r (x b)
                   (ring_mul r (ring_sign r (p b)) (ring_det r t (w b)))) =
            ring_add r
             (ring_mul r (x a)
               (ring_mul r (ring_sign r (p a)) (ring_det r t (w a))))
             (ring_sum r s
               (\b. ring_mul r (x b)
                     (ring_mul r (ring_sign r (p b)) (ring_det r t (w b)))))`,
  SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_SIGN; RING_DET]);;

let NF_CUBIC_DISC_POLY_DISCRIMINANT = prove
 (`!k:A ring b c d.
        b IN ring_carrier k /\ c IN ring_carrier k /\ d IN ring_carrier k
        ==> nf_cubic_disc k b c d =
            poly_discriminant k
             (ring_add (poly_ring k (:1))
               (ring_pow (poly_ring k (:1)) (poly_var k one) 3)
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k b)
                           (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
                 (ring_add (poly_ring k (:1))
                   (ring_mul (poly_ring k (:1)) (poly_const k c)
                             (poly_var k one))
                   (poly_const k d))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `p = ring_add (poly_ring k (:1))
         (ring_pow (poly_ring k (:1)) (poly_var k one) 3)
         (ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1)) (poly_const k b)
                     (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
           (ring_add (poly_ring k (:1))
             (ring_mul (poly_ring k (:1)) (poly_const k c)
                       (poly_var k one))
             (poly_const k (d:A))))` THEN
  SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
            MATCH_MP_TAC RING_POW) THEN REPEAT CONJ_TAC) THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_1 k:A = ring_0 k` THENL
   [SUBGOAL_THEN `nf_cubic_disc k b c d IN ring_carrier (k:A ring)` MP_TAC
    THENL [REWRITE_TAC[nf_cubic_disc] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      POLY_DISCRIMINANT_IN_CARRIER) THEN
    SUBGOAL_THEN `ring_carrier k = {ring_0 k:A}` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM trivial_ring; TRIVIAL_RING_10]; ALL_TAC] THEN
    REWRITE_TAC[IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. coeff n (p:(1->num)->A) =
        if n = 0 then d else if n = 1 then c else if n = 2 then b
        else if n = 3 then ring_1 k else ring_0 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_LMUL; RING_POWERSERIES_POW;
                 RING_POWERSERIES_VAR; COEFF_POLY_VARPOW; COEFF_POLY_VAR;
                 COEFF_POLY_CONST] THEN
    GEN_TAC THEN
    MAP_EVERY ASM_CASES_TAC [`n = 0`; `n = 1`; `n = 2`; `n = 3`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_0; RING_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries k (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg k (p:(1->num)->A) = 3` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    X_GEN_TAC `e:num` THEN ASM_CASES_TAC `e <= 3` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE
     `~(e <= 3) ==> ~(e = 0) /\ ~(e = 1) /\ ~(e = 2) /\ ~(e = 3)`];
    ALL_TAC] THEN
  REWRITE_TAC[poly_discriminant] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `{i:num | i < 5} = {0,1,2,3,4}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let t = find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                    "ring_det" with Failure _ -> false) w in
    ABBREV_TAC (mk_eq(mk_var("m",type_of(rand t)),rand t))) THEN
  SUBGOAL_THEN `!i j. (m:num->num->A) i j IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_OF_NUM; COEFF_IN_CARRIER;
                 RING_POWERSERIES_POLY_DERIV];
    ALL_TAC] THEN
  FIND_ASSUM (fun hth ->
    SIMP_TAC[NTD_DET_STEP; NTD_SUM_STEP; RING_DET_EMPTY; RING_SUM_CLAUSES;
             FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; ARITH_EQ;
             RING_SIGN_SWAP; hth])
   `!i j. (m:num->num->A) i j IN ring_carrier k` THEN
  REWRITE_TAC[swap; ARITH_EQ] THEN
  EXPAND_TAC "m" THEN REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[COEFF_POLY_DERIV] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[nf_cubic_disc] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (is_eq o snd o strip_forall o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables over k with u a P-unit and r, s, t P-integral, and   *)
(* P-minimal models: existence, uniqueness up to such changes, and the       *)
(* criteria v_P(c4) = 0 and v_P(Delta) < 12.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Changes of variables over a field: the coefficients of the new model,     *)
(* its b-invariants, and models isomorphic over k.                           *)
(* ------------------------------------------------------------------------- *)

let NF_EC_COV_CARRIER = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
            b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
            b6 IN ring_carrier k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    not(is_var(lhs(concl th)))))) THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let NTP_DIV_EQ = prove
 (`!k x y d:A.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        d IN ring_carrier k /\ ~(d = ring_0 k)
        ==> (ring_div k x d = y <=> ring_mul k d y = x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv k d:A`,`e:A`) THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RING_TAC);;

let NF_EC_COV_EQ = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k
        ==> (ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) <=>
             ring_mul k u b1 =
             ring_add k a1 (ring_mul k (ring_of_num k 2) s) /\
             ring_mul k (ring_pow k u 2) b2 =
             ring_sub k
              (ring_add k (ring_sub k a2 (ring_mul k s a1))
                          (ring_mul k (ring_of_num k 3) r))
              (ring_pow k s 2) /\
             ring_mul k (ring_pow k u 3) b3 =
             ring_add k (ring_add k a3 (ring_mul k r a1))
                        (ring_mul k (ring_of_num k 2) t) /\
             ring_mul k (ring_pow k u 4) b4 =
             ring_sub k
              (ring_add k
                (ring_sub k
                  (ring_add k (ring_sub k a4 (ring_mul k s a3))
                              (ring_mul k (ring_of_num k 2)
                                          (ring_mul k r a2)))
                  (ring_mul k (ring_add k t (ring_mul k r s)) a1))
                (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
              (ring_mul k (ring_of_num k 2) (ring_mul k s t)) /\
             ring_mul k (ring_pow k u 6) b6 =
             ring_sub k
              (ring_sub k
                (ring_sub k
                  (ring_add k
                    (ring_add k (ring_add k a6 (ring_mul k r a4))
                                (ring_mul k (ring_pow k r 2) a2))
                    (ring_pow k r 3))
                  (ring_mul k t a3))
                (ring_pow k t 2))
              (ring_mul k r (ring_mul k t a1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REPEAT(MATCH_MP_TAC(TAUT `(a <=> b) /\ (c <=> d) ==> (a /\ c <=> b /\ d)`)
         THEN CONJ_TAC) THEN
  MATCH_MP_TAC NTP_DIV_EQ THEN ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let NTP_B_SCALE = prove
 (`!k:A ring u b1 b2 b3 b4 b6.
        u IN ring_carrier k /\ b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
        b3 IN ring_carrier k /\ b4 IN ring_carrier k /\ b6 IN ring_carrier k
        ==> ring_mul k (ring_pow k u 2) (ec_b2(k,b1,b2,b3,b4,b6)) =
            ec_b2(k,ring_mul k u b1,ring_mul k (ring_pow k u 2) b2,
                  ring_mul k (ring_pow k u 3) b3,
                  ring_mul k (ring_pow k u 4) b4,
                  ring_mul k (ring_pow k u 6) b6) /\
            ring_mul k (ring_pow k u 4) (ec_b4(k,b1,b2,b3,b4,b6)) =
            ec_b4(k,ring_mul k u b1,ring_mul k (ring_pow k u 2) b2,
                  ring_mul k (ring_pow k u 3) b3,
                  ring_mul k (ring_pow k u 4) b4,
                  ring_mul k (ring_pow k u 6) b6) /\
            ring_mul k (ring_pow k u 6) (ec_b6(k,b1,b2,b3,b4,b6)) =
            ec_b6(k,ring_mul k u b1,ring_mul k (ring_pow k u 2) b2,
                  ring_mul k (ring_pow k u 3) b3,
                  ring_mul k (ring_pow k u 4) b4,
                  ring_mul k (ring_pow k u 6) b6) /\
            ring_mul k (ring_pow k u 8) (ec_b8(k,b1,b2,b3,b4,b6)) =
            ec_b8(k,ring_mul k u b1,ring_mul k (ring_pow k u 2) b2,
                  ring_mul k (ring_pow k u 3) b3,
                  ring_mul k (ring_pow k u 4) b4,
                  ring_mul k (ring_pow k u 6) b6)`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let NTP_COV_B_RING = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ring_mul k u b1 = ring_add k a1 (ring_mul k (ring_of_num k 2) s) /\
        ring_mul k (ring_pow k u 2) b2 =
        ring_sub k
         (ring_add k (ring_sub k a2 (ring_mul k s a1))
                     (ring_mul k (ring_of_num k 3) r))
         (ring_pow k s 2) /\
        ring_mul k (ring_pow k u 3) b3 =
        ring_add k (ring_add k a3 (ring_mul k r a1))
                   (ring_mul k (ring_of_num k 2) t) /\
        ring_mul k (ring_pow k u 4) b4 =
        ring_sub k
         (ring_add k
           (ring_sub k
             (ring_add k (ring_sub k a4 (ring_mul k s a3))
                         (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
             (ring_mul k (ring_add k t (ring_mul k r s)) a1))
           (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
         (ring_mul k (ring_of_num k 2) (ring_mul k s t)) /\
        ring_mul k (ring_pow k u 6) b6 =
        ring_sub k
         (ring_sub k
           (ring_sub k
             (ring_add k
               (ring_add k (ring_add k a6 (ring_mul k r a4))
                           (ring_mul k (ring_pow k r 2) a2))
               (ring_pow k r 3))
             (ring_mul k t a3))
           (ring_pow k t 2))
         (ring_mul k r (ring_mul k t a1))
        ==> ring_mul k (ring_pow k u 2) (ec_b2(k,b1,b2,b3,b4,b6)) =
            ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                       (ring_mul k (ring_of_num k 12) r) /\
            ring_mul k (ring_pow k u 4) (ec_b4(k,b1,b2,b3,b4,b6)) =
            ring_add k
             (ring_add k (ec_b4(k,a1,a2,a3,a4,a6))
                         (ring_mul k r (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 6) (ring_pow k r 2)) /\
            ring_mul k (ring_pow k u 6) (ec_b6(k,b1,b2,b3,b4,b6)) =
            ring_add k
             (ring_add k
               (ring_add k (ec_b6(k,a1,a2,a3,a4,a6))
                 (ring_mul k (ring_of_num k 2)
                             (ring_mul k r (ec_b4(k,a1,a2,a3,a4,a6)))))
               (ring_mul k (ring_pow k r 2) (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 4) (ring_pow k r 3)) /\
            ring_mul k (ring_pow k u 8) (ec_b8(k,b1,b2,b3,b4,b6)) =
            ring_add k
             (ring_add k
               (ring_add k
                 (ring_add k (ec_b8(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 3)
                               (ring_mul k r (ec_b6(k,a1,a2,a3,a4,a6)))))
                 (ring_mul k (ring_of_num k 3)
                   (ring_mul k (ring_pow k r 2) (ec_b4(k,a1,a2,a3,a4,a6)))))
               (ring_mul k (ring_pow k r 3) (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 3) (ring_pow k r 4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NTP_B_SCALE] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN REPEAT CONJ_TAC THEN
  RING_TAC);;

let NF_EC_COV_B = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ring_mul k (ring_pow k u 2) (ec_b2(k,b1,b2,b3,b4,b6)) =
            ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                       (ring_mul k (ring_of_num k 12) r) /\
            ring_mul k (ring_pow k u 4) (ec_b4(k,b1,b2,b3,b4,b6)) =
            ring_add k
             (ring_add k (ec_b4(k,a1,a2,a3,a4,a6))
                         (ring_mul k r (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 6) (ring_pow k r 2)) /\
            ring_mul k (ring_pow k u 6) (ec_b6(k,b1,b2,b3,b4,b6)) =
            ring_add k
             (ring_add k
               (ring_add k (ec_b6(k,a1,a2,a3,a4,a6))
                 (ring_mul k (ring_of_num k 2)
                             (ring_mul k r (ec_b4(k,a1,a2,a3,a4,a6)))))
               (ring_mul k (ring_pow k r 2) (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 4) (ring_pow k r 3)) /\
            ring_mul k (ring_pow k u 8) (ec_b8(k,b1,b2,b3,b4,b6)) =
            ring_add k
             (ring_add k
               (ring_add k
                 (ring_add k (ec_b8(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 3)
                               (ring_mul k r (ec_b6(k,a1,a2,a3,a4,a6)))))
                 (ring_mul k (ring_of_num k 3)
                   (ring_mul k (ring_pow k r 2) (ec_b4(k,a1,a2,a3,a4,a6)))))
               (ring_mul k (ring_pow k r 3) (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 3) (ring_pow k r 4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_EC_COV_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MP_TAC(SPEC_ALL NF_EC_COV_EQ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MATCH_MP_TAC NTP_COV_B_RING THEN
  MAP_EVERY EXISTS_TAC [`s:A`; `t:A`] THEN ASM_REWRITE_TAC[]);;

let NF_EC_MODEL_REFL = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> nf_ec_model k (a1,a2,a3,a4,a6) (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_ec_model] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_1 k:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
  ASM_SIMP_TAC[RING_1; RING_0; FIELD_NONTRIVIAL; EC_COV_ID]);;

let NF_EC_MODEL_DISC = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
            b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
            b6 IN ring_carrier k /\
            ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_model] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_EC_COV_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_INV; RING_POW; FIELD_INV_EQ_0; FIELD_POW_EQ_0]);;

let NTP_EC_MODEL_COMPOSE = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6 u' r' s' t'
          c1 c2 c3 c4 c6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        u' IN ring_carrier k /\ r' IN ring_carrier k /\
        s' IN ring_carrier k /\ t' IN ring_carrier k /\ ~(u' = ring_0 k) /\
        ec_cov(k,b1,b2,b3,b4,b6) (u',r',s',t') = (k,c1,c2,c3,c4,c6)
        ==> nf_ec_model k (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `u':A`; `r':A`; `s':A`; `t':A`]
    EC_COV_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[nf_ec_model] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k u u':A`; `ring_add k r (ring_mul k (ring_pow k u 2) r'):A`;
    `ring_add k s (ring_mul k u s'):A`;
    `ring_add k t
      (ring_add k (ring_mul k (ring_pow k u 2) (ring_mul k s r'))
                  (ring_mul k (ring_pow k u 3) t')):A`] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let NTP_EC_COV_INVERSE = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ring_inv k u IN ring_carrier k /\
            ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)) IN
            ring_carrier k /\
            ring_neg k (ring_mul k s (ring_inv k u)) IN ring_carrier k /\
            ring_mul k (ring_sub k (ring_mul k r s) t)
                       (ring_pow k (ring_inv k u) 3) IN ring_carrier k /\
            ~(ring_inv k u = ring_0 k) /\
            ec_cov(k,b1,b2,b3,b4,b6)
             (ring_inv k u,
              ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)),
              ring_neg k (ring_mul k s (ring_inv k u)),
              ring_mul k (ring_sub k (ring_mul k r s) t)
                         (ring_pow k (ring_inv k u) 3)) =
            (k,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let NF_EC_MODEL_TRANS = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> !c. nf_ec_model k (b1,b2,b3,b4,b6) c <=>
                nf_ec_model k (a1,a2,a3,a4,a6) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL NF_EC_COV_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `u':A` (X_CHOOSE_THEN `r':A`
   (X_CHOOSE_THEN `s':A` (X_CHOOSE_THEN `t':A` STRIP_ASSUME_TAC))) o
   REWRITE_RULE[nf_ec_model]) THENL
   [MATCH_MP_TAC NTP_EC_MODEL_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
      `u':A`; `r':A`; `s':A`; `t':A`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL NTP_EC_COV_INVERSE) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC NTP_EC_MODEL_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv k u:A`;
      `ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)):A`;
      `ring_neg k (ring_mul k s (ring_inv k u)):A`;
      `ring_mul k (ring_sub k (ring_mul k r s) t)
                  (ring_pow k (ring_inv k u) 3):A`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `u':A`; `r':A`; `s':A`; `t':A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables with u a P-unit and r, s, t P-integral.              *)
(* ------------------------------------------------------------------------- *)

let NF_PCOV_COMPOSE = prove
 (`!k:A ring P u1 r1 s1 t1 u2 r2 s2 t2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pcov k P (u1,r1,s1,t1) /\ nf_pcov k P (u2,r2,s2,t2)
        ==> nf_pcov k P
             (ring_mul k u1 u2,
              ring_add k r1 (ring_mul k (ring_pow k u1 2) r2),
              ring_add k s1 (ring_mul k u1 s2),
              ring_add k t1
               (ring_add k (ring_mul k (ring_pow k u1 2) (ring_mul k s1 r2))
                           (ring_mul k (ring_pow k u1 3) t2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pcov] THEN STRIP_TAC THEN
  NFR_CARRIER_TAC THEN ASM_SIMP_TAC[NF_PMULT_UNIT_MUL] THEN
  REPEAT CONJ_TAC THEN NFR_PINT_TAC);;

let NF_PCOV_INVERSE = prove
 (`!k:A ring P u r s t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t)
        ==> nf_pcov k P
             (ring_inv k u,
              ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)),
              ring_neg k (ring_mul k s (ring_inv k u)),
              ring_mul k (ring_sub k (ring_mul k r s) t)
                         (ring_pow k (ring_inv k u) 3))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pcov] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN NFR_PINT_TAC);;

let NTP_UNIT_POW = prove
 (`!k:A ring P u m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P u /\ ~nf_pmult k P 1 u
        ==> nf_pint k P (ring_pow k u m) /\ ~nf_pmult k P 1 (ring_pow k u m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  CONJ_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; NFF_PMULT_NOT_ONE; NF_PMULT_UNIT_MUL; RING_POW]);;

let NTP_PMULT_DIV_UNIT = prove
 (`!k:A ring P n m u x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P u /\ ~nf_pmult k P 1 u /\
        x IN ring_carrier k
        ==> (nf_pmult k P n (ring_div k x (ring_pow k u m)) <=>
             nf_pmult k P n x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_inv k u:A`; `m:num`]
    NTP_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `ring_div k x (ring_pow k u m) =
    ring_mul k (ring_pow k (ring_inv k u) m) (x:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_INV_POW] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_POW; RING_INV];
    MATCH_MP_TAC NF_PMULT_UNIT_MUL THEN ASM_REWRITE_TAC[]]);;

let NF_PCOV_PINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6
        ==> nf_pint k P b1 /\ nf_pint k P b2 /\ nf_pint k P b3 /\
            nf_pint k P b4 /\ nf_pint k P b6 /\
            (!n. nf_pmult k P n (ec_disc(k,b1,b2,b3,b4,b6)) <=>
                 nf_pmult k P n (ec_disc(k,a1,a2,a3,a4,a6))) /\
            (!n. nf_pmult k P n (ec_c4(k,b1,b2,b3,b4,b6)) <=>
                 nf_pmult k P n (ec_c4(k,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pcov] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_c4(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NTP_PMULT_DIV_UNIT] THEN
  UNDISCH_TAC
   `ec_cov(k:A ring,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)` THEN
  REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW] THEN
  REPEAT CONJ_TAC THEN NFR_PINT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A root of a polynomial with P-integral coefficients and unit leading      *)
(* coefficient is P-integral; r, s, t are P-integral when u and both         *)
(* models are (Silverman, AEC VII.1.3(d)).                                   *)
(* ------------------------------------------------------------------------- *)

let NTP_ROOT4_RING = prove
 (`!k:A ring x w a c3 c2 c1 c0.
        x IN ring_carrier k /\ w IN ring_carrier k /\ a IN ring_carrier k /\
        c3 IN ring_carrier k /\ c2 IN ring_carrier k /\
        c1 IN ring_carrier k /\ c0 IN ring_carrier k /\
        ring_mul k x w = ring_1 k /\
        ring_add k (ring_mul k a (ring_pow k x 4))
         (ring_add k (ring_mul k c3 (ring_pow k x 3))
           (ring_add k (ring_mul k c2 (ring_pow k x 2))
             (ring_add k (ring_mul k c1 x) c0))) = ring_0 k
        ==> a = ring_neg k
                 (ring_add k (ring_mul k c3 w)
                   (ring_add k (ring_mul k c2 (ring_pow k w 2))
                     (ring_add k (ring_mul k c1 (ring_pow k w 3))
                                 (ring_mul k c0 (ring_pow k w 4)))))`,
  RING_TAC);;

let NTP_ROOT4 = prove
 (`!k:A ring P x a c3 c2 c1 c0.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ a IN ring_carrier k /\ ~nf_pmult k P 1 a /\
        nf_pint k P c3 /\ nf_pint k P c2 /\ nf_pint k P c1 /\
        nf_pint k P c0 /\
        ring_add k (ring_mul k a (ring_pow k x 4))
         (ring_add k (ring_mul k c3 (ring_pow k x 3))
           (ring_add k (ring_mul k c2 (ring_pow k x 2))
             (ring_add k (ring_mul k c1 x) c0))) = ring_0 k
        ==> nf_pint k P x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `nf_pint k P (x:A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NFR_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `ring_inv k x:A`; `a:A`; `c3:A`;
                 `c2:A`; `c1:A`; `c0:A`] NTP_ROOT4_RING) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `~nf_pmult k P 1
      (ring_neg k
        (ring_add k (ring_mul k c3 (ring_inv k x))
          (ring_add k (ring_mul k c2 (ring_pow k (ring_inv k x) 2))
            (ring_add k (ring_mul k c1 (ring_pow k (ring_inv k x) 3))
                    (ring_mul k c0 (ring_pow k (ring_inv k x) 4))))):A)` THEN
  REWRITE_TAC[] THEN NFR_PMULT_TAC `1`);;

let NTP_QUAD_PINT = prove
 (`!k:A ring P x c1 c0.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ nf_pint k P c1 /\ nf_pint k P c0 /\
        ring_add k (ring_pow k x 2) (ring_add k (ring_mul k c1 x) c0) =
        ring_0 k
        ==> nf_pint k P x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `nf_pint k P (x:A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `c1:A`; `ring_neg k c0:A`]
    NFR_PINT_QUADRATIC_NONINT) THEN
  NFR_CARRIER_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k x 2) (ring_mul k c1 x))
               (ring_neg k c0) =
    ring_add k (ring_pow k x 2) (ring_add k (ring_mul k c1 x) (c0:A))`
  SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[]]);;

let NTP_RST_POLYS = prove
 (`!k:A ring r u d2 d4 d6 d8 e6 e8.
        r IN ring_carrier k /\ u IN ring_carrier k /\
        d2 IN ring_carrier k /\ d4 IN ring_carrier k /\
        d6 IN ring_carrier k /\ d8 IN ring_carrier k /\
        e6 IN ring_carrier k /\ e8 IN ring_carrier k /\
        ring_mul k (ring_pow k u 6) e6 =
        ring_add k
         (ring_add k
           (ring_add k d6 (ring_mul k (ring_of_num k 2) (ring_mul k r d4)))
           (ring_mul k (ring_pow k r 2) d2))
         (ring_mul k (ring_of_num k 4) (ring_pow k r 3)) /\
        ring_mul k (ring_pow k u 8) e8 =
        ring_add k
         (ring_add k
           (ring_add k
             (ring_add k d8 (ring_mul k (ring_of_num k 3) (ring_mul k r d6)))
             (ring_mul k (ring_of_num k 3) (ring_mul k (ring_pow k r 2) d4)))
           (ring_mul k (ring_pow k r 3) d2))
         (ring_mul k (ring_of_num k 3) (ring_pow k r 4))
        ==> ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k r 4))
             (ring_add k (ring_mul k d2 (ring_pow k r 3))
               (ring_add k
                 (ring_mul k (ring_mul k (ring_of_num k 2) d4)
                             (ring_pow k r 2))
                 (ring_add k
                   (ring_mul k (ring_sub k d6 (ring_mul k (ring_pow k u 6) e6))
                               r)
                   (ring_0 k)))) = ring_0 k /\
            ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k r 4))
             (ring_add k (ring_mul k d2 (ring_pow k r 3))
               (ring_add k
                 (ring_mul k (ring_mul k (ring_of_num k 3) d4)
                             (ring_pow k r 2))
                 (ring_add k (ring_mul k (ring_mul k (ring_of_num k 3) d6) r)
                   (ring_sub k d8 (ring_mul k (ring_pow k u 8) e8))))) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

let NTP_RST_ST = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b2 b6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        b2 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ring_mul k (ring_pow k u 2) b2 =
        ring_sub k
         (ring_add k (ring_sub k a2 (ring_mul k s a1))
                     (ring_mul k (ring_of_num k 3) r))
         (ring_pow k s 2) /\
        ring_mul k (ring_pow k u 6) b6 =
        ring_sub k
         (ring_sub k
           (ring_sub k
             (ring_add k
               (ring_add k (ring_add k a6 (ring_mul k r a4))
                           (ring_mul k (ring_pow k r 2) a2))
               (ring_pow k r 3))
             (ring_mul k t a3))
           (ring_pow k t 2))
         (ring_mul k r (ring_mul k t a1))
        ==> ring_add k (ring_pow k s 2)
             (ring_add k (ring_mul k a1 s)
               (ring_sub k (ring_mul k (ring_pow k u 2) b2)
                           (ring_add k a2 (ring_mul k (ring_of_num k 3) r)))) =
            ring_0 k /\
            ring_add k (ring_pow k t 2)
             (ring_add k (ring_mul k (ring_add k a3 (ring_mul k r a1)) t)
               (ring_sub k (ring_mul k (ring_pow k u 6) b6)
                 (ring_add k
                   (ring_add k (ring_add k a6 (ring_mul k r a4))
                               (ring_mul k (ring_pow k r 2) a2))
                   (ring_pow k r 3)))) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

let NTP_PRIME_DIV23 = prove
 (`!p. prime p
       ==> (p divides 2 ==> ~(p divides 3)) /\
           (~(p divides 2) ==> ~(p divides 4))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `p = 2` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]];
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `2`; `2`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[ARITH]]);;

let NF_COV_PINT_RST = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pint k P b1 /\ nf_pint k P b2 /\ nf_pint k P b3 /\
        nf_pint k P b4 /\ nf_pint k P b6 /\
        r IN ring_carrier k /\ s IN ring_carrier k /\ t IN ring_carrier k /\
        nf_pint k P u /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> nf_pint k P r /\ nf_pint k P s /\ nf_pint k P t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `nf_pint (k:A ring) P (ec_b2(k,a1,a2,a3,a4,a6)) /\
    nf_pint k P (ec_b4(k,a1,a2,a3,a4,a6)) /\
    nf_pint k P (ec_b6(k,a1,a2,a3,a4,a6)) /\
    nf_pint k P (ec_b8(k,a1,a2,a3,a4,a6)) /\
    nf_pint k P (ec_b6(k,b1,b2,b3,b4,b6)) /\
    nf_pint k P (ec_b8(k,b1,b2,b3,b4,b6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN REPEAT CONJ_TAC THEN
    NFR_PINT_TAC;
    NFR_CARRIER_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (r:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `r:A`; `u:A`; `ec_b2(k:A ring,a1,a2,a3,a4,a6)`;
      `ec_b4(k:A ring,a1,a2,a3,a4,a6)`; `ec_b6(k:A ring,a1,a2,a3,a4,a6)`;
      `ec_b8(k:A ring,a1,a2,a3,a4,a6)`; `ec_b6(k:A ring,b1,b2,b3,b4,b6)`;
      `ec_b8(k:A ring,b1,b2,b3,b4,b6)`] NTP_RST_POLYS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC_ALL NF_EC_COV_B) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NTP_PRIME_DIV23) THEN
    ASM_CASES_TAC `ring_char(nf_residue_field (k:A ring) P) divides 2` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC NTP_ROOT4 THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_of_num k 3:A`; `ec_b2(k:A ring,a1,a2,a3,a4,a6)`;
        `ring_mul k (ring_of_num k 3) (ec_b4(k:A ring,a1,a2,a3,a4,a6))`;
        `ring_mul k (ring_of_num k 3) (ec_b6(k:A ring,a1,a2,a3,a4,a6))`;
        `ring_sub k (ec_b8(k:A ring,a1,a2,a3,a4,a6))
                    (ring_mul k (ring_pow k u 8) (ec_b8(k,b1,b2,b3,b4,b6)))`];
      MAP_EVERY EXISTS_TAC
       [`ring_of_num k 4:A`; `ec_b2(k:A ring,a1,a2,a3,a4,a6)`;
        `ring_mul k (ring_of_num k 2) (ec_b4(k:A ring,a1,a2,a3,a4,a6))`;
        `ring_sub k (ec_b6(k:A ring,a1,a2,a3,a4,a6))
                    (ring_mul k (ring_pow k u 6) (ec_b6(k,b1,b2,b3,b4,b6)))`;
        `ring_0 k:A`]] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THEN NFR_PINT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `b2:A`; `b6:A`] NTP_RST_ST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC_ALL NF_EC_COV_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (s:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NTP_QUAD_PINT THEN
    MAP_EVERY EXISTS_TAC
     [`a1:A`; `ring_sub k (ring_mul k (ring_pow k u 2) b2)
                   (ring_add k a2 (ring_mul k (ring_of_num k 3) r)):A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NFR_PINT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NTP_QUAD_PINT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add k a3 (ring_mul k r a1):A`;
    `ring_sub k (ring_mul k (ring_pow k u 6) b6)
      (ring_add k (ring_add k (ring_add k a6 (ring_mul k r a4))
                              (ring_mul k (ring_pow k r 2) a2))
                  (ring_pow k r 3)):A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NFR_PINT_TAC);;

(* ------------------------------------------------------------------------- *)
(* P-minimal models: sufficient conditions, two P-minimal models differ      *)
(* by an nf_pcov change, such changes preserve P-minimality, and every       *)
(* curve has a P-minimal model.                                              *)
(* ------------------------------------------------------------------------- *)

let NTP_UNIT_CASES = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> nf_pmult k P 1 u \/ nf_pint k P (ring_inv k u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[nf_pmult; nf_pint; RING_INV; FIELD_INV_EQ_0;
               NUMBER_FIELD_VALUATION_INV] THEN
  INT_ARITH_TAC);;

let NTP_PMINIMAL_SUFF = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        (!u r s t b1 b2 b3 b4 b6.
            u IN ring_carrier k /\ r IN ring_carrier k /\
            s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
            ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
            nf_pint k P b1 /\ nf_pint k P b2 /\ nf_pint k P b3 /\
            nf_pint k P b4 /\ nf_pint k P b6
            ==> ~nf_pmult k P 1 u)
        ==> nf_pminimal k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[nf_pminimal] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NTP_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `(n:num) = n + 0`] THEN
  MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0] THEN
  NFR_PINT_TAC);;

let NF_PMINIMAL_C4 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_c4(k,a1,a2,a3,a4,a6))
        ==> nf_pminimal k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NTP_PMINIMAL_SUFF THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ec_c4(k:A ring,b1,b2,b3,b4,b6))` ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN NFR_PINT_TAC; NFR_CARRIER_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM o CONJUNCT1) THEN
  SUBGOAL_THEN `ec_c4(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NTP_DIV_EQ; RING_POW; FIELD_POW_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC
   `~nf_pmult k P 1
      (ring_mul k (ring_pow k u 4) (ec_c4(k:A ring,b1,b2,b3,b4,b6)))` THEN
  REWRITE_TAC[] THEN NFR_PMULT_TAC `1`);;

let NF_PMINIMAL_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 12 (ec_disc(k,a1,a2,a3,a4,a6))
        ==> nf_pminimal k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NTP_PMINIMAL_SUFF THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ec_disc(k:A ring,b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN NFR_PINT_TAC;
    NFR_CARRIER_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NTP_DIV_EQ; RING_POW; FIELD_POW_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC
   `~nf_pmult k P 12
      (ring_mul k (ring_pow k u 12) (ec_disc(k:A ring,b1,b2,b3,b4,b6)))` THEN
  REWRITE_TAC[] THEN NFR_PMULT_TAC `1`);;

let NTP_PMULT_VAL_LE = prove
 (`!k:A ring P x y.
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\ nf_pint k P x /\
        (!n. nf_pmult k P n x ==> nf_pmult k P n y)
        ==> dedekind_valuation (ring_of_integers k,k) I P x <=
            dedekind_valuation (ring_of_integers k,k) I P y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= dedekind_valuation (ring_of_integers k,k) I P (x:A)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[nf_pint];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `num_of_int(dedekind_valuation (ring_of_integers k,k) I P (x:A))`) THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; INT_OF_NUM_OF_INT; INT_LE_REFL]);;

let NF_PMINIMAL_COV = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\ nf_pminimal k P (b1,b2,b3,b4,b6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> nf_pcov k P (u,r,s,t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `nf_pminimal k P (b1:A,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `nf_pminimal k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_pminimal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a")))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b")))))) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(SPEC_ALL NTP_EC_COV_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REMOVE_THEN "a" (MP_TAC o SPECL
   [`u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "b" (MP_TAC o SPECL
   [`ring_inv k u:A`;
    `ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)):A`;
    `ring_neg k (ring_mul k s (ring_inv k u)):A`;
    `ring_mul k (ring_sub k (ring_mul k r s) t)
                (ring_pow k (ring_inv k u) 3):A`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k:A ring,b1,b2,b3,b4,b6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MODEL_DISC) THEN
    ASM_REWRITE_TAC[nf_ec_model] THEN ANTS_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pint k P (ec_disc(k:A ring,a1,a2,a3,a4,a6)) /\
    nf_pint k P (ec_disc(k:A ring,b1,b2,b3,b4,b6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN CONJ_TAC THEN
    NFR_PINT_TAC;
    NFR_CARRIER_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P
    (ec_disc(k:A ring,b1,b2,b3,b4,b6)) =
    dedekind_valuation (ring_of_integers k,k) I P (ec_disc(k,a1,a2,a3,a4,a6)) -
    &12 * dedekind_valuation (ring_of_integers k,k) I P u`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_VALUATION_POW;
                 RING_POW; FIELD_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_valuation (ring_of_integers k,k) I P (u:A) = &0`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ec_disc(k:A ring,a1,a2,a3,a4,a6)`;
                   `ec_disc(k:A ring,b1,b2,b3,b4,b6)`] NTP_PMULT_VAL_LE) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ec_disc(k:A ring,b1,b2,b3,b4,b6)`;
                   `ec_disc(k:A ring,a1,a2,a3,a4,a6)`] NTP_PMULT_VAL_LE) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (u:A) /\ ~nf_pmult k P 1 u` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_pint; nf_pmult] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NF_COV_PINT_RST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[nf_pcov]);;

let NF_PCOV_PMINIMAL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> nf_pminimal k P (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `nf_pminimal k P (a1:A,a2,a3,a4,a6)` THEN
  GEN_REWRITE_TAC LAND_CONV [nf_pminimal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a")))))) THEN
  MP_TAC(SPEC_ALL NF_PCOV_PINT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[nf_pcov] o check
   (fun th -> concl th = `nf_pcov k P (u:A,r,s,t)`)) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[nf_pminimal] THEN
  MAP_EVERY X_GEN_TAC
   [`u':A`; `r':A`; `s':A`; `t':A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
    `c6:A`] THEN
  STRIP_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `u':A`; `r':A`; `s':A`; `t':A`]
    EC_COV_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "a" (MP_TAC o SPECL
   [`ring_mul k u u':A`; `ring_add k r (ring_mul k (ring_pow k u 2) r'):A`;
    `ring_add k s (ring_mul k u s'):A`;
    `ring_add k t
      (ring_add k (ring_mul k (ring_pow k u 2) (ring_mul k s r'))
                  (ring_mul k (ring_pow k u 3) t')):A`;
    `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NTP_DISC_VAL_POS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
            &0 <= dedekind_valuation (ring_of_integers k,k) I P
              (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_EC_REDUCE_DISC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[nf_pint]);;

let NF_PMINIMAL_EXISTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?b1 b2 b3 b4 b6.
                nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                nf_pminimal k P (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC
   `\n. ?c1 c2 c3 c4 c6.
          nf_ec_model k (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
          nf_pint k P c1 /\ nf_pint k P c2 /\ nf_pint k P c3 /\
          nf_pint k P c4 /\ nf_pint k P c6 /\
          dedekind_valuation (ring_of_integers k,k) I P
            (ec_disc(k:A ring,c1,c2,c3,c4,c6)) =
          &n`
   num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      NF_EC_INTEGRAL_MODEL) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`u:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `nf_pint k P (b1:A) /\ nf_pint k P b2 /\ nf_pint k P b3 /\
      nf_pint k P b4 /\ nf_pint k P b6`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `nf_ec_model k (a1,a2,a3,a4,a6) (b1:A,b2,b3,b4,b6)`
    ASSUME_TAC THENL
     [REWRITE_TAC[nf_ec_model] THEN
      MAP_EVERY EXISTS_TAC
       [`u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MODEL_DISC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NTP_DISC_VAL_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                             (ec_disc(k:A ring,b1,b2,b3,b4,b6)))` THEN
    MAP_EVERY EXISTS_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A`
     (X_CHOOSE_THEN `c4:A` (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC)))))
   (LABEL_TAC "min"))) THEN
  MAP_EVERY EXISTS_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[nf_pminimal] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_ec_model k (a1,a2,a3,a4,a6) (d1:A,d2,d3,d4,d6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
      NF_EC_MODEL_TRANS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NTP_DISC_VAL_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] NTP_DISC_VAL_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "min" (MP_TAC o SPEC
   `num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                 (ec_disc(k:A ring,d1,d2,d3,d4,d6)))`) THEN
  MATCH_MP_TAC(TAUT `q /\ (~p ==> r) ==> (p ==> ~q) ==> r`) THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    REWRITE_TAC[NOT_LT; GSYM INT_OF_NUM_LE] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; NF_PMULT_VALUATION] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Roots modulo P in the finite field O/P, lifted to P-integral elements:    *)
(* Fermat, p-th roots, double roots of quadratics and multiple roots of      *)
(* cubics, and the singular point of the reduction moved to (0,0).           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finite fields: p-th roots and nonzero numerals.                          *)
(* ------------------------------------------------------------------------- *)

let NTF_FIELD_PTH_ROOT = prove
 (`!f:A ring x.
        field f /\ FINITE(ring_carrier f) /\ x IN ring_carrier f
        ==> ?y. y IN ring_carrier f /\ ring_pow f y (ring_char f) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_IMP_PERFECT) THEN
  ASM_SIMP_TAC[perfect_field; FINITE_INTEGRAL_DOMAIN_CHAR;
               FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ]);;

let NTF_NUM_NZ = prove
 (`!f:A ring q.
        prime(ring_char f) /\ prime q /\ ~(ring_char f = q)
        ==> ~(ring_of_num f q = ring_0 f)`,
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN MESON_TAC[DIVIDES_PRIME_PRIME]);;

let NTF_NUM_INV = prove
 (`!f:A ring q.
        field f /\ ~(ring_of_num f q = ring_0 f)
        ==> ring_inv f (ring_of_num f q) IN ring_carrier f /\
            ring_mul f (ring_of_num f q) (ring_inv f (ring_of_num f q)) =
            ring_1 f`,
  SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* Quadratics over a finite field: a double root when the discriminant       *)
(* vanishes (a square root in characteristic 2).                             *)
(* ------------------------------------------------------------------------- *)

let NTF_QUAD_ODD_ID = prove
 (`!f:A ring b c h.
        b IN ring_carrier f /\ c IN ring_carrier f /\ h IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f
        ==> ring_add f (ring_mul f (ring_of_num f 2)
                         (ring_neg f (ring_mul f h b))) b = ring_0 f /\
            ring_sub f
             (ring_add f (ring_pow f (ring_neg f (ring_mul f h b)) 2)
                         (ring_mul f b (ring_neg f (ring_mul f h b))))
             c =
            ring_mul f (ring_neg f (ring_pow f h 2))
              (ring_add f (ring_pow f b 2) (ring_mul f (ring_of_num f 4) c))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTF_QUAD_CHAR2_ID = prove
 (`!f:A ring b c.
        b IN ring_carrier f /\ c IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f
        ==> ring_add f (ring_pow f b 2) (ring_mul f (ring_of_num f 4) c) =
            ring_pow f b 2`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTF_FIELD_QUAD = prove
 (`!f:A ring b c.
        field f /\ FINITE(ring_carrier f) /\
        b IN ring_carrier f /\ c IN ring_carrier f /\
        ring_add f (ring_pow f b 2) (ring_mul f (ring_of_num f 4) c) = ring_0 f
        ==> ?y. y IN ring_carrier f /\
                ring_add f (ring_mul f (ring_of_num f 2) y) b = ring_0 f /\
                ring_sub f (ring_add f (ring_pow f y 2) (ring_mul f b y)) c =
                ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
   [SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
    UNDISCH_TAC `ring_add f (ring_pow f b 2) (ring_mul f (ring_of_num f 4) c) =
                 ring_0 (f:A ring)` THEN
    ASM_SIMP_TAC[NTF_QUAD_CHAR2_ID] THEN DISCH_TAC THEN
    SUBGOAL_THEN `b = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `b:A`; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A`] NTF_FIELD_PTH_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    EXISTS_TAC `y:A` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_0; RING_POW;
                 RING_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `2`] NTF_NUM_NZ) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `2`] NTF_NUM_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f (ring_of_num f 2):A`,`h:A`) THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_neg f (ring_mul f h b):A` THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `h:A`] NTF_QUAD_ODD_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    REWRITE_TAC[];
    MATCH_MP_TAC RING_MUL_RZERO THEN RING_CARRIER_TAC]);;

let NTF_QUAD_GEN_ID1 = prove
 (`!f:A ring a b c w.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        w IN ring_carrier f /\ ring_mul f a w = ring_1 f
        ==> ring_add f (ring_pow f (ring_mul f b w) 2)
                       (ring_mul f (ring_of_num f 4)
                                   (ring_neg f (ring_mul f c w))) =
            ring_mul f (ring_pow f w 2)
              (ring_sub f (ring_pow f b 2)
                          (ring_mul f (ring_of_num f 4) (ring_mul f a c)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTF_QUAD_GEN_ID2 = prove
 (`!f:A ring a b c w y.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        w IN ring_carrier f /\ y IN ring_carrier f /\ ring_mul f a w = ring_1 f
        ==> ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a y)) b =
            ring_mul f a (ring_add f (ring_mul f (ring_of_num f 2) y)
                                     (ring_mul f b w)) /\
            ring_add f (ring_add f (ring_mul f a (ring_pow f y 2))
                                   (ring_mul f b y)) c =
            ring_mul f a
             (ring_sub f (ring_add f (ring_pow f y 2)
                                     (ring_mul f (ring_mul f b w) y))
                         (ring_neg f (ring_mul f c w)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTF_FIELD_QUAD_GEN = prove
 (`!f:A ring a b c.
        field f /\ FINITE(ring_carrier f) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        b IN ring_carrier f /\ c IN ring_carrier f /\
        ring_sub f (ring_pow f b 2)
                   (ring_mul f (ring_of_num f 4) (ring_mul f a c)) = ring_0 f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x)) b =
                ring_0 f /\
                ring_add f (ring_add f (ring_mul f a (ring_pow f x 2))
                                       (ring_mul f b x)) c = ring_0 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] RING_INV) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f a:A`,`w:A`) THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_mul f b w:A`;
                 `ring_neg f (ring_mul f c w):A`] NTF_FIELD_QUAD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_NEG] THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `w:A`]
      NTF_QUAD_GEN_ID1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN RING_CARRIER_TAC;
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `y:A` THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `w:A`; `y:A`]
    NTF_QUAD_GEN_ID2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Cubics over a finite field: a multiple root when the discriminant         *)
(* vanishes. With D = 2 (b^2 - 3 c) a unit, x = (9 d - b c) / D; otherwise   *)
(* x = -b / 3 at characteristic >= 5, a cube root of -d at 3 (then b = c     *)
(* = 0) and a square root of -c at 2 (disc = (b c - d)^2 there).             *)
(* ------------------------------------------------------------------------- *)

let NTF_CUBIC_UNIT_ID = prove
 (`!f:A ring b c d w x.
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        w IN ring_carrier f /\
        ring_mul f (ring_mul f (ring_of_num f 2)
                     (ring_sub f (ring_pow f b 2)
                                 (ring_mul f (ring_of_num f 3) c))) w =
        ring_1 f /\
        x = ring_mul f (ring_sub f (ring_mul f (ring_of_num f 9) d)
                                   (ring_mul f b c)) w
        ==> ring_add f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                         (ring_mul f (ring_of_num f 2) (ring_mul f b x)))
             c =
            ring_mul f (nf_cubic_disc f b c d)
              (ring_neg f (ring_mul f (ring_of_num f 9) (ring_pow f w 2))) /\
            ring_add f
             (ring_add f
               (ring_add f (ring_pow f x 3) (ring_mul f b (ring_pow f x 2)))
               (ring_mul f c x))
             d =
            ring_mul f (nf_cubic_disc f b c d)
              (ring_neg f
                (ring_mul f
                  (ring_add f
                    (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f b 3))
                                (ring_mul f (ring_of_num f 9)
                                            (ring_mul f b c)))
                    (ring_mul f (ring_of_num f 27) d))
                  (ring_pow f w 3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[nf_cubic_disc] THEN CONJ_TAC THEN RING_TAC);;

let NTF_CUBIC_DISC2 = prove
 (`!f:A ring b c d.
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f
        ==> nf_cubic_disc f b c d =
            ring_pow f (ring_sub f (ring_mul f b c) d) 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_cubic_disc] THEN RING_TAC);;

let NTF_CUBIC_CHAR2_ID = prove
 (`!f:A ring b c d x.
        b IN ring_carrier f /\ x IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        c = ring_neg f (ring_pow f x 2) /\ d = ring_mul f b c
        ==> ring_add f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                         (ring_mul f (ring_of_num f 2) (ring_mul f b x)))
             c = ring_0 f /\
            ring_add f
             (ring_add f
               (ring_add f (ring_pow f x 3) (ring_mul f b (ring_pow f x 2)))
               (ring_mul f c x))
             d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONJ_TAC THEN RING_TAC);;

let NTF_CUBIC_CHAR3_B = prove
 (`!f:A ring b c.
        b IN ring_carrier f /\ c IN ring_carrier f /\
        ring_of_num f 3 = ring_0 f
        ==> ring_sub f (ring_pow f b 2) (ring_mul f (ring_of_num f 3) c) =
            ring_pow f b 2`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTF_CUBIC_CHAR3_C = prove
 (`!f:A ring c d.
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ring_of_num f 3 = ring_0 f
        ==> nf_cubic_disc f (ring_0 f) c d = ring_neg f (ring_pow f c 3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_cubic_disc] THEN RING_TAC);;

let NTF_CUBIC_CHAR3_ID = prove
 (`!f:A ring d x.
        x IN ring_carrier f /\ ring_of_num f 3 = ring_0 f /\
        d = ring_neg f (ring_pow f x 3)
        ==> ring_add f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                         (ring_mul f (ring_of_num f 2)
                                     (ring_mul f (ring_0 f) x)))
             (ring_0 f) = ring_0 f /\
            ring_add f
             (ring_add f
               (ring_add f (ring_pow f x 3)
                           (ring_mul f (ring_0 f) (ring_pow f x 2)))
               (ring_mul f (ring_0 f) x))
             d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONJ_TAC THEN RING_TAC);;

let NTF_CUBIC_27 = prove
 (`!f:A ring b c d.
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f
        ==> ring_pow f
             (ring_add f
               (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f b 3))
                           (ring_mul f (ring_of_num f 9) (ring_mul f b c)))
               (ring_mul f (ring_of_num f 27) d)) 2 =
            ring_sub f
             (ring_mul f (ring_of_num f 4)
               (ring_pow f (ring_sub f (ring_pow f b 2)
                                       (ring_mul f (ring_of_num f 3) c)) 3))
             (ring_mul f (ring_of_num f 27) (nf_cubic_disc f b c d))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_cubic_disc] THEN RING_TAC);;

let NTF_CUBIC_5_ID = prove
 (`!f:A ring b c d w x.
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        w IN ring_carrier f /\ ring_mul f (ring_of_num f 3) w = ring_1 f /\
        x = ring_neg f (ring_mul f b w)
        ==> ring_add f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                         (ring_mul f (ring_of_num f 2) (ring_mul f b x)))
             c =
            ring_mul f (ring_sub f (ring_pow f b 2)
                                   (ring_mul f (ring_of_num f 3) c))
                       (ring_neg f w) /\
            ring_add f
             (ring_add f
               (ring_add f (ring_pow f x 3) (ring_mul f b (ring_pow f x 2)))
               (ring_mul f c x))
             d =
            ring_mul f
             (ring_add f
               (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f b 3))
                           (ring_mul f (ring_of_num f 9) (ring_mul f b c)))
               (ring_mul f (ring_of_num f 27) d))
             (ring_pow f w 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  CONJ_TAC THEN RING_TAC);;

let NTF_CUBIC_D1 = prove
 (`!f:A ring b c d.
        integral_domain f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        ring_sub f (ring_pow f b 2) (ring_mul f (ring_of_num f 3) c) =
        ring_0 f /\
        nf_cubic_disc f b c d = ring_0 f
        ==> ring_add f
             (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f b 3))
                         (ring_mul f (ring_of_num f 9) (ring_mul f b c)))
             (ring_mul f (ring_of_num f 27) d) = ring_0 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`] NTF_CUBIC_27) THEN
  ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_SUB_REFL; RING_0] THEN
  DISCH_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`f:A ring`; lhs w; `2`]
    INTEGRAL_DOMAIN_POW_EQ_0)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ASM_REWRITE_TAC[ARITH_EQ]]);;

let NTF_FIELD_CUBIC = prove
 (`!f:A ring b c d.
        field f /\ FINITE(ring_carrier f) /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        nf_cubic_disc f b c d = ring_0 f
        ==> ?x. x IN ring_carrier f /\
                ring_add f
                 (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                             (ring_mul f (ring_of_num f 2) (ring_mul f b x)))
                 c = ring_0 f /\
                ring_add f
                 (ring_add f
                   (ring_add f (ring_pow f x 3)
                               (ring_mul f b (ring_pow f x 2)))
                   (ring_mul f c x))
                 d = ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
   [SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
    SUBGOAL_THEN `?x:A. x IN ring_carrier f /\ ring_pow f x 2 = ring_neg f c`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_neg f c:A`] NTF_FIELD_PTH_ROOT) THEN
      ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    EXISTS_TAC `x:A` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NTF_CUBIC_CHAR2_ID THEN ASM_SIMP_TAC[RING_NEG_NEG] THEN
    MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`] NTF_CUBIC_DISC2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_MUL; ARITH_EQ; RING_SUB_EQ_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `2`] NTF_NUM_NZ) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_mul f (ring_of_num f 2)
      (ring_sub f (ring_pow f b 2) (ring_mul f (ring_of_num f 3) c)) =
    ring_0 (f:A ring)` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`f:A ring`;
      `ring_mul f (ring_of_num f 2)
        (ring_sub f (ring_pow f b 2) (ring_mul f (ring_of_num f 3) c)):A`]
      RING_INV) THEN
    MP_TAC(ISPECL [`f:A ring`;
      `ring_mul f (ring_of_num f 2)
        (ring_sub f (ring_pow f b 2) (ring_mul f (ring_of_num f 3) c)):A`]
      FIELD_MUL_RINV) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_OF_NUM] THEN
    SPEC_TAC(`ring_inv f (ring_mul f (ring_of_num f 2)
               (ring_sub f (ring_pow f b 2)
                           (ring_mul f (ring_of_num f 3) c))):A`,`w:A`) THEN
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `ring_mul f (ring_sub f (ring_mul f (ring_of_num f 9) d)
                                       (ring_mul f b c)) w:A` THEN
    MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`; `w:A`;
                   `ring_mul f (ring_sub f (ring_mul f (ring_of_num f 9) d)
                                           (ring_mul f b c)) w:A`]
      NTF_CUBIC_UNIT_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC;
      MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC]] THEN
  SUBGOAL_THEN
   `ring_sub f (ring_pow f b 2) (ring_mul f (ring_of_num f 3) c) =
    ring_0 (f:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul f (ring_of_num f 2)
        (ring_sub f (ring_pow f b 2) (ring_mul f (ring_of_num f 3) c)) =
      ring_0 (f:A ring)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM; RING_SUB; RING_POW; RING_MUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 3` THENL
   [SUBGOAL_THEN `ring_of_num f 3 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
    SUBGOAL_THEN `b = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`] NTF_CUBIC_CHAR3_B) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN `ring_pow f b 2 = ring_0 (f:A ring)` MP_TAC THENL
       [ASM_MESON_TAC[];
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     ARITH_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `c = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `c:A`; `d:A`] NTF_CUBIC_CHAR3_C) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN `ring_neg f (ring_pow f c 3) = ring_0 (f:A ring)` MP_TAC
      THENL
       [ASM_MESON_TAC[];
        ASM_SIMP_TAC[RING_NEG_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x:A. x IN ring_carrier f /\ ring_pow f x 3 = ring_neg f d`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_neg f d:A`] NTF_FIELD_PTH_ROOT) THEN
      ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    EXISTS_TAC `x:A` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NTF_CUBIC_CHAR3_ID THEN ASM_SIMP_TAC[RING_NEG_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `3`] NTF_NUM_NZ) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`] NTF_CUBIC_D1) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `3`] NTF_NUM_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f (ring_of_num f 3):A`,`w:A`) THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_neg f (ring_mul f b w):A` THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`; `w:A`;
                 `ring_neg f (ring_mul f b w):A`] NTF_CUBIC_5_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC;
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The singular point of a singular Weierstrass cubic over a finite          *)
(* field, moved to (0,0) by (1,r,0,t): from a multiple root of               *)
(* x^3 + (b2/4) x^2 + (b4/2) x + b6/4 at odd characteristic; at              *)
(* characteristic 2, r = -a3 / a1 and t = (a4 + 2 r a2 + 3 r^2) / a1 when   *)
(* a1 is nonzero (then Delta = a1^6 b6), square roots when a1 = 0 (and then  *)
(* a3 = 0).                                                                  *)
(* ------------------------------------------------------------------------- *)

let NTF_COV_RT = prove
 (`!f a1 a2 a3 a4 a6 r t:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        r IN ring_carrier f /\ t IN ring_carrier f
        ==> ec_cov(f,a1,a2,a3,a4,a6) (ring_1 f,r,ring_0 f,t) =
            (f,a1,ring_add f a2 (ring_mul f (ring_of_num f 3) r),
             ring_add f (ring_add f a3 (ring_mul f r a1))
                        (ring_mul f (ring_of_num f 2) t),
             ring_add f
              (ring_sub f
                (ring_add f a4
                  (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
                (ring_mul f t a1))
              (ring_mul f (ring_of_num f 3) (ring_pow f r 2)),
             ring_sub f
              (ring_sub f
                (ring_sub f
                  (ring_add f
                    (ring_add f (ring_add f a6 (ring_mul f r a4))
                                (ring_mul f (ring_pow f r 2) a2))
                    (ring_pow f r 3))
                  (ring_mul f t a3))
                (ring_pow f t 2))
              (ring_mul f r (ring_mul f t a1)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let NTF_SING_ODD_DISC = prove
 (`!f:A ring a1 a2 a3 a4 a6 h.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ h IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f
        ==> nf_cubic_disc f
             (ring_add f a2 (ring_mul f (ring_pow f a1 2) (ring_pow f h 2)))
             (ring_add f a4 (ring_mul f (ring_mul f a1 a3) h))
             (ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2))) =
            ring_mul f (ec_disc(f,a1,a2,a3,a4,a6)) (ring_pow f h 4)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_cubic_disc; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_TAC);;

let NTF_SING_ODD_ID = prove
 (`!f:A ring a1 a2 a3 a4 a6 h x t.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ h IN ring_carrier f /\
        x IN ring_carrier f /\ ring_mul f (ring_of_num f 2) h = ring_1 f /\
        t = ring_neg f (ring_mul f (ring_add f (ring_mul f a1 x) a3) h)
        ==> ring_add f (ring_add f a3 (ring_mul f x a1))
                       (ring_mul f (ring_of_num f 2) t) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_add f a4 (ring_mul f (ring_of_num f 2) (ring_mul f x a2)))
               (ring_mul f t a1))
             (ring_mul f (ring_of_num f 3) (ring_pow f x 2)) =
            ring_add f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
               (ring_mul f (ring_of_num f 2)
                 (ring_mul f
                   (ring_add f a2 (ring_mul f (ring_pow f a1 2)
                                              (ring_pow f h 2))) x)))
             (ring_add f a4 (ring_mul f (ring_mul f a1 a3) h)) /\
            ring_sub f
             (ring_sub f
               (ring_sub f
                 (ring_add f
                   (ring_add f (ring_add f a6 (ring_mul f x a4))
                               (ring_mul f (ring_pow f x 2) a2))
                   (ring_pow f x 3))
                 (ring_mul f t a3))
               (ring_pow f t 2))
             (ring_mul f x (ring_mul f t a1)) =
            ring_add f
             (ring_add f
               (ring_add f (ring_pow f x 3)
                 (ring_mul f
                   (ring_add f a2 (ring_mul f (ring_pow f a1 2)
                                              (ring_pow f h 2)))
                   (ring_pow f x 2)))
               (ring_mul f (ring_add f a4 (ring_mul f (ring_mul f a1 a3) h))
                           x))
             (ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let NTF_DISC_1_CHAR2 = prove
 (`!f:A ring a2 a3 a4 a6.
        a2 IN ring_carrier f /\ a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\ ring_char f = 2
        ==> ec_disc(f,ring_0 f,a2,a3,a4,a6) = ring_pow f a3 4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let NTF_SING_2A_E6_ID = prove
 (`!f:A ring a1 a2 a3 a4 a6 r t.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a6 IN ring_carrier f /\
        r IN ring_carrier f /\ t IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        a3 = ring_neg f (ring_mul f r a1) /\
        a4 = ring_sub f
              (ring_sub f (ring_mul f t a1)
                          (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
              (ring_mul f (ring_of_num f 3) (ring_pow f r 2))
        ==> ec_disc(f,a1,a2,a3,a4,a6) =
            ring_mul f (ring_pow f a1 6)
             (ring_sub f
               (ring_sub f
                 (ring_sub f
                   (ring_add f
                     (ring_add f (ring_add f a6 (ring_mul f r a4))
                                 (ring_mul f (ring_pow f r 2) a2))
                     (ring_pow f r 3))
                   (ring_mul f t a3))
                 (ring_pow f t 2))
               (ring_mul f r (ring_mul f t a1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let NTF_SING_2A_E34 = prove
 (`!f:A ring a1 a2 a3 a4 r t.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        r IN ring_carrier f /\ t IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        a3 = ring_neg f (ring_mul f r a1) /\
        a4 = ring_sub f
              (ring_sub f (ring_mul f t a1)
                          (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
              (ring_mul f (ring_of_num f 3) (ring_pow f r 2))
        ==> ring_add f (ring_add f a3 (ring_mul f r a1))
                       (ring_mul f (ring_of_num f 2) t) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_add f a4 (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
               (ring_mul f t a1))
             (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

let NTF_SING_2A_RT = prove
 (`!f:A ring a1 a2 a3 a4.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ ~(a1 = ring_0 f)
        ==> ?r t. r IN ring_carrier f /\ t IN ring_carrier f /\
                  a3 = ring_neg f (ring_mul f r a1) /\
                  a4 = ring_sub f
                        (ring_sub f (ring_mul f t a1)
                          (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
                        (ring_mul f (ring_of_num f 3) (ring_pow f r 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`] RING_INV) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f a1:A`,`w:A`) THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul f (ring_neg f a3) w:A` THEN
  EXISTS_TAC
   `ring_mul f
     (ring_add f
       (ring_add f a4 (ring_mul f (ring_of_num f 2)
                        (ring_mul f (ring_mul f (ring_neg f a3) w) a2)))
       (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_mul f (ring_neg f a3) w) 2))) w:A` THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC; RING_TAC]);;

let NTF_POW_MUL_EQ_0 = prove
 (`!f:A ring a x n.
        integral_domain f /\ a IN ring_carrier f /\ x IN ring_carrier f /\
        ~(a = ring_0 f)
        ==> ring_mul f (ring_pow f a n) x = ring_0 f ==> x = ring_0 f`,
  SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW]);;

let NTF_SING_2A = prove
 (`!f:A ring a1 a2 a3 a4 a6 r t.
        field f /\ ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        r IN ring_carrier f /\ t IN ring_carrier f /\ ~(a1 = ring_0 f) /\
        a3 = ring_neg f (ring_mul f r a1) /\
        a4 = ring_sub f
              (ring_sub f (ring_mul f t a1)
                          (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
              (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> ring_add f (ring_add f a3 (ring_mul f r a1))
                       (ring_mul f (ring_of_num f 2) t) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_add f a4 (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
               (ring_mul f t a1))
             (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) = ring_0 f /\
            ring_sub f
             (ring_sub f
               (ring_sub f
                 (ring_add f
                   (ring_add f (ring_add f a6 (ring_mul f r a4))
                               (ring_mul f (ring_pow f r 2) a2))
                   (ring_pow f r 3))
                 (ring_mul f t a3))
               (ring_pow f t 2))
             (ring_mul f r (ring_mul f t a1)) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `r:A`; `t:A`]
    NTF_SING_2A_E34) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  UNDISCH_TAC `ec_disc(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring)` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:A`; `t:A`] NTF_SING_2A_E6_ID) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NTF_POW_MUL_EQ_0 THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_CARRIER_TAC);;

let NTF_SING_2B_E34 = prove
 (`!f:A ring a1 a2 a3 a4 r t.
        a2 IN ring_carrier f /\ r IN ring_carrier f /\ t IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        a1 = ring_0 f /\ a3 = ring_0 f /\ a4 = ring_neg f (ring_pow f r 2)
        ==> ring_add f (ring_add f a3 (ring_mul f r a1))
                       (ring_mul f (ring_of_num f 2) t) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_add f a4 (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
               (ring_mul f t a1))
             (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

let NTF_SING_2B_E6 = prove
 (`!f:A ring a1 a2 a3 a4 a6 r t.
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        r IN ring_carrier f /\ t IN ring_carrier f /\
        a1 = ring_0 f /\ a3 = ring_0 f /\
        ring_pow f t 2 =
        ring_add f (ring_add f (ring_add f a6 (ring_mul f r a4))
                               (ring_mul f (ring_pow f r 2) a2))
                   (ring_pow f r 3)
        ==> ring_sub f
             (ring_sub f
               (ring_sub f
                 (ring_add f
                   (ring_add f (ring_add f a6 (ring_mul f r a4))
                               (ring_mul f (ring_pow f r 2) a2))
                   (ring_pow f r 3))
                 (ring_mul f t a3))
               (ring_pow f t 2))
             (ring_mul f r (ring_mul f t a1)) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

let NTF_FIELD_SINGULAR = prove
 (`!f:A ring a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> ?r t. r IN ring_carrier f /\ t IN ring_carrier f /\
                  ring_add f (ring_add f a3 (ring_mul f r a1))
                             (ring_mul f (ring_of_num f 2) t) = ring_0 f /\
                  ring_add f
                   (ring_sub f
                     (ring_add f a4
                       (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
                     (ring_mul f t a1))
                   (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) =
                  ring_0 f /\
                  ring_sub f
                   (ring_sub f
                     (ring_sub f
                       (ring_add f
                         (ring_add f (ring_add f a6 (ring_mul f r a4))
                                     (ring_mul f (ring_pow f r 2) a2))
                         (ring_pow f r 3))
                       (ring_mul f t a3))
                     (ring_pow f t 2))
                   (ring_mul f r (ring_mul f t a1)) = ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
   [ASM_CASES_TAC `a1 = ring_0 (f:A ring)` THENL
     [SUBGOAL_THEN `a3 = ring_0 (f:A ring)` ASSUME_TAC THENL
       [UNDISCH_TAC `ec_disc(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring)` THEN
        MP_TAC(ISPECL [`f:A ring`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
          NTF_DISC_1_CHAR2) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     ARITH_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?r:A. r IN ring_carrier f /\ ring_pow f r 2 = ring_neg f a4`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`f:A ring`; `ring_neg f a4:A`] NTF_FIELD_PTH_ROOT) THEN
        ASM_SIMP_TAC[RING_NEG];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?t:A. t IN ring_carrier f /\
              ring_pow f t 2 =
              ring_add f (ring_add f (ring_add f a6 (ring_mul f r a4))
                                     (ring_mul f (ring_pow f r 2) a2))
                         (ring_pow f r 3)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`f:A ring`;
          `ring_add f (ring_add f (ring_add f a6 (ring_mul f r a4))
                                  (ring_mul f (ring_pow f r 2) a2))
                      (ring_pow f r 3):A`] NTF_FIELD_PTH_ROOT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN RING_CARRIER_TAC;
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`r:A`; `t:A`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `r:A`; `t:A`]
        NTF_SING_2B_E34) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_NEG_NEG] THEN ASM_MESON_TAC[RING_OF_NUM_CHAR];
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      MATCH_MP_TAC NTF_SING_2B_E6 THEN NFF_ACC_TAC;
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`]
        NTF_SING_2A_RT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:A`
       (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`r:A`; `t:A`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NTF_SING_2A THEN NFF_ACC_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `2`] NTF_NUM_NZ) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `2`] NTF_NUM_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f (ring_of_num f 2):A`,`h:A`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_add f a2 (ring_mul f (ring_pow f a1 2) (ring_pow f h 2)):A`;
    `ring_add f a4 (ring_mul f (ring_mul f a1 a3) h):A`;
    `ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2)):A`]
   NTF_FIELD_CUBIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC;
                           RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `h:A`]
      NTF_SING_ODD_DISC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`x:A`;
    `ring_neg f (ring_mul f (ring_add f (ring_mul f a1 x) a3) h):A`] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `h:A`; `x:A`;
    `ring_neg f (ring_mul f (ring_add f (ring_mul f a1 x) a3) h):A`]
   NTF_SING_ODD_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lifting to k. NTF_PM1_THM hth facts t: |- nf_pmult k P 1 t <=> t' =       *)
(* ring_0(O/P), t' the residue of t computed by NFR_RESIDUE_RULE.            *)
(* NTF_PM1_TAC rewrites such a goal, NTF_RES_ASM_TAC adds the residue        *)
(* forms of the assumptions (nf_pmult k P 1 t and its negation), and         *)
(* NTF_LIFT_TAC z y lifts a residue z to y in O and substitutes it.          *)
(* ------------------------------------------------------------------------- *)

let NTF_PM1_THM hth facts t =
  let th = NFR_RESIDUE_RULE hth facts t in
  let eq = MP (ISPEC t (MATCH_MP NFR_RESIDUE_EQ_0 hth)) (CONJUNCT1 th) in
  SYM(GEN_REWRITE_RULE (LAND_CONV o LAND_CONV) [CONJUNCT2 th] eq);;

let NTF_PM1_TAC : tactic =
  fun (asl,w as gl) ->
    let th = NTF_PM1_THM (NFR_HYPS asl) (NFR_PINT_FACTS asl) (rand w) in
    GEN_REWRITE_TAC I [th] gl;;

let NTF_RES_ASM_TAC : tactic =
  fun (asl,w as gl) ->
    let hth = NFR_HYPS asl and facts = NFR_PINT_FACTS asl in
    let pat = `nf_pmult (k:A ring) P 1 x` in
    let res th =
      let c = concl th in
      if is_neg c && can (term_match [] pat) (rand c) then
        EQ_MP (AP_TERM `(~)` (NTF_PM1_THM hth facts (rand(rand c)))) th
      else if can (term_match [] pat) c then
        EQ_MP (NTF_PM1_THM hth facts (rand c)) th
      else fail() in
    MAP_EVERY ASSUME_TAC (mapfilter res (map snd asl)) gl;;

let NTF_LIFT_TAC z y : tactic =
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; z] NF_RESIDUE_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN y
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN (mk_comb(`nf_pint (k:A ring) P`,y)) ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PINT_INTEGER THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let NF_FERMAT_MOD = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x
        ==> nf_pmult k P 1
              (ring_sub k
                (ring_pow k x (CARD(ring_carrier(nf_residue_field k P)))) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NTF_PM1_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `nf_residue k P (x:A)`]
    FINITE_FIELD_POW_CARD) THEN
  ASM_SIMP_TAC[NF_RESIDUE; RING_SUB_REFL]);;

let NF_PTH_ROOT = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x
        ==> ?y. nf_pint k P y /\
                nf_pmult k P 1
                  (ring_sub k (ring_pow k y (ring_char(nf_residue_field k P)))
                              x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `nf_residue k P (x:A)`]
    NTF_FIELD_PTH_ROOT) THEN
  ASM_SIMP_TAC[NF_RESIDUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) THEN
  NTF_LIFT_TAC `z:A->bool` `y:A` THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN NTF_PM1_TAC THEN
  ASM_SIMP_TAC[NF_RESIDUE; RING_SUB_REFL]);;

let NF_QUAD_ROOT = prove
 (`!k:A ring P B C.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P B /\ nf_pint k P C /\
        nf_pmult k P 1
          (ring_add k (ring_pow k B 2) (ring_mul k (ring_of_num k 4) C))
        ==> ?y. nf_pint k P y /\
                nf_pmult k P 1
                  (ring_add k (ring_mul k (ring_of_num k 2) y) B) /\
                nf_pmult k P 1
                  (ring_sub k (ring_add k (ring_pow k y 2) (ring_mul k B y))
                              C)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NTF_RES_ASM_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `nf_residue k P (B:A)`;
                 `nf_residue k P (C:A)`] NTF_FIELD_QUAD) THEN
  ASM_SIMP_TAC[NF_RESIDUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) THEN
  NTF_LIFT_TAC `z:A->bool` `y:A` THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN NTF_PM1_TAC THEN ASM_REWRITE_TAC[]);;

let NF_QUAD_ROOT_GEN = prove
 (`!k:A ring P A B C.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P A /\ ~nf_pmult k P 1 A /\ nf_pint k P B /\ nf_pint k P C /\
        nf_pmult k P 1
          (ring_sub k (ring_pow k B 2)
                      (ring_mul k (ring_of_num k 4) (ring_mul k A C)))
        ==> ?x. nf_pint k P x /\
                nf_pmult k P 1
                  (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k A x))
                              B) /\
                nf_pmult k P 1
                  (ring_add k
                    (ring_add k (ring_mul k A (ring_pow k x 2))
                                (ring_mul k B x))
                    C)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NTF_RES_ASM_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `nf_residue k P (A:A)`;
                 `nf_residue k P (B:A)`; `nf_residue k P (C:A)`]
    NTF_FIELD_QUAD_GEN) THEN
  ASM_SIMP_TAC[NF_RESIDUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) THEN
  NTF_LIFT_TAC `z:A->bool` `x:A` THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN NTF_PM1_TAC THEN ASM_REWRITE_TAC[]);;

let NF_CUBIC_ROOT = prove
 (`!k:A ring P b c d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P b /\ nf_pint k P c /\ nf_pint k P d /\
        nf_pmult k P 1 (nf_cubic_disc k b c d)
        ==> ?x. nf_pint k P x /\
                nf_pmult k P 1
                  (ring_add k
                    (ring_add k
                      (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                      (ring_mul k (ring_of_num k 2) (ring_mul k b x)))
                    c) /\
                nf_pmult k P 1
                  (ring_add k
                    (ring_add k
                      (ring_add k (ring_pow k x 3)
                                  (ring_mul k b (ring_pow k x 2)))
                      (ring_mul k c x))
                    d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_cubic_disc] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NTF_RES_ASM_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `nf_residue k P (b:A)`;
                 `nf_residue k P (c:A)`; `nf_residue k P (d:A)`]
    NTF_FIELD_CUBIC) THEN
  REWRITE_TAC[nf_cubic_disc] THEN ASM_SIMP_TAC[NF_RESIDUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) THEN
  NTF_LIFT_TAC `z:A->bool` `x:A` THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN NTF_PM1_TAC THEN ASM_REWRITE_TAC[]);;

let NF_SINGULAR_POINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6))
        ==> ?r t b1 b2 b3 b4 b6.
                nf_pint k P r /\ nf_pint k P t /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,ring_0 k,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_nf2 k P (b1,b2,b3,b4,b6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`] NF_EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`]
    NTF_FIELD_SINGULAR) THEN
  ASM_SIMP_TAC[NF_RESIDUE; NF_RESIDUE_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:A->bool`
   (X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC)) THEN
  NTF_LIFT_TAC `r0:A->bool` `r:A` THEN NTF_LIFT_TAC `t0:A->bool` `t:A` THEN
  MAP_EVERY EXISTS_TAC
   [`r:A`; `t:A`; `a1:A`;
    `ring_add k a2 (ring_mul k (ring_of_num k 3) r):A`;
    `ring_add k (ring_add k a3 (ring_mul k r a1))
                (ring_mul k (ring_of_num k 2) t):A`;
    `ring_add k
      (ring_sub k
        (ring_add k a4 (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
        (ring_mul k t a1))
      (ring_mul k (ring_of_num k 3) (ring_pow k r 2)):A`;
    `ring_sub k
      (ring_sub k
        (ring_sub k
          (ring_add k
            (ring_add k (ring_add k a6 (ring_mul k r a4))
                        (ring_mul k (ring_pow k r 2) a2))
            (ring_pow k r 3))
          (ring_mul k t a3))
        (ring_pow k t 2))
      (ring_mul k r (ring_mul k t a1)):A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NTF_COV_RT THEN NFR_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[nf_tate_nf2] THEN REPEAT CONJ_TAC THEN
    TRY NFR_PINT_TAC THEN NTF_PM1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Steps 1-6: shapes and invariance of the tests of steps 3, 4 and 5,        *)
(* discriminant bounds and the normalization of step 6.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Valuation tools.                                                          *)
(* ------------------------------------------------------------------------- *)

let NTA_PMULT_POW_REV = prove
 (`!k:A ring P x n m j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier k /\
        nf_pmult k P m (ring_pow k x n) /\ n * j < m + n
        ==> nf_pmult k P j x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `nf_pmult k P m (ring_pow k (x:A) n)` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_POW; FIELD_POW_EQ_0;
               NUMBER_FIELD_VALUATION_POW] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&n * (dedekind_valuation (ring_of_integers k,k) I P (x:A) + &1) <= &n * &j`
  MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(n:num) * j < m + n` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_ADD] THEN
  UNDISCH_TAC `&m <= &n * dedekind_valuation (ring_of_integers k,k) I P
               (x:A)` THEN
  INT_ARITH_TAC);;

let NTA_RING_SUB_SUB = prove
 (`!f:A ring x z.
        x IN ring_carrier f /\ z IN ring_carrier f
        ==> ring_add f x (ring_sub f z x) = z /\
            ring_sub f z (ring_sub f z x) = x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTA_PMULT_UNIT_EQ = prove
 (`!k:A ring P j n u x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P u /\ ~nf_pmult k P 1 u /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        nf_pmult k P j (ring_sub k (ring_mul k (ring_pow k u n) y) x)
        ==> (nf_pmult k P j x <=> nf_pmult k P j y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP NFF_PINT_CARRIER (ASSUME `nf_pint k P (u:A)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `n:num`]
    NTP_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `j:num`; `ring_pow k u n:A`;
                 `y:A`] NF_PMULT_UNIT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `j:num`; `x:A`;
                   `ring_sub k (ring_mul k (ring_pow k u n) y) x:A`]
      NF_PMULT_ADD);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `j:num`;
                   `ring_mul k (ring_pow k u n) y:A`;
                   `ring_sub k (ring_mul k (ring_pow k u n) y) x:A`]
      NF_PMULT_SUB)] THEN
  ASM_SIMP_TAC[NTA_RING_SUB_SUB; RING_MUL; RING_POW]);;

let NTA_PMULT_DIV = prove
 (`!k:A ring P h n x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ h IN ring_carrier k /\ ~(h = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P h = &1 /\
        nf_pmult k P n x
        ==> ?w. nf_pint k P w /\ x = ring_mul k (ring_pow k h n) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASSUME_TAC(MATCH_MP NFF_PMULT_CARRIER (ASSUME `nf_pmult k P n (x:A)`)) THEN
  EXISTS_TAC `ring_mul k (ring_pow k (ring_inv k h) n) x:A` THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `x:A = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_INV; nf_pint; RING_0];
      ALL_TAC] THEN
    UNDISCH_TAC `nf_pmult k P n (x:A)` THEN
    ASM_SIMP_TAC[nf_pint; nf_pmult; RING_MUL; RING_POW; RING_INV;
                 FIELD_POW_EQ_0; FIELD_INV_EQ_0; FIELD_MUL_EQ_0;
                 NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
                 NUMBER_FIELD_VALUATION_INV] THEN
    INT_ARITH_TAC;
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_INV; GSYM RING_MUL_POW;
                 FIELD_MUL_RINV; RING_POW_ONE; RING_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Tactics: carrier membership, levels by NFF_PMULT_ASM_TAC, P-integral cov. *)
(* ------------------------------------------------------------------------- *)

(* NTA_CARRIER_TAC proves carrier goals for ring expressions in atoms with  *)
(* carrier, nf_pint or nf_pmult assumptions (it fails if goals remain);     *)
(* NTA_LEVEL_TAC proves nf_pint and nf_pmult goals by NFF_PMULT_ASM_TAC;    *)
(* NTA_PCOV_TAC proves nf_pcov goals for changes (ring_1 k,ring_0 k,s,t).   *)

let NTA_CARRIER_TAC =
  REPEAT(FIRST
   [CONJ_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP NFF_PINT_CARRIER th));
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP NFF_PMULT_CARRIER th));
    MATCH_ACCEPT_TAC RING_0; MATCH_ACCEPT_TAC RING_1;
    MATCH_ACCEPT_TAC RING_OF_NUM; MATCH_MP_TAC RING_NEG;
    MATCH_MP_TAC RING_POW; MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
    MATCH_MP_TAC RING_MUL]) THEN
  NO_TAC;;

let NTA_LEVEL_TAC =
  (GEN_REWRITE_TAC I [GSYM NF_PMULT_0] THEN NFF_PMULT_ASM_TAC `1`) ORELSE
  NFF_PMULT_ASM_TAC `1`;;

let NTA_PCOV_TAC =
  REWRITE_TAC[nf_pcov] THEN REPEAT CONJ_TAC THEN
  (NTA_LEVEL_TAC ORELSE
   (MATCH_MP_TAC NFF_PMULT_NOT_ONE THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Ring identities over a generic ring.                                      *)
(* ------------------------------------------------------------------------- *)

let NTA_B_REL = prove
 (`!f:A ring a1 a2 a3 a4 a6.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_pow f (ec_b4(f,a1,a2,a3,a4,a6)) 2 =
            ring_sub f
             (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ec_b6(f,a1,a2,a3,a4,a6)))
             (ring_mul f (ring_of_num f 4) (ec_b8(f,a1,a2,a3,a4,a6)))`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let NTA_C4_B2 = prove
 (`!f:A ring a1 a2 a3 a4 a6.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_pow f (ec_b2(f,a1,a2,a3,a4,a6)) 2 =
            ring_add f (ec_c4(f,a1,a2,a3,a4,a6))
             (ring_mul f (ring_of_num f 24) (ec_b4(f,a1,a2,a3,a4,a6)))`,
  REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let NTA_B_SOLVE = prove
 (`!f:A ring a1 a2 a3 a4 a6.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_pow f a1 2 =
            ring_sub f (ec_b2(f,a1,a2,a3,a4,a6))
                       (ring_mul f (ring_of_num f 4) a2) /\
            ring_pow f a3 2 =
            ring_sub f (ec_b6(f,a1,a2,a3,a4,a6))
                       (ring_mul f (ring_of_num f 4) a6) /\
            ring_pow f a4 2 =
            ring_sub f
             (ring_add f (ring_mul f (ring_pow f a1 2) a6)
               (ring_add f (ring_mul f (ring_of_num f 4) (ring_mul f a2 a6))
                 (ring_sub f (ring_mul f a2 (ring_pow f a3 2))
                             (ring_mul f a1 (ring_mul f a3 a4)))))
             (ec_b8(f,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[ec_b2; ec_b6; ec_b8] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let NTA_SQ_ID = prove
 (`!f:A ring a1 a2 s.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ s IN ring_carrier f
        ==> ring_sub f (ring_sub f a2 (ring_mul f s a1)) (ring_pow f s 2) =
            ring_sub f (ring_neg f (ring_sub f (ring_pow f s 2) a2))
                       (ring_mul f s a1)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTA_SQ6_ID = prove
 (`!f:A ring a3 a6 h y w.
        a3 IN ring_carrier f /\ h IN ring_carrier f /\ y IN ring_carrier f /\
        w IN ring_carrier f /\ ring_mul f (ring_pow f h 2) w = a6
        ==> ring_sub f (ring_sub f a6 (ring_mul f (ring_mul f h y) a3))
                       (ring_pow f (ring_mul f h y) 2) =
            ring_sub f
             (ring_neg f (ring_mul f (ring_pow f h 2)
                                     (ring_sub f (ring_pow f y 2) w)))
             (ring_mul f (ring_mul f h y) a3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  RING_TAC);;

let NTA_COV_10 = prove
 (`!k:A ring a1 a2 a3 a4 a6 s t.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k
        ==> ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,ring_0 k,s,t) =
            (k,ring_add k a1 (ring_mul k (ring_of_num k 2) s),
             ring_sub k (ring_sub k a2 (ring_mul k s a1)) (ring_pow k s 2),
             ring_add k a3 (ring_mul k (ring_of_num k 2) t),
             ring_sub k
              (ring_sub k (ring_sub k a4 (ring_mul k s a3)) (ring_mul k t a1))
              (ring_mul k (ring_of_num k 2) (ring_mul k s t)),
             ring_sub k (ring_sub k a6 (ring_mul k t a3)) (ring_pow k t 2))`,
  REWRITE_TAC[ec_cov; PAIR_EQ; ring_div; RING_POW_ONE; RING_INV_1] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTA_COV_ODD = prove
 (`!k:A ring a1 a2 a3 a4 a6 i.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ i IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) i = ring_1 k
        ==> ec_cov(k,a1,a2,a3,a4,a6)
             (ring_1 k,ring_0 k,ring_neg k (ring_mul k i a1),
              ring_neg k (ring_mul k i a3)) =
            (k,ring_0 k,ring_mul k (ring_pow k i 2) (ec_b2(k,a1,a2,a3,a4,a6)),
             ring_0 k,ring_mul k i (ec_b4(k,a1,a2,a3,a4,a6)),
             ring_mul k (ring_pow k i 2) (ec_b6(k,a1,a2,a3,a4,a6)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_neg k (ring_mul k i a1):A`;
                 `ring_neg k (ring_mul k i a3):A`] NTA_COV_10) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NTA_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ; ec_b2; ec_b4; ec_b6] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the change of variables equations.                        *)
(* ------------------------------------------------------------------------- *)

let NTA_COV_RT = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ring_pow k r 3 =
            ring_sub k
             (ring_sub k
               (ring_mul k r
                 (ring_add k
                   (ring_add k
                     (ring_sub k (ring_mul k (ring_pow k u 4) b4) a4)
                     (ring_mul k s
                       (ring_sub k (ring_mul k (ring_pow k u 3) b3) a3)))
                   (ring_mul k s a3)))
               (ring_mul k (ring_of_num k 2)
                 (ring_add k
                   (ring_sub k
                     (ring_sub k (ring_mul k (ring_pow k u 6) b6) a6)
                     (ring_mul k r a4))
                   (ring_mul k t a3))))
             (ring_mul k t (ring_sub k (ring_mul k (ring_pow k u 3) b3) a3)) /\
            ring_pow k t 2 =
            ring_sub k
             (ring_sub k
               (ring_add k (ring_mul k a2 (ring_pow k r 2)) (ring_pow k r 3))
               (ring_mul k a1 (ring_mul k r t)))
             (ring_add k
               (ring_sub k (ring_sub k (ring_mul k (ring_pow k u 6) b6) a6)
                           (ring_mul k r a4))
               (ring_mul k t a3)) /\
            ring_sub k (ring_mul k (ring_pow k u 6) b6) a6 =
            ring_sub k
             (ring_sub k
               (ring_sub k
                 (ring_add k
                   (ring_add k (ring_mul k r a4)
                               (ring_mul k (ring_pow k r 2) a2))
                   (ring_pow k r 3))
                 (ring_mul k t a3))
               (ring_pow k t 2))
             (ring_mul k r (ring_mul k t a1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NF_EC_COV_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_COV_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let e3,e4,e6 = match CONJUNCTS th with
                     [_;_;e3;e4;e6] -> e3,e4,e6 | _ -> failwith "" in
    MP_TAC e3 THEN MP_TAC e4 THEN MP_TAC e6) THEN
  SPEC_TAC(`ring_mul k (ring_pow k u 6) b6:A`,`B6:A`) THEN
  SPEC_TAC(`ring_mul k (ring_pow k u 4) b4:A`,`B4:A`) THEN
  SPEC_TAC(`ring_mul k (ring_pow k u 3) b3:A`,`B3:A`) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let NTA_COV_BDIFF = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ring_sub k (ring_mul k (ring_pow k u 6) (ec_b6(k,b1,b2,b3,b4,b6)))
                       (ec_b6(k,a1,a2,a3,a4,a6)) =
            ring_add k
             (ring_add k
               (ring_mul k (ring_of_num k 2)
                           (ring_mul k r (ec_b4(k,a1,a2,a3,a4,a6))))
               (ring_mul k (ring_pow k r 2) (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 4) (ring_pow k r 3)) /\
            ring_sub k (ring_mul k (ring_pow k u 8) (ec_b8(k,b1,b2,b3,b4,b6)))
                       (ec_b8(k,a1,a2,a3,a4,a6)) =
            ring_add k
             (ring_add k
               (ring_add k
                 (ring_mul k (ring_of_num k 3)
                             (ring_mul k r (ec_b6(k,a1,a2,a3,a4,a6))))
                 (ring_mul k (ring_of_num k 3)
                   (ring_mul k (ring_pow k r 2) (ec_b4(k,a1,a2,a3,a4,a6)))))
               (ring_mul k (ring_pow k r 3) (ec_b2(k,a1,a2,a3,a4,a6))))
             (ring_mul k (ring_of_num k 3) (ring_pow k r 4))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP NF_EC_COV_B) THEN
  SPEC_TAC(`ring_mul k (ring_pow k u 8) (ec_b8(k,b1,b2,b3,b4,b6)):A`,
           `B8:A`) THEN
  SPEC_TAC(`ring_mul k (ring_pow k u 6) (ec_b6(k,b1,b2,b3,b4,b6)):A`,
           `B6:A`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Divisibility of the b-invariants in the normal forms nf2, nf4 and nf5.    *)
(* ------------------------------------------------------------------------- *)

let NTA_NF2_B = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf2 k P (a1,a2,a3,a4,a6)
        ==> nf_pint k P (ec_b2(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 1 (ec_b4(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 1 (ec_b6(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 1 (ec_b8(k,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_nf2; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN NTA_LEVEL_TAC);;

let NTA_NF4_B = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf4 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 1 (ec_b2(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 1 (ec_b4(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 2 (ec_b6(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 2 (ec_b8(k,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_nf4; nf_tate_nf3; nf_tate_nf2;
              ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN NTA_LEVEL_TAC);;

let NTA_NF5_B = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf5 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 1 (ec_b2(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 2 (ec_b4(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 2 (ec_b6(k,a1,a2,a3,a4,a6)) /\
            nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_tate_nf5] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF4_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `nf_tate_nf4 k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_tate_nf4; nf_tate_nf3; nf_tate_nf2] THEN STRIP_TAC THEN
  NFR_CARRIER_TAC THEN
  MATCH_MP_TAC NTA_PMULT_POW_REV THEN MAP_EVERY EXISTS_TAC [`2`; `3`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY NTA_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NTA_B_REL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN NTA_LEVEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Residue characteristic 2: v_P(4) >= 2 and square roots modulo P.          *)
(* ------------------------------------------------------------------------- *)

let NTA_EVEN_4 = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pmult k P 1 (ring_of_num k 2)
        ==> nf_pmult k P 2 (ring_of_num k 4)`,
  REPEAT STRIP_TAC THEN SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN NTA_LEVEL_TAC);;

let NTA_SQRT_EVEN = prove
 (`!k:A ring P c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pmult k P 1 (ring_of_num k 2) /\
        nf_pint k P c
        ==> ?y. nf_pint k P y /\
                nf_pmult k P 1 (ring_sub k (ring_pow k y 2) c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NTA_EVEN_4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `c:A`]
    NF_QUAD_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN REPEAT CONJ_TAC THEN
    NTA_LEVEL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASSUME_TAC(MATCH_MP NFF_PINT_CARRIER (ASSUME `nf_pint k P (y:A)`)) THEN
  UNDISCH_TAC
   `nf_pmult k P 1
     (ring_sub k (ring_add k (ring_pow k y 2) (ring_mul k (ring_0 k) y))
                 (c:A))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Shape of a change of variables between models in nf2; invariance of the   *)
(* tests of steps 3, 4 and 5.                                                *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_NF2_SHAPE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_nf2 k P (a1,a2,a3,a4,a6) /\ nf_tate_nf2 k P (b1,b2,b3,b4,b6)
        ==> nf_pmult k P 1 r /\ nf_pmult k P 1 t`,
  REWRITE_TAC[nf_tate_nf2; nf_pcov] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pmult k P 1 (r:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NTA_PMULT_POW_REV THEN MAP_EVERY EXISTS_TAC [`3`; `1`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL NTA_COV_RT) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    NTA_LEVEL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NTA_PMULT_POW_REV THEN MAP_EVERY EXISTS_TAC [`2`; `1`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL NTA_COV_RT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  NTA_LEVEL_TAC);;

let NF_TATE_NF3_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_nf3 k P (a1,a2,a3,a4,a6) /\ nf_tate_nf3 k P (b1,b2,b3,b4,b6)
        ==> (nf_pmult k P 2 a6 <=> nf_pmult k P 2 b6)`,
  REWRITE_TAC[nf_tate_nf3] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_TATE_NF2_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf2 k P (b1:A,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `nf_tate_nf2 k P (a1:A,a2,a3,a4,a6)` THEN
  UNDISCH_TAC `nf_pcov k P (u:A,r,s,t)` THEN
  REWRITE_TAC[nf_pcov; nf_tate_nf2] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTA_PMULT_UNIT_EQ THEN MAP_EVERY EXISTS_TAC [`6`; `u:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL NTA_COV_RT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  NTA_LEVEL_TAC);;

let NF_TATE_NF4_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_nf4 k P (a1,a2,a3,a4,a6) /\ nf_tate_nf4 k P (b1,b2,b3,b4,b6)
        ==> (nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6)) <=>
             nf_pmult k P 3 (ec_b8(k,b1,b2,b3,b4,b6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF4_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                 `b6:A`] NTA_NF4_B) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf4 k P (b1:A,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `nf_tate_nf4 k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_tate_nf4; nf_tate_nf3] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_TATE_NF2_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf2 k P (a1:A,a2,a3,a4,a6)` THEN
  UNDISCH_TAC `nf_pcov k P (u:A,r,s,t)` THEN
  REWRITE_TAC[nf_pcov; nf_tate_nf2] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTA_PMULT_UNIT_EQ THEN MAP_EVERY EXISTS_TAC [`8`; `u:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NTA_CARRIER_TAC THEN
  MP_TAC(SPEC_ALL NTA_COV_BDIFF) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  NTA_LEVEL_TAC);;

let NF_TATE_NF5_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\ nf_tate_nf5 k P (b1,b2,b3,b4,b6)
        ==> (nf_pmult k P 3 (ec_b6(k,a1,a2,a3,a4,a6)) <=>
             nf_pmult k P 3 (ec_b6(k,b1,b2,b3,b4,b6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF5_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                 `b6:A`] NTA_NF5_B) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf5 k P (b1:A,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `nf_tate_nf5 k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_tate_nf5; nf_tate_nf4; nf_tate_nf3] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_TATE_NF2_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf2 k P (a1:A,a2,a3,a4,a6)` THEN
  UNDISCH_TAC `nf_pcov k P (u:A,r,s,t)` THEN
  REWRITE_TAC[nf_pcov; nf_tate_nf2] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTA_PMULT_UNIT_EQ THEN MAP_EVERY EXISTS_TAC [`6`; `u:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NTA_CARRIER_TAC THEN
  MP_TAC(SPEC_ALL NTA_COV_BDIFF) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  NTA_LEVEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Valuation bounds for the discriminant, and sf6 implies nf6.               *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_NF2_REDUCTION = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf2 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
            (nf_pmult k P 1 (ec_b2(k,a1,a2,a3,a4,a6)) <=>
             nf_pmult k P 1 (ec_c4(k,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF2_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_disc] THEN NTA_LEVEL_TAC; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[ec_c4] THEN NTA_LEVEL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `nf_tate_nf2 k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_tate_nf2] THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MATCH_MP_TAC NTA_PMULT_POW_REV THEN MAP_EVERY EXISTS_TAC [`2`; `1`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY NTA_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NTA_C4_B2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN NTA_LEVEL_TAC);;

let NF_TATE_NF3_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf3 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 2 (ec_disc(k,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_nf3] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF2_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc] THEN NTA_LEVEL_TAC);;

let NF_TATE_NF4_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf4 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 3 (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF4_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc] THEN NTA_LEVEL_TAC);;

let NF_TATE_NF5_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf5 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 4 (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF5_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc] THEN NTA_LEVEL_TAC);;

let NF_TATE_SF6_NF6 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf6 k P (a1,a2,a3,a4,a6)
        ==> nf_tate_nf6 k P (a1,a2,a3,a4,a6)`,
  REWRITE_TAC[nf_tate_sf6; nf_tate_nf6; nf_tate_nf5; nf_tate_nf4;
              nf_tate_nf3; nf_tate_nf2; ec_b2; ec_b6; ec_b8] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN NTA_LEVEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Step 6: from nf6 to sf6 by a translation (1,0,s,t).                       *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_NORM6 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf6 k P (a1,a2,a3,a4,a6)
        ==> ?s t b1 b2 b3 b4 b6.
                nf_pcov k P (ring_1 k,ring_0 k,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,ring_0 k,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_sf6 k P (b1,b2,b3,b4,b6)`,
  REWRITE_TAC[nf_tate_nf6] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NTA_NF5_B) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf5 k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_tate_nf5; nf_tate_nf4; nf_tate_nf3; nf_tate_nf2] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_of_num k 2:A)` ASSUME_TAC THENL
   [NTA_LEVEL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `nf_pmult k P 1 (ring_of_num k 2:A)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NTA_EVEN_4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `nf_pmult k P 1 (a1:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC NTA_PMULT_POW_REV THEN
      MAP_EVERY EXISTS_TAC [`2`; `1`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        NTA_B_SOLVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      NTA_LEVEL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `nf_pmult k P 2 (a3:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC NTA_PMULT_POW_REV THEN
      MAP_EVERY EXISTS_TAC [`2`; `3`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        NTA_B_SOLVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      NTA_LEVEL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `nf_pmult k P 2 (a4:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC NTA_PMULT_POW_REV THEN
      MAP_EVERY EXISTS_TAC [`2`; `3`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        NTA_B_SOLVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
      NTA_LEVEL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?t:A. nf_pmult k P 1 t /\
            nf_pmult k P 3
             (ring_sub k (ring_sub k a6 (ring_mul k t a3)) (ring_pow k t 2))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_UNIFORMIZER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `nf_pint k P (h:A)` ASSUME_TAC THENL
       [MATCH_MP_TAC NF_PINT_INTEGER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASSUME_TAC(MATCH_MP NFF_PINT_CARRIER (ASSUME `nf_pint k P (h:A)`)) THEN
      SUBGOAL_THEN `nf_pmult k P 1 (h:A)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[nf_pmult; INT_LE_REFL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `h:A`; `2`; `a6:A`]
        NTA_PMULT_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`] NTA_SQRT_EVEN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      ASSUME_TAC(MATCH_MP NFF_PINT_CARRIER (ASSUME `nf_pint k P (w:A)`)) THEN
      ASSUME_TAC(MATCH_MP NFF_PINT_CARRIER (ASSUME `nf_pint k P (y:A)`)) THEN
      EXISTS_TAC `ring_mul k h y:A` THEN CONJ_TAC THENL
       [NTA_LEVEL_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `a3:A`; `a6:A`; `h:A`; `y:A`; `w:A`]
        NTA_SQ6_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN NTA_LEVEL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a2:A`] NTA_SQRT_EVEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    ASSUME_TAC(MATCH_MP NFF_PINT_CARRIER (ASSUME `nf_pint k P (s:A)`)) THEN
    ASSUME_TAC(MATCH_MP NFF_PMULT_CARRIER (ASSUME `nf_pmult k P 1 (t:A)`)) THEN
    SUBGOAL_THEN
     `nf_pmult k P 1
       (ring_sub k (ring_sub k a2 (ring_mul k s a1)) (ring_pow k s 2):A)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `s:A`] NTA_SQ_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN NTA_LEVEL_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`s:A`; `t:A`;
      `ring_add k a1 (ring_mul k (ring_of_num k 2) s):A`;
      `ring_sub k (ring_sub k a2 (ring_mul k s a1)) (ring_pow k s 2):A`;
      `ring_add k a3 (ring_mul k (ring_of_num k 2) t):A`;
      `ring_sub k
        (ring_sub k (ring_sub k a4 (ring_mul k s a3)) (ring_mul k t a1))
        (ring_mul k (ring_of_num k 2) (ring_mul k s t)):A`;
      `ring_sub k (ring_sub k a6 (ring_mul k t a3)) (ring_pow k t 2):A`] THEN
    REPEAT CONJ_TAC THENL
     [NTA_PCOV_TAC;
      MATCH_MP_TAC NTA_COV_10 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[nf_tate_sf6] THEN REPEAT CONJ_TAC THEN NTA_LEVEL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i:A. nf_pint k P i /\ ring_mul k (ring_of_num k 2) i = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k 2:A`]
      NF_PINT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_inv k (ring_of_num k 2):A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP NFF_PINT_CARRIER (ASSUME `nf_pint k P (i:A)`)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_neg k (ring_mul k i a1):A`; `ring_neg k (ring_mul k i a3):A`;
    `ring_0 k:A`; `ring_mul k (ring_pow k i 2) (ec_b2(k,a1,a2,a3,a4,a6)):A`;
    `ring_0 k:A`; `ring_mul k i (ec_b4(k,a1,a2,a3,a4,a6)):A`;
    `ring_mul k (ring_pow k i 2) (ec_b6(k,a1,a2,a3,a4,a6)):A`] THEN
  REPEAT CONJ_TAC THENL
   [NTA_PCOV_TAC;
    MATCH_MP_TAC NTA_COV_ODD THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[nf_tate_sf6; NF_PMULT_ZERO] THEN REPEAT CONJ_TAC THEN
    NTA_LEVEL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Steps 6-11: shapes, invariance, nesting, discriminant bounds, the         *)
(* normalizations of steps 7 and 9, and step 11 (non-minimality).            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tactics. NTB_LEVEL_TAC proves nf_pmult k P n tm or nf_pint k P tm from    *)
(* the level facts among the assumptions (NFF_PMULT_ASM_TAC of nfreduce.ml); *)
(* NTB_RING_TAC proves a ring identity after clearing the equations among    *)
(* the assumptions; NTB_ID_TAC ls does the same with the labelled equations  *)
(* ls as hypotheses.                                                         *)
(* ------------------------------------------------------------------------- *)

let NTB_SPLIT_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o
                       check (is_conj o concl)));;

let NTB_LEVEL_TAC : tactic =
  fun (asl,w as gl) ->
    let f = fst(strip_comb w) in
    if is_const f && fst(dest_const f) = "nf_pint" then
      (GEN_REWRITE_TAC I [GSYM NF_PMULT_0] THEN NFF_PMULT_ASM_TAC `1`) gl
    else
      (TRY(CONV_TAC(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV))) THEN
       NFF_PMULT_ASM_TAC `1`) gl;;

let NTB_RING_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;;

let NTB_ID_TAC ls : tactic =
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) ls THEN NTB_RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* Level lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let NTB_PMULT_CONG = prove
 (`!k:A ring P n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        nf_pmult k P n (ring_sub k x y)
        ==> (nf_pmult k P n x <=> nf_pmult k P n y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `y:A = ring_sub k x (ring_sub k x y)` SUBST1_TAC THENL
     [NTB_RING_TAC; MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `x:A = ring_add k (ring_sub k x y) y` SUBST1_TAC THENL
     [NTB_RING_TAC; MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[]]]);;

let NTB_PMULT_UNIT_POW = prove
 (`!k:A ring P n m u x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ x IN ring_carrier k
        ==> (nf_pmult k P n (ring_mul k (ring_pow k u m) x) <=>
             nf_pmult k P n x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NFF_PINT_CARRIER); ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; NF_PMULT_ZERO] THEN
  SUBGOAL_THEN `~(ring_mul k (ring_pow k u m) x:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_POW; FIELD_POW_NONZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL; RING_POW; FIELD_POW_NONZERO;
               NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* A uniformizer w: v_P(w^m y) = m + v_P(y), and factorizations x = w^m y.   *)
(* ------------------------------------------------------------------------- *)

let NTB_UNIF_MUL = prove
 (`!k:A ring P w m n y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
        y IN ring_carrier k
        ==> (nf_pmult k P (m + n) (ring_mul k (ring_pow k w m) y) <=>
             nf_pmult k P n y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `y:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; NF_PMULT_ZERO] THEN
  SUBGOAL_THEN `~(ring_mul k (ring_pow k w m) y:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_POW; FIELD_POW_NONZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL; RING_POW; FIELD_POW_NONZERO;
               NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW] THEN
  REWRITE_TAC[INT_MUL_RID; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let NTB_UNIF_MUL1 = prove
 (`!k:A ring P w n y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
        y IN ring_carrier k
        ==> (nf_pmult k P (n + 1) (ring_mul k w y) <=> nf_pmult k P n y)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `1`; `n:num`; `y:A`]
    NTB_UNIF_MUL) THEN
  ASM_SIMP_TAC[RING_POW_1]);;

let NTB_UNIF_DIV = prove
 (`!k:A ring P w m n x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
        x IN ring_carrier k
        ==> (nf_pmult k P n (ring_div k x (ring_pow k w m)) <=>
             nf_pmult k P (m + n) x) /\
            ring_mul k (ring_pow k w m) (ring_div k x (ring_pow k w m)) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k w m) (ring_div k x (ring_pow k w m)) = x:A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_NONZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `m:num`; `n:num`;
                 `ring_div k x (ring_pow k w m):A`] NTB_UNIF_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_MUL; RING_INV; RING_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let NTB_UNIF_FACTOR = prove
 (`!k:A ring P w m n x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
        nf_pmult k P (m + n) x
        ==> ?y. nf_pmult k P n y /\ x = ring_mul k (ring_pow k w m) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NFF_PMULT_CARRIER); ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `m:num`; `n:num`; `x:A`]
    NTB_UNIF_DIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_div k x (ring_pow k w m):A` THEN ASM_REWRITE_TAC[]);;

let NTB_UNIFORMIZER = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?w. w IN ring_carrier k /\ ~(w = ring_0 k) /\
                dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
                nf_pint k P w /\ nf_pmult k P 1 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:A` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[nf_pint; nf_pmult] THEN INT_ARITH_TAC);;

(* NTB_CARRIER_TAC adds x IN ring_carrier k for the nf_pint and nf_pmult     *)
(* assumptions.                                                              *)

let NTB_CARRIER_TAC : tactic =
  fun (asl,w as gl) ->
    let ths = mapfilter (fun (_,th) ->
      try MATCH_MP NFF_PINT_CARRIER th
      with Failure _ -> MATCH_MP NFF_PMULT_CARRIER th) asl in
    let rec dedup acc l =
      match l with
        [] -> rev acc
      | th::t -> if exists (fun th' -> concl th' = concl th) acc ||
                    exists (fun (_,th') -> concl th' = concl th) asl
                 then dedup acc t else dedup (th::acc) t in
    MAP_EVERY ASSUME_TAC (dedup [] ths) gl;;

(* ------------------------------------------------------------------------- *)
(* Changes of variables with u = 1, and the coordinate equations of a        *)
(* change of variables between P-integral models.                            *)
(* ------------------------------------------------------------------------- *)

let NTB_PCOV_1 = prove
 (`!k:A ring P r s t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P r /\ nf_pint k P s /\ nf_pint k P t
        ==> nf_pcov k P (ring_1 k,r,s,t)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[nf_pcov] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[nf_pint; nf_pmult; RING_1; FIELD_NONTRIVIAL;
               NUMBER_FIELD_VALUATION_1] THEN
  INT_ARITH_TAC);;

let NTB_COV_1 = prove
 (`!k:A ring a1 a2 a3 a4 a6 r s t.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r IN ring_carrier k /\ s IN ring_carrier k /\ t IN ring_carrier k
        ==> ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
            (k,ring_add k a1 (ring_mul k (ring_of_num k 2) s),
             ring_sub k
              (ring_add k (ring_sub k a2 (ring_mul k s a1))
                          (ring_mul k (ring_of_num k 3) r))
              (ring_pow k s 2),
             ring_add k (ring_add k a3 (ring_mul k r a1))
                        (ring_mul k (ring_of_num k 2) t),
             ring_sub k
              (ring_add k
                (ring_sub k
                  (ring_add k (ring_sub k a4 (ring_mul k s a3))
                              (ring_mul k (ring_of_num k 2)
                                          (ring_mul k r a2)))
                  (ring_mul k (ring_add k t (ring_mul k r s)) a1))
                (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
              (ring_mul k (ring_of_num k 2) (ring_mul k s t)),
             ring_sub k
              (ring_sub k
                (ring_sub k
                  (ring_add k
                    (ring_add k (ring_add k a6 (ring_mul k r a4))
                                (ring_mul k (ring_pow k r 2) a2))
                    (ring_pow k r 3))
                  (ring_mul k t a3))
                (ring_pow k t 2))
              (ring_mul k r (ring_mul k t a1)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN NTB_RING_TAC);;

let NTB_PCOV_EQ = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pint k P b1 /\ nf_pint k P b2 /\ nf_pint k P b3 /\
        nf_pint k P b4 /\ nf_pint k P b6
        ==> ring_mul k u b1 = ring_add k a1 (ring_mul k (ring_of_num k 2) s) /\
            ring_mul k (ring_pow k u 2) b2 =
            ring_sub k
             (ring_add k (ring_sub k a2 (ring_mul k s a1))
                         (ring_mul k (ring_of_num k 3) r))
             (ring_pow k s 2) /\
            ring_mul k (ring_pow k u 3) b3 =
            ring_add k (ring_add k a3 (ring_mul k r a1))
                       (ring_mul k (ring_of_num k 2) t) /\
            ring_mul k (ring_pow k u 4) b4 =
            ring_sub k
             (ring_add k
               (ring_sub k
                 (ring_add k (ring_sub k a4 (ring_mul k s a3))
                             (ring_mul k (ring_of_num k 2)
                                         (ring_mul k r a2)))
                 (ring_mul k (ring_add k t (ring_mul k r s)) a1))
               (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
             (ring_mul k (ring_of_num k 2) (ring_mul k s t)) /\
            ring_mul k (ring_pow k u 6) b6 =
            ring_sub k
             (ring_sub k
               (ring_sub k
                 (ring_add k
                   (ring_add k (ring_add k a6 (ring_mul k r a4))
                               (ring_mul k (ring_pow k r 2) a2))
                   (ring_pow k r 3))
                 (ring_mul k t a3))
               (ring_pow k t 2))
             (ring_mul k r (ring_mul k t a1))`,
  REWRITE_TAC[nf_pcov] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NTB_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_COV_EQ) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;

(* The setting of the shape and invariance proofs: the definitions defs are *)
(* unfolded in the assumptions and the coordinate equations, labelled c1,    *)
(* c2, c3, c4, c6, are stated right to left, so that ASM_REWRITE_TAC does    *)
(* not rewrite the terms u^i b_i elsewhere.                                  *)

let NTB_SETUP_TAC defs : tactic =
  RULE_ASSUM_TAC(REWRITE_RULE defs) THEN NTB_SPLIT_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTB_PCOV_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1" o SYM) (CONJUNCTS_THEN2
   (LABEL_TAC "c2" o SYM) (CONJUNCTS_THEN2 (LABEL_TAC "c3" o SYM)
   (CONJUNCTS_THEN2 (LABEL_TAC "c4" o SYM) (LABEL_TAC "c6" o SYM))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[nf_pcov]) THEN NTB_SPLIT_TAC THEN
  NTB_CARRIER_TAC;;

(* ------------------------------------------------------------------------- *)
(* The cubic discriminant: weights, translations and a congruence.           *)
(* ------------------------------------------------------------------------- *)

let NTB_CUBIC_DISC_HOMOG = prove
 (`!k:A ring u b c d.
        u IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k
        ==> nf_cubic_disc k (ring_mul k u b) (ring_mul k (ring_pow k u 2) c)
                            (ring_mul k (ring_pow k u 3) d) =
            ring_mul k (ring_pow k u 6) (nf_cubic_disc k b c d) /\
            nf_cubic_disc k (ring_mul k (ring_pow k u 2) b)
                            (ring_mul k (ring_pow k u 4) c)
                            (ring_mul k (ring_pow k u 6) d) =
            ring_mul k (ring_pow k u 12) (nf_cubic_disc k b c d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_cubic_disc] THEN NTB_RING_TAC);;

let NTB_CUBIC_DISC_TRANSLATE = prove
 (`!k:A ring x b c d.
        x IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k
        ==> nf_cubic_disc k (ring_add k b (ring_mul k (ring_of_num k 3) x))
             (ring_add k
               (ring_add k c (ring_mul k (ring_of_num k 2) (ring_mul k x b)))
               (ring_mul k (ring_of_num k 3) (ring_pow k x 2)))
             (ring_add k
               (ring_add k (ring_add k d (ring_mul k x c))
                           (ring_mul k (ring_pow k x 2) b))
               (ring_pow k x 3)) =
            nf_cubic_disc k b c d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_cubic_disc] THEN NTB_RING_TAC);;

let NTB_CUBIC_DISC_CONG = prove
 (`!k:A ring P x2 x4 x6 e2 e4 e6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P 1 x2 /\ nf_pmult k P 2 x4 /\ nf_pmult k P 3 x6 /\
        nf_pmult k P 2 e2 /\ nf_pmult k P 3 e4 /\ nf_pmult k P 4 e6
        ==> nf_pmult k P 7
             (ring_sub k
               (nf_cubic_disc k (ring_add k x2 e2) (ring_add k x4 e4)
                                (ring_add k x6 e6))
               (nf_cubic_disc k x2 x4 x6))`,
  REPEAT STRIP_TAC THEN NTB_CARRIER_TAC THEN
  SUBGOAL_THEN
   `ring_sub (k:A ring)
     (nf_cubic_disc k (ring_add k x2 e2) (ring_add k x4 e4)
                      (ring_add k x6 e6))
     (nf_cubic_disc k x2 x4 x6) =
    ring_add k
     (ring_sub k
      (ring_sub k
       (ring_sub k
        (ring_mul k
         (ring_add k (ring_mul k e2 (ring_add k x4 e4)) (ring_mul k x2 e4))
         (ring_add k (ring_mul k (ring_add k x2 e2) (ring_add k x4 e4))
                     (ring_mul k x2 x4)))
        (ring_mul k (ring_of_num k 4)
          (ring_mul k e4
            (ring_add k
              (ring_add k (ring_pow k (ring_add k x4 e4) 2)
                          (ring_mul k (ring_add k x4 e4) x4))
              (ring_pow k x4 2)))))
       (ring_mul k (ring_of_num k 4)
         (ring_add k
           (ring_mul k
             (ring_mul k e2
               (ring_add k
                 (ring_add k (ring_pow k (ring_add k x2 e2) 2)
                             (ring_mul k (ring_add k x2 e2) x2))
                 (ring_pow k x2 2)))
             (ring_add k x6 e6))
           (ring_mul k (ring_pow k x2 3) e6))))
      (ring_mul k (ring_of_num k 27)
        (ring_mul k e6 (ring_add k (ring_add k x6 e6) x6))))
     (ring_mul k (ring_of_num k 18)
       (ring_add k
         (ring_add k
           (ring_mul k (ring_mul k e2 (ring_add k x4 e4)) (ring_add k x6 e6))
           (ring_mul k (ring_mul k x2 e4) (ring_add k x6 e6)))
         (ring_mul k (ring_mul k x2 x4) e6)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[nf_cubic_disc] THEN NTB_RING_TAC; NTB_LEVEL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Nesting of the normal forms and lower bounds for v_P(Delta).              *)
(* ------------------------------------------------------------------------- *)

let NTB_SF6_NF2 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf6 k P (a1,a2,a3,a4,a6)
        ==> nf_tate_nf2 k P (a1,a2,a3,a4,a6)`,
  REWRITE_TAC[nf_tate_sf6; nf_tate_nf2] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NTB_LEVEL_TAC);;

let NTB_ISTAR1_SF6 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_istar k P 1 (a1,a2,a3,a4,a6)
        ==> nf_tate_sf6 k P (a1,a2,a3,a4,a6)`,
  REWRITE_TAC[nf_tate_istar; nf_tate_sf6] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  NTB_LEVEL_TAC);;

let NF_TATE_SF8_SF6 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf8 k P (a1,a2,a3,a4,a6)
        ==> nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
            nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_sf8; nf_tate_sf6; nf_tate_pdisc; nf_cubic_disc] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  NTB_LEVEL_TAC);;

let NF_TATE_SF9_SF8 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf9 k P (a1,a2,a3,a4,a6)
        ==> nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
            nf_tate_dbl8 k P (a1,a2,a3,a4,a6)`,
  REWRITE_TAC[nf_tate_sf9; nf_tate_dbl8] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN NTB_LEVEL_TAC);;

let NF_TATE_SF6_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf6 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 6 (ec_disc(k,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_sf6] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN NTB_LEVEL_TAC);;

let NF_TATE_SF8_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf8 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 8 (ec_disc(k,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_sf8] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN NTB_LEVEL_TAC);;

let NF_TATE_SF9_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf9 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 9 (ec_disc(k,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_sf9; nf_tate_sf8] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN NTB_LEVEL_TAC);;

let NF_TATE_SF10_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf10 k P (a1,a2,a3,a4,a6)
        ==> nf_pmult k P 10 (ec_disc(k,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[nf_tate_sf10; nf_tate_sf9; nf_tate_sf8] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN NTB_LEVEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Step 6: the shape of the change of variables and the invariance of the    *)
(* test. With x2 = a2 + 3 r, x4 = a4 + 2 r a2 + 3 r^2 and                    *)
(* x6 = a6 + r a4 + r^2 a2 + r^3 one has u^2 b2 = x2 mod P^2,                *)
(* u^4 b4 = x4 mod P^3, u^6 b6 = x6 mod P^4, and D(x2,x4,x6) = D(a2,a4,a6).  *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_SF6_SHAPE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf6 k P (b1,b2,b3,b4,b6)
        ==> nf_pmult k P 1 r /\ nf_pmult k P 1 s /\ nf_pmult k P 2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_TATE_NF2_SHAPE) THEN
  ASM_SIMP_TAC[NTB_SF6_NF2] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf6] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (s:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC(GEN `x:A`
     (ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `2`; `1`; `1`]
       NTA_PMULT_POW_REV)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow (k:A ring) s 2 =
      ring_sub k
       (ring_add k (ring_sub k a2 (ring_mul k s a1))
                   (ring_mul k (ring_of_num k 3) r))
       (ring_mul k (ring_pow k u 2) b2)`
    SUBST1_TAC THENL [NTB_ID_TAC ["c2"]; NTB_LEVEL_TAC];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(GEN `x:A`
     (ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `2`; `3`; `2`]
       NTA_PMULT_POW_REV)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (k:A ring) t 2 =
    ring_sub k
     (ring_sub k
      (ring_sub k
       (ring_add k
        (ring_add k (ring_add k a6 (ring_mul k r a4))
                    (ring_mul k (ring_pow k r 2) a2))
        (ring_pow k r 3))
       (ring_mul k t a3))
      (ring_mul k r (ring_mul k t a1)))
     (ring_mul k (ring_pow k u 6) b6)`
  SUBST1_TAC THENL [NTB_ID_TAC ["c6"]; NTB_LEVEL_TAC]);;

let NF_TATE_SF6_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf6 k P (b1,b2,b3,b4,b6)
        ==> (nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6)) <=>
             nf_pmult k P 7 (nf_tate_pdisc k (b1,b2,b3,b4,b6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_TATE_SF6_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf6] THEN REWRITE_TAC[nf_tate_pdisc] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `7`; `12`; `u:A`;
                 `nf_cubic_disc k b2 b4 (b6:A)`] NTB_PMULT_UNIT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_cubic_disc] THEN RING_CARRIER_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `b2:A`; `b4:A`; `b6:A`]
    NTB_CUBIC_DISC_HOMOG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:A`; `a2:A`; `a4:A`; `a6:A`]
    NTB_CUBIC_DISC_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring) (ring_pow k u 2) b2 =
    ring_add k (ring_add k a2 (ring_mul k (ring_of_num k 3) r))
               (ring_neg k (ring_add k (ring_mul k s a1) (ring_pow k s 2))) /\
    ring_mul k (ring_pow k u 4) b4 =
    ring_add k
     (ring_add k
      (ring_add k a4 (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
      (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
     (ring_neg k
      (ring_add k
       (ring_add k (ring_mul k s a3)
                   (ring_mul k (ring_add k t (ring_mul k r s)) a1))
       (ring_mul k (ring_of_num k 2) (ring_mul k s t)))) /\
    ring_mul k (ring_pow k u 6) b6 =
    ring_add k
     (ring_add k
      (ring_add k (ring_add k a6 (ring_mul k r a4))
                  (ring_mul k (ring_pow k r 2) a2))
      (ring_pow k r 3))
     (ring_neg k
      (ring_add k (ring_add k (ring_mul k t a3) (ring_pow k t 2))
                  (ring_mul k r (ring_mul k t a1))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THENL
     [NTB_ID_TAC ["c2"]; NTB_ID_TAC ["c4"]; NTB_ID_TAC ["c6"]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN
  MATCH_MP_TAC NTB_PMULT_CONG THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[nf_cubic_disc] THEN RING_CARRIER_TAC;
    REWRITE_TAC[nf_cubic_disc] THEN RING_CARRIER_TAC;
    MATCH_MP_TAC NTB_CUBIC_DISC_CONG THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NTB_LEVEL_TAC]);;

(* NTB_CONG_TAC reduces nf_pmult k P n x <=> nf_pmult k P n y to             *)
(* nf_pmult k P n (ring_sub k x y), proving the carrier conditions.          *)

let NTB_CONG_TAC : tactic =
  MATCH_MP_TAC NTB_PMULT_CONG THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC);;

(* With x2 = a2 + 3 r and the analogues, an sf8 model B would give           *)
(* x2 = 0 mod P^2, 2 r a2 + 3 r^2 = 0 mod P^3 and r^2 a2 + r^3 = 0 mod P^4,  *)
(* so r^3 = 0 mod P^4, P^2 | r and P^2 | a2.                                 *)

let NF_TATE_ISTAR_SF8_EXCLUSIVE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_istar k P 1 (a1,a2,a3,a4,a6)
        ==> ~nf_tate_sf8 k P (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_TATE_SF6_SHAPE) THEN
  ASM_SIMP_TAC[NTB_ISTAR1_SF6; NF_TATE_SF8_SF6] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_istar; nf_tate_sf8] THEN
  SUBGOAL_THEN
   `nf_pmult k P 2 (ring_add k a2 (ring_mul k (ring_of_num k 3) (r:A)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add (k:A ring) a2 (ring_mul k (ring_of_num k 3) r) =
      ring_add k
       (ring_add k (ring_mul k (ring_pow k u 2) b2) (ring_mul k s a1))
       (ring_pow k s 2)`
    SUBST1_TAC THENL [NTB_ID_TAC ["c2"]; NTB_LEVEL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 3
     (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k r a2))
                 (ring_mul k (ring_of_num k 3) (ring_pow k r 2)):A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add (k:A ring) (ring_mul k (ring_of_num k 2) (ring_mul k r a2))
                          (ring_mul k (ring_of_num k 3) (ring_pow k r 2)) =
      ring_add k
       (ring_add k
        (ring_add k (ring_sub k (ring_mul k (ring_pow k u 4) b4) a4)
                    (ring_mul k s a3))
        (ring_mul k (ring_add k t (ring_mul k r s)) a1))
       (ring_mul k (ring_of_num k 2) (ring_mul k s t))`
    SUBST1_TAC THENL [NTB_ID_TAC ["c4"]; NTB_LEVEL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 4
     (ring_add k (ring_mul k (ring_pow k r 2) a2) (ring_pow k r 3):A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add (k:A ring) (ring_mul k (ring_pow k r 2) a2) (ring_pow k r 3) =
      ring_add k
       (ring_add k
        (ring_add k
         (ring_sub k (ring_sub k (ring_mul k (ring_pow k u 6) b6) a6)
                     (ring_mul k r a4))
         (ring_mul k t a3))
        (ring_pow k t 2))
       (ring_mul k r (ring_mul k t a1))`
    SUBST1_TAC THENL [NTB_ID_TAC ["c6"]; NTB_LEVEL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 2 (r:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC(GEN `x:A`
     (ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `3`; `4`; `2`]
       NTA_PMULT_POW_REV)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow (k:A ring) r 3 =
      ring_add k
       (ring_sub k
        (ring_mul k (ring_pow k r 2)
                    (ring_add k a2 (ring_mul k (ring_of_num k 3) r)))
        (ring_mul k r
          (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k r a2))
                      (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))))
       (ring_add k (ring_mul k (ring_pow k r 2) a2) (ring_pow k r 3))`
    SUBST1_TAC THENL [NTB_RING_TAC; NTB_LEVEL_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `~nf_pmult k P 2 (a2:A)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `a2 = ring_sub k (ring_add k a2 (ring_mul k (ring_of_num k 3) r))
                    (ring_mul k (ring_of_num k 3) (r:A))`
  SUBST1_TAC THENL [NTB_RING_TAC; NTB_LEVEL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Steps 8-10: between models in sf8 also P^2 | r, between models in sf9     *)
(* also P^3 | t; then u^6 (b3^2 + 4 b6) = a3^2 + 4 a6 mod P^5,               *)
(* u^4 b4 = a4 mod P^4 and u^6 b6 = a6 mod P^6.                              *)
(* ------------------------------------------------------------------------- *)

let NTB_SF8_SHAPE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf8 k P (b1,b2,b3,b4,b6)
        ==> nf_pmult k P 2 r /\ nf_pmult k P 1 s /\ nf_pmult k P 2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_TATE_SF6_SHAPE) THEN
  ASM_SIMP_TAC[NF_TATE_SF8_SF6] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf8] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GEN `x:A`
     (ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `3`; `4`; `2`]
       NTA_PMULT_POW_REV)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (k:A ring) r 3 =
    ring_add k
     (ring_add k
      (ring_add k
       (ring_sub k
        (ring_sub k (ring_sub k (ring_mul k (ring_pow k u 6) b6) a6)
                    (ring_mul k r a4))
        (ring_mul k (ring_pow k r 2) a2))
       (ring_mul k t a3))
      (ring_pow k t 2))
     (ring_mul k r (ring_mul k t a1))`
  SUBST1_TAC THENL [NTB_ID_TAC ["c6"]; NTB_LEVEL_TAC]);;

let NF_TATE_SF8_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf8 k P (b1,b2,b3,b4,b6)
        ==> (nf_tate_dbl8 k P (a1,a2,a3,a4,a6) <=>
             nf_tate_dbl8 k P (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTB_SF8_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf8] THEN REWRITE_TAC[nf_tate_dbl8] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `5`; `6`; `u:A`;
                 `ring_add k (ring_pow k b3 2)
                             (ring_mul k (ring_of_num k 4) (b6:A))`]
    NTB_PMULT_UNIT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN NTB_CONG_TAC THEN
  SUBGOAL_THEN
   `ring_sub (k:A ring)
     (ring_mul k (ring_pow k u 6)
                 (ring_add k (ring_pow k b3 2)
                             (ring_mul k (ring_of_num k 4) b6)))
     (ring_add k (ring_pow k a3 2) (ring_mul k (ring_of_num k 4) a6)) =
    ring_add k
     (ring_add k
      (ring_add k
       (ring_add k (ring_mul k (ring_pow k r 2) (ring_pow k a1 2))
                   (ring_mul k (ring_mul k (ring_mul k (ring_of_num k 2) r) a1)
                               a3))
       (ring_mul k (ring_mul k (ring_of_num k 4) r) a4))
      (ring_mul k (ring_mul k (ring_of_num k 4) (ring_pow k r 2)) a2))
     (ring_mul k (ring_of_num k 4) (ring_pow k r 3))`
  SUBST1_TAC THENL [NTB_ID_TAC ["c3"; "c6"]; NTB_LEVEL_TAC]);;

let NTB_SF9_SHAPE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf9 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf9 k P (b1,b2,b3,b4,b6)
        ==> nf_pmult k P 2 r /\ nf_pmult k P 1 s /\ nf_pmult k P 3 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTB_SF8_SHAPE) THEN
  ASM_SIMP_TAC[NF_TATE_SF9_SF8] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf9; nf_tate_sf8] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GEN `x:A`
     (ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `2`; `5`; `3`]
       NTA_PMULT_POW_REV)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (k:A ring) t 2 =
    ring_sub k
     (ring_sub k
      (ring_sub k
       (ring_add k
        (ring_add k (ring_add k a6 (ring_mul k r a4))
                    (ring_mul k (ring_pow k r 2) a2))
        (ring_pow k r 3))
       (ring_mul k t a3))
      (ring_mul k r (ring_mul k t a1)))
     (ring_mul k (ring_pow k u 6) b6)`
  SUBST1_TAC THENL [NTB_ID_TAC ["c6"]; NTB_LEVEL_TAC]);;

let NF_TATE_SF9_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf9 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf9 k P (b1,b2,b3,b4,b6)
        ==> (nf_pmult k P 4 a4 <=> nf_pmult k P 4 b4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTB_SF9_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf9; nf_tate_sf8] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `4`; `4`; `u:A`; `b4:A`]
    NTB_PMULT_UNIT_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN NTB_CONG_TAC THEN
  SUBGOAL_THEN
   `ring_sub (k:A ring) (ring_mul k (ring_pow k u 4) b4) a4 =
    ring_sub k
     (ring_add k
      (ring_sub k
       (ring_add k (ring_neg k (ring_mul k s a3))
                   (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
       (ring_mul k (ring_add k t (ring_mul k r s)) a1))
      (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
     (ring_mul k (ring_of_num k 2) (ring_mul k s t))`
  SUBST1_TAC THENL [NTB_ID_TAC ["c4"]; NTB_LEVEL_TAC]);;

let NF_TATE_SF10_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf10 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf10 k P (b1,b2,b3,b4,b6)
        ==> (nf_pmult k P 6 a6 <=> nf_pmult k P 6 b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTB_SF9_SHAPE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[nf_tate_sf10]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN NTB_SETUP_TAC [nf_tate_sf9; nf_tate_sf8] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `6`; `6`; `u:A`; `b6:A`]
    NTB_PMULT_UNIT_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN NTB_CONG_TAC THEN
  SUBGOAL_THEN
   `ring_sub (k:A ring) (ring_mul k (ring_pow k u 6) b6) a6 =
    ring_sub k
     (ring_sub k
      (ring_sub k
       (ring_add k
        (ring_add k (ring_mul k r a4) (ring_mul k (ring_pow k r 2) a2))
        (ring_pow k r 3))
       (ring_mul k t a3))
      (ring_pow k t 2))
     (ring_mul k r (ring_mul k t a1))`
  SUBST1_TAC THENL [NTB_ID_TAC ["c6"]; NTB_LEVEL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The normalizations of steps 7 and 9: with a uniformizer w, write          *)
(* a2 = w c2, a4 = w^2 c4, a6 = w^3 c6 and move a multiple root x of         *)
(* T^3 + c2 T^2 + c4 T + c6 mod P to 0 by r = w x; write a3 = w^2 c3,        *)
(* a6 = w^4 c6 and move a double root y of Y^2 + c3 Y - c6 mod P to 0 by     *)
(* t = w^2 y.                                                                *)
(* ------------------------------------------------------------------------- *)

let NTB_UNIF_DIV_PINT = prove
 (`!k:A ring P w m x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
        nf_pmult k P m x
        ==> nf_pint k P (ring_div k x (ring_pow k w m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NFF_PMULT_CARRIER); ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `m:num`; `0`; `x:A`]
    NTB_UNIF_DIV) THEN
  ASM_REWRITE_TAC[NF_PMULT_0; ADD_CLAUSES] THEN SIMP_TAC[]);;

let NF_TATE_NORM7 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
        nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6))
        ==> ?r b1 b2 b3 b4 b6.
                nf_pcov k P (ring_1 k,r,ring_0 k,ring_0 k) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,ring_0 k,ring_0 k) =
                (k,b1,b2,b3,b4,b6) /\
                (nf_tate_istar k P 1 (b1,b2,b3,b4,b6) \/
                 nf_tate_sf8 k P (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_tate_sf6; nf_tate_pdisc] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NTB_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `1`; `0`; `a2:A`]
    NTB_UNIF_FACTOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `2`; `0`; `a4:A`]
    NTB_UNIF_FACTOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `3`; `0`; `a6:A`]
    NTB_UNIF_FACTOR) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; NF_PMULT_0; RING_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c4:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  NTB_CARRIER_TAC THEN
  SUBGOAL_THEN `nf_pmult k P 1 (nf_cubic_disc k c2 c4 (c6:A))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `6`; `1`;
                   `nf_cubic_disc k c2 c4 (c6:A)`] NTB_UNIF_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_cubic_disc] THEN
      RING_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM o CONV_RULE NUM_REDUCE_CONV)] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A`; `c2:A`; `c4:A`; `c6:A`]
      NTB_CUBIC_DISC_HOMOG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c2:A`; `c4:A`; `c6:A`]
    NF_CUBIC_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN NTB_CARRIER_TAC THEN
  EXISTS_TAC `ring_mul k w (x:A)` THEN
  MAP_EVERY EXISTS_TAC
   [`a1:A`;
    `ring_mul k w (ring_add k c2 (ring_mul k (ring_of_num k 3) x)):A`;
    `ring_add k a3 (ring_mul k (ring_mul k w x) a1):A`;
    `ring_mul k (ring_pow k w 2)
      (ring_add k
        (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                    (ring_mul k (ring_of_num k 2) (ring_mul k c2 x)))
        c4):A`;
    `ring_mul k (ring_pow k w 3)
      (ring_add k
        (ring_add k
          (ring_add k (ring_pow k x 3) (ring_mul k c2 (ring_pow k x 2)))
          (ring_mul k c4 x))
        c6):A`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NTB_PCOV_1 THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NTB_LEVEL_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `ring_mul k w c2:A`; `a3:A`;
                   `ring_mul k (ring_pow k w 2) c4:A`;
                   `ring_mul k (ring_pow k w 3) c6:A`; `ring_mul k w x:A`;
                   `ring_0 k:A`; `ring_0 k:A`] NTB_COV_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN NTB_RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `nf_pmult k P 1 (ring_add k c2 (ring_mul k (ring_of_num k 3) (x:A)))`
  THENL
   [DISJ2_TAC THEN REWRITE_TAC[nf_tate_sf8] THEN REPEAT CONJ_TAC THEN
    NTB_LEVEL_TAC;
    DISJ1_TAC THEN REWRITE_TAC[nf_tate_istar] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN TRY NTB_LEVEL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `1`;
                   `ring_add k c2 (ring_mul k (ring_of_num k 3) (x:A))`]
      NTB_UNIF_MUL1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV th]) THEN
    ASM_REWRITE_TAC[]]);;

let NF_TATE_NORM9 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
        nf_tate_dbl8 k P (a1,a2,a3,a4,a6)
        ==> ?t b1 b2 b3 b4 b6.
                nf_pcov k P (ring_1 k,ring_0 k,ring_0 k,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,ring_0 k,ring_0 k,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_sf9 k P (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_tate_sf8; nf_tate_dbl8] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NTB_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `2`; `0`; `a3:A`]
    NTB_UNIF_FACTOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `4`; `0`; `a6:A`]
    NTB_UNIF_FACTOR) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; NF_PMULT_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c3:A` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  NTB_CARRIER_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_add k (ring_pow k c3 2) (ring_mul k (ring_of_num k 4) (c6:A)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `4`; `1`;
                   `ring_add k (ring_pow k c3 2)
                               (ring_mul k (ring_of_num k 4) (c6:A))`]
      NTB_UNIF_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM o CONV_RULE NUM_REDUCE_CONV)] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k w 4)
       (ring_add k (ring_pow k c3 2) (ring_mul k (ring_of_num k 4) c6)) =
      ring_add k (ring_pow k (ring_mul k (ring_pow k w 2) c3) 2)
                 (ring_mul k (ring_of_num k 4)
                             (ring_mul k (ring_pow k w 4) (c6:A)))`
    SUBST1_TAC THENL [NTB_RING_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c3:A`; `c6:A`] NF_QUAD_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN NTB_CARRIER_TAC THEN
  EXISTS_TAC `ring_mul k (ring_pow k w 2) (y:A)` THEN
  MAP_EVERY EXISTS_TAC
   [`a1:A`; `a2:A`;
    `ring_mul k (ring_pow k w 2)
      (ring_add k (ring_mul k (ring_of_num k 2) y) c3):A`;
    `ring_sub k a4 (ring_mul k (ring_mul k (ring_pow k w 2) y) a1):A`;
    `ring_neg k
      (ring_mul k (ring_pow k w 4)
        (ring_sub k (ring_add k (ring_pow k y 2) (ring_mul k c3 y)) c6)):A`]
  THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NTB_PCOV_1 THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NTB_LEVEL_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`;
                   `ring_mul k (ring_pow k w 2) c3:A`; `a4:A`;
                   `ring_mul k (ring_pow k w 4) c6:A`; `ring_0 k:A`;
                   `ring_0 k:A`; `ring_mul k (ring_pow k w 2) y:A`]
      NTB_COV_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN NTB_RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[nf_tate_sf9; nf_tate_sf8] THEN REPEAT CONJ_TAC THEN
  NTB_LEVEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Step 11: the change of variables (w,0,0,0) gives the P-integral model     *)
(* (a_i / w^i) with Delta / w^12; conversely a P-integral model of smaller   *)
(* v_P(Delta) comes from (u,r,s,t) with P | u, and (1,r,s,t) then gives the  *)
(* model (u^i b_i).                                                          *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_SF11_NONMINIMAL = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf11 k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ~nf_pminimal k P (a1,a2,a3,a4,a6)`,
  REWRITE_TAC[nf_tate_sf11; nf_tate_sf10; nf_tate_sf9; nf_tate_sf8] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NTB_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NTB_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `nf_pint k P (ring_div k a1 w) /\
    nf_pint k P (ring_div k a2 (ring_pow k w 2)) /\
    nf_pint k P (ring_div k a3 (ring_pow k w 3)) /\
    nf_pint k P (ring_div k a4 (ring_pow k w 4)) /\
    nf_pint k P (ring_div k a6 (ring_pow k w 6):A)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_div k a1 w = ring_div k a1 (ring_pow k w 1):A`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_POW_1]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NTB_UNIF_DIV_PINT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov(k,a1,a2,a3,a4,a6) (w,ring_0 k,ring_0 k,ring_0 k) =
    (k,ring_div k a1 w,ring_div k a2 (ring_pow k w 2),
     ring_div k a3 (ring_pow k w 3),ring_div k a4 (ring_pow k w 4),
     ring_div k a6 (ring_pow k w 6):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_COV_SCALE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(k,ring_div k a1 w,ring_div k a2 (ring_pow k w 2),
            ring_div k a3 (ring_pow k w 3),ring_div k a4 (ring_pow k w 4),
            ring_div k a6 (ring_pow k w 6)) =
    ring_div k (ec_disc(k,a1,a2,a3,a4,a6)) (ring_pow k w 12):A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `w:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
      EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint (k:A ring) P (ec_disc(k,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`] NF_EC_REDUCE_DISC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NFF_PINT_CARRIER); ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. dedekind_valuation (ring_of_integers (k:A ring),k) I P
    (ec_disc(k,a1,a2,a3,a4,a6)) =
        &n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN
    UNDISCH_TAC `nf_pint (k:A ring) P (ec_disc(k,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[nf_pint];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[nf_pminimal; NOT_FORALL_THM; NOT_IMP] THEN
  MAP_EVERY EXISTS_TAC
   [`w:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
    `ring_div k a1 w:A`; `ring_div k a2 (ring_pow k w 2):A`;
    `ring_div k a3 (ring_pow k w 3):A`; `ring_div k a4 (ring_pow k w 4):A`;
    `ring_div k a6 (ring_pow k w 6):A`] THEN
  ASM_REWRITE_TAC[RING_0] THEN EXISTS_TAC `n:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `12`; `n:num`;
                 `ec_disc(k,a1,a2,a3,a4,a6):A`] NTB_UNIF_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let NF_TATE_NONMINIMAL_SF11 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P a1 /\ nf_pint k P a2 /\
        nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~nf_pminimal k P (a1,a2,a3,a4,a6)
        ==> ?r s t b1 b2 b3 b4 b6.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_sf11 k P (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `~nf_pminimal k P (a1,a2,a3,a4,a6:A)` THEN
  ASM_REWRITE_TAC[nf_pminimal; NOT_FORALL_THM; NOT_IMP] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NTB_CARRIER_TAC THEN
  SUBGOAL_THEN
   `ec_disc(k,c1,c2,c3,c4,c6) =
    ring_div k (ec_disc(k,a1,a2,a3,a4,a6)) (ring_pow k u 12):A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (u:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PMULT_VALUATION] THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P n (ec_disc(k,c1,c2,c3,c4,c6):A)` THEN
    ASM_REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `nf_pint k P (ring_inv k (ring_pow k u 12):A)` ASSUME_TAC
    THENL
     [ASM_SIMP_TAC[nf_pint; RING_INV; RING_POW; FIELD_INV_EQ_0;
                   FIELD_POW_NONZERO; NUMBER_FIELD_VALUATION_INV;
                   NUMBER_FIELD_VALUATION_POW] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`; `0`;
                   `ec_disc(k,a1,a2,a3,a4,a6):A`;
                   `ring_inv k (ring_pow k u 12):A`] NF_PMULT_MUL) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (u:A)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NF_COV_PINT_RST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NF_EC_COV_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`r:A`; `s:A`; `t:A`; `ring_mul k u c1:A`;
    `ring_mul k (ring_pow k u 2) c2:A`; `ring_mul k (ring_pow k u 3) c3:A`;
    `ring_mul k (ring_pow k u 4) c4:A`; `ring_mul k (ring_pow k u 6) c6:A`]
  THEN
  CONJ_TAC THENL [MATCH_MP_TAC NTB_PCOV_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:A`; `s:A`; `t:A`] NTB_COV_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[PAIR_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[nf_tate_sf11; nf_tate_sf10; nf_tate_sf9; nf_tate_sf8] THEN
  REPEAT CONJ_TAC THEN NTB_LEVEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The I*_n subprocedure at every level n >= 1.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* NTC_DIV2_CONV evaluates x DIV 2 for x linear in variables with even       *)
(* coefficients, e.g. (2 * j + 5) DIV 2 = j + 2.                             *)
(* ------------------------------------------------------------------------- *)

let NTC_DIV2_CONV =
  let add_tm = `(+):num->num->num` and mul_tm = `( * ):num->num->num` in
  let rec lin tm =
    if is_numeral tm then [],dest_small_numeral tm else
    match tm with
      Comb(Comb(Const("+",_),x),y) ->
        let (cx,nx) = lin x and (cy,ny) = lin y in
        itlist (fun (v,a) acc ->
          try let b = assoc v acc in
              (v,a + b)::filter (fun (w,_) -> w <> v) acc
          with Failure _ -> (v,a)::acc) cx cy,nx + ny
    | Comb(Comb(Const("*",_),x),y) when is_numeral x ->
        let c = dest_small_numeral x and (cy,ny) = lin y in
        map (fun (v,a) -> v,c * a) cy,c * ny
    | Comb(Comb(Const("*",_),x),y) when is_numeral y ->
        let c = dest_small_numeral y and (cx,nx) = lin x in
        map (fun (v,a) -> v,c * a) cx,c * nx
    | Var(_,_) -> [tm,1],0
    | _ -> failwith "NTC_DIV2_CONV: not linear" in
  let mk_lin cs n =
    let mk_term (v,a) =
      if a = 1 then v else mk_comb(mk_comb(mul_tm,mk_small_numeral a),v) in
    let ts = map mk_term (filter (fun (_,a) -> a <> 0) cs) in
    let ts' = if n = 0 && ts <> [] then ts else ts @ [mk_small_numeral n] in
    end_itlist (fun s t -> mk_comb(mk_comb(add_tm,s),t)) ts' in
  fun tm ->
    match tm with
      Comb(Comb(Const("DIV",_),x),two) when two = `2` ->
        let (cs,n) = lin x in
        if exists (fun (_,a) -> a mod 2 <> 0) cs
        then failwith "NTC_DIV2_CONV: odd coefficient" else
        let v = mk_lin (map (fun (w,a) -> w,a / 2) cs) (n / 2) in
        let r = mk_small_numeral(n mod 2) in
        MP (SPECL [x; `2`; v; r] DIV_UNIQ)
           (ARITH_RULE(mk_conj(mk_eq(x,mk_comb(mk_comb(add_tm,
              mk_comb(mk_comb(mul_tm,v),`2`)),r)),
              mk_comb(mk_comb(`(<):num->num->bool`,r),`2`))))
    | _ -> failwith "NTC_DIV2_CONV";;

(* ------------------------------------------------------------------------- *)
(* NTC_PMULT_RULE ctx hth ths l tm proves |- nf_pmult k P l tm for a ring    *)
(* polynomial tm over k, given hth = |- number_field k /\                    *)
(* prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}), facts ths of the *)
(* form |- nf_pmult k P m v or |- nf_pint k P v for the atoms v (any level   *)
(* terms m, such as j + 2 or (n + 3) DIV 2) and arithmetic facts ctx (such   *)
(* as |- 1 <= j) used by ARITH_RULE to compare levels. Sums are proved at    *)
(* level l, products and powers (also with symbolic exponents) from the      *)
(* levels of their factors; a sum inside a product gets the smaller level of *)
(* its summands, which must be comparable. Whole subterms are looked up      *)
(* among the facts first.                                                    *)
(* ------------------------------------------------------------------------- *)

let NTC_PMULT_RULE =
  let lev th = rand(rator(concl th)) in
  let le_tm = `(<=):num->num->bool` in
  fun ctx hth ths ->
    let hyps = CONJUNCTS hth in
    let k = rand(concl(el 0 hyps)) in
    let pp = lhand(rand(concl(el 2 hyps))) in
    let mp th ants = MP th (end_itlist CONJ (hyps @ ants)) in
    let le_th a b =
      let tm = mk_comb(mk_comb(le_tm,a),b) in
      let eq = DEPTH_CONV NTC_DIV2_CONV tm in
      let tm' = rand(concl eq) in
      EQ_MP (SYM eq)
       (if ctx = [] then ARITH_RULE tm' else
        MP (ARITH_RULE(mk_imp(list_mk_conj(map concl ctx),tm')))
           (end_itlist CONJ ctx)) in
    let to_pmult th =
      if can (term_match [] `nf_pint (k:A ring) P x`) (concl th)
      then EQ_MP (SYM(PART_MATCH rand NF_PMULT_0 (concl th))) th
      else th in
    let ths' = map to_pmult ths in
    let facts = itlist (fun th acc ->
      let v = rand(concl th) in
      try let th0 = assoc v acc in
          if can (le_th (lev th0)) (lev th)
          then (v,th)::filter (fun (w,_) -> w <> v) acc else acc
      with Failure _ -> (v,th)::acc) (rev ths') [] in
    let fact tm = assoc tm facts in
    let lower th l =
      if lev th = l then th else
      MP (ISPECL [k; pp; l; lev th; rand(concl th)] NF_PMULT_MONO)
         (CONJ (le_th l (lev th)) th) in
    let is0 t =
      match t with Comb(Const("ring_0",_),r) -> r = k | _ -> false in
    let rec best tm =
      try fact tm with Failure _ ->
      match tm with
        Comb(Comb(Const("ring_of_num",_),r),n) when r = k ->
          MP (ISPECL [k; pp; n] NF_PMULT_NUM) hth
      | Comb(Const("ring_1",_),r) when r = k ->
          CONV_RULE (RAND_CONV(REWRITE_CONV[RING_OF_NUM_1]))
                    (MP (ISPECL [k; pp; `1`] NF_PMULT_NUM) hth)
      | Comb(Comb(Const("ring_neg",_),r),x) when r = k ->
          MATCH_MP NF_PMULT_NEG (best x)
      | Comb(Comb(Comb(Const("ring_mul",_),r),x),y) when r = k ->
          let thx = best x and thy = best y in
          mp (ISPECL [k; pp; lev thx; lev thy; x; y] NF_PMULT_MUL) [thx; thy]
      | Comb(Comb(Comb(Const("ring_pow",_),r),x),n) when r = k ->
          let thx = best x in
          mp (ISPECL [k; pp; lev thx; x; n] NF_PMULT_POW) [thx]
      | Comb(Comb(Comb(Const("ring_add",_),r),x),y) when r = k ->
          bsum NF_PMULT_ADD x y
      | Comb(Comb(Comb(Const("ring_sub",_),r),x),y) when r = k ->
          bsum NF_PMULT_SUB x y
      | _ -> failwith ("NTC_PMULT_RULE: no fact for "^string_of_term tm)
    and bsum th2 x y =
      if is0 x then
        let thy = best y in
        let l = lev thy in
        mp (ISPECL [k; pp; l; x; y] th2)
           [ISPECL [k; pp; l] NF_PMULT_ZERO; thy]
      else if is0 y then
        let thx = best x in
        let l = lev thx in
        mp (ISPECL [k; pp; l; x; y] th2)
           [thx; ISPECL [k; pp; l] NF_PMULT_ZERO]
      else
      let thx = best x and thy = best y in
      let l = if can (le_th (lev thx)) (lev thy) then lev thx
              else if can (le_th (lev thy)) (lev thx) then lev thy
              else failwith "NTC_PMULT_RULE: incomparable levels" in
      mp (ISPECL [k; pp; l; x; y] th2) [lower thx l; lower thy l]
    and at l tm =
      try lower (fact tm) l with Failure _ ->
      match tm with
        Comb(Const("ring_0",_),r) when r = k ->
          ISPECL [k; pp; l] NF_PMULT_ZERO
      | Comb(Comb(Const("ring_neg",_),r),x) when r = k ->
          MATCH_MP NF_PMULT_NEG (at l x)
      | Comb(Comb(Comb(Const("ring_add",_),r),x),y) when r = k ->
          mp (ISPECL [k; pp; l; x; y] NF_PMULT_ADD) [at l x; at l y]
      | Comb(Comb(Comb(Const("ring_sub",_),r),x),y) when r = k ->
          mp (ISPECL [k; pp; l; x; y] NF_PMULT_SUB) [at l x; at l y]
      | _ -> lower (best tm) l in
    at;;

let NTC_PMULT_TAC ctx hth ths : tactic =
  fun (asl,w as gl) ->
    let l = rand(rator w) and tm = rand w in
    ACCEPT_TAC(NTC_PMULT_RULE ctx hth ths l tm) gl;;

(* The same with the standing hypotheses, the atom facts and the arithmetic  *)
(* facts (inequalities between natural numbers) taken from the assumptions; *)
(* a goal nf_pint k P tm is first turned into nf_pmult k P 0 tm.             *)

let NTC_PMULT_ASM_TAC : tactic =
  let pint_th = GSYM NF_PMULT_0 in
  let isfact th =
    can (term_match [] `nf_pmult (k:A ring) P n x`) (concl th) ||
    can (term_match [] `nf_pint (k:A ring) P x`) (concl th) in
  let isctx th =
    let c = concl th in
    (is_binary "<=" c || is_binary "<" c) && type_of(lhand c) = `:num` in
  let main : tactic =
    fun (asl,w as gl) ->
      let ths = map snd asl in
      NTC_PMULT_TAC (filter isctx ths) (NFR_HYPS asl) (filter isfact ths) gl in
  fun (asl,w as gl) ->
    if can (term_match [] `nf_pint (k:A ring) P x`) w
    then (GEN_REWRITE_TAC I [pint_th] THEN main) gl
    else main gl;;

(* ------------------------------------------------------------------------- *)
(* NTC_EXPAND_RULE ths tm proves |- tm = tm' for a ring polynomial tm over   *)
(* k, with tm' the expanded sum of monomials (integer coefficients, like     *)
(* terms collected), by RING_RULE; ths are carrier facts for the atoms.      *)
(* NTC_PMULT_POLY_TAC expands the polynomial of a goal nf_pmult k P l tm,    *)
(* with the carrier facts from the assumptions, and calls NTC_PMULT_ASM_TAC: *)
(* for levels that need cancellations.                                       *)
(* ------------------------------------------------------------------------- *)

let NTC_EXPAND_RULE =
  let rec padd p q =
    match p,q with
      [],_ -> q
    | _,[] -> p
    | (m1,c1)::p',(m2,c2)::q' ->
        let c = compare m1 m2 in
        if c = 0 then
          let s = c1 + c2 in
          if s = 0 then padd p' q' else (m1,s)::padd p' q'
        else if c < 0 then (m1,c1)::padd p' q
        else (m2,c2)::padd p q' in
  let pneg p = map (fun (m,c) -> (m,-c)) p in
  let rec mmul m1 m2 =
    match m1,m2 with
      [],_ -> m2
    | _,[] -> m1
    | (a1,e1)::m1',(a2,e2)::m2' ->
        let c = compare a1 a2 in
        if c = 0 then (a1,e1 + e2)::mmul m1' m2'
        else if c < 0 then (a1,e1)::mmul m1' m2
        else (a2,e2)::mmul m1 m2' in
  let pmul p q =
    itlist (fun (m1,c1) acc ->
      itlist (fun (m2,c2) acc' -> padd [mmul m1 m2,c1 * c2] acc') q acc)
    p [] in
  let rec ppow p n = if n = 0 then [[],1] else pmul p (ppow p (n - 1)) in
  let rec poly k tm =
    match tm with
      Comb(Comb(Comb(Const("ring_add",_),r),x),y) when r = k ->
        padd (poly k x) (poly k y)
    | Comb(Comb(Comb(Const("ring_sub",_),r),x),y) when r = k ->
        padd (poly k x) (pneg(poly k y))
    | Comb(Comb(Const("ring_neg",_),r),x) when r = k -> pneg(poly k x)
    | Comb(Comb(Comb(Const("ring_mul",_),r),x),y) when r = k ->
        pmul (poly k x) (poly k y)
    | Comb(Comb(Comb(Const("ring_pow",_),r),x),n)
        when r = k && is_numeral n ->
        ppow (poly k x) (dest_small_numeral n)
    | Comb(Comb(Const("ring_of_num",_),r),n) when r = k && is_numeral n ->
        let c = dest_small_numeral n in if c = 0 then [] else [[],c]
    | Comb(Const("ring_0",_),r) when r = k -> []
    | Comb(Const("ring_1",_),r) when r = k -> [[],1]
    | _ -> [[tm,1],1] in
  let term_of k p =
    let mk2 c x y = list_mk_icomb c [k;x;y] in
    let num c = list_mk_icomb "ring_of_num" [k; mk_small_numeral c] in
    let atom (a,e) =
      if e = 1 then a else list_mk_icomb "ring_pow" [k;a;mk_small_numeral e] in
    let mono m = end_itlist (mk2 "ring_mul") (map atom m) in
    let mterm (m,c) =
      if m = [] then num c else if c = 1 then mono m
      else mk2 "ring_mul" (num c) (mono m) in
    match p with
      [] -> list_mk_icomb "ring_0" [k]
    | (m,c)::rest ->
        let t0 = if c > 0 then mterm (m,c)
                 else list_mk_icomb "ring_neg" [k; mterm (m,-c)] in
        List.fold_left (fun acc (m,c) ->
          if c > 0 then mk2 "ring_add" acc (mterm (m,c))
          else mk2 "ring_sub" acc (mterm (m,-c))) t0 rest in
  let rec prove_conj ths tm =
    if is_conj tm
    then CONJ (prove_conj ths (lhand tm)) (prove_conj ths (rand tm))
    else try find (fun th -> concl th = tm) ths
         with Failure _ ->
           failwith ("NTC_EXPAND_RULE: no carrier fact "^string_of_term tm) in
  fun ths tm ->
    let k = match strip_comb tm with
              Const(_,_),(r::_) -> r
            | _ -> failwith "NTC_EXPAND_RULE: not a ring term" in
    let tm' = term_of k (poly k tm) in
    let th = RING_RULE(mk_eq(tm,tm')) in
    if is_imp(concl th) then MP th (prove_conj ths (lhand(concl th)))
    else th;;

let NTC_CARRIER_FACTS (asl:(string*thm)list) =
  let ths = map snd asl in
  filter (fun th -> can (term_match [] `(x:A) IN ring_carrier r`) (concl th))
         ths @
  mapfilter (MATCH_MP NFF_PINT_CARRIER) ths @
  mapfilter (MATCH_MP NFF_PMULT_CARRIER) ths;;

let NTC_PMULT_POLY_TAC : tactic =
  fun (asl,w as gl) ->
    let th = NTC_EXPAND_RULE (NTC_CARRIER_FACTS asl) (rand w) in
    (SUBST1_TAC th THEN NTC_PMULT_ASM_TAC) gl;;

let NTC_ARITH_TAC = CONV_TAC(DEPTH_CONV NTC_DIV2_CONV) THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The normal form and the test at even and odd levels.                      *)
(* ------------------------------------------------------------------------- *)

let NTC_ISTAR_EVEN = prove
 (`!k:A ring P j a1 a2 a3 a4 a6.
        nf_tate_istar k P (2 * j) (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 a1 /\ nf_pmult k P 1 a2 /\ ~nf_pmult k P 2 a2 /\
        nf_pmult k P (j + 2) a3 /\ nf_pmult k P (j + 2) a4 /\
        nf_pmult k P (2 * j + 3) a6`,
  REWRITE_TAC[nf_tate_istar; ARITH_RULE
   `(2 * j + 4) DIV 2 = j + 2 /\ (2 * j + 5) DIV 2 = j + 2`]);;

let NTC_ISTAR_ODD = prove
 (`!k:A ring P j a1 a2 a3 a4 a6.
        nf_tate_istar k P (2 * j + 1) (a1,a2,a3,a4,a6) <=>
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P 1 a1 /\ nf_pmult k P 1 a2 /\ ~nf_pmult k P 2 a2 /\
        nf_pmult k P (j + 2) a3 /\ nf_pmult k P (j + 3) a4 /\
        nf_pmult k P (2 * j + 4) a6`,
  REWRITE_TAC[nf_tate_istar; ARITH_RULE
   `((2 * j + 1) + 4) DIV 2 = j + 2 /\ ((2 * j + 1) + 5) DIV 2 = j + 3 /\
    (2 * j + 1) + 3 = 2 * j + 4`]);;

let NTC_DBL_EVEN = prove
 (`!k:A ring P j a1 a2 a3 a4 a6.
        nf_tate_istar_dbl k P (2 * j) (a1,a2,a3,a4,a6) <=>
        nf_pmult k P (2 * j + 5)
          (ring_sub k (ring_pow k a4 2)
                      (ring_mul k (ring_of_num k 4) (ring_mul k a2 a6)))`,
  REWRITE_TAC[nf_tate_istar_dbl; ODD_MULT; ARITH_ODD]);;

let NTC_DBL_ODD = prove
 (`!k:A ring P j a1 a2 a3 a4 a6.
        nf_tate_istar_dbl k P (2 * j + 1) (a1,a2,a3,a4,a6) <=>
        nf_pmult k P (2 * j + 5)
          (ring_add k (ring_pow k a3 2) (ring_mul k (ring_of_num k 4) a6))`,
  REWRITE_TAC[nf_tate_istar_dbl; ODD_ADD; ODD_MULT; ARITH_ODD] THEN
  REWRITE_TAC[ARITH_RULE `(2 * j + 1) + 4 = 2 * j + 5`]);;

(* ------------------------------------------------------------------------- *)
(* Valuation facts: roots of powers, cancelling an element of valuation 1,   *)
(* congruences up to a unit factor, and powers of a uniformizer.             *)
(* ------------------------------------------------------------------------- *)

let NTC_PMULT_POW_ROOT = prove
 (`!k:A ring P e j l x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(e = 0) /\ e * j + 1 <= l /\ x IN ring_carrier k /\
        nf_pmult k P l (ring_pow k x e)
        ==> nf_pmult k P (j + 1) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  SUBGOAL_THEN `~(ring_pow k x e:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  UNDISCH_TAC `nf_pmult k P l (ring_pow k x e:A)` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_POW; NUMBER_FIELD_VALUATION_POW] THEN
  ABBREV_TAC `v = dedekind_valuation (ring_of_integers k,k) I P (x:A)` THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&e * v <= &e * &j:int` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_POS] THEN
    UNDISCH_TAC `v < &(j + 1):int` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&l <= &e * v:int` THEN UNDISCH_TAC `e * j + 1 <= l` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

let NTC_PMULT_UNIT_CANCEL = prove
 (`!k:A ring P n a x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P 1 a /\ ~nf_pmult k P 2 a /\ x IN ring_carrier k /\
        nf_pmult k P (n + 1) (ring_mul k a x)
        ==> nf_pmult k P n x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[NFF_PMULT_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `a:A = ring_0 k` THENL
   [ASM_MESON_TAC[NF_PMULT_ZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  SUBGOAL_THEN `~(ring_mul k a x:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`nf_pmult k P 1 (a:A)`; `~nf_pmult k P 2 (a:A)`;
    `nf_pmult k P (n + 1) (ring_mul k a x:A)`] THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL; NUMBER_FIELD_VALUATION_MUL] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let NTC_UNIFORMIZER = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?w. w IN ring_carrier k /\ ~(w = ring_0 k) /\
                dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
                nf_pmult k P 1 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:A` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC NFF_PINT_CARRIER THEN EXISTS_TAC `P:A->bool` THEN
    MATCH_MP_TAC NF_PINT_INTEGER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; INT_LE_REFL]);;

let NTC_UNIF_CANCEL = prove
 (`!k:A ring P w m l z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P w = &1 /\
        z IN ring_carrier k /\
        nf_pmult k P (m + l) (ring_mul k (ring_pow k w m) z)
        ==> nf_pmult k P l z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `z:A = ring_0 k` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  SUBGOAL_THEN `ring_pow k w m IN ring_carrier k /\
                ~(ring_pow k w m:A = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k (ring_pow k w m) z:A = ring_0 k)` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  UNDISCH_TAC `nf_pmult k P (m + l) (ring_mul k (ring_pow k w m) z:A)` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL; NUMBER_FIELD_VALUATION_MUL;
               NUMBER_FIELD_VALUATION_POW] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* Exponents in terms of a power w^(j+1) or w^(j+2).                         *)

let NTC_POW_SPLIT = prove
 (`!r x:A j.
        x IN ring_carrier r
        ==> ring_pow r x 1 = x /\
            ring_pow r x (j + 2) = ring_mul r x (ring_pow r x (j + 1)) /\
            ring_pow r x (2 * j + 3) =
            ring_mul r x (ring_pow r (ring_pow r x (j + 1)) 2) /\
            ring_pow r x (2 * j + 4) =
            ring_mul r (ring_pow r x 2)
                       (ring_pow r (ring_pow r x (j + 1)) 2) /\
            ring_pow r x (2 * j + 4) = ring_pow r (ring_pow r x (j + 2)) 2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_1; RING_POW_POW; GSYM RING_POW_ADD;
               GSYM(CONJUNCT2 ring_pow)] THEN
  REWRITE_TAC[ADD1] THEN REPEAT CONJ_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The equations of a change of variables, and the changes (1,r,0,0) and     *)
(* (1,0,0,t) explicitly.                                                     *)
(* ------------------------------------------------------------------------- *)

let NTC_COV_EQS = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ring_mul k u b1 = ring_add k a1 (ring_mul k (ring_of_num k 2) s) /\
            ring_mul k (ring_pow k u 2) b2 =
            ring_sub k
             (ring_add k (ring_sub k a2 (ring_mul k s a1))
                         (ring_mul k (ring_of_num k 3) r))
             (ring_pow k s 2) /\
            ring_mul k (ring_pow k u 3) b3 =
            ring_add k (ring_add k a3 (ring_mul k r a1))
                       (ring_mul k (ring_of_num k 2) t) /\
            ring_mul k (ring_pow k u 4) b4 =
            ring_sub k
             (ring_add k
               (ring_sub k
                 (ring_add k (ring_sub k a4 (ring_mul k s a3))
                             (ring_mul k (ring_of_num k 2)
                                         (ring_mul k r a2)))
                 (ring_mul k (ring_add k t (ring_mul k r s)) a1))
               (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
             (ring_mul k (ring_of_num k 2) (ring_mul k s t)) /\
            ring_mul k (ring_pow k u 6) b6 =
            ring_sub k
             (ring_sub k
               (ring_sub k
                 (ring_add k
                   (ring_add k (ring_add k a6 (ring_mul k r a4))
                               (ring_mul k (ring_pow k r 2) a2))
                   (ring_pow k r 3))
                 (ring_mul k t a3))
               (ring_pow k t 2))
             (ring_mul k r (ring_mul k t a1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pcov] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`] NF_EC_COV_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`] NF_EC_COV_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[]);;

let NTC_COV_R = prove
 (`!k:A ring a1 a2 a3 a4 a6 r.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ r IN ring_carrier k
        ==> ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,ring_0 k,ring_0 k) =
            (k,a1,ring_add k a2 (ring_mul k (ring_of_num k 3) r),
             ring_add k a3 (ring_mul k r a1),
             ring_add k
              (ring_add k a4 (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
              (ring_mul k (ring_of_num k 3) (ring_pow k r 2)),
             ring_add k
              (ring_add k (ring_add k a6 (ring_mul k r a4))
                          (ring_mul k (ring_pow k r 2) a2))
              (ring_pow k r 3))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; PAIR_EQ; RING_POW_ONE; ring_div; RING_INV_1] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let NTC_COV_T = prove
 (`!k:A ring a1 a2 a3 a4 a6 t.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ t IN ring_carrier k
        ==> ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,ring_0 k,ring_0 k,t) =
            (k,a1,a2,ring_add k a3 (ring_mul k (ring_of_num k 2) t),
             ring_sub k a4 (ring_mul k t a1),
             ring_sub k (ring_sub k a6 (ring_mul k t a3)) (ring_pow k t 2))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; PAIR_EQ; RING_POW_ONE; ring_div; RING_INV_1] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Nesting of the levels, the step-6 normal form and the discriminant.       *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_ISTAR_SUC = prove
 (`!k:A ring P n a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\
        nf_tate_istar k P (n + 1) (a1,a2,a3,a4,a6)
        ==> nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
            nf_tate_istar_dbl k P n (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
   (SPEC `n:num` TNC_EVEN_ODD_CASES) THEN
  REWRITE_TAC[ARITH_RULE `(2 * j + 1) + 1 = 2 * (j + 1)`] THEN
  REWRITE_TAC[NTC_ISTAR_EVEN; NTC_ISTAR_ODD; NTC_DBL_EVEN; NTC_DBL_ODD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  NTC_PMULT_ASM_TAC);;

let NF_TATE_ISTAR_MONO = prove
 (`!k:A ring P m n a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= m /\ m <= n /\
        nf_tate_istar k P n (a1,a2,a3,a4,a6)
        ==> nf_tate_istar k P m (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_tate_istar] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NTC_PMULT_ASM_TAC);;

let NF_TATE_ISTAR_SF6 = prove
 (`!k:A ring P n a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\ nf_tate_istar k P n (a1,a2,a3,a4,a6)
        ==> nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
            nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nf_tate_istar; nf_tate_sf6; nf_tate_pdisc; nf_cubic_disc] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  NTC_PMULT_ASM_TAC);;

let NF_TATE_ISTAR_DISC = prove
 (`!k:A ring P n a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_istar k P n (a1,a2,a3,a4,a6)
        ==> nf_pmult k P (n + 6) (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
   (SPEC `n:num` TNC_EVEN_ODD_CASES) THEN
  REWRITE_TAC[NTC_ISTAR_EVEN; NTC_ISTAR_ODD] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  NTC_PMULT_ASM_TAC);;

let NTC_ISTAR_PRED = prove
 (`!k:A ring P n a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\
        nf_tate_istar k P (n + 1) (a1,a2,a3,a4,a6)
        ==> nf_tate_istar k P n (a1,a2,a3,a4,a6)`,
  SIMP_TAC[NF_TATE_ISTAR_SUC]);;

(* ------------------------------------------------------------------------- *)
(* Shapes of the changes of variables, by induction on the level. At n = 1   *)
(* the sf6 shape gives P | r, and r^3 = r E4 - 2 E6 (from the a4 and a6      *)
(* equations) gives P^2 | r. From odd n the a6 equation gives                *)
(* P^(2e+1) | t^2 with e = (n+3)/2; from even n = 2j it gives                *)
(* P^(2j+4) | a2 r^2.                                                        *)
(* ------------------------------------------------------------------------- *)

let NTC_ISTAR_SHAPE_1 = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_tate_istar k P 1 (a1,a2,a3,a4,a6) /\
        nf_tate_istar k P 1 (b1,b2,b3,b4,b6)
        ==> nf_pmult k P 1 s /\ nf_pmult k P 2 r /\ nf_pmult k P 2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] NF_TATE_ISTAR_SF6) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`] NF_TATE_ISTAR_SF6) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`] NF_TATE_SF6_SHAPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[nf_tate_istar]) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`] NTC_COV_EQS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[nf_pcov]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `nf_pmult k P 4 (ring_pow k r 3:A)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow k r 3:A =
      ring_sub k
       (ring_mul k r
         (ring_add k
           (ring_add k
             (ring_add k (ring_sub k (ring_mul k (ring_pow k u 4) b4) a4)
                         (ring_mul k s a3))
             (ring_mul k (ring_add k t (ring_mul k r s)) a1))
           (ring_mul k (ring_of_num k 2) (ring_mul k s t))))
       (ring_mul k (ring_of_num k 2)
         (ring_add k
           (ring_add k
             (ring_add k
               (ring_sub k (ring_sub k (ring_mul k (ring_pow k u 6) b6) a6)
                           (ring_mul k r a4))
               (ring_mul k t a3))
             (ring_pow k t 2))
           (ring_mul k r (ring_mul k t a1))))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      NTC_PMULT_ASM_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `3`; `1`; `4`; `r:A`]
    NTC_PMULT_POW_ROOT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let NTC_ISTAR_SHAPE_STEP = prove
 (`!k:A ring P n a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_tate_istar k P (n + 1) (a1,a2,a3,a4,a6) /\
        nf_tate_istar k P (n + 1) (b1,b2,b3,b4,b6) /\
        nf_pmult k P 1 s /\ nf_pmult k P ((n + 3) DIV 2) r /\
        nf_pmult k P ((n + 4) DIV 2) t
        ==> nf_pmult k P ((n + 4) DIV 2) r /\ nf_pmult k P ((n + 5) DIV 2) t`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
   (SPEC `n:num` TNC_EVEN_ODD_CASES) THEN
  REWRITE_TAC[ARITH_RULE `(2 * j + 1) + 1 = 2 * (j + 1)`] THEN
  REWRITE_TAC[NTC_ISTAR_EVEN; NTC_ISTAR_ODD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`] NTC_COV_EQS) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[nf_pcov]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  NFR_CARRIER_TAC THEN
  (* Four goals: r and t for n = 2 j, then r and t for n = 2 j + 1. *)
  CONJ_TAC THENL
   [SUBGOAL_THEN `nf_pmult k P (2 * j + 4) (ring_mul k a2 (ring_pow k r 2):A)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k a2 (ring_pow k r 2):A =
        ring_add k
         (ring_add k
           (ring_add k
             (ring_sub k
               (ring_sub k (ring_sub k (ring_mul k (ring_pow k u 6) b6) a6)
                           (ring_mul k r a4))
               (ring_pow k r 3))
             (ring_mul k t a3))
           (ring_pow k t 2))
         (ring_mul k r (ring_mul k t a1))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        RING_TAC;
        NTC_PMULT_ASM_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `2 * j + 3`; `a2:A`;
                   `ring_pow k r 2:A`] NTC_PMULT_UNIT_CANCEL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; ARITH_RULE `(2 * j + 3) + 1 = 2 * j + 4`];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `2`; `(2 * j + 3) DIV 2`;
                   `2 * j + 3`; `r:A`] NTC_PMULT_POW_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ] THEN NTC_ARITH_TAC; DISCH_TAC] THEN
    NTC_PMULT_ASM_TAC;
    NTC_PMULT_ASM_TAC;
    NTC_PMULT_ASM_TAC;
    SUBGOAL_THEN `nf_pmult k P (2 * j + 5) (ring_pow k t 2:A)` ASSUME_TAC
    THENL
     [SUBGOAL_THEN
       `ring_pow k t 2:A =
        ring_sub k
         (ring_sub k
           (ring_sub k
             (ring_add k
               (ring_add k (ring_add k a6 (ring_mul k r a4))
                           (ring_mul k (ring_pow k r 2) a2))
               (ring_pow k r 3))
             (ring_mul k t a3))
           (ring_mul k r (ring_mul k t a1)))
         (ring_mul k (ring_pow k u 6) b6)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        RING_TAC;
        NTC_PMULT_ASM_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `2`; `((2 * j + 1) + 4) DIV 2`;
                   `2 * j + 5`; `t:A`] NTC_PMULT_POW_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ] THEN NTC_ARITH_TAC; DISCH_TAC] THEN
    NTC_PMULT_ASM_TAC]);;

let NF_TATE_ISTAR_SHAPE = prove
 (`!k:A ring P n a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
        nf_tate_istar k P n (b1,b2,b3,b4,b6)
        ==> nf_pmult k P 1 s /\ nf_pmult k P ((n + 3) DIV 2) r /\
            nf_pmult k P ((n + 4) DIV 2) t`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ARITH_RULE `~(1 <= 0)`]; ALL_TAC] THEN
  REWRITE_TAC[ADD1; ARITH_RULE
   `(n + 1) + 3 = n + 4 /\ (n + 1) + 4 = n + 5`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC NTC_ISTAR_SHAPE_1 THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`;
                          `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nf_tate_istar (k:A ring) P n (a1,a2,a3,a4,a6) /\
                nf_tate_istar k P n (b1,b2,b3,b4,b6)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NTC_ISTAR_PRED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NTC_ISTAR_SHAPE_STEP THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`;
                        `s:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Invariance of the test: u^8 (resp. u^6) times the test polynomial of the  *)
(* new model minus the old one is a polynomial in the a_i, r, s, t whose     *)
(* monomials all reach the level of the test.                                *)
(* ------------------------------------------------------------------------- *)

let NTC_SCALE_EVEN = prove
 (`!r u b2 b4 b6:A.
        u IN ring_carrier r /\ b2 IN ring_carrier r /\ b4 IN ring_carrier r /\
        b6 IN ring_carrier r
        ==> ring_mul r (ring_pow r u 8)
             (ring_sub r (ring_pow r b4 2)
                         (ring_mul r (ring_of_num r 4) (ring_mul r b2 b6))) =
            ring_sub r (ring_pow r (ring_mul r (ring_pow r u 4) b4) 2)
             (ring_mul r (ring_of_num r 4)
               (ring_mul r (ring_mul r (ring_pow r u 2) b2)
                           (ring_mul r (ring_pow r u 6) b6)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NTC_SCALE_ODD = prove
 (`!r u b3 b6:A.
        u IN ring_carrier r /\ b3 IN ring_carrier r /\ b6 IN ring_carrier r
        ==> ring_mul r (ring_pow r u 6)
             (ring_add r (ring_pow r b3 2) (ring_mul r (ring_of_num r 4) b6)) =
            ring_add r (ring_pow r (ring_mul r (ring_pow r u 3) b3) 2)
             (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r u 6) b6))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NF_TATE_ISTAR_INVARIANT = prove
 (`!k:A ring P n a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
        (k,b1,b2,b3,b4,b6) /\
        nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
        nf_tate_istar k P n (b1,b2,b3,b4,b6)
        ==> (nf_tate_istar_dbl k P n (a1,a2,a3,a4,a6) <=>
             nf_tate_istar_dbl k P n (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`] NF_TATE_ISTAR_SHAPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`] NTC_COV_EQS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `nf_tate_istar k P n (a1:A,a2,a3,a4,a6)` THEN
    SIMP_TAC[nf_tate_istar];
    STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[nf_pcov]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
   (SPEC `n:num` TNC_EVEN_ODD_CASES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NTC_ISTAR_EVEN; NTC_ISTAR_ODD]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  NFR_CARRIER_TAC THEN
  REWRITE_TAC[NTC_DBL_EVEN; NTC_DBL_ODD] THEN
  MATCH_MP_TAC NTA_PMULT_UNIT_EQ THENL
   [EXISTS_TAC `8`; EXISTS_TAC `6`] THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  ASM_SIMP_TAC[NTC_SCALE_EVEN; NTC_SCALE_ODD] THEN
  NTC_PMULT_POLY_TAC);;

(* ------------------------------------------------------------------------- *)
(* From level n to n + 1, with a uniformizer w: for n = 2j, r = w^(j+1) x    *)
(* with x a double root mod P of A X^2 + B X + C, where a2 = w A,            *)
(* a4 = w^(j+2) B, a6 = w^(2j+3) C; for n = 2j + 1, t = w^(j+2) y with y a   *)
(* double root mod P of Y^2 + B Y - C, where a3 = w^(j+2) B,                 *)
(* a6 = w^(2j+4) C.                                                          *)
(* ------------------------------------------------------------------------- *)

let NTC_NORM_EVEN = prove
 (`!k:A ring P j a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= j /\
        nf_tate_istar k P (2 * j) (a1,a2,a3,a4,a6) /\
        nf_tate_istar_dbl k P (2 * j) (a1,a2,a3,a4,a6)
        ==> ?r t b1 b2 b3 b4 b6.
                nf_pcov k P (ring_1 k,r,ring_0 k,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,ring_0 k,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_istar k P (2 * j + 1) (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NTC_ISTAR_EVEN; NTC_DBL_EVEN] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NTC_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:num` o MATCH_MP NTC_POW_SPLIT o
    check ((=) `(w:A) IN ring_carrier k` o concl)) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `1`; `a2:A`]
      NTA_PMULT_DIV) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `j + 2`; `a4:A`]
      NTA_PMULT_DIV) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `2 * j + 3`; `a6:A`]
      NTA_PMULT_DIV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "split4" (el 3 ths)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eC" o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eB" o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eA" o SYM))) THEN
  NFR_CARRIER_TAC THEN
  (* The test after scaling, and A a P-unit. *)
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_sub k (ring_pow k B 2)
                 (ring_mul k (ring_of_num k 4) (ring_mul k A C)):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NTC_UNIF_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`w:A`; `2 * j + 4`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY RING_CARRIER_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k w (2 * j + 4))
       (ring_sub k (ring_pow k B 2)
                   (ring_mul k (ring_of_num k 4) (ring_mul k A C))):A =
      ring_sub k (ring_pow k a4 2)
                 (ring_mul k (ring_of_num k 4) (ring_mul k a2 a6))`
    SUBST1_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s (SUBST1_TAC o SYM))
       ["eA"; "eB"; "eC"] THEN
      USE_THEN "split4" SUBST1_TAC THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      REWRITE_TAC[ARITH_RULE `(2 * j + 4) + 1 = 2 * j + 5`] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~nf_pmult k P 1 (A:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~nf_pmult k P 2 (a2:A)` THEN
    REWRITE_TAC[] THEN USE_THEN "eA" (SUBST1_TAC o SYM) THEN
    NTC_PMULT_ASM_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `A:A`; `B:A`; `C:A`]
    NF_QUAD_ROOT_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  NFR_CARRIER_TAC THEN
  ABBREV_TAC `r = ring_mul k (ring_pow k w (j + 1)) (x:A)` THEN
  SUBGOAL_THEN `nf_pmult k P (j + 1) (r:A) /\ (r:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN CONJ_TAC THENL
     [NTC_PMULT_ASM_TAC; RING_CARRIER_TAC];
    ALL_TAC] THEN
  (* The new coefficients b2, b4 and b6. *)
  SUBGOAL_THEN
   `~nf_pmult k P 2 (ring_add k a2 (ring_mul k (ring_of_num k 3) r):A)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~nf_pmult k P 2 (a2:A)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `a2:A = ring_sub k (ring_add k a2 (ring_mul k (ring_of_num k 3) r))
                        (ring_mul k (ring_of_num k 3) r)`
    SUBST1_TAC THENL
     [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      NTC_PMULT_ASM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (j + 3)
     (ring_add k
       (ring_add k a4 (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
       (ring_mul k (ring_of_num k 3) (ring_pow k r 2)):A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add k
       (ring_add k a4 (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
       (ring_mul k (ring_of_num k 3) (ring_pow k r 2)):A =
      ring_add k
       (ring_mul k (ring_mul k w (ring_pow k w (j + 1)))
         (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k A x)) B))
       (ring_mul k (ring_of_num k 3) (ring_pow k r 2))`
    SUBST1_TAC THENL
     [EXPAND_TAC "r" THEN
      MAP_EVERY (fun s -> USE_THEN s (SUBST1_TAC o SYM)) ["eA"; "eB"] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      NTC_PMULT_ASM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * j + 4)
     (ring_add k
       (ring_add k (ring_add k a6 (ring_mul k r a4))
                   (ring_mul k (ring_pow k r 2) a2))
       (ring_pow k r 3):A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add k
       (ring_add k (ring_add k a6 (ring_mul k r a4))
                   (ring_mul k (ring_pow k r 2) a2))
       (ring_pow k r 3):A =
      ring_add k
       (ring_mul k (ring_mul k w (ring_pow k (ring_pow k w (j + 1)) 2))
         (ring_add k
           (ring_add k (ring_mul k A (ring_pow k x 2)) (ring_mul k B x)) C))
       (ring_pow k r 3)`
    SUBST1_TAC THENL
     [EXPAND_TAC "r" THEN
      MAP_EVERY (fun s -> USE_THEN s (SUBST1_TAC o SYM))
       ["eA"; "eB"; "eC"] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      NTC_PMULT_ASM_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`r:A`; `ring_0 k:A`; `a1:A`;
    `ring_add k a2 (ring_mul k (ring_of_num k 3) r):A`;
    `ring_add k a3 (ring_mul k r a1):A`;
    `ring_add k
      (ring_add k a4 (ring_mul k (ring_of_num k 2) (ring_mul k r a2)))
      (ring_mul k (ring_of_num k 3) (ring_pow k r 2)):A`;
    `ring_add k
      (ring_add k (ring_add k a6 (ring_mul k r a4))
                  (ring_mul k (ring_pow k r 2) a2))
      (ring_pow k r 3):A`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[nf_pcov] THEN REPEAT CONJ_TAC THEN
    ((MATCH_MP_TAC NFF_PMULT_NOT_ONE THEN ASM_REWRITE_TAC[]) ORELSE
     NTC_PMULT_ASM_TAC);
    MATCH_MP_TAC NTC_COV_R THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[NTC_ISTAR_ODD] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE NTC_PMULT_ASM_TAC)]);;

let NTC_NORM_ODD = prove
 (`!k:A ring P j a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_tate_istar k P (2 * j + 1) (a1,a2,a3,a4,a6) /\
        nf_tate_istar_dbl k P (2 * j + 1) (a1,a2,a3,a4,a6)
        ==> ?r t b1 b2 b3 b4 b6.
                nf_pcov k P (ring_1 k,r,ring_0 k,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,ring_0 k,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_istar k P ((2 * j + 1) + 1) (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NTC_ISTAR_ODD; NTC_DBL_ODD] THEN
  REWRITE_TAC[ARITH_RULE `(2 * j + 1) + 1 = 2 * (j + 1)`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NTC_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(LABEL_TAC "split5" o last o CONJUNCTS o SPEC `j:num` o
    MATCH_MP NTC_POW_SPLIT o check ((=) `(w:A) IN ring_carrier k` o concl))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `j + 2`; `a3:A`]
    NTA_PMULT_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `2 * j + 4`; `a6:A`]
    NTA_PMULT_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eC" o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eB" o SYM))) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_add k (ring_pow k B 2) (ring_mul k (ring_of_num k 4) C):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NTC_UNIF_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`w:A`; `2 * j + 4`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY RING_CARRIER_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k w (2 * j + 4))
       (ring_add k (ring_pow k B 2) (ring_mul k (ring_of_num k 4) C)):A =
      ring_add k (ring_pow k a3 2) (ring_mul k (ring_of_num k 4) a6)`
    SUBST1_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s (SUBST1_TAC o SYM)) ["eB"; "eC"] THEN
      USE_THEN "split5" SUBST1_TAC THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      REWRITE_TAC[ARITH_RULE `(2 * j + 4) + 1 = 2 * j + 5`] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `B:A`; `C:A`] NF_QUAD_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  NFR_CARRIER_TAC THEN
  ABBREV_TAC `t = ring_mul k (ring_pow k w (j + 2)) (y:A)` THEN
  SUBGOAL_THEN `nf_pmult k P (j + 2) (t:A) /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN CONJ_TAC THENL
     [NTC_PMULT_ASM_TAC; RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P ((j + 1) + 2)
     (ring_add k a3 (ring_mul k (ring_of_num k 2) t):A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add k a3 (ring_mul k (ring_of_num k 2) t):A =
      ring_mul k (ring_pow k w (j + 2))
       (ring_add k (ring_mul k (ring_of_num k 2) y) B)`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN USE_THEN "eB" (SUBST1_TAC o SYM) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      NTC_PMULT_ASM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * (j + 1) + 3)
     (ring_sub k (ring_sub k a6 (ring_mul k t a3)) (ring_pow k t 2):A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_sub k a6 (ring_mul k t a3)) (ring_pow k t 2):A =
      ring_neg k
       (ring_mul k (ring_pow k (ring_pow k w (j + 2)) 2)
         (ring_sub k (ring_add k (ring_pow k y 2) (ring_mul k B y)) C))`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      MAP_EVERY (fun s -> USE_THEN s (SUBST1_TAC o SYM)) ["eB"; "eC"] THEN
      USE_THEN "split5" SUBST1_TAC THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      NTC_PMULT_ASM_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_0 k:A`; `t:A`; `a1:A`; `a2:A`;
    `ring_add k a3 (ring_mul k (ring_of_num k 2) t):A`;
    `ring_sub k a4 (ring_mul k t a1):A`;
    `ring_sub k (ring_sub k a6 (ring_mul k t a3)) (ring_pow k t 2):A`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[nf_pcov] THEN REPEAT CONJ_TAC THEN
    ((MATCH_MP_TAC NFF_PMULT_NOT_ONE THEN ASM_REWRITE_TAC[]) ORELSE
     NTC_PMULT_ASM_TAC);
    MATCH_MP_TAC NTC_COV_T THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[NTC_ISTAR_EVEN] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE NTC_PMULT_ASM_TAC)]);;

let NF_TATE_NORM_ISTAR = prove
 (`!k:A ring P n a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\ nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
        nf_tate_istar_dbl k P n (a1,a2,a3,a4,a6)
        ==> ?r t b1 b2 b3 b4 b6.
                nf_pcov k P (ring_1 k,r,ring_0 k,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,ring_0 k,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_istar k P (n + 1) (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
   (SPEC `n:num` TNC_EVEN_ODD_CASES) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC NTC_NORM_EVEN THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `1 <= 2 * j` THEN ARITH_TAC;
    MATCH_MP_TAC NTC_NORM_ODD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Assembly: uniqueness of the type (by forward chaining over the pairs      *)
(* of types), existence and minimality of the stopping normal form, the      *)
(* type of a curve at P and the conductor exponent.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* NTS_PROP_TAC is TAS_PROP_TAC of tate.ml: it proves F from the assumptions *)
(* by forward chaining over literals. Assumptions are split into conjuncts;  *)
(* implications (also those quantified over num variables, instantiated with *)
(* the free num variables of the goal) are rules; a rule P ==> ~(X /\ Y) is  *)
(* used as P /\ X ==> ~Y, derived equivalences X <=> Y as X ==> Y and        *)
(* Y ==> X. It stops when some literal and its negation are both derived.   *)
(* ------------------------------------------------------------------------- *)

let NTS_PROP_TAC : tactic =
  let imp_neg_conj = TAUT `(p ==> ~(x /\ y)) ==> (p /\ x ==> ~y)` in
  let iff_imps = TAUT `(x <=> y) ==> (x ==> y) /\ (y ==> x)` in
  let neg_conj = TAUT `~(x /\ y) ==> (x ==> ~y)` in
  fun (asl,w as g) ->
    if not (w = `F`) then failwith "NTS_PROP_TAC" else
    let rec flatten th =
      let c = concl th in
      if is_conj c then flatten (CONJUNCT1 th) @ flatten (CONJUNCT2 th)
      else [th] in
    let ths0 = List.concat (map (flatten o snd) asl) in
    let numvars = setify Term.(<=) (filter (fun v -> type_of v = `:num`)
                                 (freesl (map concl ths0))) in
    let rec inst th =
      let c = concl th in
      if is_forall c then
        let v = fst(dest_forall c) in
        if type_of v = `:num`
        then List.concat (map (fun t -> inst (SPEC t th)) numvars)
        else []
      else [th] in
    let ths1 = List.concat (map inst ths0) in
    let rec norm th =
      let c = concl th in
      if is_imp c then
        let r = rand c in
        if is_neg r && is_conj (rand r)
        then norm (MATCH_MP imp_neg_conj th)
        else [th]
      else [] in
    let rules0 = List.concat (map norm ths1) in
    let facts0 = filter (fun th -> not (is_imp (concl th)) &&
                                   not (is_forall (concl th))) ths1 in
    let mem tm facts = exists (fun th -> aconv (concl th) tm) facts in
    let find_fact tm facts = find (fun th -> aconv (concl th) tm) facts in
    let contradiction facts =
      tryfind (fun th ->
        let c = concl th in
        if c = `F` then th
        else if is_neg c then MP (NOT_ELIM th) (find_fact (rand c) facts)
        else fail()) facts in
    let rec add_facts facts rules ths =
      match ths with
        [] -> facts,rules
      | th::rest ->
          let c = concl th in
          if is_conj c then add_facts facts rules
                              (CONJUNCT1 th :: CONJUNCT2 th :: rest)
          else if mem c facts then add_facts facts rules rest
          else if is_iff c then
            let th1,th2 = CONJ_PAIR (MATCH_MP iff_imps th) in
            add_facts (th::facts) (norm th1 @ norm th2 @ rules) rest
          else if is_imp c then add_facts facts (norm th @ rules) rest
          else if is_neg c && is_conj (rand c) then
            add_facts facts (norm (MATCH_MP neg_conj th) @ rules) rest
          else add_facts (th::facts) rules rest in
    let rec loop facts rules =
      try contradiction facts with Failure _ ->
      let rec prove_ant tm =
        if is_conj tm then CONJ (prove_ant (lhand tm)) (prove_ant (rand tm))
        else find_fact tm facts in
      let fire r =
        let th = MP r (prove_ant (lhand (concl r))) in
        if mem (concl th) facts then fail() else th in
      let newths = mapfilter fire rules in
      if newths = [] then failwith "NTS_PROP_TAC: no contradiction" else
      let facts',rules' = add_facts facts rules newths in
      if length facts' = length facts && length rules' = length rules
      then failwith "NTS_PROP_TAC: no contradiction"
      else loop facts' rules' in
    let facts,rules = add_facts [] rules0 facts0 in
    ACCEPT_TAC (loop facts rules) g;;

(* ------------------------------------------------------------------------- *)
(* Basic facts: P-integrality of models in a stopping normal form and of     *)
(* P-minimal models, exact levels nf_pmult n x /\ ~nf_pmult (n + 1) x,       *)
(* changes of variables (u,r,s,t) with nf_pcov.                              *)
(* ------------------------------------------------------------------------- *)

let NTS_MODEL_PINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 K.
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) K
        ==> nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
            nf_pint k P a4 /\ nf_pint k P a6`,
  REWRITE_TAC[nf_tate_model_kodaira; nf_good_reduction;
              nf_multiplicative_reduction; nf_tate_nf5; nf_tate_nf4;
              nf_tate_nf3; nf_tate_nf2; nf_tate_sf6; nf_tate_istar;
              nf_tate_sf10; nf_tate_sf9; nf_tate_sf8] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NTS_PMINIMAL_PINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        nf_pminimal k P (a1,a2,a3,a4,a6)
        ==> nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
            nf_pint k P a4 /\ nf_pint k P a6`,
  SIMP_TAC[nf_pminimal]);;

let NTS_INVARIANTS_CARRIER = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
            ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_CARRIER_TAC);;

let NTS_PMULT_EXACT = prove
 (`!k:A ring P x.
        nf_pint k P x /\ ~(x = ring_0 k)
        ==> ?n. nf_pmult k P n x /\ ~nf_pmult k P (n + 1) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pint] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `num_of_int(dedekind_valuation (ring_of_integers k,k) I P (x:A))`
    THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; GSYM INT_OF_NUM_ADD;
               INT_OF_NUM_OF_INT] THEN
  INT_ARITH_TAC);;

let NTS_PMULT_LT = prove
 (`!k:A ring P x i j.
        i < j /\ nf_pmult k P j x ==> nf_pmult k P (i + 1) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(i:num) < j` THEN ARITH_TAC);;

let NTS_PMULT_LE = prove
 (`!k:A ring P x j m.
        nf_pmult k P j x /\ ~nf_pmult k P (m + 1) x ==> j <= m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~nf_pmult k P (m + 1) (x:A)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NTS_PMULT_LT THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[]);;

let NTS_PMULT_EXACT_UNIQUE = prove
 (`!k:A ring P x m n.
        nf_pmult k P m x /\ ~nf_pmult k P (m + 1) x /\
        nf_pmult k P n x /\ ~nf_pmult k P (n + 1) x
        ==> m = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN
  CONJ_TAC THEN MATCH_MP_TAC NTS_PMULT_LE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `P:A->bool`; `x:A`] THEN
  ASM_REWRITE_TAC[]);;

let NTS_PMINIMAL_DISC_EXACT = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?m. nf_pmult k P m (ec_disc(k,a1,a2,a3,a4,a6)) /\
                ~nf_pmult k P (m + 1) (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NTS_PMULT_EXACT THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NTS_PMINIMAL_PINT) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_REDUCE_DISC) THEN
  ASM_SIMP_TAC[]);;

let NTS_PCOV_CARRIER = prove
 (`!k:A ring P u r s t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t)
        ==> u IN ring_carrier k /\ r IN ring_carrier k /\
            s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pcov] THEN STRIP_TAC THEN
  NFR_CARRIER_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NTS_PCOV_TRANS = prove
 (`!k:A ring P r s t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (nf_pcov k P (ring_1 k,r,s,t) <=>
             nf_pint k P r /\ nf_pint k P s /\ nf_pint k P t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFR_RESIDUE_CLAUSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[nf_pcov]);;

let NTS_PCOV_ID = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_pcov k P (ring_1 k,ring_0 k,ring_0 k,ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFR_RESIDUE_CLAUSES) THEN
  ASM_SIMP_TAC[NTS_PCOV_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Nesting of the normal forms, and the exclusivity facts: a P-integral      *)
(* change of variables with a P-unit u cannot pass the test of a step that   *)
(* the original model failed (from the invariance of the tests).             *)
(* ------------------------------------------------------------------------- *)

let NTS_NEST = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (nf_tate_nf3 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_nf2 k P (a1,a2,a3,a4,a6) /\
                 nf_pmult k P 1 (ec_b2(k,a1,a2,a3,a4,a6))) /\
            (nf_tate_nf4 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_nf3 k P (a1,a2,a3,a4,a6) /\ nf_pmult k P 2 a6) /\
            (nf_tate_nf5 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_nf4 k P (a1,a2,a3,a4,a6) /\
                 nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6))) /\
            (nf_tate_nf6 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\
                 nf_pmult k P 3 (ec_b6(k,a1,a2,a3,a4,a6))) /\
            (nf_tate_sf6 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_nf6 k P (a1,a2,a3,a4,a6)) /\
            (!n. 1 <= n /\ nf_tate_istar k P n (a1,a2,a3,a4,a6)
                 ==> nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
                     nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6)) /\
                     nf_tate_istar k P 1 (a1,a2,a3,a4,a6)) /\
            (!j m. 1 <= j /\ j < m /\ nf_tate_istar k P m (a1,a2,a3,a4,a6)
                   ==> nf_tate_istar k P j (a1,a2,a3,a4,a6) /\
                       nf_tate_istar_dbl k P j (a1,a2,a3,a4,a6)) /\
            (nf_tate_sf8 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
                 nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6))) /\
            (nf_tate_sf9 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
                 nf_tate_dbl8 k P (a1,a2,a3,a4,a6)) /\
            (nf_tate_sf10 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_sf9 k P (a1,a2,a3,a4,a6) /\ nf_pmult k P 4 a4) /\
            (nf_tate_sf11 k P (a1,a2,a3,a4,a6)
             ==> nf_tate_sf10 k P (a1,a2,a3,a4,a6) /\ nf_pmult k P 6 a6) /\
            (nf_tate_nf2 k P (a1,a2,a3,a4,a6)
             ==> nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
                 (nf_pmult k P 1 (ec_b2(k,a1,a2,a3,a4,a6)) <=>
                  nf_pmult k P 1 (ec_c4(k,a1,a2,a3,a4,a6)))) /\
            (nf_good_reduction k P (a1,a2,a3,a4,a6)
             ==> ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6))) /\
            (nf_multiplicative_reduction k P (a1,a2,a3,a4,a6)
             ==> nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
                 ~nf_pmult k P 1 (ec_c4(k,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[nf_tate_nf3]; SIMP_TAC[nf_tate_nf4]; SIMP_TAC[nf_tate_nf5];
    SIMP_TAC[nf_tate_nf6]; ASM_SIMP_TAC[NF_TATE_SF6_NF6];
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `n:num`; `a1:A`; `a2:A`; `a3:A`;
                  `a4:A`; `a6:A`] NF_TATE_ISTAR_SF6) THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `1`; `n:num`; `a1:A`; `a2:A`;
                  `a3:A`; `a4:A`; `a6:A`] NF_TATE_ISTAR_MONO) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NF_TATE_ISTAR_SUC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_TATE_ISTAR_MONO THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`1 <= j`; `(j:num) < m`] THEN ARITH_TAC;
    ASM_SIMP_TAC[NF_TATE_SF8_SF6]; ASM_SIMP_TAC[NF_TATE_SF9_SF8];
    SIMP_TAC[nf_tate_sf10]; SIMP_TAC[nf_tate_sf11];
    ASM_SIMP_TAC[NF_TATE_NF2_REDUCTION];
    SIMP_TAC[nf_good_reduction]; SIMP_TAC[nf_multiplicative_reduction]]);;

let NTS_COV_VARS = [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
  `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
  `b4:A`; `b6:A`];;

let NTS_INV_TAC th =
  MP_TAC(SPECL NTS_COV_VARS th) THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;;

let NTS_EXCL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> (nf_tate_nf3 k P (a1,a2,a3,a4,a6) /\ ~nf_pmult k P 2 a6
             ==> ~nf_tate_nf4 k P (b1,b2,b3,b4,b6)) /\
            (nf_tate_nf4 k P (a1,a2,a3,a4,a6) /\
             ~nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6))
             ==> ~nf_tate_nf5 k P (b1,b2,b3,b4,b6)) /\
            (nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\
             ~nf_pmult k P 3 (ec_b6(k,a1,a2,a3,a4,a6))
             ==> ~nf_tate_nf6 k P (b1,b2,b3,b4,b6)) /\
            (nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
             ~nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6))
             ==> ~(nf_tate_sf6 k P (b1,b2,b3,b4,b6) /\
                   nf_pmult k P 7 (nf_tate_pdisc k (b1,b2,b3,b4,b6)))) /\
            (!n. 1 <= n /\ nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
                 ~nf_tate_istar_dbl k P n (a1,a2,a3,a4,a6)
                 ==> ~(nf_tate_istar k P n (b1,b2,b3,b4,b6) /\
                       nf_tate_istar_dbl k P n (b1,b2,b3,b4,b6))) /\
            (nf_tate_istar k P 1 (a1,a2,a3,a4,a6)
             ==> ~nf_tate_sf8 k P (b1,b2,b3,b4,b6)) /\
            (nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
             ~nf_tate_dbl8 k P (a1,a2,a3,a4,a6)
             ==> ~(nf_tate_sf8 k P (b1,b2,b3,b4,b6) /\
                   nf_tate_dbl8 k P (b1,b2,b3,b4,b6))) /\
            (nf_tate_sf9 k P (a1,a2,a3,a4,a6) /\ ~nf_pmult k P 4 a4
             ==> ~nf_tate_sf10 k P (b1,b2,b3,b4,b6)) /\
            (nf_tate_sf10 k P (a1,a2,a3,a4,a6) /\ ~nf_pmult k P 6 a6
             ==> ~nf_tate_sf11 k P (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[nf_tate_nf4] THEN NTS_INV_TAC NF_TATE_NF3_INVARIANT;
    REWRITE_TAC[nf_tate_nf5] THEN NTS_INV_TAC NF_TATE_NF4_INVARIANT;
    REWRITE_TAC[nf_tate_nf6] THEN NTS_INV_TAC NF_TATE_NF5_INVARIANT;
    NTS_INV_TAC NF_TATE_SF6_INVARIANT;
    X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL (`k:A ring` :: `P:A->bool` :: `n:num` ::
                  tl(tl NTS_COV_VARS)) NF_TATE_ISTAR_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    NTS_INV_TAC NF_TATE_ISTAR_SF8_EXCLUSIVE;
    NTS_INV_TAC NF_TATE_SF8_INVARIANT;
    REWRITE_TAC[nf_tate_sf10] THEN NTS_INV_TAC NF_TATE_SF9_INVARIANT;
    REWRITE_TAC[nf_tate_sf11] THEN NTS_INV_TAC NF_TATE_SF10_INVARIANT]);;

let NTS_INVERSE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ?u' r' s' t'.
              nf_pcov k P (u',r',s',t') /\
              ec_cov(k,b1,b2,b3,b4,b6) (u',r',s',t') = (k,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `r:A`; `s:A`; `t:A`]
    NTS_PCOV_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv k (u:A)`;
    `ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)):A`;
    `ring_neg k (ring_mul k s (ring_inv k u)):A`;
    `ring_mul k (ring_sub k (ring_mul k r s) t)
                (ring_pow k (ring_inv k u) 3):A`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NF_PCOV_INVERSE THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_pair(rand(concl th)))) THEN
    MATCH_MP_TAC EC_COV_INVERSE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the type and minimality of the stopping normal forms (the   *)
(* 100 pairs of types and the 10 types against sf11 by NTS_PROP_TAC).        *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_MODEL_KODAIRA_UNIQUE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6 K L.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) K /\
        nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) L
        ==> K = L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `K:kodaira`] NTS_MODEL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL NTS_COV_VARS NF_PCOV_PINT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MP_TAC(SPECL NTS_COV_VARS NTS_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':A` (X_CHOOSE_THEN `r':A`
   (X_CHOOSE_THEN `s':A` (X_CHOOSE_THEN `t':A` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL NTS_COV_VARS NTS_EXCL) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `u':A`; `r':A`; `s':A`; `t':A`;
                `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
         NTS_EXCL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NTS_NEST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NTS_NEST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                     `ec_disc(k,a1,a2,a3,a4,a6):A`] NTS_PMULT_LT) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in is_eq c && is_pair(rand c)))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (term_match [] `nf_pcov (k:A ring) P x`) (concl th)))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `nf_tate_model_kodaira (k:A ring) P x K`)
        (concl th)))) THEN
  ASM_REWRITE_TAC[nf_tate_model_kodaira] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
  TRY(MATCH_MP_TAC(ARITH_RULE `~(n < m) /\ ~(m < n) ==> (n:num) = m`) THEN
      CONJ_TAC THEN DISCH_TAC) THEN
  NTS_PROP_TAC);;

let NF_TATE_MODEL_MINIMAL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 K.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) K
        ==> nf_pminimal k P (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `K:kodaira`] NTS_MODEL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_TATE_NONMINIMAL_SF11) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A`
   (X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A` (X_CHOOSE_THEN `b3:A`
   (X_CHOOSE_THEN `b4:A` (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC)))))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `ring_1 k:A`; `r:A`; `s:A`; `t:A`; `b1:A`;
                `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_PCOV_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `ring_1 k:A`; `r:A`; `s:A`; `t:A`; `b1:A`;
                `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTS_EXCL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NTS_NEST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NTS_NEST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in is_eq c && is_pair(rand c)))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `nf_tate_model_kodaira (k:A ring) P x K`)
        (concl th))) THEN
  REWRITE_TAC[nf_tate_model_kodaira] THEN REPEAT STRIP_TAC THEN
  NTS_PROP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Existence of the stopping normal form: translations (1,r,s,t) compose,    *)
(* keep P-minimality, the discriminant and c4; the steps from sf8, I*_n (by  *)
(* induction on a bound for the level), sf6 and nf2.                         *)
(* ------------------------------------------------------------------------- *)

let NTS_TR_TRANS = prove
 (`!k:A ring P a1 a2 a3 a4 a6 r1 s1 t1 b1 b2 b3 b4 b6 r2 s2 t2
    c1 c2 c3 c4 c6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        nf_pcov k P (ring_1 k,r1,s1,t1) /\
        ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r1,s1,t1) = (k,b1,b2,b3,b4,b6) /\
        nf_pcov k P (ring_1 k,r2,s2,t2) /\
        ec_cov(k,b1,b2,b3,b4,b6) (ring_1 k,r2,s2,t2) = (k,c1,c2,c3,c4,c6)
        ==> ?r s t. nf_pcov k P (ring_1 k,r,s,t) /\
                    ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                    (k,c1,c2,c3,c4,c6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `r1:A`; `s1:A`;
                 `t1:A`] NTS_PCOV_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `r2:A`; `s2:A`;
                 `t2:A`] NTS_PCOV_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `r1:A`; `s1:A`;
                 `t1:A`; `ring_1 k:A`; `r2:A`; `s2:A`; `t2:A`]
         NF_PCOV_COMPOSE) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 k:A`; `r1:A`; `s1:A`; `t1:A`;
                 `ring_1 k:A`; `r2:A`; `s2:A`; `t2:A`] EC_COV_COMPOSE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_MUL_LID; RING_1] THEN
  MESON_TAC[]);;

let NTS_EX_REFL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 L.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) L
        ==> ?r s t b1 b2 b3 b4 b6 K.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NTS_MODEL_PINT) THEN
  NFR_CARRIER_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`; `a1:A`;
    `a2:A`; `a3:A`; `a4:A`; `a6:A`; `L:kodaira`] THEN
  ASM_SIMP_TAC[NTS_PCOV_ID; EC_COV_ID; NUMBER_FIELD_IMP_FIELD]);;

let NTS_EX_TRANS = prove
 (`!k:A ring P a1 a2 a3 a4 a6 r1 s1 t1 c1 c2 c3 c4 c6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        nf_pcov k P (ring_1 k,r1,s1,t1) /\
        ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r1,s1,t1) = (k,c1,c2,c3,c4,c6) /\
        (?r s t b1 b2 b3 b4 b6 K.
                 nf_pcov k P (ring_1 k,r,s,t) /\
                 ec_cov(k,c1,c2,c3,c4,c6) (ring_1 k,r,s,t) =
                 (k,b1,b2,b3,b4,b6) /\
                 nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K)
        ==> ?r s t b1 b2 b3 b4 b6 K.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:A` (X_CHOOSE_THEN `s2:A`
   (X_CHOOSE_THEN `t2:A` (X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A` (X_CHOOSE_THEN `b6:A`
   (X_CHOOSE_THEN `K:kodaira` STRIP_ASSUME_TAC))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `r1:A`; `s1:A`; `t1:A`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`;
                 `r2:A`; `s2:A`; `t2:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTS_TR_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `s:A`
   (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                        `b4:A`; `b6:A`; `K:kodaira`] THEN
  ASM_REWRITE_TAC[]);;

let NTS_TR_FACTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6 r s t c1 c2 c3 c4 c6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_pcov k P (ring_1 k,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) = (k,c1,c2,c3,c4,c6)
        ==> nf_pminimal k P (c1,c2,c3,c4,c6) /\
            ec_disc(k,c1,c2,c3,c4,c6) = ec_disc(k,a1,a2,a3,a4,a6) /\
            ec_c4(k,c1,c2,c3,c4,c6) = ec_c4(k,a1,a2,a3,a4,a6) /\
            a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
            a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
            a6 IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NTS_PMINIMAL_PINT) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `r:A`; `s:A`;
                 `t:A`] NTS_PCOV_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `ring_1 k:A`; `r:A`; `s:A`; `t:A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NF_PCOV_PMINIMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 k:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_POW_ONE; ring_div; RING_INV_1;
               RING_MUL_RID; NTS_INVARIANTS_CARRIER]);;

let NTS_EX_SF8 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_sf8 k P (a1,a2,a3,a4,a6)
        ==> ?r s t b1 b2 b3 b4 b6 K.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `nf_tate_dbl8 k P (a1:A,a2,a3,a4,a6)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_IVstar` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ]] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_TATE_NORM9) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `c1:A`
   (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A` (X_CHOOSE_THEN `c4:A`
   (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `ring_0 k:A`; `ring_0 k:A`; `t:A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTS_EX_TRANS THEN
  MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_0 k:A`; `t:A`; `c1:A`; `c2:A`;
                        `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `nf_pmult k P 4 (c4:A)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_IIIstar` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ]] THEN
  ASM_CASES_TAC `nf_pmult k P 6 (c6:A)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_IIstar` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ; nf_tate_sf10]] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
                `c6:A`] NF_TATE_SF11_NONMINIMAL) THEN
  ASM_REWRITE_TAC[nf_tate_sf11; nf_tate_sf10]);;

let NTS_EX_ISTAR = prove
 (`!k:A ring P d n a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        1 <= n /\ nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
        ~nf_pmult k P (n + d) (ec_disc(k,a1,a2,a3,a4,a6))
        ==> ?r s t b1 b2 b3 b4 b6 K.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `n:num`; `a1:A`; `a2:A`; `a3:A`;
                  `a4:A`; `a6:A`] NF_TATE_ISTAR_DISC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P (n + 0) (ec_disc(k,a1,a2,a3,a4,a6):A)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(n:num) + 6` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `nf_tate_istar_dbl k P n (a1:A,a2,a3,a4,a6)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_Istar n` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
    DISJ2_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `n:num`; `a1:A`; `a2:A`; `a3:A`;
                `a4:A`; `a6:A`] NF_TATE_NORM_ISTAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `t:A`
   (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A`
   (X_CHOOSE_THEN `c4:A` (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `r:A`; `ring_0 k:A`; `t:A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTS_EX_TRANS THEN
  MAP_EVERY EXISTS_TAC [`r:A`; `ring_0 k:A`; `t:A`; `c1:A`; `c2:A`;
                        `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n + 1`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
                                `c6:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= n + 1`;
              ARITH_RULE `(n + 1) + d = n + SUC d`] THEN
  ASM_REWRITE_TAC[]);;

let NTS_EX_SF6 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_sf6 k P (a1,a2,a3,a4,a6)
        ==> ?r s t b1 b2 b3 b4 b6 K.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `nf_pmult k P 7 (nf_tate_pdisc k (a1:A,a2,a3,a4,a6))` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_Istar 0` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ]] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_TATE_NORM7) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `c1:A`
   (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A`
   (X_CHOOSE_THEN `c4:A` (X_CHOOSE_THEN `c6:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "disj"))))))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `r:A`; `ring_0 k:A`; `ring_0 k:A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTS_EX_TRANS THEN
  MAP_EVERY EXISTS_TAC [`r:A`; `ring_0 k:A`; `ring_0 k:A`; `c1:A`; `c2:A`;
                        `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "disj" DISJ_CASES_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
                  `c6:A`] NTS_PMINIMAL_DISC_EXACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NTS_EX_ISTAR THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `1`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NTS_EX_SF8 THEN ASM_REWRITE_TAC[]]);;

let NTS_EX_NF2 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_nf2 k P (a1,a2,a3,a4,a6) /\
        nf_pmult k P 1 (ec_c4(k,a1,a2,a3,a4,a6))
        ==> ?r s t b1 b2 b3 b4 b6 K.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nf_tate_nf3 k P (a1:A,a2,a3,a4,a6)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`] NF_TATE_NF2_REDUCTION) THEN
    ASM_REWRITE_TAC[nf_tate_nf3] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `nf_pmult k P 2 (a6:A)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_II` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ]] THEN
  SUBGOAL_THEN `nf_tate_nf4 k P (a1:A,a2,a3,a4,a6)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_tate_nf4]; ALL_TAC] THEN
  ASM_CASES_TAC `nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6):A)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_III` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ]] THEN
  SUBGOAL_THEN `nf_tate_nf5 k P (a1:A,a2,a3,a4,a6)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_tate_nf5]; ALL_TAC] THEN
  ASM_CASES_TAC `nf_pmult k P 3 (ec_b6(k,a1,a2,a3,a4,a6):A)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_IV` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ]] THEN
  SUBGOAL_THEN `nf_tate_nf6 k P (a1:A,a2,a3,a4,a6)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_tate_nf6]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_TATE_NORM6) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A`
    (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A`
    (X_CHOOSE_THEN `c4:A`
    (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `ring_0 k:A`; `s:A`; `t:A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTS_EX_TRANS THEN
  MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `s:A`; `t:A`; `c1:A`; `c2:A`;
                        `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NTS_EX_SF6 THEN ASM_REWRITE_TAC[]);;

let NF_TATE_MODEL_KODAIRA_EXISTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?r s t b1 b2 b3 b4 b6 K.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NTS_PMINIMAL_PINT) THEN
  ASM_CASES_TAC `nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6):A)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_I 0` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ;
                    nf_good_reduction]] THEN
  ASM_CASES_TAC `nf_pmult k P 1 (ec_c4(k,a1,a2,a3,a4,a6):A)` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`] NTS_PMINIMAL_DISC_EXACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NTS_EX_REFL THEN EXISTS_TAC `Kodaira_I m` THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ; UNWIND_THM1;
                    nf_multiplicative_reduction; nf_good_reduction]] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_SINGULAR_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `t:A`
    (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A`
    (X_CHOOSE_THEN `c4:A`
    (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `nf_pcov k P (ring_1 k,r,ring_0 k,t:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFR_RESIDUE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NTS_PCOV_TRANS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `r:A`; `ring_0 k:A`; `t:A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NTS_EX_TRANS THEN
  MAP_EVERY EXISTS_TAC [`r:A`; `ring_0 k:A`; `t:A`; `c1:A`; `c2:A`;
                        `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NTS_EX_NF2 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Kodaira type of a curve at P: it exists, is unique, is read off from  *)
(* any model in a stopping normal form, and is an isomorphism invariant.     *)
(* ------------------------------------------------------------------------- *)

let NTS_TYPE_EXISTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?K. nf_ec_kodaira_type k P (a1,a2,a3,a4,a6) K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_PMINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NF_TATE_MODEL_KODAIRA_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `s:A`
   (X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `c1:A`
   (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A`
   (X_CHOOSE_THEN `c4:A` (X_CHOOSE_THEN `c6:A`
   (X_CHOOSE_THEN `K:kodaira` STRIP_ASSUME_TAC))))))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `r:A`; `s:A`; `t:A`; `c1:A`; `c2:A`; `c3:A`;
                `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `K:kodaira` THEN REWRITE_TAC[nf_ec_kodaira_type] THEN
  EXISTS_TAC `(c1:A,c2:A,c3:A,c4:A,c6:A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[nf_ec_model] THEN
  MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `r:A`; `s:A`; `t:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `r:A`; `s:A`;
                 `t:A`] NTS_PCOV_CARRIER) THEN
  ASM_SIMP_TAC[]);;

let NTS_TYPE_UNIQUE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 K L.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_kodaira_type k P (a1,a2,a3,a4,a6) K /\
        nf_ec_kodaira_type k P (a1,a2,a3,a4,a6) L
        ==> K = L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_kodaira_type; EXISTS_PAIR_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A`
    (X_CHOOSE_THEN `c3:A` (X_CHOOSE_THEN `c4:A`
    (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
    (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
    (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o SPEC `(c1:A,c2:A,c3:A,c4:A,c6:A)`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NF_PMINIMAL_COV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NF_TATE_MODEL_KODAIRA_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `u:A`; `r:A`; `s:A`; `t:A`;
    `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_TATE_KODAIRA = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !K. nf_ec_kodaira_type k P (a1,a2,a3,a4,a6) K <=>
                K = nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_ec_kodaira_type k P (a1,a2,a3,a4,a6)
      (nf_ec_tate_kodaira k P (a1:A,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_tate_kodaira] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC NTS_TYPE_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN MATCH_MP_TAC NTS_TYPE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_TATE_KODAIRA_MODEL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 K.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K
        ==> nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TATE_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `K:kodaira`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[nf_ec_kodaira_type] THEN
  EXISTS_TAC `(b1:A,b2:A,b3:A,b4:A,b6:A)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_TATE_MODEL_MINIMAL THEN
  EXISTS_TAC `K:kodaira` THEN ASM_REWRITE_TAC[]);;

let NF_EC_TATE_KODAIRA_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> nf_ec_tate_kodaira k P (b1,b2,b3,b4,b6) =
            nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[nf_ec_tate_kodaira; nf_ec_kodaira_type]);;

(* ------------------------------------------------------------------------- *)
(* Good reduction, the valuation of the minimal discriminant and the         *)
(* conductor exponent (Ogg's formula f = v(Delta_min) + 1 - m).              *)
(* ------------------------------------------------------------------------- *)

let NTS_CURVE_MODEL = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?b1 b2 b3 b4 b6.
              nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
              nf_pminimal k P (b1,b2,b3,b4,b6) /\
              nf_tate_model_kodaira k P (b1,b2,b3,b4,b6)
                (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6)) /\
              b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
              b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
              b6 IN ring_carrier k /\
              ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TATE_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `nf_ec_tate_kodaira k P (a1:A,a2,a3,a4,a6)`) THEN
  REWRITE_TAC[nf_ec_kodaira_type; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;

let NF_EC_TATE_KODAIRA_GOOD = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_I 0 <=>
             nf_ec_good_at k P (a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`] NTS_CURVE_MODEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
     (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
     (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
    REWRITE_TAC[nf_ec_good_at] THEN
    EXISTS_TAC `(b1:A,b2:A,b3:A,b4:A,b6:A)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `nf_tate_model_kodaira (k:A ring) P x K`)
          (concl th))) THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                    GSYM KODAIRA_DISTINCT; KODAIRA_INJ; UNWIND_THM1] THEN
    REWRITE_TAC[nf_multiplicative_reduction; ADD_CLAUSES] THEN
    CONV_TAC TAUT;
    REWRITE_TAC[nf_ec_good_at; EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
     (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
     (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
    MATCH_MP_TAC NF_EC_TATE_KODAIRA_MODEL THEN
    MAP_EVERY EXISTS_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    ASM_REWRITE_TAC[nf_tate_model_kodaira]]);;

let NTS_PMINIMAL_SAME = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 c1 c2 c3 c4 c6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
        nf_pminimal k P (b1,b2,b3,b4,b6) /\ nf_pminimal k P (c1,c2,c3,c4,c6)
        ==> !n. nf_pmult k P n (ec_disc(k,b1,b2,b3,b4,b6))
                ==> nf_pmult k P n (ec_disc(k,c1,c2,c3,c4,c6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
                `c6:A`] NTS_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(c1:A,c2:A,c3:A,c4:A,c6:A)`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  UNDISCH_TAC `nf_pminimal k P (b1:A,b2,b3,b4,b6)` THEN
  REWRITE_TAC[nf_pminimal] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:A`; `r:A`; `s:A`; `t:A`; `c1:A`; `c2:A`;
                             `c3:A`; `c4:A`; `c6:A`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_MINDISC_PORD = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_pminimal k P (b1,b2,b3,b4,b6)
        ==> nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6))
                         (ec_disc(k,b1,b2,b3,b4,b6)) /\
            ~nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) + 1)
                          (ec_disc(k,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!n. (?c1 c2 c3 c4 c6.
          nf_ec_model k (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
          nf_pminimal k P (c1,c2,c3,c4,c6) /\
          nf_pmult k P n (ec_disc(k,c1,c2,c3,c4,c6)) /\
          ~nf_pmult k P (n + 1) (ec_disc(k,c1,c2,c3,c4,c6))) <=>
        nf_pmult k P n (ec_disc(k,b1,b2,b3,b4,b6)) /\
        ~nf_pmult k P (n + 1) (ec_disc(k,b1,b2,b3,b4,b6:A))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                    `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                    `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
             NTS_PMINIMAL_SAME) THEN
      MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                    `a6:A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`;
                    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
             NTS_PMINIMAL_SAME) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NTS_PMINIMAL_DISC_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[nf_ec_mindisc_pord] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

let NTS_ADD_LEVEL = prove
 (`!k:A ring P b1 b2 b3 b4 b6 K.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_tate_model_kodaira k P (b1,b2,b3,b4,b6) K /\
        (!n. ~(K = Kodaira_I n))
        ==> nf_pmult k P (kodaira_components K + 1)
                      (ec_disc(k,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nf_tate_model_kodaira] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[kodaira_components] THEN
  TRY(FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `((n:num) + 5) + 1 = n + 6`] THEN
  ASM_SIMP_TAC[NF_TATE_NF3_DISC; NF_TATE_NF4_DISC; NF_TATE_NF5_DISC;
               NF_TATE_SF6_DISC; NF_TATE_ISTAR_DISC; NF_TATE_SF8_DISC;
               NF_TATE_SF9_DISC; NF_TATE_SF10_DISC]);;

let NF_EC_CONDUCTOR_EXPONENT = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6) = 0 <=>
             nf_ec_good_at k P (a1,a2,a3,a4,a6)) /\
            (nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6) = 1 <=>
             ?n. ~(n = 0) /\
                 nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_I n) /\
            ((!n. ~(nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_I n))
             ==> 2 <= nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6)) /\
            (~nf_ec_good_at k P (a1,a2,a3,a4,a6)
             ==> nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6) +
                 kodaira_components(nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6)) =
                 nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NTS_CURVE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
         NF_EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TATE_KODAIRA_GOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[nf_ec_conductor_exponent] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `K = nf_ec_tate_kodaira k P (a1:A,a2,a3,a4,a6)` THEN
  ABBREV_TAC `m = nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6)` THEN
  ASM_CASES_TAC `?n. K = Kodaira_I n` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `nf_tate_model_kodaira (k:A ring) P x K`)
          (concl th))) THEN
    REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                GSYM KODAIRA_DISTINCT; KODAIRA_INJ; UNWIND_THM1] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN REWRITE_TAC[TAS_FORALL_NEQ; ARITH_EQ] THEN MESON_TAC[];
      STRIP_TAC THEN
      SUBGOAL_THEN `n:num = m` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC NTS_PMULT_EXACT_UNIQUE THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `P:A->bool`;
                              `ec_disc(k,b1,b2,b3,b4,b6):A`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[kodaira_components; ADD_SUB2; ARITH_EQ;
                      TAS_FORALL_NEQ] THEN
      CONJ_TAC THENL [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]; ARITH_TAC]];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                  `b6:A`; `K:kodaira`] NTS_ADD_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `ec_disc(k,b1,b2,b3,b4,b6):A`;
                  `kodaira_components K + 1`; `m:num`] NTS_PMULT_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `kodaira_components K + 1 <= m` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The case k = Q and P = pZ (rat_prime p of nfreduce.ml): models over Q,    *)
(* p-minimal models, good and multiplicative reduction and the valuation of  *)
(* the minimal discriminant (minimal.ml, frey.ml, kodaira.ml) are the        *)
(* notions above at rational_field and rat_prime p.                          *)
(* ------------------------------------------------------------------------- *)

let EC_RATIONAL_MODEL_NF = prove
 (`!a b. ec_rational_model a b <=> nf_ec_model rational_field a b`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_rational_model; nf_ec_model;
              IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]);;

let EC_GOOD_REDUCTION_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6) <=>
             nf_good_reduction rational_field (rat_prime p)
               (a1,a2,a3,a4,a6))`,
  SIMP_TAC[ec_good_reduction; nf_good_reduction; RAT_PINT_NF;
           RAT_PMULT_NF]);;

let EC_MULTIPLICATIVE_REDUCTION_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p
        ==> (ec_multiplicative_reduction p (a1,a2,a3,a4,a6) <=>
             nf_multiplicative_reduction rational_field (rat_prime p)
               (a1,a2,a3,a4,a6))`,
  SIMP_TAC[ec_multiplicative_reduction; nf_multiplicative_reduction;
           RAT_PINT_NF; RAT_PMULT_NF]);;

let EC_PMINIMAL_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p
        ==> (ec_pminimal p (a1,a2,a3,a4,a6) <=>
             nf_pminimal rational_field (rat_prime p) (a1,a2,a3,a4,a6))`,
  SIMP_TAC[ec_pminimal; nf_pminimal; RAT_PINT_NF; RAT_PMULT_NF;
           IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]);;

let EC_GOOD_AT_NF = prove
 (`!p a. prime p
         ==> (ec_good_at p a <=>
              nf_ec_good_at rational_field (rat_prime p) a)`,
  SIMP_TAC[ec_good_at; nf_ec_good_at; EC_RATIONAL_MODEL_NF; EXISTS_PAIR_THM;
           EC_GOOD_REDUCTION_NF]);;

let EC_MINDISC_PORD_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_mindisc_pord p (a1,a2,a3,a4,a6) =
            nf_ec_mindisc_pord rational_field (rat_prime p)
              (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_mindisc_pord; nf_ec_mindisc_pord;
              GSYM EC_RATIONAL_MODEL_NF] THEN
  AP_TERM_TAC THEN ABS_TAC THEN REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
  ASM_SIMP_TAC[GSYM EC_PMINIMAL_NF] THEN
  MATCH_MP_TAC(TAUT `(a /\ b ==> (c <=> d))
                     ==> (a /\ b /\ c <=> a /\ b /\ d)`) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         KODMIN_MODEL_DISC) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_PINT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RAT_PORD_EQ; RAT_PMULT_NF]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nftate_iface;;
type_invention_error := ellport_nftate_tie;;
