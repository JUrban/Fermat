(* ========================================================================= *)
(* Formal-group height 2 at a supersingular prime.                           *)
(*                                                                           *)
(*   substitution of power series and the chord identities of the            *)
(*   formal group after substitution (POWSER_SUBST_HOMOMORPHISM,             *)
(*   EC_FGL_SUBST_CHORD); the chord-tangent law with multiplicities          *)
(*   (EC_LINE_SUM_MULT)                                                      *)
(*   the formal group law over Laurent series: the points                    *)
(*   G(z) = (z / w(z), 1 / w(z)) satisfy G(z1) + G(z2) = G(F(z1,z2)),        *)
(*   [n] G(z) = G([n]_F(z)), and the Frobenius maps G(z) to G(z^p)           *)
(*   (EC_LPOINT_CURVE, EC_LPOINT_ADD, EC_LPOINT_MUL, EC_LPOINT_FROBENIUS)    *)
(*   over F_p, for a supersingular curve, [p]_F(T) = -T^(p^2) + higher       *)
(*   terms, from pi^2 - a pi + p = 0 at the generic point                    *)
(*   (EC_FORMAL_MUL_SUPERSINGULAR); over Z the [p]-coefficients below        *)
(*   degree p^2 are divisible by p (EC_FMUL_POLY_SUPERSINGULAR_INT)          *)
(*   every nonzero p-torsion point is in E_1 with (p^2 - 1) mu = e, and      *)
(*   v(x)^((p^2-1)/2) v(p) = 1, v(y)^2 = v(x)^3 over Qbar                    *)
(*   (EC_FILT_SUPERSINGULAR_TORSION_LEVEL,                                   *)
(*   EC_SUPERSINGULAR_TORSION_VALUATION)                                     *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecordinary.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_echeighttwo_iface = !the_interface;;
let ellport_echeighttwo_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The formal group law at two power series, the multiplication              *)
(* series and points over Laurent series.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The formal group law evaluated at two univariate power series z1, z2     *)
(* with zero constant term: the coefficient of t^d is that of the           *)
(* evaluation of the degree-d truncation of F. (General substitution into   *)
(* power series is powser_extend; it cannot be loaded in this chain, so     *)
(* it appears below only as the explicit term \m. coeff (m one)             *)
(* (poly_extend ... (powser_trunc k (m one) h)).)                           *)

let ec_fgl_comp = new_definition
 `ec_fgl_comp (k:A ring) a b c (z1:(1->num)->A) z2 =
        \m:1->num. coeff (m one)
          (poly_extend (k,powser_ring k (:1)) (poly_const k)
             (\i:num. if i = 0 then z1 else z2)
             (powser_trunc k (m one) (ec_fgl k a b c)))`;;

(* The multiplication-by-n series [n]_F(T) (the stable coefficients of the   *)
(* truncated multiplication polynomials).                                    *)

let ec_fmul = new_definition
 `ec_fmul (k:A ring) a b c n =
        \m:1->num. coeff (m one) (ec_fmul_poly k a b c (m one) n)`;;

(* The curve y^2 = x^3 + a x^2 + b x + c over the Laurent field k((t)), and  *)
(* its point with parameter z = x / y: (z / w(z), 1 / w(z)), NONE for z = 0. *)

let ec_lcurve = new_definition
 `ec_lcurve (f:A ring) a b c =
        laurent_field f,ring_0(laurent_field f),
        laurent_embed f (poly_const f a),ring_0(laurent_field f),
        laurent_embed f (poly_const f b),laurent_embed f (poly_const f c)`;;

let ec_lpoint = new_definition
 `ec_lpoint (f:A ring) a b c (z:(1->num)->A) =
        if z = poly_0 f then NONE
        else SOME(ring_div (laurent_field f) (laurent_embed f z)
                   (laurent_embed f (powser_compose f (ec_wser f a b c) z)),
                  ring_inv (laurent_field f)
                   (laurent_embed f (powser_compose f (ec_wser f a b c) z)))`;;

(* ------------------------------------------------------------------------- *)
(* Substitution into power series, and the chord identities.                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Basic facts; orders of products, and evaluations at series of order > 0.  *)
(* ------------------------------------------------------------------------- *)

let SUB_COEFF = prove
 (`!(k:A ring) (g:num->(1->num)->A) h i.
        coeff i (\m:1->num. coeff (m one)
                   (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                      (powser_trunc k (m one) h))) =
        coeff i (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                   (powser_trunc k i h))`,
  REWRITE_TAC[COEFF]);;

let SUB_IN_CARRIER = prove
 (`!(k:A ring) (g:num->(1->num)->A) h.
        (\m:1->num. coeff (m one)
           (poly_extend (k,powser_ring k (:1)) (poly_const k) g
              (powser_trunc k (m one) h))) IN
        ring_carrier(powser_ring k (:1))`,
  REWRITE_TAC[SVW_POWSER1_CARRIER; SUB_COEFF] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC COEFF_IN_CARRIER THEN
  REWRITE_TAC[RING_POWERSERIES; POLY_EXTEND]);;

let SUB_TRUNC1_EQ = prove
 (`!(k:A ring) d (f:(1->num)->A) f'.
        powser_trunc k d f = powser_trunc k d f' <=>
        !j. j <= d ==> coeff j f = coeff j f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF; SVC_COEFF_TRUNC] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `j:num` THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let SUB_POW_ORDER = prove
 (`!(k:A ring) (f:(1->num)->A) n.
        f IN ring_carrier(powser_ring k (:1)) /\ coeff 0 f = ring_0 k
        ==> !j. j < n ==> coeff j (ring_pow (powser_ring k (:1)) f n) =
                          ring_0 k`,
  REWRITE_TAC[COEFF_0; GSYM RING_POWERSERIES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COEFF] THEN MATCH_MP_TAC SVC_POW_ORDER THEN
  ASM_REWRITE_TAC[MONOMIAL_DEG_UNIVARIATE]);;

let SUB_PRODUCT_ORDER = prove
 (`!(k:A ring) (f:V->(1->num)->A) n s.
        FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier(powser_ring k (:1)) /\
                        !j. j < n i ==> coeff j (f i) = ring_0 k)
        ==> !j. j < nsum s n
                ==> coeff j (ring_product (powser_ring k (:1)) s f) =
                    ring_0 k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NSUM_CLAUSES; LT; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `s:V->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  MATCH_MP_TAC SVW_COEFF_MUL_ORDER THEN
  ASM_REWRITE_TAC[RING_PRODUCT]);;

let SUB_EXTEND_ORDER = prove
 (`!(k:A ring) (g:V->(1->num)->A) s p d.
        (!i. i IN s ==> g i IN ring_carrier(powser_ring k (:1)) /\
                        coeff 0 (g i) = ring_0 k) /\
        p IN ring_carrier(poly_ring k s) /\
        (!m. monomial_deg m <= d ==> p m = ring_0 k)
        ==> !j. j <= d
                ==> coeff j (poly_extend (k,powser_ring k (:1))
                                         (poly_const k) g p) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[poly_extend] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`powser_ring (k:A ring) (:1)`;
    `\f:(1->num)->A. coeff j f = ring_0 k`] RING_SUM_CLOSED)) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; COEFF_POLY_CONST; COND_ID];
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_ADD] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `j < monomial_deg(m:V->num)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((p:(V->num)->A) m = ring_0 k)` THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_CARRIER_POLY_RING] o
    check (fun th -> rator(concl th) = `(IN) (p:(V->num)->A)`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `monomial s (m:V->num)` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[monomial] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_const k ((p:(V->num)->A) m):(1->num)->A`;
     `ring_product (powser_ring k (:1)) (monomial_vars m)
        (\i:V. ring_pow (powser_ring k (:1)) ((g:V->(1->num)->A) i) (m i))`;
     `0`; `monomial_deg(m:V->num)`] SVW_COEFF_MUL_ORDER) THEN
  ASM_REWRITE_TAC[POWSER_CONST; RING_PRODUCT; LT; ADD_CLAUSES] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[monomial_deg] THEN MATCH_MP_TAC SUB_PRODUCT_ORDER THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(i:V) IN s` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW] THEN MATCH_MP_TAC SUB_POW_ORDER THEN
  ASM_SIMP_TAC[]);;

let SUB_EXTEND_AGREE = prove
 (`!(k:A ring) (g:V->(1->num)->A) s p q d.
        (!i. i IN s ==> g i IN ring_carrier(powser_ring k (:1)) /\
                        coeff 0 (g i) = ring_0 k) /\
        p IN ring_carrier(poly_ring k s) /\
        q IN ring_carrier(poly_ring k s) /\
        (!m. monomial_deg m <= d ==> p m = q m)
        ==> !j. j <= d
                ==> coeff j (poly_extend (k,powser_ring k (:1))
                                         (poly_const k) g p) =
                    coeff j (poly_extend (k,powser_ring k (:1))
                                         (poly_const k) g q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `powser_ring (k:A ring) (:1)`; `s:V->bool`;
                 `poly_const k:A->(1->num)->A`; `g:V->(1->num)->A`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`p:(V->num)->A`; `q:(V->num)->A`] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:V->(1->num)->A`; `s:V->bool`;
                 `ring_sub (poly_ring k s) (p:(V->num)->A) q`; `d:num`]
    SUB_EXTEND_ORDER) THEN
  ASM_SIMP_TAC[RING_SUB] THEN ANTS_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; poly_sub] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB_REFL THEN
    UNDISCH_TAC `(q:(V->num)->A) IN ring_carrier(poly_ring k s)` THEN
    SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_SUB] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SVF_SUB_EQ_0_IMP THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_POWERSERIES; POLY_EXTEND]);;

(* ------------------------------------------------------------------------- *)
(* Substitution is a ring homomorphism.                                      *)
(* ------------------------------------------------------------------------- *)

let SUB_TRUNC_POLY = prove
 (`!(k:A ring) s h d.
        FINITE s /\ h IN ring_carrier(powser_ring k s)
        ==> powser_trunc k d h IN ring_carrier(poly_ring k s) /\
            ring_polynomial k (powser_trunc k d (h:(V->num)->A))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `powser_trunc k d (h:(V->num)->A) IN
                ring_carrier(poly_ring k s)` MP_TAC THENL
   [ASM_SIMP_TAC[POWSER_TRUNC_IN_CARRIER];
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]]);;

let SUB_TRUNC = prove
 (`!(k:A ring) (g:num->(1->num)->A) s h d.
        FINITE s /\
        (!i. i IN s ==> g i IN ring_carrier(powser_ring k (:1)) /\
                        coeff 0 (g i) = ring_0 k) /\
        h IN ring_carrier(powser_ring k s)
        ==> powser_trunc k d
             (\m:1->num. coeff (m one)
                (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                   (powser_trunc k (m one) h))) =
            powser_trunc k d
             (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                (powser_trunc k d h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_TRUNC1_EQ; SUB_COEFF] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:num->(1->num)->A`; `s:num->bool`;
                 `powser_trunc k j (h:(num->num)->A)`;
                 `powser_trunc k d (h:(num->num)->A)`; `j:num`]
    SUB_EXTEND_AGREE) THEN
  ASM_SIMP_TAC[SUB_TRUNC_POLY] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[powser_trunc] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN REWRITE_TAC[LE_REFL]]);;

let POWSER_SUBST_HOMOMORPHISM = prove
 (`!(k:A ring) (g:num->(1->num)->A) s.
        FINITE s /\
        (!i. i IN s
             ==> g i IN ring_carrier(powser_ring k (:1)) /\
                 coeff 0 (g i) = ring_0 k)
        ==> ring_homomorphism(powser_ring k s,powser_ring k (:1))
             (\h:(num->num)->A. \m:1->num.
                coeff (m one)
                 (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                    (powser_trunc k (m one) h)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `powser_ring (k:A ring) (:1)`; `s:num->bool`;
                 `poly_const k:A->(1->num)->A`; `g:num->(1->num)->A`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[SUB_IN_CARRIER] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM FUN_EQ_COEFF; SUB_COEFF] THEN X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN
     `powser_trunc k j (ring_1(powser_ring k (s:num->bool))) =
      ring_1(poly_ring (k:A ring) s)`
    SUBST1_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES; POLY_RING_CLAUSES; poly_1;
                  poly_const] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
      REWRITE_TAC[powser_trunc] THEN
      ASM_CASES_TAC `m:num->num = monomial_1` THEN
      ASM_REWRITE_TAC[MONOMIAL_DEG_1; LE_0; COND_ID];
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      REFL_TAC];
    MAP_EVERY X_GEN_TAC [`h1:(num->num)->A`; `h2:(num->num)->A`] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; SUB_COEFF] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `s:num->bool`; `h1:(num->num)->A`; `j:num`]
      SUB_TRUNC_POLY) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:num->bool`; `h2:(num->num)->A`; `j:num`]
      SUB_TRUNC_POLY) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; POWSER_TRUNC_ADD] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_ADD o rand o
      lhand o snd) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_ADD; SUB_COEFF];
    MAP_EVERY X_GEN_TAC [`h1:(num->num)->A`; `h2:(num->num)->A`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` SVC_EQ_TRUNC) THEN X_GEN_TAC `d:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `g:num->(1->num)->A`; `s:num->bool`;
                   `ring_mul (powser_ring k s) (h1:(num->num)->A) h2`;
                   `d:num`] SUB_TRUNC) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `s:num->bool`; t; `d:num`]
        SUB_TRUNC_POLY) THEN
      MP_TAC(ISPECL [`k:A ring`; `g:num->(1->num)->A`; `s:num->bool`; t;
                     `d:num`] SUB_TRUNC))
     [`h1:(num->num)->A`; `h2:(num->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_powerseries k (h1:(num->num)->A) /\
                  ring_powerseries k (h2:(num->num)->A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POWERSERIES; POWSER_RING_MONO; SUBSET_UNIV];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `powser_trunc k d
       (ring_mul (powser_ring k (:1))
         (poly_extend (k,powser_ring k (:1)) (poly_const k)
            (g:num->(1->num)->A) (powser_trunc k d h1))
         (poly_extend (k,powser_ring k (:1)) (poly_const k)
            (g:num->(1->num)->A) (powser_trunc k d h2)))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        W(MP_TAC o PART_MATCH (rand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL
          th) o rand o rand o snd)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUB_TRUNC1_EQ] THEN
      MATCH_MP_TAC SUB_EXTEND_AGREE THEN EXISTS_TAC `s:num->bool` THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `s:num->bool`;
          `ring_mul (powser_ring k s) (h1:(num->num)->A) h2`; `d:num`]
          SUB_TRUNC_POLY) THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; POLY_RING_CLAUSES] THEN
      MP_TAC(ISPECL [`k:A ring`; `d:num`; `h1:(num->num)->A`;
                     `h2:(num->num)->A`] POWSER_TRUNC_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[powser_trunc] THEN SIMP_TAC[];
      REWRITE_TAC[POWSER_RING_CLAUSES] THEN
      MATCH_MP_TAC SVC_TRUNC_MUL_CONG THEN
      ASM_REWRITE_TAC[RING_POWERSERIES; POLY_EXTEND; SUB_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* Values on constants, variables, constant terms and the series w.          *)
(* ------------------------------------------------------------------------- *)

let SUB_TRUNC_CONST = prove
 (`!(k:A ring) d c.
        powser_trunc k d (poly_const k c:(V->num)->A) = poly_const k c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly_const] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[powser_trunc] THEN
  ASM_CASES_TAC `m:V->num = monomial_1` THEN
  ASM_REWRITE_TAC[MONOMIAL_DEG_1; LE_0; COND_ID]);;

let SUB_CONST = prove
 (`!(k:A ring) (g:num->(1->num)->A) c.
        c IN ring_carrier k
        ==> (\m:1->num. coeff (m one)
               (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                  (powser_trunc k (m one) (poly_const k c)))) =
            poly_const k c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF; SUB_COEFF; SUB_TRUNC_CONST] THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POWSER_CONST]);;

let SUB_VAR = prove
 (`!(k:A ring) (g:num->(1->num)->A) i.
        g i IN ring_carrier(powser_ring k (:1)) /\ coeff 0 (g i) = ring_0 k
        ==> (\m:1->num. coeff (m one)
               (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                  (powser_trunc k (m one) (poly_var k i)))) = g i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF; SUB_COEFF] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `powser_trunc k 0 (poly_var k i:(num->num)->A) =
                  poly_const k (ring_0 k)` SUBST1_TAC THENL
     [REWRITE_TAC[poly_var; poly_const] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
      REWRITE_TAC[powser_trunc] THEN
      ASM_CASES_TAC `m = monomial_var (i:num)` THEN
      ASM_REWRITE_TAC[MONOMIAL_DEG_VAR; COND_ID] THEN ARITH_TAC;
      ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POWSER_CONST;
                   RING_0; COEFF_POLY_CONST]];
    ASM_SIMP_TAC[SVF_TRUNC_VAR; ARITH_RULE `~(j = 0) ==> 1 <= j`] THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POWSER_CONST]]);;

let SUB_CONST_TERM = prove
 (`!(k:A ring) (g:num->(1->num)->A) s h.
        h IN ring_carrier(powser_ring k s)
        ==> coeff 0 (\m:1->num. coeff (m one)
                       (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                          (powser_trunc k (m one) h))) = h monomial_1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_COEFF] THEN
  SUBGOAL_THEN `powser_trunc k 0 (h:(num->num)->A) =
                poly_const k (h monomial_1)` SUBST1_TAC THENL
   [REWRITE_TAC[poly_const] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[powser_trunc; LE] THEN
    ASM_CASES_TAC `m:num->num = monomial_1` THEN
    ASM_REWRITE_TAC[MONOMIAL_DEG_1] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(h:(num->num)->A) IN ring_carrier(powser_ring k s)` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[monomial] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `m:num->num` MONOMIAL_DEG_EQ_0_ALT) THEN
    ASM_REWRITE_TAC[monomial; SUBSET_UNIV];
    SUBGOAL_THEN `(h:(num->num)->A) monomial_1 IN ring_carrier k`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(h:(num->num)->A) IN ring_carrier(powser_ring k s)` THEN
      SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
      ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POWSER_CONST;
                   COEFF_POLY_CONST]]]);;

let SUB_WSER = prove
 (`!(k:A ring) (g:num->(1->num)->A) s a b c X.
        FINITE s /\
        (!i. i IN s ==> g i IN ring_carrier(powser_ring k (:1)) /\
                        coeff 0 (g i) = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        X IN ring_carrier(powser_ring k s) /\ X monomial_1 = ring_0 k
        ==> (\m:1->num. coeff (m one)
               (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                  (powser_trunc k (m one)
                     (powser_compose k (ec_wser k a b c) X)))) =
            powser_compose k (ec_wser k a b c)
             (\m:1->num. coeff (m one)
                (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                   (powser_trunc k (m one) X)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:num->(1->num)->A`; `s:num->bool`]
    POWSER_SUBST_HOMOMORPHISM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_wser (k:A ring) a b c`; `X:(num->num)->A`;
                 `s:num->bool`] POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; EC_WSER_LOW] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_tsform (powser_ring k s) (poly_const k a) (poly_const k b)
              (poly_const k c) X (powser_compose k (ec_wser k a b c) X) =
    powser_compose k (ec_wser k a b c) (X:(num->num)->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `X:(num->num)->A`]
      SVW_WSER_COMPOSE_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[POWSER_RING_MONO; SUBSET_UNIV];
      REWRITE_TAC[ec_tsform; POWSER_RING_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (s:num->bool)`;
                 `powser_ring (k:A ring) (:1)`;
     `\h:(num->num)->A. \m:1->num. coeff (m one)
        (poly_extend (k,powser_ring k (:1)) (poly_const k)
           (g:num->(1->num)->A) (powser_trunc k (m one) h))`;
     `poly_const k a:(num->num)->A`; `poly_const k b:(num->num)->A`;
     `poly_const k c:(num->num)->A`; `X:(num->num)->A`;
     `powser_compose k (ec_wser k a b c) (X:(num->num)->A)`]
    SVW_TSFORM_HOM) THEN
  ASM_SIMP_TAC[POWSER_CONST; SUB_CONST] THEN DISCH_TAC THEN
  MATCH_MP_TAC EC_WSER_UNIQUE THEN ASM_REWRITE_TAC[SUB_IN_CARRIER] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:num->(1->num)->A`; `s:num->bool`;
                 `X:(num->num)->A`] SUB_CONST_TERM) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:num->(1->num)->A`; `s:num->bool`;
                 `powser_compose k (ec_wser k a b c) (X:(num->num)->A)`]
    SUB_CONST_TERM) THEN
  ASM_REWRITE_TAC[COEFF_0] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[EC_WSER_LOW] THEN ASM_SMT_TAC[EC_WSER_LOW]);;

let SUB_VAR_FACTOR = prove
 (`!(r:A ring) (v:V) s p.
        p IN ring_carrier(powser_ring r s) /\
        powser_zero_var r v p = poly_0 r
        ==> ?q. q IN ring_carrier(powser_ring r s) /\
                p = poly_mul r (poly_var r v) q`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\m. (p:(V->num)->A) (monomial_mul (monomial_var v) m)` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:V->num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~monomial s (m:V->num)` THEN
    REWRITE_TAC[monomial; CONTRAPOS_THM] THEN
    SUBGOAL_THEN `monomial_vars (m:V->num) SUBSET
                  monomial_vars (monomial_mul (monomial_var v) m)`
    MP_TAC THENL
     [REWRITE_TAC[monomial_vars; monomial_mul; SUBSET; IN_ELIM_THM] THEN
      ARITH_TAC;
      MESON_TAC[FINITE_SUBSET; SUBSET_TRANS]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries r
     (\m. (p:(V->num)->A) (monomial_mul (monomial_var v) m))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POWERSERIES; POWSER_RING_MONO; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_VAR_MUL] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[MONOMIAL_VAR_DIVIDES] THEN
  REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN COND_CASES_TAC THENL
   [AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_div; monomial_var] THEN
    X_GEN_TAC `i:V` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o C AP_THM `m:V->num` o
      check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                       is_comb(rator(lhs(concl th))))) THEN
    ASM_REWRITE_TAC[powser_zero_var; POLY_0]]);;

(* ------------------------------------------------------------------------- *)
(* The chord identities under the substitution T0 = z1, T1 = z2.             *)
(* ------------------------------------------------------------------------- *)

let SUB_CHORD_ALGEBRA = prove
 (`!(R:B ring) a b c b2 c3 t0 t1 l n d di f q w0 w1.
        integral_domain R /\
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        b2 IN ring_carrier R /\ c3 IN ring_carrier R /\
        t0 IN ring_carrier R /\ t1 IN ring_carrier R /\
        l IN ring_carrier R /\ n IN ring_carrier R /\ d IN ring_carrier R /\
        di IN ring_carrier R /\ f IN ring_carrier R /\ q IN ring_carrier R /\
        w0 IN ring_carrier R /\ w1 IN ring_carrier R /\
        ~(t0 = ring_0 R) /\
        b2 = ring_mul R (ring_of_num R 2) b /\
        c3 = ring_mul R (ring_of_num R 3) c /\
        ring_mul R l (ring_sub R t0 t1) = ring_sub R w0 w1 /\
        n = ring_sub R w0 (ring_mul R l t0) /\
        d = ring_add R (ring_1 R)
             (ring_add R (ring_mul R a l)
               (ring_add R (ring_mul R b (ring_pow R l 2))
                           (ring_mul R c (ring_pow R l 3)))) /\
        f = ring_add R (ring_add R t0 t1)
             (ring_mul R
               (ring_mul R n
                 (ring_add R a
                   (ring_add R (ring_mul R b2 l)
                               (ring_mul R c3 (ring_pow R l 2))))) di) /\
        ring_mul R d di = ring_1 R /\
        ec_tsform R a b c t0 w0 = w0 /\
        ring_sub R
         (ec_tsform R a b c (ring_0 R)
            (ring_add R (ring_mul R l (ring_0 R)) n))
         (ring_add R (ring_mul R l (ring_0 R)) n) =
        ring_mul R d
         (ring_mul R (ring_sub R (ring_0 R) t0)
           (ring_mul R (ring_sub R (ring_0 R) t1)
                       (ring_add R (ring_0 R) f))) /\
        ring_sub R f (ring_add R t0 t1) = ring_mul R t0 (ring_mul R t1 q)
        ==> f = ring_add R (ring_add R t0 t1)
                           (ring_mul R t0 (ring_mul R t1 q)) /\
            w0 = ring_add R (ring_mul R l t0) n /\
            w1 = ring_add R (ring_mul R l t1) n /\
            ring_mul R d (ring_sub R f (ring_add R t0 t1)) =
            ring_mul R n
             (ring_add R a
               (ring_add R (ring_mul R b2 l)
                           (ring_mul R c3 (ring_pow R l 2)))) /\
            ring_mul R d
             (ring_sub R (ring_mul R t0 t1)
                         (ring_mul R (ring_add R t0 t1) f)) =
            ring_sub R
             (ring_add R (ring_mul R b (ring_pow R n 2))
                         (ring_mul R c3 (ring_mul R l (ring_pow R n 2)))) l /\
            ring_mul R d (ring_mul R t0 (ring_mul R t1 f)) =
            ring_sub R (ring_mul R c (ring_pow R n 3)) n`,
  REWRITE_TAC[ec_tsform] THEN
  W(fun (asl,w) -> MATCH_ACCEPT_TAC(INTEGRAL_DOMAIN_RULE w)));;

let SUB_HOM_LHS_TAC (hth:thm) : tactic =
  W(fun (asl,w) ->
    let th = RING_HOMOMORPHISM_IMAGE_RULE hth (rand(lhs w)) in
    MP_TAC(itlist DISCH (hyp th) th) THEN
    REPEAT(ANTS_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC; ALL_TAC]) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]));;

let SUB_PUSH_TAC (hth:thm) (th:thm) : tactic =
  let f = rand(concl hth) in
  let l,r = dest_eq(concl th) in
  let thl = RING_HOMOMORPHISM_IMAGE_RULE hth l
  and thr = RING_HOMOMORPHISM_IMAGE_RULE hth r in
  let eq = TRANS (SYM thl) (TRANS (AP_TERM f th) thr) in
  MP_TAC(itlist DISCH (union (hyp thl) (hyp thr)) eq) THEN
  REPEAT(ANTS_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC; ALL_TAC]);;

let EC_FGL_SUBST_CHORD = prove
 (`!(k:A ring) a b c z1 z2 l n d fs.
        integral_domain k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        z1 IN ring_carrier(powser_ring k (:1)) /\ coeff 0 z1 = ring_0 k /\
        z2 IN ring_carrier(powser_ring k (:1)) /\ coeff 0 z2 = ring_0 k /\
        l = (\m:1->num. coeff (m one)
              (poly_extend (k,powser_ring k (:1)) (poly_const k)
                 (\i:num. if i = 0 then z1 else z2)
                 (powser_trunc k (m one) (ec_fgl_slope k a b c)))) /\
        n = (\m:1->num. coeff (m one)
              (poly_extend (k,powser_ring k (:1)) (poly_const k)
                 (\i:num. if i = 0 then z1 else z2)
                 (powser_trunc k (m one) (ec_fgl_icept k a b c)))) /\
        d = (\m:1->num. coeff (m one)
              (poly_extend (k,powser_ring k (:1)) (poly_const k)
                 (\i:num. if i = 0 then z1 else z2)
                 (powser_trunc k (m one) (ec_fgl_lead k a b c)))) /\
        fs = ec_fgl_comp k a b c z1 z2
        ==> l IN ring_carrier(powser_ring k (:1)) /\ coeff 0 l = ring_0 k /\
            n IN ring_carrier(powser_ring k (:1)) /\ coeff 0 n = ring_0 k /\
            ring_unit (powser_ring k (:1)) d /\
            fs IN ring_carrier(powser_ring k (:1)) /\ coeff 0 fs = ring_0 k /\
            (?gg. gg IN ring_carrier(powser_ring k (:1)) /\
                 fs = ring_add (powser_ring k (:1))
                       (ring_add (powser_ring k (:1)) z1 z2)
                       (ring_mul (powser_ring k (:1)) z1
                          (ring_mul (powser_ring k (:1)) z2 gg))) /\
            ring_mul (powser_ring k (:1)) l
              (ring_sub (powser_ring k (:1)) z1 z2) =
            ring_sub (powser_ring k (:1))
              (powser_compose k (ec_wser k a b c) z1)
              (powser_compose k (ec_wser k a b c) z2) /\
            powser_compose k (ec_wser k a b c) z1 =
            ring_add (powser_ring k (:1))
              (ring_mul (powser_ring k (:1)) l z1) n /\
            powser_compose k (ec_wser k a b c) z2 =
            ring_add (powser_ring k (:1))
              (ring_mul (powser_ring k (:1)) l z2) n /\
            powser_compose k (ec_wser k a b c)
              (ring_neg (powser_ring k (:1)) fs) =
            ring_add (powser_ring k (:1))
              (ring_mul (powser_ring k (:1)) l
                 (ring_neg (powser_ring k (:1)) fs)) n /\
            d = ring_add (powser_ring k (:1)) (ring_1(powser_ring k (:1)))
                 (ring_add (powser_ring k (:1))
                   (ring_mul (powser_ring k (:1)) (poly_const k a) l)
                   (ring_add (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1)) (poly_const k b)
                        (ring_pow (powser_ring k (:1)) l 2))
                     (ring_mul (powser_ring k (:1)) (poly_const k c)
                        (ring_pow (powser_ring k (:1)) l 3)))) /\
            ring_mul (powser_ring k (:1)) d
              (ring_sub (powser_ring k (:1)) fs
                 (ring_add (powser_ring k (:1)) z1 z2)) =
            ring_mul (powser_ring k (:1)) n
              (ring_add (powser_ring k (:1)) (poly_const k a)
                (ring_add (powser_ring k (:1))
                  (ring_mul (powser_ring k (:1))
                     (poly_const k (ring_mul k (ring_of_num k 2) b)) l)
                  (ring_mul (powser_ring k (:1))
                     (poly_const k (ring_mul k (ring_of_num k 3) c))
                     (ring_pow (powser_ring k (:1)) l 2)))) /\
            ring_mul (powser_ring k (:1)) d
              (ring_sub (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1)) z1 z2)
                 (ring_mul (powser_ring k (:1))
                    (ring_add (powser_ring k (:1)) z1 z2) fs)) =
            ring_sub (powser_ring k (:1))
              (ring_add (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1)) (poly_const k b)
                    (ring_pow (powser_ring k (:1)) n 2))
                 (ring_mul (powser_ring k (:1))
                    (poly_const k (ring_mul k (ring_of_num k 3) c))
                    (ring_mul (powser_ring k (:1)) l
                       (ring_pow (powser_ring k (:1)) n 2)))) l /\
            ring_mul (powser_ring k (:1)) d
              (ring_mul (powser_ring k (:1)) z1
                 (ring_mul (powser_ring k (:1)) z2 fs)) =
            ring_sub (powser_ring k (:1))
              (ring_mul (powser_ring k (:1)) (poly_const k c)
                 (ring_pow (powser_ring k (:1)) n 3)) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `sg = \h:(num->num)->A. \m:1->num. coeff (m one)
           (poly_extend (k,powser_ring k (:1)) (poly_const k)
              (\i:num. if i = 0 then z1 else z2)
              (powser_trunc k (m one) h))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_fgl_comp]) THEN
  SUBGOAL_THEN
   `!h. (\m:1->num. coeff (m one)
          (poly_extend (k,powser_ring k (:1)) (poly_const k)
             (\i:num. if i = 0 then z1 else z2)
             (powser_trunc k (m one) h))) =
        (sg:((num->num)->A)->(1->num)->A) h`
  (fun th -> RULE_ASSUM_TAC(fun a -> let c = concl a in
     if is_eq c && is_var(lhs c) then SYM(REWRITE_RULE[th] a) else a)) THENL
   [EXPAND_TAC "sg" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP SVF_ATOMS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_ICEPT th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_LEAD th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_FGL th) THEN
    ASSUME_TAC(MATCH_MP SVF_SLOPE_1 th) THEN
    ASSUME_TAC(MATCH_MP EC_FGL_SLOPE_DIFF th) THEN
    STRIP_ASSUME_TAC(MATCH_MP EC_FGL_ZERO_VAR th)) THEN
  (* The substitution T0 = z1, T1 = z2 and its values on the atoms *)
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring k {0,1},powser_ring k (:1))
                     (sg:((num->num)->A)->(1->num)->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN MATCH_MP_TAC POWSER_SUBST_HOMOMORPHISM THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:((num->num)->A)->(1->num)->A) (poly_var k 0) = z1 /\
    sg (poly_var k 1) = z2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN CONJ_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUB_VAR o lhand o snd) THEN
    REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> (sg:((num->num)->A)->(1->num)->A) (poly_const k x) =
            poly_const k x`
  ASSUME_TAC THENL [EXPAND_TAC "sg" THEN SIMP_TAC[SUB_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:((num->num)->A)->(1->num)->A) (poly_const k a) = poly_const k a /\
    sg (poly_const k b) = poly_const k b /\
    sg (poly_const k c) = poly_const k c /\
    sg (poly_const k (ring_mul k (ring_of_num k 2) b)) =
    poly_const k (ring_mul k (ring_of_num k 2) b) /\
    sg (poly_const k (ring_mul k (ring_of_num k 3) c)) =
    poly_const k (ring_mul k (ring_of_num k 3) c)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. (sg:((num->num)->A)->(1->num)->A) h IN
        ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN REWRITE_TAC[SUB_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN ring_carrier(powser_ring k {0,1})
        ==> (sg:((num->num)->A)->(1->num)->A) h monomial_1 = h monomial_1`
  ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\i. if i = 0 then z1 else (z2:(1->num)->A)`;
                   `{0,1}`; `h:(num->num)->A`] SUB_CONST_TERM) THEN
    ASM_REWRITE_TAC[COEFF_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `l IN ring_carrier(powser_ring (k:A ring) (:1)) /\
    n IN ring_carrier(powser_ring k (:1)) /\
    fs IN ring_carrier(powser_ring k (:1)) /\
    coeff 0 l = ring_0 (k:A ring) /\ coeff 0 n = ring_0 k /\
    coeff 0 fs = ring_0 k /\ ring_unit (powser_ring k (:1)) d`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COEFF_0; RING_UNIT_POWSER_RING] THEN
    MAP_EVERY EXPAND_TAC ["l"; "n"; "fs"; "d"] THEN
    ASM_SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  (* The w-series at T0, T1 and -F under the substitution *)
  SUBGOAL_THEN
   `ring_neg (powser_ring k {0,1}) (ec_fgl k a b c) IN
    ring_carrier(powser_ring k {0,1}) /\
    ring_neg (powser_ring k {0,1}) (ec_fgl k a b c) monomial_1 =
    ring_0 (k:A ring) /\
    (sg:((num->num)->A)->(1->num)->A)
      (ring_neg (powser_ring k {0,1}) (ec_fgl k a b c)) =
    ring_neg (powser_ring k (:1)) fs`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_NEG];
      REWRITE_TAC[POWSER_RING_CLAUSES; poly_neg] THEN
      ASM_REWRITE_TAC[RING_NEG_0];
      FIRST_ASSUM(fun hth ->
        if rand(concl hth) = `sg:((num->num)->A)->(1->num)->A`
        then MP_TAC(SPEC `ec_fgl (k:A ring) a b c`
                      (MATCH_MP RING_HOMOMORPHISM_NEG hth))
        else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_compose k (ec_wser k a b c)
      (ring_neg (powser_ring k {0,1}) (ec_fgl k a b c)) IN
    ring_carrier(powser_ring (k:A ring) {0,1})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ec_wser (k:A ring) a b c`;
                   `ring_neg (powser_ring k {0,1}) (ec_fgl (k:A ring) a b c)`;
                   `{0,1}`] POWSER_COMPOSE_IN_CARRIER) THEN
    ASM_SIMP_TAC[EC_WSER_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ring_carrier(powser_ring k {0,1}) /\ X monomial_1 = ring_0 k
        ==> (sg:((num->num)->A)->(1->num)->A)
              (powser_compose k (ec_wser k a b c) X) =
            powser_compose k (ec_wser k a b c) (sg X)`
  MP_TAC THENL
   [EXPAND_TAC "sg" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SUB_WSER THEN
    EXISTS_TAC `{0,1}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `poly_var k 0:(num->num)->A` th) THEN
    MP_TAC(SPEC `poly_var k 1:(num->num)->A` th) THEN
    MP_TAC(SPEC `ring_neg (powser_ring k {0,1}) (ec_fgl k a b c):
                 (num->num)->A` th)) THEN
  ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1] THEN REPEAT DISCH_TAC THEN
  (* F - T0 - T1 = T0 T1 G *)
  SUBGOAL_THEN
   `?G. G IN ring_carrier(powser_ring k {0,1}) /\
        ring_sub (powser_ring k {0,1}) (ec_fgl k a b c)
          (ring_add (powser_ring k {0,1}) (poly_var k 0) (poly_var k 1)) =
        ring_mul (powser_ring k {0,1}) (poly_var k 0)
          (ring_mul (powser_ring k {0,1}) (poly_var k 1) (G:(num->num)->A))`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC
     `H = ring_sub (powser_ring k {0,1}) (ec_fgl k a b c)
           (ring_add (powser_ring k {0,1}) (poly_var k 0)
                     (poly_var (k:A ring) 1))` THEN
    SUBGOAL_THEN `(H:(num->num)->A) IN ring_carrier(powser_ring k {0,1})`
    ASSUME_TAC THENL [EXPAND_TAC "H" THEN RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `0`; `{0,1}`] POWSER_ZERO_VAR_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`k:A ring`; `1`; `{0,1}`] POWSER_ZERO_VAR_HOMOMORPHISM) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `powser_zero_var k 0 (H:(num->num)->A) = poly_0 k /\
                  powser_zero_var k 1 H = poly_0 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN CONJ_TAC THENL
       [FIRST_ASSUM(fun hth ->
          if rand(concl hth) = `powser_zero_var (k:A ring) 0`
          then SUB_HOM_LHS_TAC hth else NO_TAC) THEN
        ASM_REWRITE_TAC[POWSER_ZERO_VAR_VAR; ARITH_EQ] THEN
        SUBGOAL_THEN
         `poly_0 k = ring_0 (powser_ring (k:A ring) {0,1}) :(num->num)->A`
        SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_ADD_LZERO; RING_SUB_REFL];
        FIRST_ASSUM(fun hth ->
          if rand(concl hth) = `powser_zero_var (k:A ring) 1`
          then SUB_HOM_LHS_TAC hth else NO_TAC) THEN
        ASM_REWRITE_TAC[POWSER_ZERO_VAR_VAR; ARITH_EQ] THEN
        SUBGOAL_THEN
         `poly_0 k = ring_0 (powser_ring (k:A ring) {0,1}) :(num->num)->A`
        SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_ADD_RZERO; RING_SUB_REFL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `0`; `{0,1}`; `H:(num->num)->A`]
      SUB_VAR_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(num->num)->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `powser_zero_var k 1 (Q:(num->num)->A) = poly_0 k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `0`] SVD_VAR_MUL_CANCEL) THEN
      REWRITE_TAC[RING_POWERSERIES_0] THEN CONJ_TAC THENL
       [REWRITE_TAC[RING_POWERSERIES] THEN
        MATCH_MP_TAC POWSER_RING_MONO THEN EXISTS_TAC `{0,1}` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `powser_ring (k:A ring) {0,1}` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`poly_var k 0:(num->num)->A`;
                                  `Q:(num->num)->A`] o
        MATCH_MP RING_HOMOMORPHISM_MUL o
        check (fun th -> rand(concl th) = `powser_zero_var (k:A ring) 1`)) THEN
      ASM_REWRITE_TAC[POWSER_RING_CLAUSES; POWSER_ZERO_VAR_VAR; ARITH_EQ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> lhs(concl th) =
        `H:(num->num)->A`)) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `poly_mul k (poly_var k 0) (poly_0 k) =
                    ring_mul (powser_ring k {0,1}) (poly_var k 0)
                             (ring_0 (powser_ring (k:A ring) {0,1}))`
      SUBST1_TAC THENL
       [REWRITE_TAC[POWSER_RING_CLAUSES];
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN REWRITE_TAC[POWSER_RING_CLAUSES]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `1`; `{0,1}`; `Q:(num->num)->A`]
      SUB_VAR_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `G:(num->num)->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `G:(num->num)->A` THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  (* The chord identities in k[[T0,T1]] *)
  SUBGOAL_THEN
   `~(poly_var k 0 = ring_0 (powser_ring (k:A ring) {0,1}))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o C AP_THM `monomial_var 0:num->num`) THEN
    REWRITE_TAC[poly_var; poly_0; poly_const] THEN
    SUBGOAL_THEN `~(monomial_var 0:num->num = monomial_1)`
     (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_THEN(MP_TAC o AP_TERM `monomial_deg:(num->num)->num`) THEN
      REWRITE_TAC[MONOMIAL_DEG_VAR; MONOMIAL_DEG_1; ARITH_EQ];
      ASM_SMT_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING;
                    TRIVIAL_RING_10]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring k {0,1}) (ec_fgl_lead k a b c)
      (ring_inv (powser_ring k (:num)) (ec_fgl_lead k a b c)) =
    ring_1 (powser_ring (k:A ring) {0,1})`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV o
      check (fun th -> concl th =
        `ring_unit (powser_ring k (:num))
                   (ec_fgl_lead (k:A ring) a b c)`)) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_tsform (powser_ring k {0,1}) (poly_const k a) (poly_const k b)
      (poly_const k c) (poly_var k 0)
      (powser_compose k (ec_wser k a b c) (poly_var k 0)) =
    powser_compose k (ec_wser k a b c) (poly_var (k:A ring) 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`;
                   `poly_var k 0:(num->num)->A`] SVW_WSER_COMPOSE_EQ) THEN
    ASM_REWRITE_TAC[POWSER_VAR; IN_UNIV; POLY_VAR_MONOMIAL_1] THEN
    REWRITE_TAC[ec_tsform; POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (powser_ring k {0,1})
     (ec_tsform (powser_ring k {0,1}) (poly_const k a) (poly_const k b)
        (poly_const k c) (ring_0 (powser_ring k {0,1}))
        (ring_add (powser_ring k {0,1})
          (ring_mul (powser_ring k {0,1}) (ec_fgl_slope k a b c)
                    (ring_0 (powser_ring k {0,1})))
          (ec_fgl_icept k a b c)))
     (ring_add (powser_ring k {0,1})
        (ring_mul (powser_ring k {0,1}) (ec_fgl_slope k a b c)
                  (ring_0 (powser_ring k {0,1})))
        (ec_fgl_icept k a b c)) =
    ring_mul (powser_ring k {0,1}) (ec_fgl_lead k a b c)
     (ring_mul (powser_ring k {0,1})
       (ring_sub (powser_ring k {0,1}) (ring_0 (powser_ring k {0,1}))
                 (poly_var k 0))
       (ring_mul (powser_ring k {0,1})
         (ring_sub (powser_ring k {0,1}) (ring_0 (powser_ring k {0,1}))
                   (poly_var k 1))
         (ring_add (powser_ring k {0,1}) (ring_0 (powser_ring k {0,1}))
                   (ec_fgl (k:A ring) a b c))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`;
                   `ring_0 (powser_ring (k:A ring) (:num))`] EC_FGL_CUBIC) THEN
    ASM_REWRITE_TAC[RING_0] THEN REWRITE_TAC[ec_tsform; POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (k:A ring) {0,1}`;
    `poly_const k a:(num->num)->A`; `poly_const k b:(num->num)->A`;
    `poly_const k c:(num->num)->A`;
    `poly_const k (ring_mul k (ring_of_num k 2) b):(num->num)->A`;
    `poly_const k (ring_mul k (ring_of_num k 3) c):(num->num)->A`;
    `poly_var k 0:(num->num)->A`; `poly_var k 1:(num->num)->A`;
    `ec_fgl_slope (k:A ring) a b c`; `ec_fgl_icept (k:A ring) a b c`;
    `ec_fgl_lead (k:A ring) a b c`;
    `ring_inv (powser_ring k (:num)) (ec_fgl_lead (k:A ring) a b c)`;
    `ec_fgl (k:A ring) a b c`; `G:(num->num)->A`;
    `powser_compose k (ec_wser k a b c) (poly_var k 0):(num->num)->A`;
    `powser_compose k (ec_wser k a b c) (poly_var k 1):(num->num)->A`]
   SUB_CHORD_ALGEBRA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ASM_REWRITE_TAC[INTEGRAL_DOMAIN_POWSER_RING] THEN NO_TAC;
           REWRITE_TAC[RING_OF_NUM_POWSER_RING; POWSER_RING_CLAUSES] THEN
           ASM_SIMP_TAC[POLY_CONST_MUL; RING_OF_NUM] THEN NO_TAC;
           REWRITE_TAC[POWSER_RING_CLAUSES] THEN
           FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[ec_fgl_icept; POWSER_RING_CLAUSES] THEN NO_TAC;
           REWRITE_TAC[ec_fgl_lead; POWSER_RING_CLAUSES] THEN NO_TAC;
           REWRITE_TAC[ec_fgl; ec_fgl_next; ring_div; POWSER_RING_CLAUSES]
           THEN NO_TAC];
    DISCH_THEN(LABEL_TAC "alg")] THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring k {0,1}) (ec_fgl_slope k a b c)
      (ring_sub (powser_ring k {0,1}) (poly_var k 0) (poly_var k 1)) =
    ring_sub (powser_ring k {0,1})
      (powser_compose k (ec_wser k a b c) (poly_var k 0))
      (powser_compose k (ec_wser k a b c) (poly_var (k:A ring) 1)) /\
    powser_compose k (ec_wser k a b c)
      (ring_neg (powser_ring k {0,1}) (ec_fgl k a b c)) =
    ring_add (powser_ring k {0,1})
      (ring_mul (powser_ring k {0,1}) (ec_fgl_slope k a b c)
         (ring_neg (powser_ring k {0,1}) (ec_fgl k a b c)))
      (ec_fgl_icept (k:A ring) a b c) /\
    ec_fgl_lead k a b c =
    ring_add (powser_ring k {0,1}) (ring_1 (powser_ring k {0,1}))
     (ring_add (powser_ring k {0,1})
       (ring_mul (powser_ring k {0,1}) (poly_const k a)
          (ec_fgl_slope k a b c))
       (ring_add (powser_ring k {0,1})
         (ring_mul (powser_ring k {0,1}) (poly_const k b)
            (ring_pow (powser_ring k {0,1}) (ec_fgl_slope k a b c) 2))
         (ring_mul (powser_ring k {0,1}) (poly_const k c)
            (ring_pow (powser_ring k {0,1})
               (ec_fgl_slope (k:A ring) a b c) 3))))`
  (LABEL_TAC "more") THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES] THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_THIRD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[POWSER_RING_CLAUSES] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      REWRITE_TAC[ec_fgl_lead; POWSER_RING_CLAUSES]];
    ALL_TAC] THEN
  (* Apply the substitution *)
  REMOVE_THEN "alg" (fun alg -> REMOVE_THEN "more" (fun more ->
    FIRST_ASSUM(fun hth ->
      if rand(concl hth) <> `sg:((num->num)->A)->(1->num)->A`
      then failwith "hom" else
      EVERY (map (SUB_PUSH_TAC hth) (CONJUNCTS alg @ CONJUNCTS more))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `(sg:((num->num)->A)->(1->num)->A) G` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The chord-tangent law with multiplicities, and the formal group           *)
(* law over Laurent series.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The chord-tangent law with multiplicities.                                *)
(* ------------------------------------------------------------------------- *)

let LSM_TANGENT = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x1 x3 y1 l n.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x1 IN ring_carrier f /\ x3 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        ring_add f x1 (ring_add f x1 x3) =
        ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l)) a2 /\
        ring_add f (ring_mul f x1 x1)
          (ring_add f (ring_mul f x1 x3) (ring_mul f x1 x3)) =
        ring_sub f a4
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
             (ring_add f (ring_mul f a1 n) (ring_mul f a3 l))) /\
        ring_mul f x1 (ring_mul f x1 x3) =
        ring_sub f (ring_add f (ring_pow f n 2) (ring_mul f a3 n)) a6
        ==> ring_add f (ring_pow f y1 2)
              (ring_add f (ring_mul f a1 (ring_mul f x1 y1))
                          (ring_mul f a3 y1)) =
            ring_add f (ring_pow f x1 3)
              (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                          (ring_add f (ring_mul f a4 x1) a6)) /\
            ring_mul f l
              (ring_add f (ring_mul f (ring_of_num f 2) y1)
                          (ring_add f (ring_mul f a1 x1) a3)) =
            ring_sub f
              (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f (ring_mul f (ring_of_num f 2)
                                         (ring_mul f a2 x1)) a4))
              (ring_mul f a1 y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `y1:A`)) THEN
  CONJ_TAC THEN RING_TAC);;

let LSM_NOT_SINGULAR = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x y l.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ l IN ring_carrier f /\
        ring_add f (ring_pow f y 2)
          (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
        ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                      (ring_add f (ring_mul f a4 x) a6)) /\
        ring_mul f l
          (ring_add f (ring_mul f (ring_of_num f 2) y)
                      (ring_add f (ring_mul f a1 x) a3)) =
        ring_sub f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
             (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x)) a4))
          (ring_mul f a1 y)
        ==> ~(ring_add f (ring_mul f (ring_of_num f 2) y)
                         (ring_add f (ring_mul f a1 x) a3) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_SINGULAR_DISC) THEN
  ASM_REWRITE_TAC[ec_curve; ec_points] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     rhs(concl th) = `ring_0(f:A ring)`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     is_comb(lhs(concl th)) && rator(rator(lhs(concl th))) =
     `ring_mul (f:A ring)`)) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let LSM_THIRD = prove
 (`!(f:A ring) a1 a2 a3 x1 x2 x3 y1 y3 l n.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y3 = ring_add f (ring_mul f l x3) n /\
        ring_add f x1 (ring_add f x2 x3) =
        ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l)) a2
        ==> SOME(ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                            (ring_add f a2 (ring_add f x1 x2)),
                 ring_sub f
                  (ring_neg f
                    (ring_add f
                      (ring_mul f (ring_add f l a1)
                        (ring_sub f
                          (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                          (ring_add f a2 (ring_add f x1 x2))))
                      (ring_sub f y1 (ring_mul f l x1))))
                  a3) =
            SOME(x3,ring_neg f (ring_add f y3 (ring_add f (ring_mul f a1 x3)
                                                        a3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
               (ring_add f a2 (ring_add f x1 x2)) = (x3:A)`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_add f x1 (ring_add f x2 x3) =
      ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l)) (a2:A)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC);;

let EC_LINE_SUM_MULT = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x1 y1 x2 y2 x3 y3 l n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        y3 = ring_add f (ring_mul f l x3) n /\
        ring_add f x1 (ring_add f x2 x3) =
        ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l)) a2 /\
        ring_add f (ring_mul f x1 x2)
          (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)) =
        ring_sub f a4
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
             (ring_add f (ring_mul f a1 n) (ring_mul f a3 l))) /\
        ring_mul f x1 (ring_mul f x2 x3) =
        ring_sub f (ring_add f (ring_pow f n 2) (ring_mul f a3 n)) a6
        ==> ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            ec_neg(f,a1,a2,a3,a4,a6) (SOME(x3,y3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = v))) [`y1:A`; `y2:A`; `y3:A`] THEN
  REWRITE_TAC[ec_add; ec_neg; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `x1:A = x2` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `x3:A`; `ring_add f (ring_mul f l x1) (n:A)`;
                   `l:A`; `n:A`] LSM_TANGENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_add f (ring_add f (ring_mul f l x1) n)
        (ring_add f (ring_add f (ring_mul f l x1) n)
                    (ring_add f (ring_mul f a1 x1) a3)) =
      ring_add f (ring_mul f (ring_of_num f 2)
                             (ring_add f (ring_mul f l x1) n))
                 (ring_add f (ring_mul f a1 x1) (a3:A))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `ring_add f (ring_mul f l x1) (n:A)`; `l:A`]
           LSM_NOT_SINGULAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th)] THEN
    SUBGOAL_THEN
     `ring_div f
       (ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1)) a4))
         (ring_mul f a1 (ring_add f (ring_mul f l x1) n)))
       (ring_add f (ring_mul f (ring_of_num f 2)
                               (ring_add f (ring_mul f l x1) n))
                   (ring_add f (ring_mul f a1 x1) a3)) = (l:A)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC];
    REWRITE_TAC[ASSUME `~(x1:A = x2)`] THEN
    SUBGOAL_THEN
     `ring_div f (ring_sub f (ring_add f (ring_mul f l x2) n)
                             (ring_add f (ring_mul f l x1) n))
                 (ring_sub f x2 x1) = (l:A)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_SUB_EQ_0] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ALL_TAC]] THEN
  MATCH_MP_TAC LSM_THIRD THEN EXISTS_TAC `n:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Laurent points lie on the curve.                                          *)
(* ------------------------------------------------------------------------- *)

let LSM_WCOMP = prove
 (`!(f:A ring) a b c z.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> powser_compose f (ec_wser f a b c) z IN
            ring_carrier(powser_ring f (:1)) /\
            coeff 0 (powser_compose f (ec_wser f a b c) z) = ring_0 f /\
            ec_tsform (powser_ring f (:1)) (poly_const f a) (poly_const f b)
              (poly_const f c) z (powser_compose f (ec_wser f a b c) z) =
            powser_compose f (ec_wser f a b c) z /\
            (~(z = poly_0 f)
             ==> ~(powser_compose f (ec_wser f a b c) z = poly_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COEFF_0]) THEN REWRITE_TAC[COEFF_0] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z:(1->num)->A`;
                 `(:1)`] POWSER_COMPOSE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_LOW) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; COEFF_0] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z:(1->num)->A`]
    SVW_WSER_COMPOSE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC
   `ec_tsform (powser_ring f (:1)) (poly_const f a) (poly_const f b)
      (poly_const f c) z (powser_compose f (ec_wser f a b c) z) =
    powser_compose f (ec_wser f a b c) (z:(1->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_CLAUSES)] THEN
  ASM_SIMP_TAC[SVW_TSFORM_0; POWSER_CONST] THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `z:(1->num)->A`; `3`]
    INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; ARITH_EQ]);;

let LSM_CURVE_FIELD = prove
 (`!(K:B ring) a b c z w.
        field K /\ a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ z IN ring_carrier K /\ w IN ring_carrier K /\
        ~(w = ring_0 K) /\ ec_tsform K a b c z w = w
        ==> ring_add K (ring_pow K (ring_inv K w) 2)
              (ring_add K (ring_mul K (ring_0 K)
                             (ring_mul K (ring_div K z w) (ring_inv K w)))
                          (ring_mul K (ring_0 K) (ring_inv K w))) =
            ring_add K (ring_pow K (ring_div K z w) 3)
              (ring_add K (ring_mul K a (ring_pow K (ring_div K z w) 2))
                          (ring_add K (ring_mul K b (ring_div K z w)) c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul K w (ring_inv K w) = ring_1 (K:B ring)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv K w IN ring_carrier (K:B ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  SPEC_TAC(`ring_inv K w:B`,`v:B`) THEN
  UNDISCH_TAC `ec_tsform K a b c z w = (w:B)` THEN
  REWRITE_TAC[ec_tsform] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let EC_LPOINT_CURVE = prove
 (`!(f:A ring) a b c z.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> ec_curve(ec_lcurve f a b c) (ec_lpoint f a b c z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_lcurve; ec_lpoint] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ec_curve] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z:(1->num)->A`]
    LSM_WCOMP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = powser_compose f (ec_wser f a b c) (z:(1->num)->A)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(powser_ring f (:1))
        ==> laurent_embed f u IN ring_carrier(laurent_field (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(laurent_embed f w = ring_0(laurent_field (f:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field(f:A ring)`;
                   `laurent_embed(f:A ring)`; `w:(1->num)->A`]
           RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field(f:A ring)`;
                 `laurent_embed(f:A ring)`; `poly_const f a:(1->num)->A`;
                 `poly_const f b:(1->num)->A`; `poly_const f c:(1->num)->A`;
                 `z:(1->num)->A`; `w:(1->num)->A`] SVW_TSFORM_HOM) THEN
  ASM_REWRITE_TAC[POWSER_CONST] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC LSM_CURVE_FIELD THEN ASM_SIMP_TAC[POWSER_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Vieta relations in x from the cubic in t, by linear combinations:         *)
(* LSM_COMBO_TAC proves l = r from labelled equations L_k = R_k and          *)
(* cofactors c_k such that l - r = sum c_k (L_k - R_k) identically.          *)
(* ------------------------------------------------------------------------- *)

let LSM_COMBO_TAC (rng:term) (cls:(term*string) list) : tactic =
  W(fun (asl,w) ->
    let cths = map (fun (c,lab) -> c,assoc lab asl) cls in
    let l,r = dest_eq w in
    let op s = mk_icomb(mk_const(s,[]),rng) in
    let add x y = mk_comb(mk_comb(op "ring_add",x),y)
    and mul x y = mk_comb(mk_comb(op "ring_mul",x),y)
    and sub x y = mk_comb(mk_comb(op "ring_sub",x),y) in
    let zero = mk_icomb(mk_const("ring_0",[]),rng) in
    let es = map (fun (_,th) -> let lk,rk = dest_eq(concl th) in sub lk rk)
                 cths in
    let mid = add r (end_itlist add (map2 (fun (c,_) e -> mul c e) cths es)) in
    TRANS_TAC EQ_TRANS mid THEN CONJ_TAC THENL
     [ZCC_PURE_RING_TAC;
      MAP_EVERY (fun ((_,th),e) ->
        SUBGOAL_THEN (mk_eq(e,zero)) SUBST1_TAC THENL
         [SUBST1_TAC th THEN MATCH_MP_TAC RING_SUB_REFL THEN
          RING_CARRIER_TAC;
          ALL_TAC]) (zip cths es) THEN
      ZCC_PURE_RING_TAC]);;

let LSM_LABEL_TAC (labs:string list) : tactic =
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
                                 (zip labs (CONJUNCTS th)));;

let LSM_SYM_RING = prove
 (`!(K:B ring) a b c lam nu d z1 z2 fs s1 s2 s3.
        a IN ring_carrier K /\ b IN ring_carrier K /\ c IN ring_carrier K /\
        lam IN ring_carrier K /\ nu IN ring_carrier K /\ d IN ring_carrier K /\
        z1 IN ring_carrier K /\ z2 IN ring_carrier K /\ fs IN ring_carrier K /\
        s1 = ring_add K (ring_mul K lam z1) nu /\
        s2 = ring_add K (ring_mul K lam z2) nu /\
        s3 = ring_add K (ring_mul K lam (ring_neg K fs)) nu /\
        d = ring_add K (ring_1 K)
             (ring_add K (ring_mul K a lam)
               (ring_add K (ring_mul K b (ring_pow K lam 2))
                           (ring_mul K c (ring_pow K lam 3)))) /\
        ring_mul K d (ring_sub K fs (ring_add K z1 z2)) =
        ring_mul K nu
         (ring_add K a
           (ring_add K (ring_mul K (ring_mul K (ring_of_num K 2) b) lam)
              (ring_mul K (ring_mul K (ring_of_num K 3) c)
                 (ring_pow K lam 2)))) /\
        ring_mul K d
          (ring_sub K (ring_mul K z1 z2) (ring_mul K (ring_add K z1 z2) fs)) =
        ring_sub K
          (ring_add K (ring_mul K b (ring_pow K nu 2))
             (ring_mul K (ring_mul K (ring_of_num K 3) c)
                (ring_mul K lam (ring_pow K nu 2)))) lam /\
        ring_mul K d (ring_mul K z1 (ring_mul K z2 fs)) =
        ring_sub K (ring_mul K c (ring_pow K nu 3)) nu
        ==> ring_mul K d (ring_mul K s1 (ring_mul K s2 s3)) =
            ring_pow K nu 3 /\
            ring_mul K d
              (ring_add K (ring_mul K z1 (ring_mul K s2 s3))
                 (ring_add K (ring_mul K z2 (ring_mul K s1 s3))
                    (ring_mul K (ring_neg K fs) (ring_mul K s1 s2)))) =
            ring_sub K (ring_mul K (ring_pow K lam 2) nu)
                       (ring_mul K a (ring_pow K nu 3)) /\
            ring_mul K d
              (ring_add K (ring_mul K z1 (ring_mul K z2 s3))
                 (ring_add K (ring_mul K z1 (ring_mul K (ring_neg K fs) s2))
                    (ring_mul K z2 (ring_mul K (ring_neg K fs) s1)))) =
            ring_add K (ring_mul K (ring_of_num K 2) (ring_mul K lam nu))
                       (ring_mul K b (ring_pow K nu 3)) /\
            ring_mul K d (ring_mul K z1 (ring_mul K z2 (ring_neg K fs))) =
            ring_sub K nu (ring_mul K c (ring_pow K nu 3))`,
  REPEAT GEN_TAC THEN
  LSM_LABEL_TAC ["ca"; "cb"; "cc"; "cl"; "cn"; "cd"; "c1"; "c2"; "cf";
                 "s1"; "s2"; "s3"; "h10"; "h11"; "h12"; "h13"] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l SUBST_ALL_TAC) ["s1"; "s2"; "s3"] THEN
  REPEAT CONJ_TAC THENL
   [LSM_COMBO_TAC `K:B ring`
     [`ring_neg K (ring_pow K lam 3):B`,"h13";
      `ring_mul K (ring_pow K lam 2) nu:B`,"h12";
      `ring_neg K (ring_mul K lam (ring_pow K nu 2)):B`,"h11";
      `ring_pow K nu 3:B`,"h10"];
    LSM_COMBO_TAC `K:B ring`
     [`ring_neg K (ring_mul K (ring_of_num K 3) (ring_pow K lam 2)):B`,"h13";
      `ring_mul K (ring_of_num K 2) (ring_mul K lam nu):B`,"h12";
      `ring_neg K (ring_pow K nu 2):B`,"h11"];
    LSM_COMBO_TAC `K:B ring`
     [`ring_neg K (ring_mul K (ring_of_num K 3) lam):B`,"h13";
      `nu:B`,"h12"];
    LSM_COMBO_TAC `K:B ring` [`ring_neg K (ring_1 K):B`,"h13"]]);;

let LSM_VIETA_INV = prove
 (`!(K:B ring) a b c lam nu d z1 z2 z3 s1 s2 s3 i1 i2 i3 ni.
        a IN ring_carrier K /\ b IN ring_carrier K /\ c IN ring_carrier K /\
        lam IN ring_carrier K /\ nu IN ring_carrier K /\ d IN ring_carrier K /\
        z1 IN ring_carrier K /\ z2 IN ring_carrier K /\ z3 IN ring_carrier K /\
        s1 IN ring_carrier K /\ s2 IN ring_carrier K /\ s3 IN ring_carrier K /\
        i1 IN ring_carrier K /\ i2 IN ring_carrier K /\ i3 IN ring_carrier K /\
        ni IN ring_carrier K /\
        ring_mul K s1 i1 = ring_1 K /\ ring_mul K s2 i2 = ring_1 K /\
        ring_mul K s3 i3 = ring_1 K /\ ring_mul K nu ni = ring_1 K /\
        s1 = ring_add K (ring_mul K lam z1) nu /\
        s2 = ring_add K (ring_mul K lam z2) nu /\
        s3 = ring_add K (ring_mul K lam z3) nu /\
        ring_mul K d (ring_mul K s1 (ring_mul K s2 s3)) = ring_pow K nu 3 /\
        ring_mul K d
          (ring_add K (ring_mul K z1 (ring_mul K s2 s3))
             (ring_add K (ring_mul K z2 (ring_mul K s1 s3))
                (ring_mul K z3 (ring_mul K s1 s2)))) =
        ring_sub K (ring_mul K (ring_pow K lam 2) nu)
                   (ring_mul K a (ring_pow K nu 3)) /\
        ring_mul K d
          (ring_add K (ring_mul K z1 (ring_mul K z2 s3))
             (ring_add K (ring_mul K z1 (ring_mul K z3 s2))
                (ring_mul K z2 (ring_mul K z3 s1)))) =
        ring_add K (ring_mul K (ring_of_num K 2) (ring_mul K lam nu))
                   (ring_mul K b (ring_pow K nu 3)) /\
        ring_mul K d (ring_mul K z1 (ring_mul K z2 z3)) =
        ring_sub K nu (ring_mul K c (ring_pow K nu 3))
        ==> i1 = ring_add K (ring_mul K (ring_mul K (ring_neg K lam) ni)
                                        (ring_mul K z1 i1)) ni /\
            i2 = ring_add K (ring_mul K (ring_mul K (ring_neg K lam) ni)
                                        (ring_mul K z2 i2)) ni /\
            i3 = ring_add K (ring_mul K (ring_mul K (ring_neg K lam) ni)
                                        (ring_mul K z3 i3)) ni /\
            ring_add K (ring_mul K z1 i1)
              (ring_add K (ring_mul K z2 i2) (ring_mul K z3 i3)) =
            ring_sub K
              (ring_add K (ring_pow K (ring_mul K (ring_neg K lam) ni) 2)
                 (ring_mul K (ring_0 K) (ring_mul K (ring_neg K lam) ni))) a /\
            ring_add K (ring_mul K (ring_mul K z1 i1) (ring_mul K z2 i2))
              (ring_add K (ring_mul K (ring_mul K z1 i1) (ring_mul K z3 i3))
                 (ring_mul K (ring_mul K z2 i2) (ring_mul K z3 i3))) =
            ring_sub K b
              (ring_add K
                 (ring_mul K (ring_of_num K 2)
                    (ring_mul K (ring_mul K (ring_neg K lam) ni) ni))
                 (ring_add K (ring_mul K (ring_0 K) ni)
                    (ring_mul K (ring_0 K)
                       (ring_mul K (ring_neg K lam) ni)))) /\
            ring_mul K (ring_mul K z1 i1)
              (ring_mul K (ring_mul K z2 i2) (ring_mul K z3 i3)) =
            ring_sub K
              (ring_add K (ring_pow K ni 2) (ring_mul K (ring_0 K) ni)) c`,
  REPEAT GEN_TAC THEN
  LSM_LABEL_TAC ["ca"; "cb"; "cc"; "cl"; "cn"; "cd"; "c1"; "c2"; "c3";
                 "d1"; "d2"; "d3"; "k1"; "k2"; "k3"; "kn";
                 "j1"; "j2"; "j3"; "jn"; "e1"; "e2"; "e3";
                 "p0"; "p1"; "p2"; "p3"] THEN
  SUBGOAL_THEN
   `ring_mul K i1 (ring_mul K i2 i3) = ring_mul K d (ring_pow K ni 3):B`
  (LABEL_TAC "ei") THENL
   [LSM_COMBO_TAC `K:B ring`
     [`ring_neg K (ring_mul K (ring_mul K i1 (ring_mul K i2 i3))
        (ring_add K (ring_1 K) (ring_add K (ring_mul K nu ni)
           (ring_mul K (ring_pow K nu 2) (ring_pow K ni 2))))):B`,"jn";
      `ring_neg K (ring_mul K (ring_pow K ni 3)
                              (ring_mul K i1 (ring_mul K i2 i3))):B`,"p0";
      `ring_mul K d (ring_pow K ni 3):B`,"j1";
      `ring_mul K (ring_mul K d (ring_pow K ni 3)) (ring_mul K s1 i1):B`,
      "j2";
      `ring_mul K (ring_mul K d (ring_pow K ni 3))
                  (ring_mul K (ring_mul K s1 i1) (ring_mul K s2 i2)):B`,
      "j3"];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [LSM_COMBO_TAC `K:B ring`
     [`ni:B`,"j1"; `ring_neg K i1:B`,"jn";
      `ring_neg K (ring_mul K ni i1):B`,"e1"];
    LSM_COMBO_TAC `K:B ring`
     [`ni:B`,"j2"; `ring_neg K i2:B`,"jn";
      `ring_neg K (ring_mul K ni i2):B`,"e2"];
    LSM_COMBO_TAC `K:B ring`
     [`ni:B`,"j3"; `ring_neg K i3:B`,"jn";
      `ring_neg K (ring_mul K ni i3):B`,"e3"];
    LSM_COMBO_TAC `K:B ring`
     [`ring_add K (ring_mul K z1 (ring_mul K s2 s3))
         (ring_add K (ring_mul K z2 (ring_mul K s1 s3))
            (ring_mul K z3 (ring_mul K s1 s2))):B`,"ei";
      `ring_pow K ni 3:B`,"p1";
      `ring_sub K (ring_mul K (ring_pow K lam 2) (ring_pow K ni 2))
         (ring_mul K a
           (ring_add K (ring_1 K) (ring_add K (ring_mul K nu ni)
              (ring_mul K (ring_pow K nu 2) (ring_pow K ni 2))))):B`,"jn";
      `ring_neg K (ring_add K (ring_mul K (ring_mul K z2 i2)
                                         (ring_mul K s3 i3))
                    (ring_mul K (ring_mul K z3 i3) (ring_mul K s2 i2))):B`,
      "j1";
      `ring_neg K (ring_add K (ring_mul K (ring_mul K z1 i1)
                                         (ring_mul K s3 i3))
                    (ring_mul K z3 i3)):B`,"j2";
      `ring_neg K (ring_add K (ring_mul K z1 i1) (ring_mul K z2 i2)):B`,
      "j3"];
    LSM_COMBO_TAC `K:B ring`
     [`ring_add K (ring_mul K z1 (ring_mul K z2 s3))
         (ring_add K (ring_mul K z1 (ring_mul K z3 s2))
            (ring_mul K z2 (ring_mul K z3 s1))):B`,"ei";
      `ring_pow K ni 3:B`,"p2";
      `ring_add K (ring_mul K (ring_of_num K 2)
                              (ring_mul K lam (ring_pow K ni 2)))
         (ring_mul K b
           (ring_add K (ring_1 K) (ring_add K (ring_mul K nu ni)
              (ring_mul K (ring_pow K nu 2) (ring_pow K ni 2))))):B`,"jn";
      `ring_neg K (ring_mul K (ring_mul K z2 z3) (ring_mul K i2 i3)):B`,
      "j1";
      `ring_neg K (ring_mul K (ring_mul K z1 z3) (ring_mul K i1 i3)):B`,
      "j2";
      `ring_neg K (ring_mul K (ring_mul K z1 z2) (ring_mul K i1 i2)):B`,
      "j3"];
    LSM_COMBO_TAC `K:B ring`
     [`ring_mul K z1 (ring_mul K z2 z3):B`,"ei";
      `ring_pow K ni 3:B`,"p3";
      `ring_sub K (ring_pow K ni 2)
         (ring_mul K c
           (ring_add K (ring_1 K) (ring_add K (ring_mul K nu ni)
              (ring_mul K (ring_pow K nu 2) (ring_pow K ni 2))))):B`,"jn"]]);;

let LSM_CHORD_FIELD = prove
 (`!(K:B ring) a b c lam nu d z1 z2 fs s1 s2 s3.
        field K /\
        a IN ring_carrier K /\ b IN ring_carrier K /\ c IN ring_carrier K /\
        lam IN ring_carrier K /\ nu IN ring_carrier K /\ d IN ring_carrier K /\
        z1 IN ring_carrier K /\ z2 IN ring_carrier K /\ fs IN ring_carrier K /\
        ~(ec_disc(K,ring_0 K,a,ring_0 K,b,c) = ring_0 K) /\
        ~(nu = ring_0 K) /\
        s1 = ring_add K (ring_mul K lam z1) nu /\
        s2 = ring_add K (ring_mul K lam z2) nu /\
        s3 = ring_add K (ring_mul K lam (ring_neg K fs)) nu /\
        d = ring_add K (ring_1 K)
             (ring_add K (ring_mul K a lam)
               (ring_add K (ring_mul K b (ring_pow K lam 2))
                           (ring_mul K c (ring_pow K lam 3)))) /\
        ring_mul K d (ring_sub K fs (ring_add K z1 z2)) =
        ring_mul K nu
         (ring_add K a
           (ring_add K (ring_mul K (ring_mul K (ring_of_num K 2) b) lam)
              (ring_mul K (ring_mul K (ring_of_num K 3) c)
                 (ring_pow K lam 2)))) /\
        ring_mul K d
          (ring_sub K (ring_mul K z1 z2) (ring_mul K (ring_add K z1 z2) fs)) =
        ring_sub K
          (ring_add K (ring_mul K b (ring_pow K nu 2))
             (ring_mul K (ring_mul K (ring_of_num K 3) c)
                (ring_mul K lam (ring_pow K nu 2)))) lam /\
        ring_mul K d (ring_mul K z1 (ring_mul K z2 fs)) =
        ring_sub K (ring_mul K c (ring_pow K nu 3)) nu
        ==> ~(s3 = ring_0 K) /\
            ec_add(K,ring_0 K,a,ring_0 K,b,c)
              (SOME(ring_div K z1 s1,ring_inv K s1))
              (SOME(ring_div K z2 s2,ring_inv K s2)) =
            ec_neg(K,ring_0 K,a,ring_0 K,b,c)
              (SOME(ring_div K (ring_neg K fs) s3,ring_inv K s3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s1 IN ring_carrier K /\ s2 IN ring_carrier K /\ (s3:B) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:B ring`; `a:B`; `b:B`; `c:B`; `lam:B`; `nu:B`; `d:B`;
                 `z1:B`; `z2:B`; `fs:B`; `s1:B`; `s2:B`; `s3:B`]
         LSM_SYM_RING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(s1 = ring_0 K) /\ ~(s2 = ring_0 K) /\ ~(s3 = ring_0 (K:B ring))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:B ring`; `nu:B`; `3`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    MP_TAC(ISPECL [`K:B ring`; `d:B`; `ring_mul K s1 (ring_mul K s2 s3):B`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`K:B ring`; `s1:B`; `ring_mul K s2 s3:B`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`K:B ring`; `s2:B`; `s3:B`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; ARITH_EQ] THEN
    SMT_TAC[];
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  MP_TAC(ISPECL [`K:B ring`; `a:B`; `b:B`; `c:B`; `lam:B`; `nu:B`; `d:B`;
                 `z1:B`; `z2:B`; `ring_neg K fs:B`; `s1:B`; `s2:B`; `s3:B`;
                 `ring_inv K s1:B`; `ring_inv K s2:B`; `ring_inv K s3:B`;
                 `ring_inv K nu:B`] LSM_VIETA_INV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (MATCH_MP_TAC RING_NEG THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
     (MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
     (MATCH_MP_TAC FIELD_MUL_RINV THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC));
    STRIP_TAC] THEN
  MATCH_MP_TAC EC_LINE_SUM_MULT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div K (ring_neg K lam) nu:B`; `ring_inv K nu:B`] THEN
  REWRITE_TAC[ring_div] THEN REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC));;

(* ------------------------------------------------------------------------- *)
(* Opposite points, w(-z) = -w(z), w(0) = 0, the case n = 0.                 *)
(* ------------------------------------------------------------------------- *)

let LSM_NEG_POINT = prove
 (`!(K:B ring) a b c u t.
        field K /\ a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ u IN ring_carrier K /\ t IN ring_carrier K
        ==> ec_neg(K,ring_0 K,a,ring_0 K,b,c)
              (SOME(ring_div K (ring_neg K u) (ring_neg K t),
                    ring_inv K (ring_neg K t))) =
            SOME(ring_div K u t,ring_inv K t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:B ring`; `u:B`; `t:B`] NFF_NEG_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ; ring_div;
                CONJUNCT2(CONJUNCT2 th)]) THEN
  SUBGOAL_THEN `ring_inv K t IN ring_carrier (K:B ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv K t:B`,`v:B`) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let LSM_NEG_SUM = prove
 (`!(K:B ring) a b c u t.
        field K /\ a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ u IN ring_carrier K /\ t IN ring_carrier K
        ==> ec_add(K,ring_0 K,a,ring_0 K,b,c)
              (SOME(ring_div K u t,ring_inv K t))
              (SOME(ring_div K (ring_neg K u) (ring_neg K t),
                    ring_inv K (ring_neg K t))) = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:B ring`; `u:B`; `t:B`] NFF_NEG_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[ec_add; ring_div; CONJUNCT2(CONJUNCT2 th)]) THEN
  SUBGOAL_THEN `ring_inv K t IN ring_carrier (K:B ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv K t:B`,`v:B`) THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; option_DISTINCT] THEN
  CONJ_TAC THEN RING_TAC);;

let LSM_WSER_NEG = prove
 (`!(f:A ring) a b c z.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        z IN ring_carrier(powser_ring f (:1))
        ==> powser_compose f (ec_wser f a b c)
              (ring_neg (powser_ring f (:1)) z) =
            ring_neg (powser_ring f (:1))
              (powser_compose f (ec_wser f a b c) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z:(1->num)->A`]
    POWSER_COMPOSE_NEG_ARG) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; EC_WSER_ODD]);;

let LSM_WSER_ZERO = prove
 (`!(f:A ring) a b c.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f
        ==> powser_compose f (ec_wser f a b c) (poly_0 f:(1->num)->A) =
            poly_0 f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `poly_0 f:(1->num)->A`;
                 `poly_0 f:(1->num)->A`] EC_WSER_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(poly_0 f:(1->num)->A) monomial_1 = ring_0 f`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[poly_0; poly_const; COND_ID]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_CLAUSES)] THEN
  REWRITE_TAC[RING_0] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `poly_const f a:(1->num)->A`;
                 `poly_const f b:(1->num)->A`; `poly_const f c:(1->num)->A`;
                 `ring_0(powser_ring (f:A ring) (:1))`] SVW_TSFORM_0) THEN
  ASM_REWRITE_TAC[POWSER_CONST; RING_0; RING_POW_ZERO; ARITH_EQ]);;

let LSM_NODE_RING = prove
 (`!(R:C ring) d n fs z1 z2 x cc.
        integral_domain R /\ ring_unit R d /\
        fs IN ring_carrier R /\ z1 IN ring_carrier R /\
        z2 IN ring_carrier R /\ x IN ring_carrier R /\ cc IN ring_carrier R /\
        ~(z1 = ring_0 R) /\ ~(z2 = ring_0 R) /\ n = ring_0 R /\
        ring_mul R d (ring_sub R fs (ring_add R z1 z2)) = ring_mul R n x /\
        ring_mul R d (ring_mul R z1 (ring_mul R z2 fs)) =
        ring_sub R (ring_mul R cc (ring_pow R n 3)) n
        ==> fs = ring_0 R /\ z2 = ring_neg R z1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `n:C`)) THEN
  SUBGOAL_THEN `(d:C) IN ring_carrier R /\ ~(d = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_UNIT_0]) THEN
    ASM_SMT_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING; trivial_ring;
                  integral_domain; TRIVIAL_RING_10];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_POW_ZERO; ARITH_EQ]) THEN
  RULE_ASSUM_TAC(SIMP_RULE[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_REFL;
                           RING_0; ASSUME `x IN ring_carrier (R:C ring)`;
                           ASSUME `cc IN ring_carrier (R:C ring)`]) THEN
  SUBGOAL_THEN `ring_sub R fs (ring_add R z1 z2) = ring_0 (R:C ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:C ring`; `d:C`; `ring_sub R fs (ring_add R z1 z2):C`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `fs = ring_0 (R:C ring)` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`R:C ring`; `d:C`; `ring_mul R z1 (ring_mul R z2 fs):C`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`R:C ring`; `z1:C`; `ring_mul R z2 fs:C`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`R:C ring`; `z2:C`; `fs:C`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_sub R (ring_0 R) (ring_add R z1 z2) = ring_0 (R:C ring)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The formal group law over Laurent series.                                 *)
(* ------------------------------------------------------------------------- *)

let LSM_MAP_TAC (hth:thm) (lab:string) (newlab:string) : tactic =
  fun (asl,w as g) ->
    let th = assoc lab asl in
    let l,r = dest_eq(concl th) in
    let thl = RING_HOMOMORPHISM_IMAGE_RULE hth l
    and thr = RING_HOMOMORPHISM_IMAGE_RULE hth r in
    let h = rand(concl hth) in
    let th' = TRANS (SYM thl) (TRANS (AP_TERM h th) thr) in
    let asms = map (concl o snd) asl in
    let hs = filter (fun t -> not(mem t asms) && not(mem t (hyp th)))
                    (hyp th') in
    (MP_TAC(itlist DISCH hs th') THEN
     REPEAT(ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) THEN
     DISCH_THEN(LABEL_TAC newlab)) g;;

let EC_LPOINT_ADD = prove
 (`!(f:A ring) a b c z1 z2.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        z1 IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z1 = ring_0 f /\
        z2 IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z2 = ring_0 f
        ==> ec_add(ec_lcurve f a b c) (ec_lpoint f a b c z1)
                                      (ec_lpoint f a b c z2) =
            ec_lpoint f a b c (ec_fgl_comp f a b c z1 z2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `(l:(1->num)->A) =
    (\m:1->num. coeff (m one)
       (poly_extend (f,powser_ring f (:1)) (poly_const f)
          (\i:num. if i = 0 then z1 else z2)
          (powser_trunc f (m one) (ec_fgl_slope f a b c))))` THEN
  ABBREV_TAC
   `(n:(1->num)->A) =
    (\m:1->num. coeff (m one)
       (poly_extend (f,powser_ring f (:1)) (poly_const f)
          (\i:num. if i = 0 then z1 else z2)
          (powser_trunc f (m one) (ec_fgl_icept f a b c))))` THEN
  ABBREV_TAC
   `(d:(1->num)->A) =
    (\m:1->num. coeff (m one)
       (poly_extend (f,powser_ring f (:1)) (poly_const f)
          (\i:num. if i = 0 then z1 else z2)
          (powser_trunc f (m one) (ec_fgl_lead f a b c))))` THEN
  ABBREV_TAC `(fs:(1->num)->A) = ec_fgl_comp f a b c z1 z2` THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z1:(1->num)->A`;
                 `z2:(1->num)->A`; `l:(1->num)->A`; `n:(1->num)->A`;
                 `d:(1->num)->A`; `fs:(1->num)->A`] EC_FGL_SUBST_CHORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  LSM_LABEL_TAC ["lc"; "l0"; "nc"; "n0"; "du"; "fc"; "f0"; "gg";
                 "f6"; "f7"; "f8"; "f9"; "f10"; "f11"; "f12"; "f13"] THEN
  REMOVE_THEN "gg" (X_CHOOSE_THEN `gg:(1->num)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f5"))) THEN
  SUBGOAL_THEN `integral_domain(powser_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_FIELD) THEN
  FIRST_ASSUM(LABEL_TAC "hom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(d:(1->num)->A) IN ring_carrier(powser_ring f (:1))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_const f a IN ring_carrier(powser_ring f (:1)) /\
    poly_const f b IN ring_carrier(powser_ring f (:1)) /\
    poly_const f c IN ring_carrier(powser_ring f (:1)) /\
    poly_const f (ring_mul f (ring_of_num f 2) b) IN
    ring_carrier(powser_ring f (:1)) /\
    poly_const f (ring_mul f (ring_of_num f 3) c) IN
    ring_carrier(powser_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_CONST; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  ASM_CASES_TAC `z1 = poly_0 f:(1->num)->A` THENL
   [SUBGOAL_THEN `fs:(1->num)->A = z2` SUBST1_TAC THENL
     [REMOVE_THEN "f5" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_CLAUSES)] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                   RING_MUL; RING_0];
      ASM_REWRITE_TAC[ec_lpoint; ec_lcurve; ec_add]];
    ALL_TAC] THEN
  ASM_CASES_TAC `z2 = poly_0 f:(1->num)->A` THENL
   [SUBGOAL_THEN `fs:(1->num)->A = z1` SUBST1_TAC THENL
     [REMOVE_THEN "f5" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_CLAUSES)] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                   RING_ADD_RZERO; RING_MUL; RING_0];
      ASM_REWRITE_TAC[ec_lpoint; ec_lcurve; ec_add]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z1:(1->num)->A`]
    LSM_WCOMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z2:(1->num)->A`]
    LSM_WCOMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `fs:(1->num)->A`]
    LSM_WCOMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(powser_ring f (:1))
        ==> laurent_embed f u IN ring_carrier(laurent_field (f:A ring))`
  (LABEL_TAC "emb") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (f:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_lpoint; ec_lcurve;
              ASSUME `~(z1 = poly_0 f:(1->num)->A)`;
              ASSUME `~(z2 = poly_0 f:(1->num)->A)`] THEN
  ASM_CASES_TAC `n = poly_0 f:(1->num)->A` THENL
   [SUBGOAL_THEN
     `~(z1 = ring_0(powser_ring f (:1))) /\
      ~(z2 = ring_0(powser_ring f (:1))) /\
      n = ring_0(powser_ring (f:A ring) (:1))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)]; ALL_TAC] THEN
    MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `d:(1->num)->A`;
      `n:(1->num)->A`; `fs:(1->num)->A`; `z1:(1->num)->A`;
      `z2:(1->num)->A`;
      `ring_add (powser_ring f (:1)) (poly_const f a)
        (ring_add (powser_ring f (:1))
          (ring_mul (powser_ring f (:1))
             (poly_const f (ring_mul f (ring_of_num f 2) b)) l)
          (ring_mul (powser_ring f (:1))
             (poly_const f (ring_mul f (ring_of_num f 3) c))
             (ring_pow (powser_ring f (:1)) l 2))):(1->num)->A`;
      `poly_const f c:(1->num)->A`] LSM_NODE_RING) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC);
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)] THEN
    REWRITE_TAC[ASSUME `fs = ring_0(powser_ring (f:A ring) (:1))`;
                CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)] THEN
    SUBGOAL_THEN
     `powser_compose f (ec_wser f a b c)
        (ring_neg (powser_ring f (:1)) z1) =
      ring_neg (powser_ring f (:1))
        (powser_compose f (ec_wser f a b c) (z1:(1->num)->A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC LSM_WSER_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[MATCH_MP (MATCH_MP
      RING_HOMOMORPHISM_NEG th) (ASSUME
       `z1 IN ring_carrier(powser_ring (f:A ring) (:1))`)] THEN
      REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG th) (ASSUME
       `powser_compose f (ec_wser f a b c) z1 IN
        ring_carrier(powser_ring (f:A ring) (:1))`)]) THEN
    MATCH_MP_TAC LSM_NEG_SUM THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (USE_THEN "emb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg (powser_ring f (:1)) (powser_compose f (ec_wser f a b c) fs) =
    ring_add (powser_ring f (:1))
     (ring_mul (powser_ring f (:1)) l (ring_neg (powser_ring f (:1)) fs))
     (n:(1->num)->A)`
  (LABEL_TAC "f9n") THENL
   [USE_THEN "f9" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LSM_WSER_NEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(f,laurent_field f)
                     (laurent_embed f o poly_const (f:A ring))`
  (LABEL_TAC "hom2") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed f (poly_const f (ring_mul f (ring_of_num f 2) b)) =
    ring_mul (laurent_field f) (ring_of_num (laurent_field f) 2)
      (laurent_embed f (poly_const f b)) /\
    laurent_embed f (poly_const f (ring_mul f (ring_of_num f 3) c)) =
    ring_mul (laurent_field f) (ring_of_num (laurent_field f) 3)
      (laurent_embed f (poly_const (f:A ring) c))`
  (LABEL_TAC "k23") THENL
   [USE_THEN "hom2" (fun th ->
      MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE th
        `ring_mul f (ring_of_num f 2) (b:A)`) THEN
      MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE th
        `ring_mul f (ring_of_num f 3) (c:A)`)) THEN
    REWRITE_TAC[o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(laurent_field f,ring_0(laurent_field f),
              laurent_embed f (poly_const f a),ring_0(laurent_field f),
              laurent_embed f (poly_const f b),
              laurent_embed f (poly_const f c)) =
      ring_0(laurent_field (f:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `laurent_field (f:A ring)`;
                   `laurent_embed f o poly_const (f:A ring)`;
                   `ring_0 (f:A ring)`; `a:A`; `ring_0 (f:A ring)`;
                   `b:A`; `c:A`] EC_DISC_MONOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (f:A ring) (:1)` THEN
      ASM_REWRITE_TAC[RING_MONOMORPHISM_POWSER_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM; POLY_CONST_0] THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[REWRITE_RULE
      [CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)]
      (MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(laurent_embed f n = ring_0(laurent_field (f:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field(f:A ring)`;
                   `laurent_embed(f:A ring)`; `n:(1->num)->A`]
           RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)];
    ALL_TAC] THEN
  USE_THEN "hom" (fun hth ->
    LSM_MAP_TAC hth "f7" "g7" THEN LSM_MAP_TAC hth "f8" "g8" THEN
    LSM_MAP_TAC hth "f9n" "g9" THEN LSM_MAP_TAC hth "f10" "g10" THEN
    LSM_MAP_TAC hth "f11" "g11" THEN LSM_MAP_TAC hth "f12" "g12" THEN
    LSM_MAP_TAC hth "f13" "g13") THEN
  USE_THEN "k23" (fun th ->
    REMOVE_THEN "g11" (LABEL_TAC "g11" o REWRITE_RULE[th]) THEN
    REMOVE_THEN "g12" (LABEL_TAC "g12" o REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL
   [`laurent_field (f:A ring)`; `laurent_embed f (poly_const f a:(1->num)->A)`;
    `laurent_embed f (poly_const f b:(1->num)->A)`;
    `laurent_embed f (poly_const f c:(1->num)->A)`;
    `laurent_embed f (l:(1->num)->A)`; `laurent_embed f (n:(1->num)->A)`;
    `laurent_embed f (d:(1->num)->A)`; `laurent_embed f (z1:(1->num)->A)`;
    `laurent_embed f (z2:(1->num)->A)`; `laurent_embed f (fs:(1->num)->A)`;
    `laurent_embed f (powser_compose f (ec_wser f a b c) (z1:(1->num)->A))`;
    `laurent_embed f (powser_compose f (ec_wser f a b c) (z2:(1->num)->A))`;
    `ring_neg (laurent_field f)
       (laurent_embed f (powser_compose f (ec_wser f a b c)
                           (fs:(1->num)->A)))`]
   LSM_CHORD_FIELD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (USE_THEN "emb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  SUBGOAL_THEN `~(fs = poly_0 f:(1->num)->A)` (fun th -> REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_neg (laurent_field f)
         (laurent_embed f (powser_compose f (ec_wser f a b c) fs)) =
        ring_0 (laurent_field (f:A ring)))` THEN
    UNDISCH_TAC `fs = poly_0 f:(1->num)->A` THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] LSM_WSER_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[REWRITE_RULE
      [CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)]
      (MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    REWRITE_TAC[RING_NEG_0];
    ALL_TAC] THEN
  MATCH_MP_TAC LSM_NEG_POINT THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (USE_THEN "emb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC)));;

(* ------------------------------------------------------------------------- *)
(* Multiples and the Frobenius of points over Laurent series.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: the coefficients of [n]_F are the stable coefficients of the      *)
(* truncated multiplication polynomials.                                     *)
(* ------------------------------------------------------------------------- *)

let MUL_TRUNC_TRUNC_LE = prove
 (`!(r:A ring) d e (p:(V->num)->A).
        e <= d ==> powser_trunc r e (powser_trunc r d p) = powser_trunc r e p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; powser_trunc] THEN
  X_GEN_TAC `m:V->num` THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MUL_COEFF_FMUL = prove
 (`!(k:A ring) a b c n j.
        coeff j (ec_fmul k a b c n) = coeff j (ec_fmul_poly k a b c j n)`,
  REWRITE_TAC[ec_fmul; COEFF]);;

let MUL_POLY_POWSER_EXTEND = prove
 (`!(k:A ring) (s:V->bool) (x:V->(1->num)->A) q.
        (!i. i IN s ==> x i IN ring_carrier(poly_ring k (:1))) /\
        q IN ring_carrier(poly_ring k s)
        ==> poly_extend (k,poly_ring k (:1)) (poly_const k) x q =
            poly_extend (k,powser_ring k (:1)) (poly_const k) x q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`;
                 `powser_ring (k:A ring) (:1)`;
                 `poly_const k:A->(1->num)->A`; `s:V->bool`;
                 `x:V->(1->num)->A`; `\p:(1->num)->A. p`;
                 `q:(V->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; SUBSET; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[RING_MONOMORPHISM_POLY_POWSER];
    REWRITE_TAC[o_DEF; ETA_AX]]);;

let MUL_TRUNC_IDEAL = prove
 (`!(k:A ring) d.
        ring_ideal (powser_ring k (:1))
          {u | u IN ring_carrier(powser_ring k (:1)) /\
               !i. i <= d ==> coeff i u = ring_0 k}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_IDEAL; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_ADD; RING_MUL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_0];
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_ADD] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0];
    MAP_EVERY X_GEN_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
    STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:(1->num)->A`; `y:(1->num)->A`; `0`;
                   `d + 1`] SVW_COEFF_MUL_ORDER) THEN
    ASM_REWRITE_TAC[LT; ARITH_RULE `(i:num) < d + 1 <=> i <= d`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MUL_EXTEND_CONG = prove
 (`!(k:A ring) (s:V->bool) (x:V->(1->num)->A) y q d.
        (!v. v IN s
             ==> x v IN ring_carrier(powser_ring k (:1)) /\
                 y v IN ring_carrier(powser_ring k (:1)) /\
                 !i. i <= d ==> coeff i (x v) = coeff i (y v)) /\
        q IN ring_carrier(poly_ring k s)
        ==> !i. i <= d
                ==> coeff i (poly_extend (k,powser_ring k (:1))
                               (poly_const k) x q) =
                    coeff i (poly_extend (k,powser_ring k (:1))
                               (poly_const k) y q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `J = {u | u IN ring_carrier(powser_ring (k:A ring) (:1)) /\
             !i. i <= d ==> coeff i u = ring_0 k}` THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (k:A ring) (:1)) J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[MUL_TRUNC_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:V->(1->num)->A.
      (!v. v IN s ==> z v IN ring_carrier(powser_ring k (:1)))
      ==> ring_homomorphism(poly_ring k s,
                            quotient_ring (powser_ring k (:1)) J)
            (ring_coset (powser_ring k (:1)) J o
             poly_extend (k,powser_ring k (:1)) (poly_const k) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u w:(1->num)->A.
        u IN ring_carrier(powser_ring k (:1)) /\
        w IN ring_carrier(powser_ring k (:1))
        ==> (ring_coset (powser_ring k (:1)) J u =
             ring_coset (powser_ring k (:1)) J w <=>
             !i. i <= d ==> coeff i u = coeff i w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_COSET_EQ] THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_SUB] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; SVW_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_coset (powser_ring (k:A ring) (:1)) J o
     poly_extend (k,powser_ring k (:1)) (poly_const k) (x:V->(1->num)->A)`;
    `ring_coset (powser_ring (k:A ring) (:1)) J o
     poly_extend (k,powser_ring k (:1)) (poly_const k) (y:V->(1->num)->A)`;
    `k:A ring`; `s:V->bool`;
    `quotient_ring (powser_ring (k:A ring) (:1)) J`]
   RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `cc:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POWSER_CONST];
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POWSER_CONST]];
    DISCH_THEN(MP_TAC o SPEC `q:(V->num)->A`) THEN
    ASM_SIMP_TAC[o_THM; POLY_EXTEND]]);;

let MUL_EXTEND_TRUNC = prove
 (`!(k:A ring) (s:V->bool) (x:V->(1->num)->A) p N j.
        FINITE s /\ p IN ring_carrier(powser_ring k s) /\
        (!v. v IN s ==> x v IN ring_carrier(poly_ring k (:1)) /\
                        coeff 0 (x v) = ring_0 k) /\
        j <= N
        ==> coeff j (poly_extend (k,poly_ring k (:1)) (poly_const k) x
                       (powser_trunc k N p)) =
            coeff j (poly_extend (k,poly_ring k (:1)) (poly_const k) x
                       (powser_trunc k j p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`; `s:V->bool`;
                 `poly_const k:A->(1->num)->A`; `x:V->(1->num)->A`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `powser_trunc k N (p:(V->num)->A) IN ring_carrier(poly_ring k s) /\
    powser_trunc k j (p:(V->num)->A) IN ring_carrier(poly_ring k s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_TRUNC_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_sub (poly_ring k s) (powser_trunc k N p)
              (powser_trunc k j p):(V->num)->A`;
    `s:V->bool`; `x:V->(1->num)->A`; `j + 1`] FLG_EXTEND_ORDER) THEN
  ASM_SIMP_TAC[RING_SUB] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:V->num` THEN
    ASM_CASES_TAC `j + 1 <= monomial_deg(m:V->num)` THEN
    ASM_REWRITE_TAC[NOT_CLAUSES] THEN
    SUBGOAL_THEN
     `monomial_deg(m:V->num) <= j /\ monomial_deg(m:V->num) <= N`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; poly_sub; powser_trunc] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_SMT_TAC[POWSER_MONOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  REWRITE_TAC[ARITH_RULE `(j:num) < j + 1`] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_SUB] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN CONJ_TAC THEN
  MATCH_MP_TAC SVW_COEFF_IN_CARRIER THEN
  MATCH_MP_TAC POLY_IN_POWSER_RING THEN REWRITE_TAC[POLY_EXTEND]);;

let MUL_STEP_STABLE = prove
 (`!(k:A ring) a b c N N' g g' j.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        g IN ring_carrier(poly_ring k (:1)) /\ coeff 0 g = ring_0 k /\
        g' IN ring_carrier(poly_ring k (:1)) /\ coeff 0 g' = ring_0 k /\
        j <= N /\ j <= N' /\
        (!i. i <= j ==> coeff i g = coeff i g')
        ==> coeff j (ec_fmul_step k a b c N g) =
            coeff j (ec_fmul_step k a b c N' g')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_fmul_step; SVC_COEFF_TRUNC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!G M. G IN ring_carrier(poly_ring k (:1)) /\ coeff 0 G = ring_0 k /\
          j <= M
          ==> coeff j (poly_extend (k,poly_ring k (:1)) (poly_const k)
                        (\i:num. if i = 0 then G else poly_var k one)
                        (powser_trunc k M (ec_fgl (k:A ring) a b c))) =
              coeff j (poly_extend (k,powser_ring k (:1)) (poly_const k)
                        (\i:num. if i = 0 then G else poly_var k one)
                        (powser_trunc k j (ec_fgl k a b c)))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `{0,1}`;
                   `\i:num. if i = 0 then G else poly_var (k:A ring) one`;
                   `ec_fgl (k:A ring) a b c`; `M:num`; `j:num`]
      MUL_EXTEND_TRUNC) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; FLG_SUBST_FACTS] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MUL_POLY_POWSER_EXTEND THEN EXISTS_TAC `{0,1}` THEN
    ASM_SIMP_TAC[FLG_SUBST_FACTS; FLG_FGL_TRUNC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{0,1}`;
                 `\i:num. if i = 0 then g else poly_var (k:A ring) one`;
                 `\i:num. if i = 0 then g' else poly_var (k:A ring) one`;
                 `powser_trunc k j (ec_fgl (k:A ring) a b c)`; `j:num`]
    MUL_EXTEND_CONG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FLG_FGL_TRUNC] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[POLY_IN_POWSER_RING; POWSER_VAR_UNIV];
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]]);;

let MUL_FMUL_POLY_STABLE = prove
 (`!(k:A ring) a b c n N N' j.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        j <= N /\ j <= N'
        ==> coeff j (ec_fmul_poly k a b c N n) =
            coeff j (ec_fmul_poly k a b c N' n)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ec_fmul_poly] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `N':num`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`; `n:num`]
    FLG_FMUL_POLY_BASIC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N':num`; `n:num`]
    FLG_FMUL_POLY_BASIC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MUL_STEP_STABLE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EC_FMUL_POLY_COEFF_STABLE = prove
 (`!(k:A ring) a b c N n j.
        integral_domain k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        j <= N
        ==> coeff j (ec_fmul_poly k a b c N n) = coeff j (ec_fmul k a b c n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MUL_COEFF_FMUL] THEN
  MATCH_MP_TAC MUL_FMUL_POLY_STABLE THEN ASM_REWRITE_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: substitution into F, composition with z, and the multiples of     *)
(* the Laurent points: [n] G(z) = G([n]_F(z)). The substitution of series g  *)
(* into a series h appears only as the explicit term                         *)
(* \m. coeff (m one) (poly_extend (k,powser_ring k (:1)) (poly_const k) g    *)
(*                     (powser_trunc k (m one) h)).                          *)
(* ------------------------------------------------------------------------- *)

let MUL_SUBST_TRUNC = prove
 (`!(k:A ring) (g:num->(1->num)->A) h d e.
        e <= d
        ==> coeff e (\m:1->num. coeff (m one)
                       (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                          (powser_trunc k (m one) (powser_trunc k d h)))) =
            coeff e (\m:1->num. coeff (m one)
                       (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                          (powser_trunc k (m one) h)))`,
  SIMP_TAC[SUB_COEFF; MUL_TRUNC_TRUNC_LE]);;

let MUL_TRUNC_VAR = prove
 (`!(k:A ring) d (i:V).
        powser_trunc k d (poly_var k i) =
        if d = 0 then poly_0 k else poly_var k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; COND_RATOR] THEN
  X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[powser_trunc; poly_var; poly_0; poly_const; COND_ID] THEN
  ASM_CASES_TAC `m = monomial_var (i:V)` THEN
  ASM_REWRITE_TAC[MONOMIAL_DEG_VAR; COND_ID] THEN
  ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MUL_COMPOSE_COEFF_CONG = prove
 (`!(k:A ring) (f1:(1->num)->A) f2 (z:(1->num)->A) d.
        (!e. e <= d ==> coeff e f1 = coeff e f2)
        ==> coeff d (powser_compose k f1 z) = coeff d (powser_compose k f2 z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_compose] THEN
  ONCE_REWRITE_TAC[COEFF] THEN REWRITE_TAC[MONOMIAL_DEG_UNIVARIATE] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `e:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MUL_HOM_POLY_RESTRICT = prove
 (`!(k:A ring) (s:V->bool) (r:B ring) f.
        ring_homomorphism(powser_ring k s,r) f
        ==> ring_homomorphism(poly_ring k s,r) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `f = (f:((V->num)->A)->B) o (\x. x)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF; ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (k:A ring) (s:V->bool)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  REWRITE_TAC[RING_MONOMORPHISM_POLY_POWSER]);;

let MUL_SUBST_COMPOSE = prove
 (`!(k:A ring) (g:num->(1->num)->A) h s z.
        FINITE s /\
        (!i. i IN s ==> g i IN ring_carrier(powser_ring k (:1)) /\
                        coeff 0 (g i) = ring_0 k) /\
        h IN ring_carrier(powser_ring k s) /\
        z IN ring_carrier(powser_ring k (:1)) /\ coeff 0 z = ring_0 k
        ==> powser_compose k
              (\m:1->num. coeff (m one)
                 (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                    (powser_trunc k (m one) h))) z =
            (\m:1->num. coeff (m one)
               (poly_extend (k,powser_ring k (:1)) (poly_const k)
                  (\i. powser_compose k (g i) z)
                  (powser_trunc k (m one) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:(1->num)->A) monomial_1 = ring_0 k` ASSUME_TAC THENL
   [MP_TAC(ISPEC `z:(1->num)->A` COEFF_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> powser_compose k ((g:num->(1->num)->A) i) (z:(1->num)->A) IN
            ring_carrier(powser_ring k (:1)) /\
            coeff 0 (powser_compose k (g i) z) = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(g:num->(1->num)->A) i`; `z:(1->num)->A`;
                   `(:1)`] POWSER_COMPOSE_IN_CARRIER) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[COEFF_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:num->(1->num)->A`; `s:num->bool`]
    POWSER_SUBST_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `\i:num. powser_compose k ((g:num->(1->num)->A) i)
                                        (z:(1->num)->A)`;
                 `s:num->bool`] POWSER_SUBST_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k s)
        ==> powser_compose k
              (\m:1->num. coeff (m one)
                 (poly_extend (k,powser_ring k (:1)) (poly_const k)
                    (g:num->(1->num)->A) (powser_trunc k (m one) p)))
              (z:(1->num)->A) =
            (\m:1->num. coeff (m one)
               (poly_extend (k,powser_ring k (:1)) (poly_const k)
                  (\i. powser_compose k (g i) z)
                  (powser_trunc k (m one) p)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\p. powser_compose k
             (\m:1->num. coeff (m one)
                (poly_extend (k,powser_ring k (:1)) (poly_const k)
                   (g:num->(1->num)->A) (powser_trunc k (m one) p)))
             (z:(1->num)->A)`;
      `\h:(num->num)->A. \m:1->num. coeff (m one)
          (poly_extend (k,powser_ring k (:1)) (poly_const k)
             (\i. powser_compose k ((g:num->(1->num)->A) i) (z:(1->num)->A))
             (powser_trunc k (m one) h))`;
      `k:A ring`; `s:num->bool`; `powser_ring (k:A ring) (:1)`]
     RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MUL_HOM_POLY_RESTRICT THEN
      SUBGOAL_THEN
       `(\p. powser_compose k
               (\m:1->num. coeff (m one)
                  (poly_extend (k,powser_ring k (:1)) (poly_const k)
                     (g:num->(1->num)->A) (powser_trunc k (m one) p)))
               (z:(1->num)->A)) =
        (\f. powser_compose k f z) o
        (\h. \m:1->num. coeff (m one)
               (poly_extend (k,powser_ring k (:1)) (poly_const k) g
                  (powser_trunc k (m one) h)))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
      ASM_SIMP_TAC[POWSER_COMPOSE_HOMOMORPHISM];
      MATCH_MP_TAC MUL_HOM_POLY_RESTRICT THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SUB_CONST; POWSER_COMPOSE_CONST];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SUB_VAR]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  SUBGOAL_THEN
   `powser_trunc k d (h:(num->num)->A) IN ring_carrier(poly_ring k s)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POWSER_TRUNC_IN_CARRIER]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `coeff d (powser_compose k
              (\m:1->num. coeff (m one)
                 (poly_extend (k,powser_ring k (:1)) (poly_const k)
                    (g:num->(1->num)->A)
                    (powser_trunc k (m one) (powser_trunc k d h))))
              (z:(1->num)->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MUL_COMPOSE_COEFF_CONG THEN X_GEN_TAC `e:num` THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MUL_SUBST_TRUNC THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MUL_SUBST_TRUNC THEN
    REWRITE_TAC[LE_REFL]]);;

let MUL_FGL_COMP_COMPOSE = prove
 (`!(k:A ring) a b c z1 z2 z.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        z1 IN ring_carrier(powser_ring k (:1)) /\ coeff 0 z1 = ring_0 k /\
        z2 IN ring_carrier(powser_ring k (:1)) /\ coeff 0 z2 = ring_0 k /\
        z IN ring_carrier(powser_ring k (:1)) /\ coeff 0 z = ring_0 k
        ==> powser_compose k (ec_fgl_comp k a b c z1 z2) z =
            ec_fgl_comp k a b c (powser_compose k z1 z)
                                (powser_compose k z2 z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_fgl_comp] THEN
  SUBGOAL_THEN
   `!i. i IN {0,1}
        ==> (if i = 0 then z1 else z2) IN
            ring_carrier(powser_ring (k:A ring) (:1)) /\
            coeff 0 (if i = 0 then z1 else z2:(1->num)->A) = ring_0 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `\i:num. if i = 0 then z1 else (z2:(1->num)->A)`;
                 `ec_fgl (k:A ring) a b c`; `{0,1}`; `z:(1->num)->A`]
    MUL_SUBST_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_SIMP_TAC[EC_FGL_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\i:num. powser_compose k (if i = 0 then z1 else z2)
                             (z:(1->num)->A)) =
    (\i. if i = 0 then powser_compose k z1 z else powser_compose k z2 z)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[]);;

let MUL_FMUL_BASIC = prove
 (`!(k:A ring) a b c n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fmul k a b c n IN ring_carrier(powser_ring k (:1)) /\
            coeff 0 (ec_fmul k a b c n) = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SVW_POWSER1_CARRIER; MUL_COEFF_FMUL] THEN
  ASM_SIMP_TAC[FLG_FMUL_POLY_BASIC] THEN GEN_TAC THEN
  MATCH_MP_TAC SVW_COEFF_IN_CARRIER THEN MATCH_MP_TAC POLY_IN_POWSER_RING THEN
  ASM_SIMP_TAC[FLG_FMUL_POLY_BASIC]);;

let MUL_FMUL_0 = prove
 (`!(k:A ring) a b c. ec_fmul k a b c 0 = poly_0 k`,
  REWRITE_TAC[GSYM FUN_EQ_COEFF; MUL_COEFF_FMUL; ec_fmul_poly;
              COEFF_POLY_0]);;

let MUL_FMUL_SUC = prove
 (`!(k:A ring) a b c n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fmul k a b c (SUC n) =
            ec_fgl_comp k a b c (ec_fmul k a b c n) (poly_var k one)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[ec_fgl_comp; SUB_COEFF] THEN
  REWRITE_TAC[MUL_COEFF_FMUL; ec_fmul_poly; ec_fmul_step;
              SVC_COEFF_TRUNC; LE_REFL] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:num`; `n:num`]
    FLG_FMUL_POLY_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `n:num`]
    MUL_FMUL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:num`] FLG_FGL_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_extend (k,poly_ring k (:1)) (poly_const k)
      (\i:num. if i = 0 then ec_fmul_poly k a b c d n else poly_var k one)
      (powser_trunc k d (ec_fgl (k:A ring) a b c)) =
    poly_extend (k,powser_ring k (:1)) (poly_const k)
      (\i:num. if i = 0 then ec_fmul_poly k a b c d n else poly_var k one)
      (powser_trunc k d (ec_fgl k a b c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MUL_POLY_POWSER_EXTEND THEN EXISTS_TAC `{0,1}` THEN
    ASM_SIMP_TAC[FLG_SUBST_FACTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{0,1}`;
     `\i:num. if i = 0 then ec_fmul_poly k a b c d n
              else poly_var (k:A ring) one`;
     `\i:num. if i = 0 then ec_fmul k a b c n else poly_var (k:A ring) one`;
     `powser_trunc k d (ec_fgl (k:A ring) a b c)`; `d:num`]
    MUL_EXTEND_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[POLY_IN_POWSER_RING; POWSER_VAR_UNIV] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[MUL_COEFF_FMUL] THEN
    MATCH_MP_TAC MUL_FMUL_POLY_STABLE THEN ASM_REWRITE_TAC[LE_REFL];
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]]);;

let MUL_LCURVE_FACTS = prove
 (`!(f:A ring) a b c.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f
        ==> group_id(ec_group(ec_lcurve f a b c)) = NONE /\
            group_mul(ec_group(ec_lcurve f a b c)) =
            ec_add(ec_lcurve f a b c) /\
            !P Q. ec_curve(ec_lcurve f a b c) P /\
                  ec_curve(ec_lcurve f a b c) Q
                  ==> ec_add(ec_lcurve f a b c) P Q =
                      ec_add(ec_lcurve f a b c) Q P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> laurent_embed f (poly_const f x) IN
            ring_carrier(laurent_field (f:A ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[POWSER_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[ec_lcurve] THEN
  MP_TAC(ISPECL
   [`laurent_field (f:A ring)`; `ring_0(laurent_field (f:A ring))`;
    `laurent_embed f (poly_const f (a:A))`;
    `ring_0(laurent_field (f:A ring))`;
    `laurent_embed f (poly_const f (b:A))`;
    `laurent_embed f (poly_const f (c:A))`] EC_GROUP) THEN
  ASM_SIMP_TAC[RING_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_ADD_SYM THEN
  ASM_SIMP_TAC[RING_0]);;

let EC_LPOINT_MUL = prove
 (`!(f:A ring) a b c z n.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> group_pow (ec_group(ec_lcurve f a b c)) (ec_lpoint f a b c z) n =
            ec_lpoint f a b c (powser_compose f (ec_fmul f a b c n) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] MUL_LCURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sym"))) THEN
  SUBGOAL_THEN `(z:(1->num)->A) monomial_1 = ring_0 f` ASSUME_TAC THENL
   [MP_TAC(ISPEC `z:(1->num)->A` COEFF_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[MUL_FMUL_0] THEN
    SUBGOAL_THEN `powser_compose f (poly_0 f) (z:(1->num)->A) = poly_0 f`
    SUBST1_TAC THENL
     [REWRITE_TAC[poly_0] THEN MATCH_MP_TAC POWSER_COMPOSE_CONST THEN
      REWRITE_TAC[RING_0];
      REWRITE_TAC[ec_lpoint]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `n:num`]
    MUL_FMUL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_fmul f a b c n:(1->num)->A`;
                 `z:(1->num)->A`; `(:1)`] POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `coeff 0 (powser_compose f (ec_fmul f a b c n) (z:(1->num)->A)) =
    ring_0 f`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COEFF_0]; ALL_TAC] THEN
  USE_THEN "sym" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(ISPEC `f:A ring` EC_LPOINT_CURVE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
                 `powser_compose f (ec_fmul f a b c n) (z:(1->num)->A)`;
                 `z:(1->num)->A`] EC_LPOINT_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[MUL_FMUL_SUC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
                 `ec_fmul f a b c n:(1->num)->A`;
                 `poly_var f one:(1->num)->A`; `z:(1->num)->A`]
    MUL_FGL_COMP_COMPOSE) THEN
  ASM_REWRITE_TAC[POWSER_VAR_UNIV; COEFF_POLY_VAR; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[POWSER_COMPOSE_VAR]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the p-power Frobenius on Laurent points, pi G(z) = G(z^p),        *)
(* when a, b, c are fixed by the p-th power.                                 *)
(* ------------------------------------------------------------------------- *)

let MUL_FROB_POWSER = prove
 (`!(f:A ring) p.
        prime p /\ ring_char f = p
        ==> ring_homomorphism(powser_ring f (:1),powser_ring f (:1))
              (\x. ring_pow (powser_ring f (:1)) x p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `powser_ring (f:A ring) (:1)` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[RING_CHAR_POWSER_RING; ring_endomorphism]);;

let MUL_WSER_FROB = prove
 (`!(f:A ring) a b c z p.
        prime p /\ ring_char f = p /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ring_pow f a p = a /\ ring_pow f b p = b /\ ring_pow f c p = c /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> ring_pow (powser_ring f (:1))
              (powser_compose f (ec_wser f a b c) z) p =
            powser_compose f (ec_wser f a b c)
              (ring_pow (powser_ring f (:1)) z p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:(1->num)->A) monomial_1 = ring_0 f` ASSUME_TAC THENL
   [MP_TAC(ISPEC `z:(1->num)->A` COEFF_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `p:num`] MUL_FROB_POWSER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z:(1->num)->A`;
                 `(:1)`] POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; EC_WSER_LOW] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f /\ ring_pow f x p = x
        ==> ring_pow (powser_ring f (:1)) (poly_const f x) p =
            poly_const (f:A ring) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POWSER_CONST) THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `p:num`] o
      MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MATCH_MP_TAC EC_WSER_UNIQUE THEN
  ASM_SIMP_TAC[RING_POW; SVW_MONOMIAL_1_CLAUSES; RING_POW_ZERO;
               PRIME_IMP_NZ] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z:(1->num)->A`]
    SVW_WSER_COMPOSE_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `powser_ring (f:A ring) (:1)`;
                 `\x:(1->num)->A. ring_pow (powser_ring f (:1)) x p`;
                 `poly_const f a:(1->num)->A`; `poly_const f b:(1->num)->A`;
                 `poly_const f c:(1->num)->A`; `z:(1->num)->A`;
                 `powser_compose f (ec_wser f a b c) (z:(1->num)->A)`]
    SVW_TSFORM_HOM) THEN
  ASM_SIMP_TAC[POWSER_CONST]);;

let EC_LPOINT_FROBENIUS = prove
 (`!(f:A ring) a b c z p.
        field f /\ prime p /\ ring_char f = p /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ring_pow f a p = a /\ ring_pow f b p = b /\ ring_pow f c p = c /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> ec_qfrob (laurent_field f) p (ec_lpoint f a b c z) =
            ec_lpoint f a b c (ring_pow (powser_ring f (:1)) z p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(powser_ring (f:A ring) (:1))` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_CASES_TAC `(z:(1->num)->A) = poly_0 f` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow (powser_ring f (:1)) (poly_0 f) p = poly_0 (f:A ring)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `p:num`]
        RING_POW_ZERO) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)];
      REWRITE_TAC[ec_lpoint; ec_qfrob; ec_map]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow (powser_ring f (:1)) z p = poly_0 (f:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `z:(1->num)->A`; `p:num`]
      INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_lpoint; ec_qfrob; ec_map] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z:(1->num)->A`; `p:num`]
    MUL_WSER_FROB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(z:(1->num)->A) monomial_1 = ring_0 f` ASSUME_TAC THENL
   [MP_TAC(ISPEC `z:(1->num)->A` COEFF_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z:(1->num)->A`;
                 `(:1)`] POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `laurent_embed f z IN ring_carrier(laurent_field (f:A ring)) /\
    laurent_embed f (powser_compose f (ec_wser f a b c) z) IN
    ring_carrier(laurent_field (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (f:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[ring_div; RING_MUL_POW; RING_INV_POW; RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* Height 2 over F_p at a supersingular prime.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Power series: coefficients of compositions, orders, [n]_F, w(z) <> 0.     *)
(* ------------------------------------------------------------------------- *)

let HT2_COEFF_COMPOSE = prove
 (`!(k:A ring) (g:(1->num)->A) (z:(1->num)->A) j.
        coeff j (powser_compose k g z) =
        ring_sum k (0..j)
          (\n. ring_mul k (coeff n g)
                 (coeff j (ring_pow (powser_ring k (:1)) z n)))`,
  REWRITE_TAC[powser_compose; COEFF; MONOMIAL_DEG_UNIVARIATE]);;

let HT2_POW_ORDER = prove
 (`!(k:A ring) (z:(1->num)->A) e n.
        z IN ring_carrier(powser_ring k (:1)) /\
        (!j. j < e ==> coeff j z = ring_0 k)
        ==> !j. j < n * e
                ==> coeff j (ring_pow (powser_ring k (:1)) z n) = ring_0 k`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LT]; ALL_TAC] THEN
  REWRITE_TAC[ring_pow; ARITH_RULE `SUC n * e = e + n * e`] THEN
  MATCH_MP_TAC SVW_COEFF_MUL_ORDER THEN ASM_SIMP_TAC[RING_POW]);;

let HT2_COMPOSE_ORDER = prove
 (`!(k:A ring) (g:(1->num)->A) (z:(1->num)->A) d e.
        g IN ring_carrier(powser_ring k (:1)) /\
        z IN ring_carrier(powser_ring k (:1)) /\
        (!j. j < d ==> coeff j g = ring_0 k) /\
        (!j. j < e ==> coeff j z = ring_0 k)
        ==> !j. j < d * e ==> coeff j (powser_compose k g z) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[HT2_COEFF_COMPOSE] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n:num < d` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; SVW_COEFF_IN_CARRIER; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff j (ring_pow (powser_ring k (:1)) (z:(1->num)->A) n) = ring_0 k`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:(1->num)->A`; `e:num`; `n:num`]
      HT2_POW_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `d * e:num` THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO; SVW_COEFF_IN_CARRIER]]);;

let HT2_WSER_NZ = prove
 (`!(f:A ring) a b c z.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f /\
        ~(z = poly_0 f)
        ==> ~(powser_compose f (ec_wser f a b c) z = poly_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `coeff 0 z = ring_0(f:A ring)` THEN
  REWRITE_TAC[COEFF_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z:(1->num)->A`]
    SVW_WSER_COMPOSE_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(z:(1->num)->A = poly_0 f)` THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_CLAUSES)] THEN
  ASM_SIMP_TAC[SVW_TSFORM_0; POWSER_CONST] THEN
  SUBGOAL_THEN `integral_domain(powser_ring (f:A ring) (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ]);;

let HT2_COMPOSE_FACTS = prove
 (`!(k:A ring) (g:(1->num)->A) (z:(1->num)->A).
        g IN ring_carrier(powser_ring k (:1)) /\
        z IN ring_carrier(powser_ring k (:1)) /\ coeff 0 z = ring_0 k
        ==> powser_compose k g z IN ring_carrier(powser_ring k (:1)) /\
            coeff 0 (powser_compose k g z) = coeff 0 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:(1->num)->A`; `z:(1->num)->A`; `(:1)`]
    POWSER_COMPOSE_IN_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `coeff 0 z = ring_0(k:A ring)` THEN
    REWRITE_TAC[COEFF_0];
    REWRITE_TAC[COEFF_0] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Field identities; the Laurent points are injective, -G(z) = G(-z).        *)
(* ------------------------------------------------------------------------- *)

let HT2_FIELD_DIV_INV = prove
 (`!(f:A ring) x1 x2 w1 w2.
        field f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        w1 IN ring_carrier f /\ w2 IN ring_carrier f /\
        ~(w1 = ring_0 f) /\ ~(w2 = ring_0 f) /\
        ring_div f x1 w1 = ring_div f x2 w2 /\
        ring_inv f w1 = ring_inv f w2
        ==> x1 = x2 /\ w1 = w2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `w1:A = w2` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[RING_INV_INV; FIELD_UNIT]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_div f x1 w2 = ring_div f x2 (w2:A)` THEN
  FIELD_TAC);;

let HT2_FIELD_NEG_DIV = prove
 (`!(f:A ring) x w.
        field f /\ x IN ring_carrier f /\ w IN ring_carrier f /\
        ~(w = ring_0 f)
        ==> ring_div f (ring_neg f x) (ring_neg f w) = ring_div f x w /\
            ring_inv f (ring_neg f w) = ring_neg f (ring_inv f w)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let HT2_LPOINT_INJ = prove
 (`!(f:A ring) a b c z1 z2.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        z1 IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z1 = ring_0 f /\
        z2 IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z2 = ring_0 f /\
        ec_lpoint f a b c z1 = ec_lpoint f a b c z2
        ==> z1 = z2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_lpoint f a b c z1 = ec_lpoint (f:A ring) a b c (z2:(1->num)->A)` THEN
  REWRITE_TAC[ec_lpoint] THEN
  ASM_CASES_TAC `z1:(1->num)->A = poly_0 f` THEN
  ASM_CASES_TAC `z2:(1->num)->A = poly_0 f` THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` LRF_EMBED) THEN
  MP_TAC(ISPEC `f:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z1:(1->num)->A`]
    HT2_COMPOSE_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z2:(1->num)->A`]
    HT2_COMPOSE_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z1:(1->num)->A`]
    HT2_WSER_NZ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z2:(1->num)->A`]
    HT2_WSER_NZ) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field(f:A ring)`; `laurent_embed f (z1:(1->num)->A)`;
    `laurent_embed f (z2:(1->num)->A)`;
    `laurent_embed f (powser_compose f (ec_wser f a b c) (z1:(1->num)->A))`;
    `laurent_embed f (powser_compose f (ec_wser f a b c) (z2:(1->num)->A))`]
   HT2_FIELD_DIV_INV) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field(f:A ring)`;
                 `laurent_embed(f:A ring)`;
                 `powser_compose f (ec_wser f a b c) (z1:(1->num)->A)`]
    RING_MONOMORPHISM_EQ_0) THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field(f:A ring)`;
                 `laurent_embed(f:A ring)`;
                 `powser_compose f (ec_wser f a b c) (z2:(1->num)->A)`]
    RING_MONOMORPHISM_EQ_0) THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field(f:A ring)`;
                 `laurent_embed(f:A ring)`; `z1:(1->num)->A`;
                 `z2:(1->num)->A`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES] THEN MESON_TAC[]);;

let HT2_LPOINT_NEG = prove
 (`!(f:A ring) a b c z.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> ec_neg (ec_lcurve f a b c) (ec_lpoint f a b c z) =
            ec_lpoint f a b c (ring_neg (powser_ring f (:1)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_lcurve; ec_lpoint; POWSER_RING_CLAUSES] THEN
  SUBGOAL_THEN `poly_neg f (z:(1->num)->A) = poly_0 f <=> z = poly_0 f`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `z:(1->num)->A`]
      RING_NEG_EQ_0) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ec_neg] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z:(1->num)->A`]
    POWSER_COMPOSE_NEG_ARG) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; EC_WSER_ODD] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `f:A ring` LRF_EMBED) THEN
  MP_TAC(ISPEC `f:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wser (f:A ring) a b c`; `z:(1->num)->A`]
    HT2_COMPOSE_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z:(1->num)->A`]
    HT2_WSER_NZ) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field(f:A ring)`;
                 `laurent_embed(f:A ring)`;
                 `powser_compose f (ec_wser f a b c) (z:(1->num)->A)`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`laurent_field(f:A ring)`; `laurent_embed f (z:(1->num)->A)`;
    `laurent_embed f (powser_compose f (ec_wser f a b c) (z:(1->num)->A))`]
   HT2_FIELD_NEG_DIV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_0; RING_DIV; RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* The curve over the Laurent field.                                         *)
(* ------------------------------------------------------------------------- *)

let HT2_LCURVE_FACTS = prove
 (`!(f:A ring) a b c.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f)
        ==> ring_monomorphism(f,laurent_field f)
              (\x. laurent_embed f (poly_const f x)) /\
            laurent_embed f (poly_const f (ring_0 f)) =
            ring_0(laurent_field f) /\
            field(laurent_field f) /\
            ring_char(laurent_field f) = ring_char f /\
            laurent_embed f (poly_const f a) IN
            ring_carrier(laurent_field f) /\
            laurent_embed f (poly_const f b) IN
            ring_carrier(laurent_field f) /\
            laurent_embed f (poly_const f c) IN
            ring_carrier(laurent_field f) /\
            ~(ec_disc(ec_lcurve f a b c) = ring_0(laurent_field f)) /\
            group_carrier(ec_group(ec_lcurve f a b c)) =
            ec_curve(ec_lcurve f a b c) /\
            group_id(ec_group(ec_lcurve f a b c)) = NONE /\
            group_inv(ec_group(ec_lcurve f a b c)) =
            ec_neg(ec_lcurve f a b c) /\
            group_mul(ec_group(ec_lcurve f a b c)) =
            ec_add(ec_lcurve f a b c) /\
            abelian_group(ec_group(ec_lcurve f a b c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` LRF_EMBED) THEN
  MP_TAC(ISPEC `f:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(f,laurent_field f)
      (\x. laurent_embed f (poly_const (f:A ring) x))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x. laurent_embed f (poly_const (f:A ring) x)) =
      laurent_embed f o poly_const f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed f (poly_const f (ring_0 f)) = ring_0(laurent_field f) /\
    laurent_embed f (poly_const f a) IN ring_carrier(laurent_field f) /\
    laurent_embed f (poly_const f b) IN ring_carrier(laurent_field f) /\
    laurent_embed f (poly_const (f:A ring) c) IN
    ring_carrier(laurent_field f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM poly_0; POWSER_CONST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `\x. laurent_embed f (poly_const (f:A ring) x)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(ec_lcurve f a b c) = ring_0(laurent_field (f:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `laurent_field(f:A ring)`;
                   `\x. laurent_embed f (poly_const (f:A ring) x)`;
                   `ring_0(f:A ring)`; `a:A`; `ring_0(f:A ring)`; `b:A`;
                   `c:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_0; ec_lcurve];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`laurent_field(f:A ring)`; `ring_0(laurent_field(f:A ring))`;
                 `laurent_embed f (poly_const (f:A ring) a)`;
                 `ring_0(laurent_field(f:A ring))`;
                 `laurent_embed f (poly_const (f:A ring) b)`;
                 `laurent_embed f (poly_const (f:A ring) c)`]
    VME_EC_GROUP) THEN
  UNDISCH_TAC
   `~(ec_disc(ec_lcurve f a b c) = ring_0(laurent_field (f:A ring)))` THEN
  ASM_REWRITE_TAC[RING_0; ec_lcurve] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* pi^2 - a pi + q = 0 over any field containing F_q.                        *)
(* ------------------------------------------------------------------------- *)

let HT2_QFROB_EC_MAP = prove
 (`!(L:B ring) (K:C ring) (j:B->C) b1 b2 b3 b4 b6 q P.
        ring_homomorphism(L,K) j /\ ec_curve(L,b1,b2,b3,b4,b6) P
        ==> ec_qfrob K q (ec_map j P) = ec_map j (ec_qfrob L q P)`,
  REPLICATE_TAC 9 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_qfrob;
              ec_map; option_INJ; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]));;

let HT2_QFROB_CURVE = prove
 (`!(L:B ring) b1 b2 b3 b4 b6 q P.
        prime(ring_char L) /\ (?r. q = ring_char L EXP r) /\
        b1 IN ring_carrier L /\ b2 IN ring_carrier L /\ b3 IN ring_carrier L /\
        b4 IN ring_carrier L /\ b6 IN ring_carrier L /\
        ring_pow L b1 q = b1 /\ ring_pow L b2 q = b2 /\
        ring_pow L b3 q = b3 /\ ring_pow L b4 q = b4 /\
        ring_pow L b6 q = b6 /\
        ec_curve(L,b1,b2,b3,b4,b6) P
        ==> ec_curve(L,b1,b2,b3,b4,b6) (ec_qfrob L q P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `q:num`] TMC_QPOW_HOM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `\z. ring_pow (L:B ring) z q`;
                 `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `P:(B#B)option`]
    EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[ec_qfrob]);;

let HT2_CHAR_EQ_FIELD = prove
 (`!(f:A ring) (L:B ring) h a1 a2 a3 a4 a6 P.
        field f /\ FINITE(ring_carrier f) /\ field L /\
        ring_monomorphism(f,L) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(L,h a1,h a2,h a3,h a4,h a6) P
        ==> ec_qfrob L (CARD(ring_carrier f))
              (ec_qfrob L (CARD(ring_carrier f)) P) =
            group_mul (ec_group(L,h a1,h a2,h a3,h a4,h a6))
              (group_zpow (ec_group(L,h a1,h a2,h a3,h a4,h a6))
                 (ec_qfrob L (CARD(ring_carrier f)) P)
                 (ec_trace(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(L,h a1,h a2,h a3,h a4,h a6)) P
                 (--(&(CARD(ring_carrier f)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier L /\ h a2 IN ring_carrier L /\
    h a3 IN ring_carrier L /\ h a4 IN ring_carrier L /\ h a6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(L,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 L)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `L:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(L:B ring) = ring_char(f:A ring)` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime(ring_char(L:B ring)) /\
    ?r. CARD(ring_carrier(f:A ring)) = ring_char L EXP r`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> ring_pow L ((h:A->B) x) (CARD(ring_carrier f)) = h x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC FINITE_FIELD_POW_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. ec_curve(L,(h:A->B) a1,h a2,h a3,h a4,h a6) Q
        ==> ec_curve(L,h a1,h a2,h a3,h a4,h a6)
             (ec_qfrob L (CARD(ring_carrier(f:A ring))) Q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HT2_QFROB_CURVE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `L:B ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(B#num)ring`
   (X_CHOOSE_THEN `j:B->B#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_homomorphism(L,K) (j:B->B#num)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `K:(B#num)ring`; `(j:B->B#num) o (h:A->B)`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_map (j:B->B#num) P`] EC_QFROB_CHAR_EQ) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `L:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_CURVE_MAP THEN EXISTS_TAC `L:B ring` THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `K:(B#num)ring`; `j:B->B#num`;
                 `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `P IN group_carrier(ec_group(L,(h:A->B) a1,h a2,h a3,h a4,h a6)) /\
    ec_qfrob L (CARD(ring_carrier(f:A ring))) P IN
    group_carrier(ec_group(L,h a1,h a2,h a3,h a4,h a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`L:B ring`; `K:(B#num)ring`; `j:B->B#num`;
    `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
    `(h:A->B) a4`; `(h:A->B) a6`] SSA_EC_MAP_INJ) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN group_carrier(ec_group(L,(h:A->B) a1,h a2,h a3,h a4,h a6))
          ==> ec_curve(L,h a1,h a2,h a3,h a4,h a6) x`
    MATCH_MP_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_ZPOW th; GROUP_ZPOW]) THEN
  MP_TAC(ISPECL [`L:B ring`; `K:(B#num)ring`; `j:B->B#num`;
                 `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `CARD(ring_carrier(f:A ring))`]
    HT2_QFROB_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]));;

let HT2_LCURVE_CHAR_EQ = prove
 (`!(f:A ring) a b c P.
        field f /\ FINITE(ring_carrier f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        ec_curve(ec_lcurve f a b c) P
        ==> ec_qfrob (laurent_field f) (CARD(ring_carrier f))
              (ec_qfrob (laurent_field f) (CARD(ring_carrier f)) P) =
            group_mul (ec_group(ec_lcurve f a b c))
              (group_zpow (ec_group(ec_lcurve f a b c))
                 (ec_qfrob (laurent_field f) (CARD(ring_carrier f)) P)
                 (ec_trace(f,ring_0 f,a,ring_0 f,b,c)))
              (group_zpow (ec_group(ec_lcurve f a b c)) P
                 (--(&(CARD(ring_carrier f)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] HT2_LCURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 (CONJUNCTS th)))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `laurent_field(f:A ring)`;
    `\x. laurent_embed f (poly_const (f:A ring) x)`;
    `ring_0(f:A ring)`; `a:A`; `ring_0(f:A ring)`; `b:A`; `c:A`]
   HT2_CHAR_EQ_FIELD)) THEN
  ASM_REWRITE_TAC[RING_0] THEN REWRITE_TAC[GSYM ec_lcurve] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integer multiples of Laurent points.                                      *)
(* ------------------------------------------------------------------------- *)

let HT2_ZPOW_LPOINT = prove
 (`!(f:A ring) a b c z m.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> ?v. v IN ring_carrier(powser_ring f (:1)) /\
                coeff 0 v = ring_0 f /\
                group_zpow (ec_group(ec_lcurve f a b c))
                  (ec_lpoint f a b c z) m = ec_lpoint f a b c v /\
                !d. (!j. j < d ==> coeff j z = ring_0 f)
                    ==> (!j. j < d ==> coeff j v = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
    (SPEC `m:int` INT_IMAGE) THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `z:(1->num)->A`; `n:num`]
    EC_LPOINT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `n:num`]
    MUL_FMUL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_fmul (f:A ring) a b c n`; `z:(1->num)->A`]
    HT2_COMPOSE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (SUBGOAL_THEN
   `!d. (!j. j < d ==> coeff j z = ring_0 f)
        ==> (!j. j < d ==> coeff j (powser_compose f (ec_fmul f a b c n)
                                      (z:(1->num)->A)) = ring_0 f)`
  (LABEL_TAC "ord") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_fmul (f:A ring) a b c n`;
                   `z:(1->num)->A`; `1`; `d:num`] HT2_COMPOSE_ORDER) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ARITH_RULE `(j:num) < 1 <=> j = 0`] THEN
    ASM_SIMP_TAC[FORALL_UNWIND_THM2];
    ALL_TAC]) THENL
   [EXISTS_TAC `powser_compose f (ec_fmul f a b c n) (z:(1->num)->A)` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_neg (powser_ring f (:1))
                 (powser_compose f (ec_fmul f a b c n) (z:(1->num)->A))` THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] HT2_LCURVE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HT2_LPOINT_NEG; RING_NEG] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_NEG] THEN
    ASM_REWRITE_TAC[RING_NEG_0] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THEN
    REMOVE_THEN "ord" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[RING_NEG_0]]);;

(* ------------------------------------------------------------------------- *)
(* The order argument.                                                       *)
(* ------------------------------------------------------------------------- *)

let HT2_COEFF_XPOW = prove
 (`!(f:A ring) n j.
        coeff j (ring_pow (powser_ring f (:1)) (poly_var f one) n) =
        if j = n then ring_1 f else ring_0 f`,
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_VARPOW]);;

let HT2_RING_SOLVE = prove
 (`!(r:A ring) x c.
        x IN ring_carrier r /\ c IN ring_carrier r /\
        ring_add r (ring_add r x c) (ring_0 r) = ring_0 r
        ==> c = ring_neg r x`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN RING_TAC);;

let HT2_COEFF_ADD = prove
 (`!(f:A ring) (x:(1->num)->A) y j.
        coeff j (ring_add (powser_ring f (:1)) x y) =
        ring_add f (coeff j x) (coeff j y)`,
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_ADD]);;

let HT2_LT_MULT = prove
 (`!d p. ~(d = 0) /\ 2 <= p ==> d < d * p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `d * 2` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let HT2_ORDER_ARGUMENT = prove
 (`!(f:A ring) p u v gg.
        2 <= p /\
        u IN ring_carrier(powser_ring f (:1)) /\ coeff 0 u = ring_0 f /\
        gg IN ring_carrier(powser_ring f (:1)) /\
        v = ring_add (powser_ring f (:1))
              (ring_add (powser_ring f (:1))
                 (ring_pow (powser_ring f (:1)) (poly_var f one) (p * p)) u)
              (ring_mul (powser_ring f (:1))
                 (ring_pow (powser_ring f (:1)) (poly_var f one) (p * p))
                 (ring_mul (powser_ring f (:1)) u gg)) /\
        (!d. (!j. j < d ==> coeff j u = ring_0 f)
             ==> (!j. j < d * p ==> coeff j v = ring_0 f))
        ==> (!j. j < p * p ==> coeff j u = ring_0 f) /\
            coeff (p * p) u = ring_neg f (ring_1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "vord" o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(LABEL_TAC "veq" o SYM o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN
   `ring_pow (powser_ring f (:1)) (poly_var f one) (p * p) IN
    ring_carrier(powser_ring (f:A ring) (:1))`
  ASSUME_TAC THENL [SIMP_TAC[RING_POW; POWSER_VAR_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p * p = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. coeff j (v:(1->num)->A) =
        ring_add f
         (ring_add f
           (if j = p * p then ring_1 f else ring_0 f) (coeff j u))
         (coeff j (ring_mul (powser_ring f (:1))
           (ring_pow (powser_ring f (:1)) (poly_var f one) (p * p))
           (ring_mul (powser_ring f (:1)) u gg)))`
  (LABEL_TAC "vco") THENL
   [GEN_TAC THEN USE_THEN "veq" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[HT2_COEFF_ADD; HT2_COEFF_XPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (!j. j < e ==> coeff j u = ring_0 f)
        ==> !j. j < p * p + e
                ==> coeff j (ring_mul (powser_ring f (:1))
                     (ring_pow (powser_ring f (:1)) (poly_var f one) (p * p))
                     (ring_mul (powser_ring f (:1)) u gg)) = ring_0 (f:A ring)`
  (LABEL_TAC "mord") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`;
      `ring_pow (powser_ring f (:1)) (poly_var f one) (p * p):(1->num)->A`;
      `ring_mul (powser_ring f (:1)) u (gg:(1->num)->A)`;
      `(p:num) * p`; `e:num`] SVW_COEFF_MUL_ORDER) THEN
    ASM_SIMP_TAC[RING_MUL; HT2_COEFF_XPOW; LT_IMP_NE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `u:(1->num)->A`; `gg:(1->num)->A`;
                   `e:num`; `0`] SVW_COEFF_MUL_ORDER) THEN
    ASM_REWRITE_TAC[LT; ADD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d < p * p ==> coeff d u = ring_0 (f:A ring)`
  (LABEL_TAC "low") THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
    ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!j. j < d ==> coeff j u = ring_0 (f:A ring)` ASSUME_TAC
    THENL
     [REPEAT STRIP_TAC THEN
       USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
       ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `coeff d (v:(1->num)->A) = ring_0 f` MP_TAC THENL
     [USE_THEN "vord" (MP_TAC o SPEC `d:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
      MATCH_MP_TAC HT2_LT_MULT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "vco" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    USE_THEN "mord" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LT; ADD_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0(f:A ring)`; `coeff d (u:(1->num)->A)`]
      HT2_RING_SOLVE) THEN
    ASM_SIMP_TAC[RING_0; SVW_COEFF_IN_CARRIER; RING_NEG_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coeff (p * p) (v:(1->num)->A) = ring_0 f` MP_TAC THENL
   [USE_THEN "vord" (MP_TAC o SPEC `(p:num) * p`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
    MATCH_MP_TAC HT2_LT_MULT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vco" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "mord" (MP_TAC o SPEC `(p:num) * p`) THEN
  ANTS_TAC THENL [USE_THEN "low" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(p:num) * p`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT2_RING_SOLVE THEN
  ASM_SIMP_TAC[RING_1; SVW_COEFF_IN_CARRIER]);;

let HT2_GROUP_MOVE = prove
 (`!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\ x = group_mul G y (group_inv G z)
        ==> group_mul G x z = y`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let HT2_MAIN = prove
 (`!(f:A ring) p a b c.
        field f /\ FINITE(ring_carrier f) /\ CARD(ring_carrier f) = p /\
        prime p /\ ring_char f = p /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        (&p:int) divides ec_trace(f,ring_0 f,a,ring_0 f,b,c)
        ==> (!j. j < p EXP 2 ==> coeff j (ec_fmul f a b c p) = ring_0 f) /\
            coeff (p EXP 2) (ec_fmul f a b c p) = ring_neg f (ring_1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXP_2] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN
   `ring_pow f a p = a /\ ring_pow f b p = b /\ ring_pow (f:A ring) c p = c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `CARD(ring_carrier(f:A ring)) = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FINITE_FIELD_POW_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] HT2_LCURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `p:num`]
    MUL_FMUL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(0 = p) /\ ~(0 = p * p)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0; ARITH_RULE `0 = n <=> n = 0`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(powser_ring (f:A ring) (:1)) /\
    coeff 0 (poly_var f one:(1->num)->A) = ring_0 f /\
    ring_pow (powser_ring f (:1)) (poly_var f one) p IN
    ring_carrier(powser_ring f (:1)) /\
    coeff 0 (ring_pow (powser_ring f (:1)) (poly_var f one) p) = ring_0 f /\
    ring_pow (powser_ring f (:1)) (poly_var f one) (p * p) IN
    ring_carrier(powser_ring f (:1)) /\
    coeff 0 (ring_pow (powser_ring f (:1)) (poly_var f one) (p * p)) =
    ring_0 f`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_VAR_UNIV; COEFF_POLY_VAR; ARITH_EQ;
                    HT2_COEFF_XPOW] THEN
    SIMP_TAC[RING_POW; POWSER_VAR_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_qfrob (laurent_field f) p
      (ec_lpoint f a b c (poly_var f one:(1->num)->A)) =
    ec_lpoint f a b c
      (ring_pow (powser_ring f (:1)) (poly_var f one) p) /\
    ec_qfrob (laurent_field f) p
      (ec_lpoint f a b c
        (ring_pow (powser_ring f (:1)) (poly_var f one:(1->num)->A) p)) =
    ec_lpoint f a b c
      (ring_pow (powser_ring f (:1)) (poly_var f one) (p * p))`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_LPOINT_FROBENIUS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) EC_LPOINT_FROBENIUS o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_POW_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
        ==> ec_lpoint f a b c (z:(1->num)->A) IN
            group_carrier(ec_group(ec_lcurve f a b c))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] HT2_LCURVE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN] THEN MATCH_MP_TAC EC_LPOINT_CURVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (ec_group(ec_lcurve f a b c))
      (ec_lpoint f a b c (poly_var f one:(1->num)->A)) (-- &p) =
    group_inv (ec_group(ec_lcurve f a b c))
      (ec_lpoint f a b c (ec_fmul f a b c p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ZPOW_POW] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
                   `poly_var f one:(1->num)->A`; `p:num`] EC_LPOINT_MUL) THEN
    ASM_SIMP_TAC[HSE_COMPOSE_T];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_divides] o
    check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
                     rator(rator(concl th)) = `(divides):int->int->bool`))
  THEN DISCH_THEN(X_CHOOSE_TAC `tq:int`) THEN
  SUBGOAL_THEN
   `group_zpow (ec_group(ec_lcurve f a b c))
      (ec_lpoint f a b c
        (ring_pow (powser_ring f (:1)) (poly_var f one) p)) (&p * tq) =
    group_zpow (ec_group(ec_lcurve f a b c))
      (ec_lpoint f a b c
        (powser_compose f (ec_fmul f a b c p)
          (ring_pow (powser_ring f (:1)) (poly_var f one:(1->num)->A) p)))
      tq`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_NPOW] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC EC_LPOINT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_fmul (f:A ring) a b c p`;
                 `ring_pow (powser_ring f (:1))
                    (poly_var f one:(1->num)->A) p`]
    HT2_COMPOSE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. (!j. j < d ==> coeff j (ec_fmul f a b c p) = ring_0 f)
        ==> !j. j < d * p
                ==> coeff j (powser_compose f (ec_fmul f a b c p)
                      (ring_pow (powser_ring f (:1))
                        (poly_var f one:(1->num)->A) p)) = ring_0 f`
  (LABEL_TAC "v1ord") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_fmul (f:A ring) a b c p`;
                   `ring_pow (powser_ring f (:1))
                      (poly_var f one:(1->num)->A) p`;
                   `d:num`; `p:num`] HT2_COMPOSE_ORDER) THEN
    ASM_REWRITE_TAC[HT2_COEFF_XPOW] THEN ANTS_TAC THENL
     [SIMP_TAC[LT_IMP_NE]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
                 `powser_compose f (ec_fmul f a b c p)
                   (ring_pow (powser_ring f (:1))
                     (poly_var f one:(1->num)->A) p)`; `tq:int`]
    HT2_ZPOW_LPOINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vord"))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
                 `ec_lpoint f a b c (poly_var f one:(1->num)->A)`]
    HT2_LCURVE_CHAR_EQ) THEN
  ASM_SIMP_TAC[EC_LPOINT_CURVE] THEN DISCH_THEN(LABEL_TAC "rel") THEN
  SUBGOAL_THEN
   `group_mul (ec_group(ec_lcurve f a b c))
      (ec_lpoint f a b c
        (ring_pow (powser_ring f (:1)) (poly_var f one) (p * p)))
      (ec_lpoint f a b c (ec_fmul f a b c p)) =
    ec_lpoint f a b c (v:(1->num)->A)`
  MP_TAC THENL
   [MATCH_MP_TAC HT2_GROUP_MOVE THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    REMOVE_THEN "rel" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] HT2_LCURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
    `ring_pow (powser_ring f (:1)) (poly_var f one) (p * p):(1->num)->A`;
    `ec_fmul (f:A ring) a b c p`] EC_LPOINT_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
    `ring_pow (powser_ring f (:1)) (poly_var f one) (p * p):(1->num)->A`;
    `ec_fmul (f:A ring) a b c p`] EC_FGL_SUBST_CHORD)) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 5 ths; el 6 ths] THEN
    X_CHOOSE_THEN `gg:(1->num)->A` STRIP_ASSUME_TAC (el 7 ths)) THEN
  SUBGOAL_THEN
   `!z. ec_lpoint f a b c z = ec_lpoint f a b c v
        ==> z IN ring_carrier(powser_ring f (:1)) /\ coeff 0 z = ring_0 f
            ==> z = (v:(1->num)->A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] HT2_LPOINT_INJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun inj -> FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP inj th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC HT2_ORDER_ARGUMENT THEN
  MAP_EVERY EXISTS_TAC [`v:(1->num)->A`; `gg:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REMOVE_THEN "vord" MATCH_MP_TAC THEN
  REMOVE_THEN "v1ord" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let EC_FORMAL_MUL_SUPERSINGULAR = prove
 (`!p A B C.
        prime p /\ ~(p = 2) /\
        A IN ring_carrier(integer_mod_ring p) /\
        B IN ring_carrier(integer_mod_ring p) /\
        C IN ring_carrier(integer_mod_ring p) /\
        ~(ec_disc(integer_mod_ring p,ring_0(integer_mod_ring p),A,
                  ring_0(integer_mod_ring p),B,C) =
          ring_0(integer_mod_ring p)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,ring_0(integer_mod_ring p),A,
                   ring_0(integer_mod_ring p),B,C)
        ==> (!j. j < p EXP 2
                 ==> coeff j (ec_fmul (integer_mod_ring p) A B C p) =
                     ring_0(integer_mod_ring p)) /\
            coeff (p EXP 2) (ec_fmul (integer_mod_ring p) A B C p) =
            ring_neg (integer_mod_ring p) (ring_1(integer_mod_ring p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `p:num`; `A:int`; `B:int`; `C:int`]
    HT2_MAIN) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The [p]-polynomial over Z at a supersingular prime.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Coefficientwise ring homomorphisms commute with truncation, with          *)
(* substitution into polynomials (poly_extend) and with the truncated        *)
(* multiplication polynomials of the formal group (ec_fmul_poly).            *)
(* ------------------------------------------------------------------------- *)

let ZSS_TRUNC_HOM = prove
 (`!R1 R2 (h:A->B) n (q:(V->num)->A).
        ring_homomorphism(R1,R2) h
        ==> h o powser_trunc R1 n q = powser_trunc R2 n (h o q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; powser_trunc] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let ZSS_POLY_EXTEND_HOM = prove
 (`!R1 R2 (h:A->B) (x:V->(W->num)->A) q.
        ring_homomorphism(R1,R2) h /\
        (!i. x i IN ring_carrier(poly_ring R1 (:W))) /\
        q IN ring_carrier(poly_ring R1 (:V))
        ==> h o poly_extend (R1,poly_ring R1 (:W)) (poly_const R1) x q =
            poly_extend (R2,poly_ring R2 (:W)) (poly_const R2)
                        (\i. h o x i) (h o q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (h:A->B) o (x:V->(W->num)->A) i IN ring_carrier(poly_ring R2 (:W))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `R1:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R1:A ring`; `poly_ring (R2:B ring) (:W)`; `(:V)`;
    `(\p:(W->num)->A. (h:A->B) o p) o
     poly_extend (R1,poly_ring R1 (:W)) (poly_const R1)
                 (x:V->(W->num)->A)`;
    `poly_extend (R2,poly_ring R2 (:W)) (poly_const R2)
       (\i. (h:A->B) o (x:V->(W->num)->A) i) o
     (\p:(V->num)->A. h o p)`]
   POLY_RING_HOMOMORPHISM_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (R1:A ring) (:W)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (R2:B ring) (:V)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST]];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier R2` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST] THEN
    ASM_SIMP_TAC[ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                   POLY_COMPOSE_HOMOMORPHISM_CONST] THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST] THEN
    REWRITE_TAC[MATCH_MP POLY_COMPOSE_HOMOMORPHISM_VAR
                 (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)] THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST]]);;

let ZSS_FMUL_STEP_HOM = prove
 (`!R1 R2 (h:A->B) a b c N g.
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1 /\
        g IN ring_carrier(poly_ring R1 (:1))
        ==> h o ec_fmul_step R1 a b c N g =
            ec_fmul_step R2 (h a) (h b) (h c) N (h o g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_fmul_step] THEN
  REWRITE_TAC[MATCH_MP ZSS_TRUNC_HOM
               (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`R1:A ring`; `R2:B ring`; `h:A->B`;
    `\i:num. if i = 0 then g else poly_var (R1:A ring) one`;
    `powser_trunc R1 N (ec_fgl (R1:A ring) a b c)`]
   ZSS_POLY_EXTEND_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[POLY_VAR; IN_UNIV];
      MATCH_MP_TAC SVB_TRUNC_POLY01 THEN ASM_SIMP_TAC[EC_FGL_IN_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MATCH_MP ZSS_TRUNC_HOM
               (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`]
    FGC_FGL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[MATCH_MP POLY_COMPOSE_HOMOMORPHISM_VAR
               (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)]);;

let ZSS_FMUL_POLY_HOM = prove
 (`!R1 R2 (h:A->B) a b c N n.
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1
        ==> h o ec_fmul_poly R1 a b c N n =
            ec_fmul_poly R2 (h a) (h b) (h c) N n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_fmul_poly] THENL
   [REWRITE_TAC[MATCH_MP ECFBASE_POLY_01
                 (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`;
                 `N:num`; `ec_fmul_poly (R1:A ring) a b c N n`]
    ZSS_FMUL_STEP_HOM) THEN
  ASM_REWRITE_TAC[PMP_FMUL_POLY_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over Z: reduce the [p]-polynomial mod p (ZSS_FMUL_POLY_HOM at ring_of_int *)
(* of integer_mod_ring p), pass to the stable coefficients of [p]_F and use  *)
(* the height-2 shape -T^(p^2) + ... over F_p.                               *)
(* ------------------------------------------------------------------------- *)

let EC_FMUL_POLY_SUPERSINGULAR_INT = prove
 (`!p A B C N.
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,&0,A,&0,B,C)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,&0,A rem &p,&0,B rem &p,C rem &p) /\
        p EXP 2 <= N
        ==> (!j. j < p EXP 2
                 ==> (&p:int) divides
                     coeff j (ec_fmul_poly integer_ring A B C N p)) /\
            (coeff (p EXP 2) (ec_fmul_poly integer_ring A B C N p) ==
             -- &1) (mod &p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(integer_mod_ring p) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= N
        ==> coeff j (ec_fmul_poly integer_ring A B C N p) rem &p =
            coeff j (ec_fmul (integer_mod_ring p) (A rem &p) (B rem &p)
                       (C rem &p) p)`
  (LABEL_TAC "red") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`;
                   `ring_of_int (integer_mod_ring p)`; `A:int`; `B:int`;
                   `C:int`; `N:num`; `p:num`] ZSS_FMUL_POLY_HOM) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV;
                INTEGER_MOD_RING_OF_INT] THEN
    DISCH_THEN(MP_TAC o AP_TERM `coeff j:((1->num)->int)->int`) THEN
    REWRITE_TAC[COEFF_COMPOSE; INTEGER_MOD_RING_OF_INT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(ISPEC `integer_mod_ring p` EC_FMUL_POLY_COEFF_STABLE) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM;
                    INTEGRAL_DOMAIN_INTEGER_MOD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `A rem &p`; `B rem &p`; `C rem &p`]
    EC_FORMAL_MUL_SUPERSINGULAR) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`;
                   `ring_of_int (integer_mod_ring p)`; `&0:int`; `A:int`;
                   `&0:int`; `B:int`; `C:int`] EC_DISC_MAP) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV;
                INTEGER_MOD_RING_OF_INT; INT_REM_ZERO] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[INT_REM_EQ_0];
    STRIP_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    SUBGOAL_THEN `(j:num) <= N` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j < p EXP 2`; `p EXP 2 <= N`] THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "red" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `(j:num) <= N`)]) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM INT_REM_EQ] THEN
    USE_THEN "red" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `p EXP 2 <= N`)]) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING; INT_NEG_REM]]);;

(* ------------------------------------------------------------------------- *)
(* Levels and valuations of p-torsion at a supersingular prime.              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: over k the coefficients of the multiplication polynomials of an   *)
(* integral model are the images of the integer ones (ZSS_FMUL_POLY_HOM at   *)
(* ring_of_int k).                                                           *)
(* ------------------------------------------------------------------------- *)

let SSV_FMUL_POLY_INT = prove
 (`!(k:A ring) A B C N n j.
        coeff j (ec_fmul_poly k (ring_of_int k A) (ring_of_int k B)
                                (ring_of_int k C) N n) =
        ring_of_int k (coeff j (ec_fmul_poly integer_ring A B C N n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `k:A ring`; `ring_of_int (k:A ring)`;
                 `A:int`; `B:int`; `C:int`; `N:num`; `n:num`]
    ZSS_FMUL_POLY_HOM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
              IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COEFF_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: at a good supersingular prime p the reduced curve has no nonzero  *)
(* p-torsion over any field of characteristic p (through an algebraic        *)
(* closure and EC_SUPERSINGULAR_PTRIV), so in a number field every p-torsion *)
(* point lies in E_1 (NF_EC_REDUCE_GROUP_HOMOMORPHISM).                      *)
(* ------------------------------------------------------------------------- *)

let SSV_RESIDUE_INT = prove
 (`!(k:A ring) P z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_residue k P (ring_of_int k z) =
            ring_of_int (nf_residue_field k P) z`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (SPEC `z:int` INT_IMAGE) THEN
  REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_OF_NUM] THENL
   [ASM_SIMP_TAC[NF_RESIDUE_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k n:A`]
    NF_RESIDUE_NEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_PINT_INTEGER THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM;
                    RING_OF_INT_IN_RING_OF_INTEGERS];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[NF_RESIDUE_NUM]]);;

let SSV_DISC_INT = prove
 (`!(f:B ring) A B C.
        ec_disc(f,ring_0 f,ring_of_int f A,ring_0 f,ring_of_int f B,
                ring_of_int f C) =
        ring_of_int f (ec_disc(integer_ring,&0,A,&0,B,C))`,
  REWRITE_TAC[GSYM GXA_EC_DISC_INT_EQ; RING_OF_INT_0]);;

let SSV_PTRIV_CLOSED = prove
 (`!(l:B ring) p A B C.
        algebraically_closed_field l /\ ring_char l = p /\ prime p /\
        ~((&p:int) divides ec_disc(integer_ring,&0,A,&0,B,C)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,&0,A rem &p,&0,B rem &p,C rem &p)
        ==> ec_ptriv(l,ring_0 l,ring_of_int l A,ring_0 l,ring_of_int l B,
                     ring_of_int l C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:int. x rem &p IN ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT; RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `(&0:int) IN ring_carrier(integer_mod_ring p)` ASSUME_TAC
  THENL [ASM_MESON_TAC[INT_REM_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(integer_mod_ring p,&0,A rem &p,&0,B rem &p,C rem &p) =
      ring_0(integer_mod_ring p))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `A:int`; `B:int`; `C:int`] HSE_DISC_REM) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INT_REM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `l:B ring`; `ring_of_int (l:B ring)`;
                 `&0:int`; `A rem &p`; `&0:int`; `B rem &p`; `C rem &p`]
    EC_SUPERSINGULAR_PTRIV) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               PRIME_IMP_NZ; RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT] THEN
  ASM_REWRITE_TAC[ec_supersingular; INTEGER_MOD_RING_CHAR] THEN
  MP_TAC(ISPEC `l:B ring` RING_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[RING_OF_INT_0]);;

let SSV_PTRIV = prove
 (`!(f:B ring) p A B C Q.
        field f /\ ring_char f = p /\ prime p /\
        ~((&p:int) divides ec_disc(integer_ring,&0,A,&0,B,C)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,&0,A rem &p,&0,B rem &p,C rem &p) /\
        ec_curve(f,ring_0 f,ring_of_int f A,ring_0 f,ring_of_int f B,
                 ring_of_int f C) Q /\
        group_pow (ec_group(f,ring_0 f,ring_of_int f A,ring_0 f,
                            ring_of_int f B,ring_of_int f C)) Q p = NONE
        ==> Q = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:B ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(B#num)ring` (X_CHOOSE_THEN `g:B->B#num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(g:B->B#num) (ring_0 f) = ring_0 l /\
    !z. (g:B->B#num) (ring_of_int f z) = ring_of_int l z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(f,ring_0 f,ring_of_int f A,ring_0 f,ring_of_int f B,
              ring_of_int f C) = ring_0 (f:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SSV_DISC_INT; RING_OF_INT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(B#num)ring`; `p:num`; `A:int`; `B:int`; `C:int`]
    SSV_PTRIV_CLOSED) THEN
  ASM_REWRITE_TAC[ec_ptriv] THEN
  DISCH_THEN(MP_TAC o SPEC `ec_map (g:B->B#num) Q`) THEN
  MP_TAC(ISPECL [`f:B ring`; `l:(B#num)ring`; `g:B->B#num`;
                 `ring_0 f:B`; `ring_of_int f A:B`; `ring_0 f:B`;
                 `ring_of_int f B:B`; `ring_of_int f C:B`; `Q:(B#B)option`]
    EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[RING_0; RING_OF_INT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `l:(B#num)ring`; `g:B->B#num`;
                 `ring_0 f:B`; `ring_of_int f A:B`; `ring_0 f:B`;
                 `ring_of_int f B:B`; `ring_of_int f C:B`]
    ZCB_EC_MAP_MONO) THEN
  ASM_REWRITE_TAC[RING_0; RING_OF_INT] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPECL [`Q:(B#B)option`; `p:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`f:B ring`; `ring_0 f:B`; `ring_of_int f A:B`; `ring_0 f:B`;
                 `ring_of_int f B:B`; `ring_of_int f C:B`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0; RING_OF_INT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ec_map] THEN
  SPEC_TAC(`Q:(B#B)option`,`Q:(B#B)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT]);;

let SSV_TORS_FILT1 = prove
 (`!(k:A ring) P p A B C R.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~((&p:int) divides ec_disc(integer_ring,&0,A,&0,B,C)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,&0,A rem &p,&0,B rem &p,C rem &p) /\
        R IN ec_tors(k,ring_0 k,ring_of_int k A,ring_0 k,ring_of_int k B,
                     ring_of_int k C) p
        ==> nf_ec_filt k P 1 R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. nf_pint k P (ring_of_int k z:A)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  UNDISCH_TAC
   `R IN ec_tors(k:A ring,ring_0 k,ring_of_int k A,ring_0 k,
                 ring_of_int k B,ring_of_int k C) p` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_0 k,ring_of_int k A,ring_0 k,ring_of_int k B,
              ring_of_int k C) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SSV_DISC_INT; RING_OF_INT_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (k:A ring)`)) THEN
    REWRITE_TAC[INT_DIVIDES_ZERO] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &0)` THEN REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k A:A`;
                 `ring_of_int k B:A`; `ring_of_int k C:A`; `R:(A#A)option`]
    NF_EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `p:num`;
                 `A:int`; `B:int`; `C:int`; `nf_ec_reduce (k:A ring) P R`]
    SSV_PTRIV) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~nf_pmult k P 1 (ec_disc(k,ring_0 k,ring_of_int k A,ring_0 k,
                             ring_of_int k B,ring_of_int (k:A ring) C))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SSV_DISC_INT] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ec_disc(integer_ring,&0,A,&0,B,C)`]
      SVI_RING_OF_INT_UNIT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k A:A`;
                 `ring_of_int k B:A`; `ring_of_int k C:A`]
    NF_EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[SSV_RESIDUE_INT; NF_RESIDUE_0] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`;
                   `ring_of_int k A:A`; `ring_0 k:A`; `ring_of_int k B:A`;
                   `ring_of_int k C:A`; `R:(A#A)option`]
      NF_EC_REDUCE_CURVE) THEN
    ASM_SIMP_TAC[SSV_RESIDUE_INT; NF_RESIDUE_0; NFV_PINT_CLOSED];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:(A#A)option`; `p:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_of_int k A:A`; `ring_0 k:A`;
                 `ring_of_int k B:A`; `ring_of_int k C:A`] EC_GROUP_CURVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0; RING_OF_INT];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[nf_ec_reduce]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the level of a nonzero p-torsion point at a supersingular prime.  *)
(* With N = p^2 and t = t(R) for R in E_mu[p]: P_p(t) is in                  *)
(* P^((N+1) mu), c_0 = 0, c_1 = p, p | c_j for 1 <= j < p^2 and              *)
(* c_(p^2) == -1 (EC_FMUL_POLY_SUPERSINGULAR_INT through SSV_FMUL_POLY_INT), *)
(* so p t - t^(p^2) is in P^B for B <= min(e + 2 mu, (p^2 + 1) mu); the two  *)
(* terms have valuations e + mu and p^2 mu, which must agree.                *)
(* ------------------------------------------------------------------------- *)

let SSV_DISC_NZ = prove
 (`!(k:A ring) p A B C.
        ring_char k = 0 /\
        ~((&p:int) divides ec_disc(integer_ring,&0,A,&0,B,C))
        ==> ~(ec_disc(k,ring_0 k,ring_of_int k A,ring_0 k,ring_of_int k B,
                      ring_of_int k C) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SSV_DISC_INT; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~((&p:int) divides &0)` THEN REWRITE_TAC[INT_DIVIDES_0]);;

let SSV_PMULT_INT_DIV = prove
 (`!(k:A ring) P p z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        (&p:int) divides z
        ==> nf_pmult k P
              (ramification_index (integer_ring,ring_of_integers k)
                                  (ring_of_int k) P)
              (ring_of_int k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST1_TAC o
    REWRITE_RULE[int_divides]) THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `ramification_index (integer_ring,ring_of_integers k) (ring_of_int k)
       (P:A->bool)`; `0`; `ring_of_num k p:A`; `ring_of_int k q:A`]
    NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[nf_pmult; RING_OF_NUM] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    MATCH_MP_TAC NF_PINT_INTEGER THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS]]);;

let SSV_RING_ID = prove
 (`!k:A ring x y.
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_sub k (ring_mul k x y) (ring_neg k y) =
            ring_mul k (ring_add k x (ring_1 k)) y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSV_TERM_BOUND = prove
 (`!(k:A ring) P r p mu L t (Q:(1->num)->A) d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 2 <= p /\
        nf_pmult k P mu t /\
        (!j. nf_pint k P (coeff j Q)) /\ coeff 0 Q = ring_0 k /\
        (!j. 1 <= j /\ j < p EXP 2 ==> nf_pmult k P r (coeff j Q)) /\
        nf_pmult k P r (ring_add k (coeff (p EXP 2) Q) (ring_1 k)) /\
        L <= r + 2 * mu /\ d <= p EXP 2
        ==> nf_pmult k P L
             (if d = 1 then ring_0 k
              else if d = p EXP 2
              then ring_sub k (ring_mul k (coeff (p EXP 2) Q)
                                          (ring_pow k t (p EXP 2)))
                              (ring_neg k (ring_pow k t (p EXP 2)))
              else ring_mul k (coeff d Q) (ring_pow k t d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  SUBGOAL_THEN `!j. nf_pmult k P (j * mu) (ring_pow k (t:A) j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NF_PMULT_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coeff j (Q:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= p EXP 2` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[EXP_2; LE_SQUARE_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `(d:num) = 1` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  ASM_CASES_TAC `(d:num) = p EXP 2` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_mul k (coeff (p EXP 2) (Q:(1->num)->A))
                             (ring_pow k t (p EXP 2)))
                 (ring_neg k (ring_pow k t (p EXP 2))) =
      ring_mul k (ring_add k (coeff (p EXP 2) Q) (ring_1 k))
                 (ring_pow k (t:A) (p EXP 2))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SSV_RING_ID THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `(r:num) + p EXP 2 * mu` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(r:num) + 2 * mu` THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL; LE_MULT_RCANCEL];
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(d:num) = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; NF_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= (d:num) /\ 1 <= d /\ d < p EXP 2` STRIP_ASSUME_TAC
  THENL
   [MAP_EVERY UNDISCH_TAC
     [`~((d:num) = 0)`; `~((d:num) = 1)`; `~((d:num) = p EXP 2)`;
      `(d:num) <= p EXP 2`] THEN
    SPEC_TAC(`p EXP 2`,`n:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(r:num) + d * mu` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(r:num) + 2 * mu` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL; LE_MULT_RCANCEL];
    MATCH_MP_TAC NF_PMULT_MUL THEN ASM_SIMP_TAC[]]);;

let SSV_PT_PMULT = prove
 (`!(k:A ring) P p A B C R mu L.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,&0,A,&0,B,C)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,&0,A rem &p,&0,B rem &p,C rem &p) /\
        R IN ec_tors(k,ring_0 k,ring_of_int k A,ring_0 k,ring_of_int k B,
                     ring_of_int k C) p /\
        1 <= mu /\ nf_ec_filt k P mu R /\
        L <= ramification_index (integer_ring,ring_of_integers k)
               (ring_of_int k) P + 2 * mu /\
        L <= (p EXP 2 + 1) * mu
        ==> nf_pmult k P L
             (ring_sub k (ring_mul k (ring_of_num k p) (nf_ec_tcoord k R))
                         (ring_pow k (nf_ec_tcoord k R) (p EXP 2)))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ring_sub] THEN
  ABBREV_TAC `r = ramification_index (integer_ring,ring_of_integers k)
                    (ring_of_int k) (P:A->bool)` THEN
  ABBREV_TAC `t = nf_ec_tcoord k (R:(A#A)option)` THEN
  ABBREV_TAC `Q = ec_fmul_poly k (ring_of_int k A) (ring_of_int k B)
                    (ring_of_int k C) (p EXP 2) p:(1->num)->A` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `3 <= (p:num) /\ 2 <= p /\ 2 <= p EXP 2` STRIP_ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~((p:num) = 2)` THEN
    MP_TAC(SPEC `p:num` LE_SQUARE_REFL) THEN REWRITE_TAC[EXP_2] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. nf_pint k P (ring_of_int k z:A)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k p IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `A:int`; `B:int`; `C:int`]
    SSV_DISC_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `R:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  SUBGOAL_THEN
   `coeff 0 (Q:(1->num)->A) = ring_0 k /\ coeff 1 Q = ring_of_num k p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A:A`; `ring_of_int k B:A`;
                     `ring_of_int k C:A`; `p EXP 2`; `p:num`]
        FLG_FMUL_POLY_BASIC) THEN
      SIMP_TAC[RING_OF_INT];
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k A:A`;
                     `ring_of_int k B:A`; `ring_of_int k C:A`; `p EXP 2`;
                     `p:num`] EC_FMUL_POLY_PRIME_COEFFS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXP_2] THEN
        MATCH_MP_TAC(ARITH_RULE `(a:num) <= b ==> a <= b + 1`) THEN
        REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `A:int`; `B:int`; `C:int`; `p EXP 2`]
    EC_FMUL_POLY_SUPERSINGULAR_INT) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!j. nf_pint k P (coeff j (Q:(1->num)->A))) /\
    (!j. 1 <= j /\ j < p EXP 2 ==> nf_pmult k P r (coeff j Q)) /\
    nf_pmult k P r (ring_add k (coeff (p EXP 2) Q) (ring_1 k))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[SSV_FMUL_POLY_INT] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN EXPAND_TAC "r" THEN
      MATCH_MP_TAC SSV_PMULT_INT_DIV THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM RING_OF_INT_1; GSYM RING_OF_INT_ADD] THEN
      EXPAND_TAC "r" THEN MATCH_MP_TAC SSV_PMULT_INT_DIV THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!x n:int. (x == --(&1)) (mod n) ==> n divides (x + &1)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coeff j (Q:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k A:A`;
                 `ring_of_int k B:A`; `ring_of_int k C:A`; `p EXP 2`;
                 `mu:num`; `R:(A#A)option`; `p:num`] EC_FMUL_POLY_APPROX) THEN
  UNDISCH_TAC
   `R IN ec_tors(k:A ring,ring_0 k,ring_of_int k A,ring_0 k,
                 ring_of_int k B,ring_of_int k C) p` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CONJUNCT1 nf_ec_tcoord] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A:A`; `ring_of_int k B:A`;
                 `ring_of_int k C:A`; `p EXP 2`; `p:num`; `t:A`]
    OGD_FMUL_EVAL_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `0..p EXP 2`;
    `\d. ring_mul k (coeff d Q) (ring_pow k t d):A`; `1:num`; `p EXP 2`;
    `ring_neg k (ring_pow k t (p EXP 2)):A`] OGD_RING_SUM_SPLIT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_NEG] THEN
    UNDISCH_TAC `2 <= p EXP 2` THEN SPEC_TAC(`p EXP 2`,`n:num`) THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  ABBREV_TAC
   `g = ring_sum k (0..p EXP 2)
         (\d. if d = 1 then ring_0 k
              else if d = p EXP 2
              then ring_sub k (ring_mul k (coeff (p EXP 2) Q)
                                          (ring_pow k t (p EXP 2)))
                              (ring_neg k (ring_pow k t (p EXP 2)))
              else ring_mul k (coeff d Q) (ring_pow k t d)):A` THEN
  ABBREV_TAC
   `z = ring_add k (ring_mul k (ring_of_num k p) t)
                   (ring_neg k (ring_pow k t (p EXP 2))):A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `nf_pmult k P L (g:A)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC OGD_PMULT_SUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SSV_TERM_BOUND THEN
    MAP_EVERY EXISTS_TAC [`r:num`; `mu:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A) IN ring_carrier k /\ (z:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[RING_SUM];
      EXPAND_TAC "z" THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z = ring_sub k (ring_neg k (ring_sub k (ring_0 k) (ring_add k g z)))
                   (g:A)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(g:A) IN ring_carrier k`; `(z:A) IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NF_PMULT_NEG THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN
  EXISTS_TAC `(p EXP 2 + 1) * (mu:num)` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the target EC_FILT_SUPERSINGULAR_TORSION_LEVEL. With              *)
(* e = v_P(p): p t has valuation e + mu and t^(p^2) has valuation p^2 mu; if *)
(* they differed, p t - t^(p^2) would have valuation min(e + mu, p^2 mu)    *)
(* (CNT_PMULT_ADD_DISTINCT), against SSV_PT_PMULT.                           *)
(* ------------------------------------------------------------------------- *)

let EC_FILT_SUPERSINGULAR_TORSION_LEVEL = prove
 (`!(k:A ring) P p A B C R.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,&0,A,&0,B,C)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,&0,A rem &p,&0,B rem &p,C rem &p) /\
        R IN ec_tors(k,ring_0 k,ring_of_int k A,ring_0 k,ring_of_int k B,
                     ring_of_int k C) p /\
        ~(R = NONE)
        ==> nf_ec_filt k P 1 R /\
            !mu. 1 <= mu /\ nf_ec_filt k P mu R /\
                 ~nf_pmult k P (mu + 1) (nf_ec_tcoord k R)
                 ==> (p EXP 2 - 1) * mu =
                     ramification_index (integer_ring,ring_of_integers k)
                       (ring_of_int k) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`; `A:int`; `B:int`;
                   `C:int`; `R:(A#A)option`] SSV_TORS_FILT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `r = ramification_index (integer_ring,ring_of_integers k)
                    (ring_of_int k) (P:A->bool)` THEN
  ABBREV_TAC `t = nf_ec_tcoord k (R:(A#A)option)` THEN
  X_GEN_TAC `mu:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `3 <= (p:num)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~((p:num) = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN ring_carrier k /\
    ~(ring_of_num k p = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    UNDISCH_TAC `3 <= (p:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `R:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `t:A`]
    NWA_PMULT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  SUBGOAL_THEN
   `!L. L <= (r:num) + 2 * mu /\ L <= (p EXP 2 + 1) * mu
        ==> nf_pmult k P L
             (ring_add k (ring_mul k (ring_of_num k p) t)
                         (ring_neg k (ring_pow k (t:A) (p EXP 2))))`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`; `A:int`; `B:int`;
                   `C:int`; `R:(A#A)option`; `mu:num`; `L:num`]
      SSV_PT_PMULT) THEN
    ASM_REWRITE_TAC[ring_sub];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k p:A`; `t:A`;
                 `&r:int`; `&mu:int`] CNT_VAL_MUL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`; `&mu:int`; `p EXP 2`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_neg k (ring_pow k (t:A) (p EXP 2)) IN ring_carrier (k:A ring) /\
    ~(ring_neg k (ring_pow k t (p EXP 2)) = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P
      (ring_neg k (ring_pow k t (p EXP 2))) = &(p EXP 2 * mu)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; NUMBER_FIELD_VALUATION_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:num) + mu = p EXP 2 * mu` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(x < y) /\ ~(y < x) ==> (x:num) = y`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [USE_THEN "key" (MP_TAC o SPEC `r + mu + 1`) THEN ANTS_TAC THENL
       [REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
        MAP_EVERY UNDISCH_TAC [`r + mu < p EXP 2 * mu`; `1 <= (mu:num)`] THEN
        SPEC_TAC(`p EXP 2 * mu`,`y:num`) THEN ARITH_TAC;
        DISCH_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `r + mu:num`;
        `p EXP 2 * mu:num`; `r + mu + 1:num`;
        `ring_mul k (ring_of_num k p) t:A`;
        `ring_neg k (ring_pow k t (p EXP 2)):A`] CNT_PMULT_ADD_DISTINCT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL] THEN
        UNDISCH_TAC `r + mu < p EXP 2 * mu` THEN
        SPEC_TAC(`p EXP 2 * mu`,`y:num`) THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `(a:num) <= MIN b c <=> a <= b /\ a <= c`] THEN
      ARITH_TAC;
      USE_THEN "key" (MP_TAC o SPEC `p EXP 2 * mu + 1`) THEN ANTS_TAC THENL
       [REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
        MAP_EVERY UNDISCH_TAC [`p EXP 2 * mu < r + mu`; `1 <= (mu:num)`] THEN
        SPEC_TAC(`p EXP 2 * mu`,`y:num`) THEN ARITH_TAC;
        DISCH_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `r + mu:num`;
        `p EXP 2 * mu:num`; `p EXP 2 * mu + 1:num`;
        `ring_mul k (ring_of_num k p) t:A`;
        `ring_neg k (ring_pow k t (p EXP 2)):A`] CNT_PMULT_ADD_DISTINCT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL] THEN
        UNDISCH_TAC `p EXP 2 * mu < r + mu` THEN
        SPEC_TAC(`p EXP 2 * mu`,`y:num`) THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `(a:num) <= MIN b c <=> a <= b /\ a <= c`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB; MULT_CLAUSES] THEN
  UNDISCH_TAC `(r:num) + mu = p EXP 2 * mu` THEN
  SPEC_TAC(`p EXP 2 * mu`,`y:num`) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 5: the form in a number field. For the model                         *)
(* (0, b2, 0, 8 b4, 16 b6) of X = 4x, Y = 8y + 4 A1 x + 4 A3 (trace and      *)
(* discriminant from EC_TRACE_INTEGRAL_MODEL_INVARIANT and HSE_DISC_MODEL),  *)
(* a nonzero p-torsion point (X,Y) of level nu has v(X) = -2 nu and          *)
(* v(Y) = -3 nu with (p^2 - 1) nu = e, so v(x^((p^2-1)/2) p) = 0; and        *)
(* y^2 / x^3 = (Y^2 / X^3) (1 - A1 X / Y - 4 A3 / Y)^2 is a P-unit.          *)
(* ------------------------------------------------------------------------- *)

let SSV_LEAN_SHORT = prove
 (`!(K:A ring) P p a b c X Y.
        number_field K /\ prime_ideal (ring_of_integers K) P /\
        ~(P = {ring_0 K}) /\ ring_char(nf_residue_field K P) = p /\
        ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,&0,a,&0,b,c)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,&0,a rem &p,&0,b rem &p,c rem &p) /\
        SOME(X,Y) IN ec_tors(K,ring_0 K,ring_of_int K a,ring_0 K,
                             ring_of_int K b,ring_of_int K c) p
        ==> X IN ring_carrier K /\ Y IN ring_carrier K /\
            ~(X = ring_0 K) /\ ~(Y = ring_0 K) /\
            nf_pmult K P 1 (ring_div K X Y) /\
            nf_pmult K P 1 (ring_inv K Y) /\
            ?nu. (p EXP 2 - 1) * nu =
                 ramification_index (integer_ring,ring_of_integers K)
                   (ring_of_int K) P /\
                 dedekind_valuation (ring_of_integers K,K) I P X =
                 --(&2 * &nu) /\
                 dedekind_valuation (ring_of_integers K,K) I P Y =
                 --(&3 * &nu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  SUBGOAL_THEN `!z. nf_pint K P (ring_of_int K z:A)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `p:num`; `a:int`; `b:int`;
                 `c:int`; `SOME(X:A,Y:A)`]
    EC_FILT_SUPERSINGULAR_TORSION_LEVEL) THEN
  ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lev")) THEN
  SUBGOAL_THEN
   `ec_curve(K,ring_0 K,ring_of_int K a,ring_0 K,ring_of_int K b,
             ring_of_int K c) (SOME(X:A,Y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(X:A,Y:A) IN ec_tors(K,ring_0 K,ring_of_int K a,ring_0 K,
                               ring_of_int K b,ring_of_int K c) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier K /\ (Y:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[NFF_CURVE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_of_int K a:A`;
                 `ring_of_int K b:A`; `ring_of_int K c:A`; `X:A`; `Y:A`]
    NF_EC_FILT_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_of_int K a:A`;
                 `ring_of_int K b:A`; `ring_of_int K c:A`; `X:A`; `Y:A`]
    NFF_POINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt] o
    check (fun th -> concl th = `nf_ec_filt K P 1 (SOME(X:A,Y:A))`)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3 * 1` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_of_int K a:A`;
                 `ring_of_int K b:A`; `ring_of_int K c:A`; `X:A`; `Y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `nu:num` THEN
  REMOVE_THEN "lev" (MP_TAC o SPEC `nu:num`) THEN
  ASM_REWRITE_TAC[nf_ec_tcoord] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `nu:num`; `ring_div K X Y:A`]
    NWA_PMULT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `nu:num`; `SOME(X:A,Y:A)`]
      SVA_FILT_TCOORD) THEN
    ASM_REWRITE_TAC[nf_ec_tcoord];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `X:A`; `Y:A`]
    NUMBER_FIELD_VALUATION_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`&2 * dedekind_valuation (ring_of_integers K,K) I P Y =
     &3 * dedekind_valuation (ring_of_integers K,K) I P (X:A)`;
    `dedekind_valuation (ring_of_integers K,K) I P (ring_div K (X:A) Y) =
     &nu`] THEN
  INT_ARITH_TAC);;

let SSV_SHORT_MODEL = prove
 (`!A1 A2 A3 A4 A6 p.
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p)
        ==> ~((&p:int) divides
              ec_disc(integer_ring,&0,ec_b2(integer_ring,A1,A2,A3,A4,A6),&0,
                      &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6),
                      &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6))) /\
            (&p:int) divides
              ec_trace(integer_mod_ring p,&0,
                       ec_b2(integer_ring,A1,A2,A3,A4,A6) rem &p,&0,
                       (&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)) rem &p,
                       (&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)) rem &p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[HSE_DISC_MODEL; PRIME_INT_DIVPROD_EQ] THEN
    REWRITE_TAC[GSYM num_divides] THEN
    MP_TAC(SPECL [`12`; `p:num`; `2`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPECL
   [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `&0:int`;
    `ec_b2(integer_ring,A1,A2,A3,A4,A6)`; `&0:int`;
    `&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)`;
    `&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)`; `p:num`]
   EC_TRACE_INTEGRAL_MODEL_INVARIANT) THEN
  ASM_REWRITE_TAC[HSE_RATIONAL_MODEL; INT_REM_ZERO] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let SSV_FOUR = prove
 (`!r:A ring. ring_of_num r 4 = ring_pow r (ring_of_num r 2) 2`,
  REWRITE_TAC[GSYM RING_OF_NUM_EXP] THEN CONV_TAC NUM_REDUCE_CONV);;

let SSV_HALF = prove
 (`!p. ODD p ==> p EXP 2 - 1 = 2 * ((p EXP 2 - 1) DIV 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `EVEN(p EXP 2 - 1)` MP_TAC THENL
   [REWRITE_TAC[EVEN_SUB] THEN REWRITE_TAC[GSYM NOT_ODD; ODD_EXP] THEN
    ASM_REWRITE_TAC[ARITH];
    REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ]]);;

let SSV_FIELD_ID = prove
 (`!(f:A ring) X Y a1 a3 u.
        field f /\ ~(ring_char f divides 2) /\
        X IN ring_carrier f /\ Y IN ring_carrier f /\
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        u IN ring_carrier f /\
        ~(X = ring_0 f) /\ ~(Y = ring_0 f) /\ ~(u = ring_0 f)
        ==> ring_div f
             (ring_pow f
               (ring_div f
                 (ring_sub f (ring_sub f Y (ring_mul f a1 X))
                             (ring_mul f (ring_pow f u 2) a3))
                 (ring_pow f u 3)) 2)
             (ring_pow f (ring_div f X (ring_pow f u 2)) 3) =
            ring_mul f (ring_div f (ring_pow f Y 2) (ring_pow f X 3))
             (ring_pow f
               (ring_add f (ring_1 f)
                 (ring_neg f
                   (ring_add f (ring_mul f a1 (ring_div f X Y))
                     (ring_mul f (ring_mul f (ring_pow f u 2) a3)
                                 (ring_inv f Y))))) 2)`,
  REPEAT STRIP_TAC THEN FIELD_TAC THEN ASM_REWRITE_TAC[]);;

let SSV_NF_LEAN = prove
 (`!(K:A ring) P p A1 A2 A3 A4 A6 x y.
        number_field K /\ prime_ideal (ring_of_integers K) P /\
        ~(P = {ring_0 K}) /\ ring_char(nf_residue_field K P) = p /\
        ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        SOME(x,y) IN ec_tors(K,ring_of_int K A1,ring_of_int K A2,
                             ring_of_int K A3,ring_of_int K A4,
                             ring_of_int K A6) p
        ==> ~(x = ring_0 K) /\
            (~(ring_mul K (ring_pow K x ((p EXP 2 - 1) DIV 2))
                          (ring_of_num K p) = ring_0 K) /\
             dedekind_valuation (ring_of_integers K,K) I P
              (ring_mul K (ring_pow K x ((p EXP 2 - 1) DIV 2))
                          (ring_of_num K p)) = &0) /\
            (~(ring_div K (ring_pow K y 2) (ring_pow K x 3) = ring_0 K) /\
             dedekind_valuation (ring_of_integers K,K) I P
              (ring_div K (ring_pow K y 2) (ring_pow K x 3)) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`]
    SSV_SHORT_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = ec_b2(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `b = &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `c = &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `&0:int`; `a:int`; `b:int`; `c:int`]
    ASM_COV_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN
    REWRITE_TAC[ec_b2; ec_b4; ec_b6; INTEGER_RING; INTEGER_RING_OF_NUM;
                INTEGER_RING_POW] THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `ring_of_int K a:A`;
                 `ring_0 K:A`; `ring_of_int K b:A`; `ring_of_int K c:A`;
                 `ring_of_int K A1:A`; `ring_of_int K A2:A`;
                 `ring_of_int K A3:A`; `ring_of_int K A4:A`;
                 `ring_of_int K A6:A`; `ring_of_num K 2:A`;
                 `ring_neg K (ring_of_int K (&0)):A`; `ring_of_int K A1:A`;
                 `ring_mul K (ring_of_num K 4) (ring_of_int K A3):A`;
                 `p:num`] QGB_EC_COV_TORS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_OF_INT; RING_OF_NUM; RING_NEG; RING_MUL] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC] THEN
  UNDISCH_TAC
   `SOME(x:A,y:A) IN
    ec_tors (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,
             ring_of_int K A4,ring_of_int K A6) p` THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPEC `R0:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `X:A` (X_CHOOSE_THEN `Y:A` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[ec_cov_point; option_DISTINCT; GSYM option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `p:num`; `a:int`; `b:int`;
                 `c:int`; `X:A`; `Y:A`] SSV_LEAN_SHORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC))))))) THEN
  ASM_SIMP_TAC[RING_OF_INT_0; RING_NEG_0; RING_SUB_RZERO; SSV_FOUR] THEN
  SUBGOAL_THEN
   `ring_of_num K 2 IN ring_carrier K /\
    ~(ring_of_num K 2 = ring_0 (K:A ring)) /\
    dedekind_valuation (ring_of_integers K,K) I P (ring_of_num K 2) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_of_num K 2:A`]
      NF_PINT_UNIT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NFV_PINT_CLOSED; DIVIDES_PRIME_PRIME; PRIME_2];
      SIMP_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_of_num K 2:A`; `&0:int`;
                 `2`] CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_of_num K 2:A`; `&0:int`;
                 `3`] CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `X:A`;
                 `ring_pow K (ring_of_num K 2) 2:A`; `--(&2 * &nu):int`;
                 `&0:int`] CNT_VAL_DIV) THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ABBREV_TAC `n = (p EXP 2 - 1) DIV 2` THEN
    SUBGOAL_THEN `p EXP 2 - 1 = 2 * n` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC SSV_HALF THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_ODD) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `P:A->bool`;
                   `ring_div K X (ring_pow K (ring_of_num K 2) 2):A`;
                   `--(&2 * &nu):int`; `n:num`] CNT_VAL_POW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `P:A->bool`;
      `ring_pow K (ring_div K X (ring_pow K (ring_of_num K 2) 2)) n:A`;
      `ring_of_num K p:A`; `&n * --(&2 * &nu):int`;
      `&(ramification_index (integer_ring,ring_of_integers K)
           (ring_of_int K) (P:A->bool)):int`] CNT_VAL_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(p EXP 2 - 1) * nu =
      ramification_index (integer_ring,ring_of_integers K) (ring_of_int K)
        (P:A->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `X:A`; `Y:A`; `ring_of_int K A1:A`;
                 `ring_of_int K A3:A`; `ring_of_num K 2:A`] SSV_FIELD_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT; DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `D = ring_add K (ring_mul K (ring_of_int K A1) (ring_div K X Y))
         (ring_mul K (ring_mul K (ring_pow K (ring_of_num K 2) 2)
                                 (ring_of_int K A3))
                     (ring_inv K Y)):A` THEN
  SUBGOAL_THEN `nf_pmult K P 1 (D:A)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    SUBGOAL_THEN
     `nf_pint K P (ring_of_int K A1:A) /\ nf_pint K P (ring_of_int K A3:A) /\
      nf_pint K P (ring_of_num K 2:A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NF_PINT_INTEGER; RING_OF_INT_IN_RING_OF_INTEGERS;
                   NFV_PINT_CLOSED];
      ALL_TAC] THEN
    NFF_PMULT_ASM_TAC `1`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_neg K D:A`]
    NF_PMULT_ONE_ADD) THEN
  ASM_SIMP_TAC[NF_PMULT_NEG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`;
                 `ring_add K (ring_1 K) (ring_neg K D):A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add K (ring_1 K) (ring_neg K D) IN ring_carrier (K:A ring)`
  ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`;
                 `ring_add K (ring_1 K) (ring_neg K D):A`; `&0:int`; `2`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `Y:A`; `--(&3 * &nu):int`; `2`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `X:A`; `--(&2 * &nu):int`; `3`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`; `ring_pow K Y 2:A`;
                 `ring_pow K X 3:A`; `&2 * --(&3 * &nu):int`;
                 `&3 * --(&2 * &nu):int`] CNT_VAL_DIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `P:A->bool`;
                 `ring_div K (ring_pow K Y 2) (ring_pow K X 3):A`;
                 `ring_pow K (ring_add K (ring_1 K) (ring_neg K D)) 2:A`;
                 `&2 * --(&3 * &nu) - &3 * --(&2 * &nu):int`; `&0:int`]
    CNT_VAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 7: over Q-bar. The coordinates of the point lie in a number          *)
(* field e (ZCA_SETUP) where v cap e is the valuation ring at                *)
(* P = m cap O_e, and a P-unit of e is a unit of v.                          *)
(* ------------------------------------------------------------------------- *)

let SSV_DIV_SUBFIELD = prove
 (`!(k:A ring) e a b.
        field(subfield_generated k e) /\
        b IN ring_carrier(subfield_generated k e) /\ ~(b = ring_0 k)
        ==> ring_div (subfield_generated k e) a b = ring_div k a b`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_div; CONJUNCT2 SUBFIELD_GENERATED] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[]);;

let SSV_UNIT_FROM_VAL = prove
 (`!(k:A ring) v e P z.
        valuation_subring k v /\
        e subfield_of k /\ ring_carrier(subfield_generated k e) = e /\
        number_field(subfield_generated k e) /\
        prime_ideal (ring_of_integers(subfield_generated k e)) P /\
        ~(P = {ring_0 k}) /\
        (!x. x IN e ==> (x IN v <=> nf_pint (subfield_generated k e) P x)) /\
        z IN e /\ ~(z = ring_0 k) /\
        dedekind_valuation (ring_of_integers(subfield_generated k e),
                            subfield_generated k e) I P z = &0
        ==> ring_unit (subring_generated k v) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[ring_unit; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN `field(subfield_generated k (e:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`; `z:A`]
    NUMBER_FIELD_VALUATION_INV) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; INT_NEG_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `z:A`]
    RING_INV_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k (z:A) IN e` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[nf_pint; CONJUNCT2 SUBFIELD_GENERATED; INT_LE_REFL];
    EXISTS_TAC `ring_inv k (z:A)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[nf_pint; CONJUNCT2 SUBFIELD_GENERATED; INT_LE_REFL];
      MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]]]);;

let EC_SUPERSINGULAR_TORSION_VALUATION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        valuation_lies_over k (v,m) p /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p
        ==> ring_unit (subring_generated k v)
             (ring_mul k (ring_pow k x ((p EXP 2 - 1) DIV 2))
                         (ring_of_num k p)) /\
            ring_unit (subring_generated k v)
             (ring_div k (ring_pow k y 2) (ring_pow k x 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` ASSUME_TAC
  THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &0)` THEN REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A)) /\
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)) (SOME(x,y)) p =
    NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `{x:A,y:A}`] ZCA_SETUP) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET;
                  EMPTY_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:(A->bool)->(A->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `e:A->bool`] GXA_SUBFIELD_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e:A->bool)))`;
                 `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `x:A`; `y:A`] SSV_NF_LEAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED;
                    RING_OF_INT_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
              RING_OF_NUM_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(subfield_generated k (e:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[subfield_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k x 3 IN (e:A->bool) /\ ~(ring_pow k x 3 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `ring_pow k y 2:A`;
                 `ring_pow k x 3:A`] SSV_DIV_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k x ((p EXP 2 - 1) DIV 2)) (ring_of_num k p) IN
    (e:A->bool) /\
    ring_div k (ring_pow k y 2) (ring_pow k x 3) IN e`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_POW; IN_SUBFIELD_INV;
                 IN_SUBRING_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  CONJ_TAC THEN MATCH_MP_TAC SSV_UNIT_FROM_VAL THEN
  MAP_EVERY EXISTS_TAC
   [`e:A->bool`;
    `m INTER ring_carrier(ring_of_integers
                           (subfield_generated k (e:A->bool)))`] THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_echeighttwo_iface;;
type_invention_error := ellport_echeighttwo_tie;;
