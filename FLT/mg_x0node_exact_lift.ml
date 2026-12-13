(* ========================================================================= *)
(* The exact lift at a node of the model of X_0(N q), q a prime not dividing *)
(* N: a function over the rationals in the second valuation ring whose       *)
(* second residue is regular at the Frobenius image of a supersingular place *)
(* w has the same second residue as a node integer at w over the rationals.  *)
(*                                                                           *)
(* Let (redbar,iota,(w1,r1),(w2,r2)) be a prolongation tuple of the field of *)
(* level N q over k0, v the valuation ring of k0 over q and red its          *)
(* reduction to the algebraically closed field k of characteristic q.        *)
(*                                                                           *)
(* X0NQ_NODE_EXACT_LIFT_SND. Let b be a function of level N q over the       *)
(* rationals that lies in w2, with h = iota(r2 b) regular at the Frobenius   *)
(* image Fr w of a place w of the set Ws of the regularity law. Then there   *)
(* is a node integer c at w over the rationals with iota(r2 c) = h. HOW:     *)
(* h has coefficients in the prime field (the Atkin-Lehner image of b is a   *)
(* quotient x / z of series over the integers localized at q, z with a       *)
(* coefficient 1: MODULAR_RED_LOC_HOM_OVER_RATIONALS_FROBENIUS_FIXED), so it *)
(* is the image of a function hz over the field with q elements. There the   *)
(* integral closure of the polynomials in j is a Dedekind domain with the    *)
(* function field as its fractions, and the functions whose image is regular *)
(* at Fr w are a valuation ring over it: hz = A0 / B0 with A0, B0 integral   *)
(* and B0 a unit at Fr w (X0_FUNCTION_FIELD_PRIME_FIELD_FRACTION). The       *)
(* images A, B are regular at every affine place, so they lift to functions  *)
(* fA, fB of level N over the rationals with coefficients in v, regular at   *)
(* every place with affine specialization. Their pullbacks under q -> q^q    *)
(* are node integers over the rationals with second residues A and B         *)
(* (X0NQ_BETA_LIFT_NODE_INTEGER), and the pullback of fB is a unit at every  *)
(* place over w: its values there reduce to the value of B at Fr w, which is *)
(* not 0 (X0NQ_NODE_INTEGER_UNIT_OF_SND_UNIT). c is the quotient.            *)
(*                                                                           *)
(* General lemmas: RATIONAL_IMAGE_REDUCTION_FROBENIUS_FIXED                  *)
(* (the reduction of a rational element of a subring to a field of           *)
(* characteristic q is fixed by c -> c^q),                                   *)
(* LAURENT_FROBENIUS_FIXED_QUOTIENT (a quotient of two Laurent series with   *)
(* coefficients in the prime field has its coefficients there),              *)
(* MODULAR_RED_LOC_HOM_OVER_RATIONALS_FROBENIUS_FIXED,                       *)
(* X0_FUNCTION_FIELD_PRIME_FIELD_FRACTION.                                   *)
(*                                                                           *)
(* The main theorem uses the lift of integral functions to characteristic 0  *)
(* in the charts of the j-line, the existence of an Atkin-Lehner             *)
(* automorphism over the rationals, and that the square of Frobenius fixes   *)
(* the supersingular places.                                                 *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0node_exact_lift_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_width_legs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_sepfn.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_noderesidues.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_heightone_gauss.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_chartbase.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_valuerange_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
type_invention_error := true;;

let mg_x0node_exact_lift_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas                                                            *)
(* ------------------------------------------------------------------------- *)

(* The integers of a field k of prime characteristic q are fixed by          *)
(* c -> c^q.                                                                 *)
let RING_OF_INT_FROBENIUS_FIXED = prove
 (`!(k:A ring) q.
     field k /\ prime q /\ ring_char k = q
     ==> !n. ring_pow k (ring_of_int k n) q = ring_of_int k n`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `k:A ring` FROBENIUS_FIXED) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_of_int (k:A ring) n`) THEN MESON_TAC[]);;

(* The reduction of a rational element of a subring v of k0 to a field k of  *)
(* prime characteristic q is fixed by c -> c^q: for c = p / d in lowest      *)
(* terms the reduction of d is not 0 (else q would divide p and d), the      *)
(* reductions of p and d are integers of k, and these are fixed.             *)
let RATIONAL_IMAGE_REDUCTION_FROBENIUS_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) v (red:B->A) q c.
     ring_homomorphism(rational_field,k0) hq /\ v subring_of k0 /\
     field k /\ prime q /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     c IN v /\ c IN IMAGE hq (ring_carrier rational_field)
     ==> ring_pow k (red c) q = red c`,
  REPEAT GEN_TAC THEN INTRO_TAC "hq vs fk pq ch hr cv cq" THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rc")
    (LABEL_TAC "rm" o last o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `!n. ring_of_int k0 n IN (v:B->bool) /\
        (red:B->A)(ring_of_int k0 n) = ring_of_int k n`
  (LABEL_TAC "ri") THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_INT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated (k0:B ring) v`; `k:A ring`;
                   `red:B->A`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow k (ring_of_int (k:A ring) n) q = ring_of_int k n`
  (LABEL_TAC "fi") THENL
   [MATCH_MP_TAC RING_OF_INT_FROBENIUS_FIXED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cq" MP_TAC THEN
  REWRITE_TAC[IN_IMAGE; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "rx"))) THEN
  USE_THEN "rx" (MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `d:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "cop")
     (CONJUNCTS_THEN2 (LABEL_TAC "dz") MP_TAC)))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_mul rational_field x (ring_of_int rational_field d) =
      ring_of_int rational_field p`
    (LABEL_TAC "eq") THENL
     [REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
      USE_THEN "dz" MP_TAC THEN MP_TAC th THEN
      REWRITE_TAC[int_eq; int_of_num_th] THEN CONV_TAC REAL_FIELD;
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `ring_mul k0 ((hq:real->B) x) (ring_of_int k0 d) = ring_of_int k0 p`
  (LABEL_TAC "e0") THENL
   [USE_THEN "hq" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
    USE_THEN "eq" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "hq" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[RING_OF_INT; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(red:B->A)(hq(x:real)) IN ring_carrier k` (LABEL_TAC "ac")
  THENL [USE_THEN "rc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "e0" (MP_TAC o AP_TERM `red:B->A`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "e1") THEN
  ASM_CASES_TAC `ring_of_int (k:A ring) d = ring_0 k` THENL
   [REMOVE_THEN "e1" MP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    UNDISCH_TAC `ring_of_int (k:A ring) d = ring_0 k` THEN
    ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(&q:int) divides &1` MP_TAC THENL
     [USE_THEN "cop" MP_TAC THEN
      UNDISCH_TAC `(&q:int) divides p` THEN
      UNDISCH_TAC `(&q:int) divides d` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_int (k:A ring) d`] THEN
  REMOVE_THEN "e1" (fun e1 ->
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT; RING_POW] THEN
    SUBGOAL_THEN
     `ring_pow k (ring_mul k ((red:B->A)(hq(x:real))) (ring_of_int k d)) q =
      ring_mul k (red(hq x)) (ring_of_int k d)`
    MP_TAC THENL
     [REWRITE_TAC[e1] THEN USE_THEN "fi" MATCH_ACCEPT_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_OF_INT]);;

(* A Laurent series y over a field of prime characteristic q with y b = a,   *)
(* b not 0, where the coefficients of a and of b are fixed by c -> c^q, has  *)
(* coefficients fixed by c -> c^q: the coefficient map of c -> c^q is a ring *)
(* endomorphism t of the Laurent field with t a = a and t b = b, so          *)
(* (t y) b = y b and t y = y.                                                *)
let LAURENT_FROBENIUS_FIXED_QUOTIENT = prove
 (`!(k:A ring) q y a b.
     field k /\ prime q /\ ring_char k = q /\
     y IN ring_carrier(laurent_field k) /\
     a IN ring_carrier(laurent_field k) /\
     b IN ring_carrier(laurent_field k) /\
     ~(b = ring_0(laurent_field k)) /\
     ring_mul (laurent_field k) y b = a /\
     (!i. ring_pow k (laurent_coeff k i a) q = laurent_coeff k i a) /\
     (!i. ring_pow k (laurent_coeff k i b) q = laurent_coeff k i b)
     ==> !i. ring_pow k (laurent_coeff k i y) q = laurent_coeff k i y`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk pq ch yc ac bc bz ya af bf" THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (\c:A. ring_pow k c q)`
  (LABEL_TAC "hf") THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k) (\c:A. ring_pow k c q) z IN
            ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i
                  (laurent_coeffmap (k,k) (\c:A. ring_pow k c q) z) =
                ring_pow k (laurent_coeff k i z) q`
  (LABEL_TAC "tc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`;
                   `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,k) (\c:A. ring_pow k c q) a = a /\
    laurent_coeffmap (k,k) (\c:A. ring_pow k c q) b = b`
  (CONJUNCTS_THEN2 (LABEL_TAC "ta") (LABEL_TAC "tb")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,k) (\c:A. ring_pow k c q) y = y`
  (LABEL_TAC "ty") THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field (k:A ring)`;
      `b:((1->num)->A)#((1->num)->A)->bool`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_coeffmap (k,k) (\c:A. ring_pow k c q)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`y:((1->num)->A)#((1->num)->A)->bool`;
      `b:((1->num)->A)#((1->num)->A)->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  GEN_TAC THEN
  REMOVE_THEN "tc" (MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o SYM o SPEC `i:int`));;

(* Two identities of a commutative ring and of a field: for f s = t and      *)
(* f z = x also t z = x s; and from y s = t, t z = x s with s not 0 follows  *)
(* y z = x.                                                                  *)
let mg_x0nel_cross_identity = RING_RULE
 `!r (f:A) s z t x.
     f IN ring_carrier r /\ s IN ring_carrier r /\ z IN ring_carrier r /\
     t IN ring_carrier r /\ x IN ring_carrier r /\
     ring_mul r f s = t /\ ring_mul r f z = x
     ==> ring_mul r t z = ring_mul r x s`;;

let mg_x0nel_cancel_identity = prove
 (`!f (y:A) z x s t.
     field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
     x IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f /\
     ~(s = ring_0 f) /\ ring_mul f y s = t /\
     ring_mul f t z = ring_mul f x s
     ==> ring_mul f y z = x`,
  FIELD_TAC);;

(* The reduction of a function over the rationals that lies in the localized *)
(* modular ring of v has coefficients fixed by c -> c^q: f z = x with series *)
(* x, z over the rationals of v, z with a coefficient 1; for f s = r with r, *)
(* s in the modular ring also r z = x s, so the reduction of f times the     *)
(* reduction of z is the reduction of x, and the reductions of x and z have  *)
(* fixed coefficients.                                                       *)
let MODULAR_RED_LOC_HOM_OVER_RATIONALS_FROBENIUS_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) n v (red:B->A) q f.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(n = 0) /\
     valuation_subring k0 v /\ field k /\ prime q /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     (!c. c IN v ==> (red c = ring_0 k <=>
                      ~ring_unit (subring_generated k0 v) c)) /\
     (!t. t IN v /\ ~(ring_inv k0 t IN v) ==> red t = ring_0 k) /\
     f IN node_field_over k0 n (IMAGE hq (ring_carrier rational_field)) /\
     f IN modular_localized (k0,k) v red n
     ==> !i. ring_pow k (laurent_coeff k i
                 (modular_red_loc_hom (k0,k) v red n f)) q =
             laurent_coeff k i (modular_red_loc_hom (k0,k) v red n f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 hq nz vs fk pq ch hr ku ki fo fm" THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vsub") THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC `Kf = IMAGE (hq:real->B) (ring_carrier rational_field)` THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
    RATIONAL_FIELD_IMAGE_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ksf") (LABEL_TAC "knf")) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `Kf:B->bool`;
                 `red:B->A`; `q:num`] DVR_COEFF_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dvr") THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `n:num`;
                 `v:B->bool`; `red:B->A`; `Kf:B->bool`;
                 `f:((1->num)->B)#((1->num)->B)->bool`]
    MODULAR_LOCALIZED_OVER_PRIMITIVE_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `z:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "xk") (CONJUNCTS_THEN2 (LABEL_TAC "zk")
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i0:int` (LABEL_TAC "z1"))
          (LABEL_TAC "fz")))))) THEN
  SUBGOAL_THEN
   `x IN laurent_integral_coeffs (k0:B ring) v /\
    z IN laurent_integral_coeffs k0 v`
  (CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "zv")) THENL
   [USE_THEN "xk" MP_TAC THEN USE_THEN "zk" MP_TAC THEN
    REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; coeff_subring; IN_ELIM_THM;
                IN_INTER] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN laurent_integral_coeffs k0 (coeff_subring v Kf)
        ==> !i. ring_pow k (laurent_coeff k i
                    (laurent_coeffmap (k0,k) (red:B->A) y)) q =
                laurent_coeff k i (laurent_coeffmap (k0,k) red y)`
  (LABEL_TAC "fix") THENL
   [GEN_TAC THEN
    REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; coeff_subring; IN_ELIM_THM;
                IN_INTER] THEN
    STRIP_TAC THEN GEN_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                   `y:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MATCH_MP_TAC RATIONAL_IMAGE_REDUCTION_FROBENIUS_FIXED THEN
    MAP_EVERY EXISTS_TAC [`k0:B ring`; `hq:real->B`; `v:B->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "fm" MP_TAC THEN
  REWRITE_TAC[MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fl")
   (X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "rr") (CONJUNCTS_THEN2 (LABEL_TAC "sr")
         (CONJUNCTS_THEN2 (LABEL_TAC "snz") (LABEL_TAC "fs"))))))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `n:num`]
    MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ri") THEN
  SUBGOAL_THEN `modular_ring (k0:B ring) v n subring_of laurent_field k0`
  (LABEL_TAC "rs") THENL
   [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s IN laurent_integral_coeffs (k0:B ring) v /\
    r IN laurent_integral_coeffs k0 v`
  (CONJUNCTS_THEN2 (LABEL_TAC "sv") (LABEL_TAC "rv")) THENL
   [USE_THEN "ri" MP_TAC THEN USE_THEN "sr" MP_TAC THEN
    USE_THEN "rr" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `modular_ring (k0:B ring) v n`;
                 `f:((1->num)->B)#((1->num)->B)->bool`;
                 `r:((1->num)->B)#((1->num)->B)->bool`;
                 `s:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_SPEC) THEN
  ASM_REWRITE_TAC[GSYM MODULAR_LOCALIZED; GSYM MODULAR_RED_LOC_HOM] THEN
  DISCH_THEN(LABEL_TAC "spec") THEN
  SUBGOAL_THEN
   `modular_red_loc_hom (k0,k) v (red:B->A) n f IN
    ring_carrier(laurent_field k)`
  (LABEL_TAC "rhoc") THENL
   [REWRITE_TAC[MODULAR_RED_LOC_HOM] THEN
    MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                   `modular_ring (k0:B ring) v n`;
                   `f:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_RED_LOC_UNIQUE) THEN
    ASM_REWRITE_TAC[GSYM MODULAR_LOCALIZED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k0) r z =
    ring_mul (laurent_field (k0:B ring)) x s`
  (LABEL_TAC "cross") THENL
   [MATCH_MP_TAC mg_x0nel_cross_identity THEN
    EXISTS_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["sv"; "zv"; "rv"; "xv"] THEN
    REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k0:B ring)`;
                 `laurent_integral_coeffs (k0:B ring) v`;
                 `laurent_field (k:A ring)`;
                 `laurent_coeffmap (k0,k) (red:B->A)`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING;
               LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cc")
    (LABEL_TAC "cm" o last o CONJUNCTS)) THEN
  REMOVE_THEN "cross"
   (MP_TAC o AP_TERM `laurent_coeffmap (k0,k) (red:B->A)`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "rcross") THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (k0,k) (red:B->A) z = ring_0(laurent_field k))`
  (LABEL_TAC "znz") THENL
   [MATCH_MP_TAC LAURENT_COEFFMAP_PRIMITIVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `i0:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (modular_red_loc_hom (k0,k) v red n f)
             (laurent_coeffmap (k0,k) (red:B->A) z) =
    laurent_coeffmap (k0,k) red x`
  (LABEL_TAC "rz") THENL
   [MATCH_MP_TAC mg_x0nel_cancel_identity THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_coeffmap (k0,k) (red:B->A) s`;
      `laurent_coeffmap (k0,k) (red:B->A) r`] THEN
    ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_FROBENIUS_FIXED_QUOTIENT THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_coeffmap (k0,k) (red:B->A) x`;
    `laurent_coeffmap (k0,k) (red:B->A) z`] THEN
  ASM_SIMP_TAC[]);;

(* The coefficient map from the function field of X_0(N) over the field with *)
(* q elements to that over a field k of characteristic q is a field          *)
(* extension; its values have coefficients fixed by c -> c^q; and it maps a  *)
(* function integral over the polynomials in j into every place that holds   *)
(* j (the image is integral over the polynomials in j over k).               *)
let X0_FUNCTION_FIELD_PRIME_FIELD_COEFFMAP = prove
 (`!(k:A ring) q N.
     field k /\ prime q /\ ring_char k = q /\ ~(N = 0)
     ==> field(integer_mod_ring q) /\
         field_extension
          (x0_function_field (integer_mod_ring q) N,x0_function_field k N)
          (laurent_coeffmap (integer_mod_ring q,k) (ring_of_int k)) /\
         (!y n. y IN ring_carrier(x0_function_field (integer_mod_ring q) N)
                ==> ring_pow k (laurent_coeff k n
                       (laurent_coeffmap (integer_mod_ring q,k)
                          (ring_of_int k) y)) q =
                    laurent_coeff k n
                       (laurent_coeffmap (integer_mod_ring q,k)
                          (ring_of_int k) y)) /\
         (!y u. integral_element
                 (subring_generated (x0_function_field (integer_mod_ring q) N)
                   (modular_jq (integer_mod_ring q) INSERT
                    IMAGE (laurent_const (integer_mod_ring q))
                          (ring_carrier (integer_mod_ring q))),
                  x0_function_field (integer_mod_ring q) N) I y /\
                curve_place (k,x0_function_field k N) (laurent_const k) u /\
                modular_jq k IN u
                ==> laurent_coeffmap (integer_mod_ring q,k) (ring_of_int k) y
                    IN u)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk pq ch nz" THEN
  SUBGOAL_THEN
   `field(integer_mod_ring q) /\
    ring_homomorphism (integer_mod_ring q,k) (ring_of_int (k:A ring)) /\
    field_extension (integer_mod_ring q,k) (ring_of_int (k:A ring))`
  (CONJUNCTS_THEN2 (LABEL_TAC "f0")
    (CONJUNCTS_THEN2 (LABEL_TAC "hz") (LABEL_TAC "e0"))) THENL
   [ASM_REWRITE_TAC[field_extension; FIELD_INTEGER_MOD_RING;
                    RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `k:A ring`; `ring_of_int (k:A ring)`;
                 `N:num`] X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cj") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "fe" o CONJUNCT1)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`y:((1->num)->int)#((1->num)->int)->bool`; `n:int`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `k:A ring`; `ring_of_int (k:A ring)`;
                   `y:((1->num)->int)#((1->num)->int)->bool`]
      LAURENT_COEFFMAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`integer_mod_ring q`; `N:num`]
        X0_FUNCTION_FIELD_SUBSET_LAURENT_FIELD) THEN
      ASM SET_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_OF_INT_FROBENIUS_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`y:((1->num)->int)#((1->num)->int)->bool`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_INTEGRAL_ADJOIN THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `modular_jq (k:A ring)`] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SUBRING_HOMOMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`x0_function_field (integer_mod_ring q) N`;
    `ring_carrier(x0_function_field (integer_mod_ring q) N)`;
    `modular_jq (integer_mod_ring q) INSERT
     IMAGE (laurent_const (integer_mod_ring q))
           (ring_carrier (integer_mod_ring q))`] THEN
  ASM_REWRITE_TAC[CARRIER_SUBRING_OF; SUBRING_GENERATED_RING_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "fe" (ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM);
    ASM_SIMP_TAC[INSERT_SUBSET; MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `N:num`]
      X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[ring_homomorphism];
    ASM_REWRITE_TAC[IMAGE_CLAUSES; INSERT_SUBSET; IN_INSERT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INSERT] THEN
    X_GEN_TAC `c:int` THEN DISCH_TAC THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[RING_OF_INT];
    ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]]);;

(* A function h of X_0(N) over k with coefficients fixed by c -> c^q that is *)
(* regular at a place u holding j is a quotient a / b of two functions with  *)
(* fixed coefficients that are regular at every place holding j, b a unit at *)
(* u: h is the image of a function hz over the field with q elements; there  *)
(* the integral closure of the polynomials in j is a Dedekind domain with    *)
(* the function field as its fractions, and the functions with image in u    *)
(* are a valuation ring over it, so hz = a0 / b0 with b0 a unit of that ring *)
(* (when it is the whole field every fraction will do).                      *)
let X0_FUNCTION_FIELD_PRIME_FIELD_FRACTION = prove
 (`!(k:A ring) q N u h.
     field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\
     curve_place (k,x0_function_field k N) (laurent_const k) u /\
     modular_jq k IN u /\
     h IN ring_carrier(x0_function_field k N) /\ h IN u /\
     (!n. ring_pow k (laurent_coeff k n h) q = laurent_coeff k n h)
     ==> ?a b. a IN ring_carrier(x0_function_field k N) /\
               b IN ring_carrier(x0_function_field k N) /\
               (!n. ring_pow k (laurent_coeff k n a) q =
                    laurent_coeff k n a) /\
               (!n. ring_pow k (laurent_coeff k n b) q =
                    laurent_coeff k n b) /\
               (!u'. curve_place (k,x0_function_field k N)
                       (laurent_const k) u' /\
                     modular_jq k IN u'
                     ==> a IN u' /\ b IN u') /\
               ~(b = ring_0(x0_function_field k N)) /\
               ring_inv (x0_function_field k N) b IN u /\
               ring_mul (x0_function_field k N) b h = a`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk pq ch nz qn up ju gc gu gf" THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_PRIME_FIELD_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (CONJUNCTS_THEN2
   (LABEL_TAC "fe") (CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "ci")))) THEN
  MP_TAC(ISPECL [`q:num`; `N:num`; `k:A ring`;
                 `h:((1->num)->A)#((1->num)->A)->bool`]
    EXISTS_MEM_ZMOD_COEFFMAP_EQ_OF_COEFF_POW_CHAR_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hz:((1->num)->int)#((1->num)->int)->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "h0c") (LABEL_TAC "h0g"))) THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `N:num`]
    X0NQ_JQ_INTEGRAL_CLOSURE_DEDEKIND) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; INTEGER_MOD_RING_CHAR] THEN
  ABBREV_TAC
   `s0 = {y | integral_element
              (subring_generated (x0_function_field (integer_mod_ring q) N)
                (modular_jq (integer_mod_ring q) INSERT
                 IMAGE (laurent_const (integer_mod_ring q))
                       (ring_carrier (integer_mod_ring q))),
               x0_function_field (integer_mod_ring q) N) I y}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ded") (LABEL_TAC "fof")) THEN
  SUBGOAL_THEN
   `!y. y IN s0 <=>
        integral_element
         (subring_generated (x0_function_field (integer_mod_ring q) N)
           (modular_jq (integer_mod_ring q) INSERT
            IMAGE (laurent_const (integer_mod_ring q))
                  (ring_carrier (integer_mod_ring q))),
          x0_function_field (integer_mod_ring q) N) I y`
  (LABEL_TAC "sdef") THENL
   [EXPAND_TAC "s0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `s0 subring_of x0_function_field (integer_mod_ring q) N`
  (LABEL_TAC "ssub") THENL
   [EXPAND_TAC "s0" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION_I];
    ALL_TAC] THEN
  ABBREV_TAC
   `w0 = {x | x IN ring_carrier(x0_function_field (integer_mod_ring q) N) /\
              laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))
                x IN u}` THEN
  SUBGOAL_THEN
   `valuation_subring (x0_function_field (integer_mod_ring q) N) w0`
  (LABEL_TAC "w0v") THENL
   [EXPAND_TAC "w0" THEN
    MP_TAC(ISPECL
     [`laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))`;
      `x0_function_field (integer_mod_ring q) N`;
      `x0_function_field (k:A ring) N`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `{x | x IN u /\
            (x = ring_0 (x0_function_field (k:A ring) N) \/
             ~(ring_inv (x0_function_field k N) x IN u))}`]
     VALUATION_SUBRING_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "up"
       (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place]) THEN
      SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:(((1->num)->int)#((1->num)->int)->bool)->bool) SUBSET w0`
  (LABEL_TAC "sw") THENL
   [REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:((1->num)->int)#((1->num)->int)->bool` THEN
    USE_THEN "sdef" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    EXPAND_TAC "w0" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
      USE_THEN "ci" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hz:((1->num)->int)#((1->num)->int)->bool) IN w0`
  (LABEL_TAC "h0w") THENL
   [EXPAND_TAC "w0" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a0 b0. a0 IN s0 /\ b0 IN s0 /\
            ~(b0 = ring_0(x0_function_field (integer_mod_ring q) N)) /\
            ring_inv (x0_function_field (integer_mod_ring q) N) b0 IN w0 /\
            ring_mul (x0_function_field (integer_mod_ring q) N) b0 hz = a0`
  MP_TAC THENL
   [ASM_CASES_TAC
     `(w0:(((1->num)->int)#((1->num)->int)->bool)->bool) =
      ring_carrier(x0_function_field (integer_mod_ring q) N)`
    THENL
     [USE_THEN "fof"
       (MP_TAC o SPEC `hz:((1->num)->int)#((1->num)->int)->bool` o
        last o CONJUNCTS o GEN_REWRITE_RULE I [field_of_fractions]) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `a0:((1->num)->int)#((1->num)->int)->bool` THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `b0:((1->num)->int)#((1->num)->int)->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_INV THEN
      USE_THEN "ssub" MP_TAC THEN REWRITE_TAC[subring_of; SUBSET] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC DEDEKIND_VALUATION_SUBRING_FRACTION THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:((1->num)->int)#((1->num)->int)->bool`
   (X_CHOOSE_THEN `b0:((1->num)->int)#((1->num)->int)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "a0s") (CONJUNCTS_THEN2 (LABEL_TAC "b0s")
       (CONJUNCTS_THEN2 (LABEL_TAC "b0z")
         (CONJUNCTS_THEN2 (LABEL_TAC "b0i") (LABEL_TAC "bh"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))
       (a0:((1->num)->int)#((1->num)->int)->bool)`;
    `laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))
       (b0:((1->num)->int)#((1->num)->int)->bool)`] THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (x0_function_field (integer_mod_ring q) N,x0_function_field k N)
     (laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))) /\
    field(x0_function_field (integer_mod_ring q) N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "fl0")) THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  USE_THEN "mono"
   (LABEL_TAC "hom" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field (integer_mod_ring q) N)
        ==> laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring)) x
            IN ring_carrier(x0_function_field k N)`
  (LABEL_TAC "cmc") THENL
   [USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a0 IN ring_carrier(x0_function_field (integer_mod_ring q) N) /\
    b0 IN ring_carrier(x0_function_field (integer_mod_ring q) N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "a0c") (LABEL_TAC "b0c")) THENL
   [USE_THEN "a0s" MP_TAC THEN USE_THEN "b0s" MP_TAC THEN
    USE_THEN "ssub" MP_TAC THEN REWRITE_TAC[subring_of; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "sdef" (fun sd ->
    USE_THEN "a0s" (ASSUME_TAC o REWRITE_RULE[sd]) THEN
    USE_THEN "b0s" (ASSUME_TAC o REWRITE_RULE[sd])) THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`x0_function_field (integer_mod_ring q) N`;
      `x0_function_field (k:A ring) N`;
      `laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))`;
      `b0:((1->num)->int)#((1->num)->int)->bool`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    USE_THEN "b0i" MP_TAC THEN EXPAND_TAC "w0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "hom" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    USE_THEN "h0g" (SUBST1_TAC o SYM) THEN
    USE_THEN "bh" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "hom" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pullback under q -> q^q of a function of level N that is regular at   *)
(* the places with affine specialization                                     *)
(* ------------------------------------------------------------------------- *)

(* Such a pullback is regular at every place U of level N q whose first      *)
(* reduction is an affine place: the restriction of U along the second map   *)
(* of the level N is a place whose specialization is the second reduction of *)
(* U; it is the Frobenius image of the first reduction or has it as its      *)
(* Frobenius image, and the Frobenius map on places keeps the affine places. *)
let X0NQ_BETA_PULLBACK_REGULAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) f U.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ field k /\ ring_char k = q /\
     place_specialization k k0 hq N q v m red sp sppic /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) U /\
     curve_place (k,x0_function_field k N) (laurent_const k)
       (place_spec_reduce_fst k0 hq N q sp U) /\
     is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp U) /\
     (!P. curve_place (k0,modular_function_field_bar k0 hq N)
            (laurent_const k0) P /\
          is_affine_geom_place k N (sp P)
          ==> f IN P)
     ==> hecke_beta_bar k0 N q f IN U`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 hq pq nz fk ch ps up wap aff hf" THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
    `U:(((1->num)->B)#((1->num)->B)->bool)->bool`] CURVE_PLACE_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
      USE_THEN "up" MP_TAC THEN
      REWRITE_TAC[curve_place; o_THM; hecke_beta_bar] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; PRIME_IMP_NZ]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Ub = {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
              hecke_beta_bar k0 N q x IN
              (U:(((1->num)->B)#((1->num)->B)->bool)->bool)}` THEN
  DISCH_THEN(LABEL_TAC "ub") THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN Ub`
  MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "Ub" THEN SIMP_TAC[IN_ELIM_THM]] THEN
  USE_THEN "hf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ps" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [place_specialization]) THEN
  USE_THEN "wap" MP_TAC THEN
  USE_THEN "aff" MP_TAC THEN REWRITE_TAC[place_spec_reduce_fst] THEN
  UNDISCH_TAC
   `place_spec_d1 (k:A ring) (k0:B ring) hq N q
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))` THEN
  REWRITE_TAC[place_spec_d1] THEN
  DISCH_THEN(MP_TAC o SPEC
   `U:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `wa = (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool))
         {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
              hecke_alpha_bar k0 N q x IN
              (U:(((1->num)->B)#((1->num)->B)->bool)->bool)}` THEN
  SUBGOAL_THEN
   `curve_place (k:A ring,x0_function_field k N) (laurent_const k)
     ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)) Ub)`
  (LABEL_TAC "wbp") THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
    `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)) Ub`]
    FROB_ON_PLACES_GEOM_LEVEL_AFFINE) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
    `wa:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    FROB_ON_PLACES_GEOM_LEVEL_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* A theorem of the tuple at the variables of its own statement (the goals   *)
(* below use the same names), its last variables specialized.                *)
let mg_x0nel_ats th tms =
  let vs,_ = strip_forall(concl th) in
  let lvs = snd(chop_list (length vs - length tms) vs) in
  SPECL tms (GENL lvs (SPEC_ALL th));;

let mg_x0nel_at th tm = mg_x0nel_ats th [tm];;

(* Let f be a function of level N over the rationals with coefficients in v  *)
(* that is regular at the places with affine specialization. Its pullback c  *)
(* under q -> q^q is a node integer over the rationals at every affine place *)
(* w; the first residue of c is the pullback of the reduction of f and the   *)
(* second residue is the reduction of f (the Atkin-Lehner involution maps c  *)
(* to f).                                                                    *)
let X0NQ_BETA_LIFT_NODE_INTEGER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 w g0 f.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ valuation_subring k0 v /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     ~(q divides N) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
     is_affine_geom_place k N w /\
     g0 IN ring_carrier(x0_function_field_full rational_field N) /\
     laurent_coeffmap (rational_field,k0) hq g0 = f /\
     f IN ring_carrier(modular_function_field_bar k0 hq N) /\
     f IN laurent_integral_coeffs k0 v /\
     (!P. curve_place (k0,modular_function_field_bar k0 hq N)
            (laurent_const k0) P /\
          is_affine_geom_place k N (sp P)
          ==> f IN P)
     ==> hecke_beta_bar k0 N q f IN
         prolong_tuple_node_integers_over k0 hq q N sp w1 w2
           (IMAGE hq (ring_carrier rational_field)) w /\
         iota(r1(hecke_beta_bar k0 N q f)) =
         laurent_qexpand k q (laurent_coeffmap (k0,k) red f) /\
         iota(r2(hecke_beta_bar k0 N q f)) = laurent_coeffmap (k0,k) red f`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 hq pq nz vs fk ch hr ps fkr hres pt qn wpl aff g0c fg fc \
             fi hf" THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0 /\ ~(q = 0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "vsub") (LABEL_TAC "q0")) THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN USE_THEN "vs" MP_TAC THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  ABBREV_TAC `c = hecke_beta_bar (k0:B ring) N q f` THEN
  SUBGOAL_THEN
   `c IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "cF") THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC HECKE_BETA_BAR_IN THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN `c IN laurent_integral_coeffs (k0:B ring) v`
  (LABEL_TAC "cI") THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[hecke_beta_bar] THEN
    MATCH_MP_TAC LAURENT_QEXPAND_INTEGRAL_COEFFS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(mg_x0nel_at X0NQ_TUPLE_INTEGRAL_RESIDUE
    `c:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cw1") (LABEL_TAC "cr1")) THEN
  SUBGOAL_THEN
   `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "fF") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `f:((1->num)->B)#((1->num)->B)->bool`]
      HECKE_ALPHA_BAR_IN) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_alpha_bar];
    ALL_TAC] THEN
  MP_TAC(mg_x0nel_at X0NQ_TUPLE_INTEGRAL_RESIDUE
    `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fw1") (LABEL_TAC "fr1")) THEN
  MP_TAC(mg_x0nel_at X0NQ_ATKIN_LEHNER_LEGS
    `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[hecke_alpha_bar] THEN
  DISCH_THEN(LABEL_TAC "al2" o CONJUNCT2) THEN
  USE_THEN "pt" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    SUBGOAL_THEN `f IN modular_localized (k0,k) v (red:B->A) (N * q)`
    (LABEL_TAC "fml") THENL
     [MP_TAC(SPEC `f:((1->num)->B)#((1->num)->B)->bool` (el 7 cs)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:((1->num)->B)#((1->num)->B)->bool) IN w2`
    (LABEL_TAC "cw2") THENL
     [MP_TAC(SPEC `c:((1->num)->B)#((1->num)->B)->bool` (el 8 cs)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `c:((1->num)->B)#((1->num)->B)->bool` (el 9 cs)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cr2")) THEN
  SUBGOAL_THEN
   `c IN node_field_over (k0:B ring) (N * q)
           (IMAGE (hq:real->B) (ring_carrier rational_field))`
  (LABEL_TAC "cQ") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      NODE_FIELD_OVER_RATIONALS_EQ_COEFFMAP_IMAGE) THEN
    ASM_SIMP_TAC[MULT_EQ_0; X0_FUNCTION_FIELD_EQ_FULL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `laurent_qexpand rational_field q
        (g0:((1->num)->real)#((1->num)->real)->bool)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[hecke_beta_bar] THEN
      USE_THEN "fg" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
      USE_THEN "g0c" MP_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      MP_TAC(ISPECL [`rational_field`; `\x:real. x`; `N:num`; `q:num`;
                     `g0:((1->num)->real)#((1->num)->real)->bool`]
        HECKE_BETA_BAR_IN) THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                   RING_HOMOMORPHISM_ID; hecke_beta_bar]];
    ALL_TAC] THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS_OVER; PROLONG_TUPLE_NODE_INTEGERS;
              IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN EXPAND_TAC "c" THEN
    MATCH_MP_TAC X0NQ_BETA_PULLBACK_REGULAR THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`] THEN
    ASM_REWRITE_TAC[];
    EXPAND_TAC "c" THEN REWRITE_TAC[hecke_beta_bar] THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_QEXPAND THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Units among the node integers                                             *)
(* ------------------------------------------------------------------------- *)

(* Let w be an affine place of the set Ws of the regularity law with         *)
(* Frobenius(Frobenius w) = w, and f a node integer at w over Kf whose first *)
(* residue is not 0 and whose second residue is a unit at Frobenius w. Then  *)
(* 1 / f is a node integer at w: f is a unit of both valuation rings; the    *)
(* two residues of f have a common value a' at w and at Frobenius w (the     *)
(* regularity law), a' is not 0, and every value of f at a place over w lies *)
(* in v and reduces to a', so it is not 0 and f is a unit of that place.     *)
let X0NQ_NODE_INTEGER_UNIT_OF_SND_UNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 Ws Kf w f.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k
         /\ prolong_tuple_order_law_fixed k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
         is_affine_geom_place k N w /\
     IMAGE (FST(arith_frob_c k q N)) (IMAGE (FST(arith_frob_c k q N)) w) = w /\
     prolong_tuple_regularity_law k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) Ws /\ w IN Ws /\
     f IN prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w /\
     ~(iota(r1 f) = ring_0(x0_function_field k N)) /\
     ~(iota(r2 f) = ring_0(x0_function_field k N)) /\
     ring_inv (x0_function_field k N) (iota(r2 f)) IN
     IMAGE (FST(arith_frob_c k q N)) w
     ==> ring_inv (modular_function_field_bar k0 hq (N * q)) f IN
         prolong_tuple_node_integers k0 hq q N sp w1 w2 w`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac ol wp aff fr2 rl wW fo n1 n2 iu" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` (LABEL_TAC "nq") THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  USE_THEN "fo" (fun th ->
    LABEL_TAC "fn" (CONJUNCT1(REWRITE_RULE
      [PROLONG_TUPLE_NODE_INTEGERS_OVER; IN_ELIM_THM] th))) THEN
  USE_THEN "fn" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE
      [PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] th) in
    LABEL_TAC "f1" (el 0 cs) THEN LABEL_TAC "f2" (el 1 cs) THEN
    LABEL_TAC "fU" (el 2 cs)) THEN
  USE_THEN "pt" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    let i0 = MATCH_MP RING_HOMOMORPHISM_0 (el 2 cs) in
    let k1 = el 4 (CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation]
                    (el 4 cs)))
    and k2 = el 4 (CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation]
                    (el 5 cs))) in
    MP_TAC(SPEC `f:((1->num)->B)#((1->num)->B)->bool` k2) THEN
    MP_TAC(SPEC `f:((1->num)->B)#((1->num)->B)->bool` k1) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `r1 (f:((1->num)->B)#((1->num)->B)->bool) =
      ring_0 (x0_function_field_full (kr:C ring) N)`
    THENL [ASM_SMT_TAC[i0]; ALL_TAC] THEN
    ASM_CASES_TAC
     `r2 (f:((1->num)->B)#((1->num)->B)->bool) =
      ring_0 (x0_function_field_full (kr:C ring) N)`
    THENL [ASM_SMT_TAC[i0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fz") (LABEL_TAC "i1")) THEN
    DISCH_THEN(LABEL_TAC "i2" o CONJUNCT2)) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_HOMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "s1" o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "fc") THENL
   [USE_THEN "s1" MP_TAC THEN USE_THEN "f1" MP_TAC THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hcL" o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "exF") THEN
  USE_THEN "exF"
   (LABEL_TAC "hcF" o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0NQ_ARITH_FROB_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fwp") THEN
  MP_TAC(SPEC_ALL X0NQ_NODE_RESIDUES_REGULAR_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `a':A`
   (CONJUNCTS_THEN2 (LABEL_TAC "ak") (CONJUNCTS_THEN2 (LABEL_TAC "a'k")
     (CONJUNCTS_THEN2 (LABEL_TAC "v1") (CONJUNCTS_THEN2 (LABEL_TAC "v2")
       (LABEL_TAC "vals"))))))) THEN
  MP_TAC(mg_x0nel_at X0NQ_NODE_RESIDUE_COMMON_VALUE
    `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 (LABEL_TAC "ck")
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool))
     (r1 (f:((1->num)->B)#((1->num)->B)->bool))`;
    `a:A`; `c:A`] CURVE_HAS_VALUE_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `IMAGE (FST(arith_frob_c (k:A ring) q N))
           (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool))
     (r2 (f:((1->num)->B)#((1->num)->B)->bool))`;
    `a':A`; `c:A`] CURVE_HAS_VALUE_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~((c:A) = ring_0 k)` (LABEL_TAC "cnz") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))
      (r2 (f:((1->num)->B)#((1->num)->B)->bool)) IN
      ring_carrier(x0_function_field k N)`
    ASSUME_TAC THENL
     [USE_THEN "fwp" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_place]) THEN
      USE_THEN "v2" MP_TAC THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "v2" MP_TAC THEN
    USE_THEN "hcL" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `IMAGE (FST(arith_frob_c (k:A ring) q N))
             (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->A)#((1->num)->A)->bool))
       (r2 (f:((1->num)->B)#((1->num)->B)->bool))`]
     CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
  ABBREV_TAC
   `b = curve_eval (k0,modular_function_field_bar k0 hq (N * q))
          (laurent_const (k0:B ring))
          (U:(((1->num)->B)#((1->num)->B)->bool)->bool)
          (f:((1->num)->B)#((1->num)->B)->bool)` THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier k0` (LABEL_TAC "bk") THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `f:((1->num)->B)#((1->num)->B)->bool`] CURVE_HAS_VALUE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fv")] THEN
  REMOVE_THEN "vals" (MP_TAC o SPECL
   [`U:(((1->num)->B)#((1->num)->B)->bool)->bool`; `b:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bv") (LABEL_TAC "rb")) THEN
  SUBGOAL_THEN `~((b:B) = ring_0 k0)` (LABEL_TAC "bnz") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "rb" MP_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "vlo" MP_TAC THEN
      SIMP_TAC[valuation_lies_over; valuation_subring];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 2 (CONJUNCTS th)]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `f:((1->num)->B)#((1->num)->B)->bool`; `b:B`] CURVE_HAS_VALUE_INV) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exact lift                                                            *)
(* ------------------------------------------------------------------------- *)

(* An identity of a commutative ring: for b d = 1 and b h = a also a d = h.  *)
let mg_x0nel_quotient_identity = RING_RULE
 `!r (b:A) d h a.
     b IN ring_carrier r /\ d IN ring_carrier r /\ h IN ring_carrier r /\
     a IN ring_carrier r /\
     ring_mul r b d = ring_1 r /\ ring_mul r b h = a
     ==> ring_mul r a d = h`;;

(* A function b of level N q over the rationals that lies in the second      *)
(* valuation ring and whose second residue is regular at the Frobenius image *)
(* of the place w of Ws has the same second residue as a node integer at w   *)
(* over the rationals: the quotient of the pullbacks of the lifts of a       *)
(* numerator and of a denominator, the denominator a unit at the Frobenius   *)
(* image of w.                                                               *)
let X0NQ_NODE_EXACT_LIFT_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 Ws w b.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
       algebraically_closed_field k /\ ~(q divides N) /\
   (!c. c IN v ==> (red c = ring_0 k <=> ~ring_unit (subring_generated k0
       v) c)) /\ prolong_tuple_is_model k k0 hq q N v red sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\ prolong_tuple_order_law_fixed k k0
       hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) /\
   FINITE Ws /\ (!w. w IN Ws ==> w IN ss_places q N k) /\
       prolong_tuple_regularity_law k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) Ws /\ prolong_tuple_node_value_law k
       k0 hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) Ws /\ w IN Ws /\
   b IN node_field_over k0 (N * q) (IMAGE hq (ring_carrier rational_field)) /\
   b IN w2 /\
   iota(r2 b) IN IMAGE (FST(arith_frob_c k q N)) w
   ==> ?c. c IN prolong_tuple_node_integers_over k0 hq q N sp w1 w2
               (IMAGE hq (ring_carrier rational_field)) w /\
           iota(r2 c) = iota(r2 b)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac qn ku mdl ol fin wss rl nvl wW bQ bw2 breg" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0) /\ ~(q = 0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "nq") (LABEL_TAC "q0")) THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  USE_THEN "vlo" (fun th -> LABEL_TAC "vs"
    (CONJUNCT1(GEN_REWRITE_RULE I [valuation_lies_over] th))) THEN
  (* the place w and its Frobenius image *)
  SUBGOAL_THEN
   `(w:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q N (k:A ring)`
  (LABEL_TAC "wss1") THENL
   [USE_THEN "wss" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "wss1" (fun th ->
    let th1 = REWRITE_RULE
      [SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE] th in
    LABEL_TAC "wp" (CONJUNCT1 th1) THEN
    LABEL_TAC "aff" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th1)))) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`;
                `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_SS_PLACES_FROB_SQ_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fr2") THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0NQ_ARITH_FROB_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fwp") THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN
    IMAGE (FST(arith_frob_c k q N))
          (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`
  (LABEL_TAC "jfw") THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `modular_jq (k:A ring)` THEN
    ASM_SIMP_TAC[ARITH_FROB_C_JQ] THEN USE_THEN "aff" MP_TAC THEN
    SIMP_TAC[IS_AFFINE_GEOM_PLACE];
    ALL_TAC] THEN
  (* the function b and its Atkin-Lehner image *)
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_HOMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fF" (el 0 cs) THEN LABEL_TAC "s2" (el 3 cs) THEN
    LABEL_TAC "h2" (el 7 cs)) THEN
  SUBGOAL_THEN
   `b IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "bF") THENL
   [USE_THEN "s2" MP_TAC THEN USE_THEN "bw2" MP_TAC THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `atkin_lehner_bar k0 hq N q b IN
    node_field_over (k0:B ring) (N * q)
      (IMAGE (hq:real->B) (ring_carrier rational_field))`
  (LABEL_TAC "aQ") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      NODE_FIELD_OVER_RATIONALS_EQ_COEFFMAP_IMAGE) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_EQ_FULL] THEN
    DISCH_THEN(fun th ->
      USE_THEN "bQ" MP_TAC THEN REWRITE_TAC[th; IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->real)#((1->num)->real)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    EXISTS_TAC
     `atkin_lehner_involution_full N q
        (y:((1->num)->real)#((1->num)->real)->bool)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
        X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
      ASM_REWRITE_TAC[is_base_change_aut_of] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`N:num`; `q:num`]
        ATKIN_LEHNER_INVOLUTION_FULL_GALOIS) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])];
    ALL_TAC] THEN
  ABBREV_TAC `a = atkin_lehner_bar (k0:B ring) hq N q b` THEN
  SUBGOAL_THEN
   `a IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "aF") THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC ATKIN_LEHNER_BAR_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = (iota:(((1->num)->C)#((1->num)->C)->bool)->
              (((1->num)->A)#((1->num)->A)->bool))
        (r2 (b:((1->num)->B)#((1->num)->B)->bool))` THEN
  USE_THEN "pt" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    SUBGOAL_THEN `a IN modular_localized (k0,k) v (red:B->A) (N * q)`
    (LABEL_TAC "aml") THENL
     [MP_TAC(SPEC `b:((1->num)->B)#((1->num)->B)->bool` (el 8 cs)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_red_loc_hom (k0,k) v (red:B->A) (N * q) a =
      (h:((1->num)->A)#((1->num)->A)->bool)`
    (LABEL_TAC "gdef") THENL
     [MP_TAC(SPEC `a:((1->num)->B)#((1->num)->B)->bool` (el 10 cs)) THEN
      MP_TAC(SPEC `b:((1->num)->B)#((1->num)->B)->bool` (el 9 cs)) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "h" THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2);
      ALL_TAC] THEN
    LABEL_TAC "kb" (CONJ (el 0 cs) (el 1 cs))) THEN
  (* the second residue of b has coefficients in the prime field *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N * q`; `v:B->bool`;
    `red:B->A`; `q:num`; `a:((1->num)->B)#((1->num)->B)->bool`]
   MODULAR_RED_LOC_HOM_OVER_RATIONALS_FROBENIUS_FIXED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `red:B->A`;
                   `kr:C ring`; `res:B->C`; `redbar:C->A`]
      X0NQ_RED_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gfix")] THEN
  SUBGOAL_THEN
   `(h:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(x0_function_field k N)`
  (LABEL_TAC "gc") THENL
   [USE_THEN "fwp" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place]) THEN
    USE_THEN "breg" MP_TAC THEN
    REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* numerator and denominator over the prime field *)
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `IMAGE (FST(arith_frob_c (k:A ring) q N))
           (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `h:((1->num)->A)#((1->num)->A)->bool`]
   X0_FUNCTION_FIELD_PRIME_FIELD_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ga:((1->num)->A)#((1->num)->A)->bool`
   (X_CHOOSE_THEN `gb:((1->num)->A)#((1->num)->A)->bool`
     (fun th -> let cs = CONJUNCTS th in
        LABEL_TAC "gac" (el 0 cs) THEN LABEL_TAC "gbc" (el 1 cs) THEN
        LABEL_TAC "gaf" (el 2 cs) THEN LABEL_TAC "gbf" (el 3 cs) THEN
        LABEL_TAC "gab" (el 4 cs) THEN LABEL_TAC "gbz" (el 5 cs) THEN
        LABEL_TAC "gbi" (el 6 cs) THEN LABEL_TAC "gbg" (el 7 cs)))) THEN
  (* their lifts to characteristic 0 *)
  MP_TAC(mg_x0nel_at X0NQ_LIFT_OF_COEFF_POW_EQ_AFFINE
    `ga:((1->num)->A)#((1->num)->A)->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    REWRITE_TAC[IS_AFFINE_GEOM_PLACE] THEN STRIP_TAC THEN
    USE_THEN "gab" (MP_TAC o SPEC
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ha:((1->num)->real)#((1->num)->real)->bool`
   (X_CHOOSE_THEN `fa:((1->num)->B)#((1->num)->B)->bool`
     (fun th -> let cs = CONJUNCTS th in
        LABEL_TAC "hac" (el 0 cs) THEN LABEL_TAC "faF" (el 1 cs) THEN
        LABEL_TAC "fah" (SYM(el 2 cs)) THEN LABEL_TAC "fai" (el 3 cs) THEN
        LABEL_TAC "far" (SYM(el 4 cs)) THEN LABEL_TAC "faU" (el 5 cs)))) THEN
  MP_TAC(mg_x0nel_at X0NQ_LIFT_OF_COEFF_POW_EQ_AFFINE
    `gb:((1->num)->A)#((1->num)->A)->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    REWRITE_TAC[IS_AFFINE_GEOM_PLACE] THEN STRIP_TAC THEN
    USE_THEN "gab" (MP_TAC o SPEC
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hb:((1->num)->real)#((1->num)->real)->bool`
   (X_CHOOSE_THEN `fb:((1->num)->B)#((1->num)->B)->bool`
     (fun th -> let cs = CONJUNCTS th in
        LABEL_TAC "hbc" (el 0 cs) THEN LABEL_TAC "fbF" (el 1 cs) THEN
        LABEL_TAC "fbh" (SYM(el 2 cs)) THEN LABEL_TAC "fbi" (el 3 cs) THEN
        LABEL_TAC "fbr" (SYM(el 4 cs)) THEN LABEL_TAC "fbU" (el 5 cs)))) THEN
  (* the pullbacks of the two lifts are node integers over the rationals *)
  MP_TAC(mg_x0nel_ats X0NQ_BETA_LIFT_NODE_INTEGER
   [`ha:((1->num)->real)#((1->num)->real)->bool`;
    `fa:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ca = hecke_beta_bar (k0:B ring) N q fa` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "can")
    (CONJUNCTS_THEN2 (LABEL_TAC "ca1") (LABEL_TAC "ca2"))) THEN
  MP_TAC(mg_x0nel_ats X0NQ_BETA_LIFT_NODE_INTEGER
   [`hb:((1->num)->real)#((1->num)->real)->bool`;
    `fb:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `cb = hecke_beta_bar (k0:B ring) N q fb` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cbn")
    (CONJUNCTS_THEN2 (LABEL_TAC "cb1") (LABEL_TAC "cb2"))) THEN
  (* the pullback of the denominator is a unit among the node integers *)
  SUBGOAL_THEN
   `~(laurent_qexpand k q (gb:((1->num)->A)#((1->num)->A)->bool) =
      ring_0(x0_function_field k N))`
  (LABEL_TAC "qnz") THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `gb IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [USE_THEN "gbc" MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `N:num`]
        X0_FUNCTION_FIELD_SUBSET_LAURENT_FIELD) THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                   `laurent_qexpand (k:A ring) q`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_FIELD] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (MP_TAC o SPEC `ring_1(laurent_field(k:A ring))`) ASSUME_TAC) THENL
     [ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL;
                    LAURENT_FIELD];
      MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                     `laurent_qexpand (k:A ring) q`;
                     `gb:((1->num)->A)#((1->num)->A)->bool`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[X0_FUNCTION_FIELD_RING_OPS] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "gbz" MP_TAC THEN
      REWRITE_TAC[X0_FUNCTION_FIELD_RING_OPS]];
    ALL_TAC] THEN
  MP_TAC(mg_x0nel_ats X0NQ_NODE_INTEGER_UNIT_OF_SND_UNIT
   [`IMAGE (hq:real->B) (ring_carrier rational_field)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `cb:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cbi") THEN
  (* the quotient *)
  USE_THEN "can" (fun th ->
    let th1 = REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS_OVER; IN_ELIM_THM] th in
    LABEL_TAC "cai" (CONJUNCT1 th1) THEN LABEL_TAC "caq" (CONJUNCT2 th1)) THEN
  USE_THEN "cbn" (fun th ->
    let th1 = REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS_OVER; IN_ELIM_THM] th in
    LABEL_TAC "cbj" (CONJUNCT1 th1) THEN LABEL_TAC "cbq" (CONJUNCT2 th1)) THEN
  USE_THEN "cai" (fun th -> LABEL_TAC "caw" (CONJUNCT1(CONJUNCT2
    (REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] th)))) THEN
  USE_THEN "cbj" (fun th -> LABEL_TAC "cbw" (CONJUNCT1(CONJUNCT2
    (REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] th)))) THEN
  USE_THEN "cbi" (fun th -> LABEL_TAC "dw" (CONJUNCT1(CONJUNCT2
    (REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] th)))) THEN
  SUBGOAL_THEN
   `cb IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "cbF") THENL
   [USE_THEN "s2" MP_TAC THEN USE_THEN "cbw" MP_TAC THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_function_field_bar (k0:B ring) hq (N * q)`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `x0_function_field (k:A ring) N`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) o
     (r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`]
   RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "hc" (el 0 cs) THEN LABEL_TAC "h1" (el 1 cs) THEN
    LABEL_TAC "hz" (el 2 cs) THEN LABEL_TAC "hm" (el 4 cs)) THEN
  SUBGOAL_THEN
   `~(cb = ring_0(modular_function_field_bar (k0:B ring) hq (N * q)))`
  (LABEL_TAC "cbz") THENL
   [DISCH_THEN(fun th -> USE_THEN "cb2" (MP_TAC o REWRITE_RULE[th])) THEN
    USE_THEN "hz" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gbz" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `node_field_over (k0:B ring) (N * q)
      (IMAGE (hq:real->B) (ring_carrier rational_field)) subfield_of
    laurent_field k0`
  (LABEL_TAC "nsf") THENL
   [REWRITE_TAC[node_field_over] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) ca
      (ring_inv (modular_function_field_bar k0 hq (N * q)) cb)` THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS_OVER; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL X0NQ_NODE_INTEGERS_RING) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring; subring_of];
      SIMP_TAC[]];
    REMOVE_THEN "cbz" MP_TAC THEN
    REWRITE_TAC[MODULAR_FUNCTION_FIELD_BAR_RING_OPS] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`;
                   `cb:((1->num)->B)#((1->num)->B)->bool`]
      MODULAR_FUNCTION_FIELD_BAR_RING_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "hm" (fun hm ->
      SUBGOAL_THEN
       `ring_mul (x0_function_field k N) gb
          ((iota:(((1->num)->C)#((1->num)->C)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool))
           (r2 (ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
                  cb))) =
        ring_1 (x0_function_field (k:A ring) N)`
      ASSUME_TAC THENL
       [MP_TAC(SPECL
         [`cb:((1->num)->B)#((1->num)->B)->bool`;
          `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
             cb`] hm) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[FIELD_MUL_RINV];
        ALL_TAC] THEN
      MP_TAC(SPECL
       [`ca:((1->num)->B)#((1->num)->B)->bool`;
        `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
           cb`] hm) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC mg_x0nel_quotient_identity THEN
    EXISTS_TAC `gb:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[]]);;

the_interface := mg_x0node_exact_lift_saved_interface;;
type_invention_error := mg_x0node_exact_lift_saved_tie;;
