(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: over every place of    *)
(* the residue curve that is not affine (a cusp) there are a place of the    *)
(* infinity side with that first reduction and a place of the zero side      *)
(* with that second reduction.                                               *)
(*                                                                           *)
(* Notation: k0 an algebraically closed field algebraic over the rationals,  *)
(* v a valuation subring of k0 over q with a homomorphism red into a field   *)
(* k of characteristic q; FN and FF the function fields of level N and N q   *)
(* over k0; alpha (the inclusion) and beta (q -> q^q) the two maps of FN     *)
(* into FF; j, j(q^q) = beta j, t = j(q^q) / j^q and t' = j / j(q^q)^q.      *)
(*                                                                           *)
(* X0NQ_SIDES_OVER_A_CUSP (the last theorem). Proof. A place u of the        *)
(* residue curve that is not affine is sp w for a place w of FN at which j   *)
(* has no value in v (the laws of a place specialization). FF has degree     *)
(* q + 1 over beta FN and the minimal polynomial of j is the modular         *)
(* polynomial Phi_q(beta j, Y) (FLT/heckealphaminpoly.ml), so the norm of    *)
(* 1 - t' along beta is (1/j)^(q (q + 1)) Phi_q(j, j^q) in FN. By            *)
(* Kronecker's congruence Phi_q is the array of (X - Y^q) (X^q - Y) plus an  *)
(* array divisible by q, and the first vanishes at (j, j^q): the norm is a   *)
(* sum of terms (a multiple of q) (1/j)^e, each with a value at w in the     *)
(* kernel of red (1/j has at w a value in v). The value of a norm at w is    *)
(* the product of the values over the places of FF above w; t' has at each   *)
(* of them a value in v, with reduction 1 on the zero side and 0 on the      *)
(* infinity side: so one of them is on the zero side, and its second         *)
(* reduction is u. Its image under the Atkin-Lehner involution is on the     *)
(* infinity side, with first reduction u.                                    *)
(*                                                                           *)
(* The existence of the Atkin-Lehner automorphism over the rationals         *)
(* (EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of                   *)
(* FLT/modcurve_atkinlehnerexists.ml) is used for the infinity side          *)
(* only. That a place where j has no value in v is on one of the two         *)
(* sides is X0NQ_INFTY_OR_ZERO_SIDE_OF_CUSPIDAL of                           *)
(* FLT/mg_x0model_cuspsides.ml.                                              *)
(*                                                                           *)
(* General lemmas: CURVE_EVAL_STRUCTURE_MAP_CONG,                            *)
(* RING_PRODUCT_HOMOMORPHISM_KERNEL, CURVE_NORM_VALUE_KERNEL_PLACE,          *)
(* RING_POW_CANCEL_INVERSE, CURVE_EVAL_ONE_SUB.                              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cuspfibre_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_cuspsides.ml";;
type_invention_error := false;;
needs "FLT/heckealphaminpoly.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phidegree.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affineorjneg.ml";;
prioritize_complex();; prioritize_int();; prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/normminpoly.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := true;;

let mg_x0model_cuspfibre_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Values and norms at the places over a place.                              *)
(* ------------------------------------------------------------------------- *)

(* The value at a place depends on the structure map only through its        *)
(* values on the constants (beside CURVE_PLACE_CONG).                        *)
let CURVE_EVAL_STRUCTURE_MAP_CONG = prove
 (`!k l (h1:A->B) h2 w x.
        (!c. c IN ring_carrier k ==> h1 c = h2 c)
        ==> curve_eval (k,l) h1 w x = curve_eval (k,l) h2 w x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_eval] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:A` THEN
  SUBGOAL_THEN
   `!d. d IN ring_carrier k
        ==> ((h1:A->B) d = x \/ ~(ring_inv l (ring_sub l (h1 d) x) IN w) <=>
             (h2:A->B) d = x \/ ~(ring_inv l (ring_sub l (h2 d) x) IN w))`
  MP_TAC THENL [ASM_SIMP_TAC[]; SMT_TAC[]]);;

(* A homomorphism red of a subring av into an integral domain that kills a   *)
(* product of elements of av kills one of the factors.                       *)
let RING_PRODUCT_HOMOMORPHISM_KERNEL = prove
 (`!(k:A ring) av (kk:D ring) (red:A->D) (g:K->A) s.
        av subring_of k /\ integral_domain kk /\
        ring_homomorphism (subring_generated k av,kk) red /\
        (!a. a IN s ==> g a IN av) /\
        red (ring_product k s g) = ring_0 kk
        ==> ?a. a IN s /\ red (g a) = ring_0 kk`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->bool`; `kk:D ring`; `red:A->D`]
    SUBRING_HOMOMORPHISM_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REFUTE_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `\x:A. x IN av /\ ~((red:A->D) x = ring_0 kk)`;
    `g:K->A`; `s:K->bool`] RING_PRODUCT_CLOSED)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_1];
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[INTEGRAL_DOMAIN_NONTRIVIAL; TRIVIAL_RING_10];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* If the value at v of the norm of f lies in the kernel of a homomorphism   *)
(* red of a subring av of the constants into an integral domain, and f has   *)
(* at every place over v a value in av, then red kills the value of f at     *)
(* one of the places over v.                                                 *)
let CURVE_NORM_VALUE_KERNEL_PLACE = prove
 (`!k l l' (h:A->B) (j:B->C) v f av (kk:D ring) (red:A->D).
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1 /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> curve_place_degree (k,l') (j o h) w = 1) /\
        av subring_of k /\ integral_domain kk /\
        ring_homomorphism (subring_generated k av,kk) red /\
        f IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> f IN w /\ curve_eval (k,l') (j o h) w f IN av) /\
        red (curve_eval (k,l) h v (algebra_norm (l,l') j f)) = ring_0 kk
        ==> ?w. curve_place (k,l') (j o h) w /\
                (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
                red (curve_eval (k,l') (j o h) w f) = ring_0 kk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `f:C`] CURVE_EVAL_TRACE_NORM_FIBRE_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST_ALL_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `av:A->bool`; `kk:D ring`; `red:A->D`;
    `\w:C->bool. ring_pow k (curve_eval (k,l') ((j:B->C) o (h:A->B)) w f)
         (ramification_index (subring_generated l v,subring_generated l' w) j
            {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})`;
    `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
          !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}`]
    RING_PRODUCT_HOMOMORPHISM_KERNEL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->bool`; `kk:D ring`; `red:A->D`]
    SUBRING_HOMOMORPHISM_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_eval (k,l') ((j:B->C) o (h:A->B)) w f IN av` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `(red:A->D)
     (ring_pow k (curve_eval (k,l') ((j:B->C) o (h:A->B)) w f)
       (ramification_index (subring_generated l v,subring_generated l' w) j
          {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})) =
    ring_0 kk` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Powers of an inverse.                                                     *)
(* ------------------------------------------------------------------------- *)

(* If x z = 1 then x^n z^e = z^(e - n) for n <= e.                           *)
let RING_POW_CANCEL_INVERSE = prove
 (`!r (x:A) z n e.
        x IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r x z = ring_1 r /\ n <= e
        ==> ring_mul r (ring_pow r x n) (ring_pow r z e) =
            ring_pow r z (e - n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow r (z:A) e =
    ring_mul r (ring_pow r z n) (ring_pow r z (e - n))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; GSYM RING_MUL_POW; RING_POW_ONE;
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The function field of level N q over the function field of level N along  *)
(* beta: the frame.                                                          *)
(* ------------------------------------------------------------------------- *)

(* FF is a finite separable extension of FN along beta of degree q + 1;      *)
(* beta fixes the constants; j and j(q^q) = beta j; j is not a constant.     *)
let X0NQ_BETA_FIBRE_SETUP = prove
 (`!(k0:B ring) (hq:real->B) N q.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ ~(q divides N)
        ==> field k0 /\ ring_homomorphism(rational_field,k0) hq /\
            ring_char k0 = 0 /\
            field_extension (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) /\
            field_extension (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) /\
            finite_extension
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_beta_bar k0 N q) /\
            separable_extension
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_beta_bar k0 N q) /\
            extension_degree
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_beta_bar k0 N q) = q + 1 /\
            (!c. c IN ring_carrier k0
                 ==> (hecke_beta_bar k0 N q o laurent_const k0) c =
                     laurent_const k0 c) /\
            modular_jbar k0 hq = modular_jq k0 /\
            modular_jnbar k0 hq q = hecke_beta_bar k0 N q (modular_jq k0) /\
            modular_jq k0 IN
            ring_carrier(modular_function_field_bar k0 hq N) /\
            modular_jq k0 IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            (!a. a IN ring_carrier k0
                 ==> ~(modular_jq k0 = laurent_const k0 a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ALGEBRAIC_EXTENSION_RATIONAL_CHAR_0) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    FINRANK_ALONG_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `separable_extension
     (modular_function_field_bar (k0:B ring) hq N,
      modular_function_field_bar k0 hq (N * q))
     (hecke_beta_bar k0 N q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `laurent_const (k0:B ring)`] RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k0
        ==> (hecke_beta_bar k0 N q o laurent_const k0) c =
            laurent_const (k0:B ring) c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[o_THM; hecke_beta_bar; LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_JQ_FACTS) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`] X0NQ_JQ_FACTS) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`] X0NQ_JQ_FACTS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  REPLICATE_TAC 3 (DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[hecke_beta_bar]);;

(* ------------------------------------------------------------------------- *)
(* The norm of 1 - t' along beta.                                            *)
(* ------------------------------------------------------------------------- *)

let CUSPFIBRE_ONE_SUB_LEMMA = RING_RULE
 `!r (t:A) z y x.
      t IN ring_carrier r /\ z IN ring_carrier r /\ y IN ring_carrier r /\
      x IN ring_carrier r /\
      ring_mul r t y = x /\ ring_mul r z y = ring_1 r
      ==> ring_sub r (ring_1 r) t = ring_mul r z (ring_sub r y x)`;;

(* For modular polynomial data c, mc of level q: the norm of 1 - t' along    *)
(* beta is the double sum of c at (j, j^q) times (1/j)^(q (q + 1)), in the   *)
(* field of level N. (The minimal polynomial of j along beta is the slice    *)
(* of the modular polynomial, of degree q + 1 = the degree of the field of   *)
(* level N q; 1 - t' = beta((1/j)^q) (beta(j^q) - j).)                       *)
let X0NQ_BETA_NORM_ONE_SUB_T_ZERO = prove
 (`!(k0:B ring) (hq:real->B) N q (c:num->num->int) mc.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ ~(q divides N) /\
        (!a b. mc < a \/ mc < b ==> c a b = &0) /\
        (!b. c (dedekind_psi q) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi q < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c mc (modular_jq rational_field)
         (laurent_qexpand rational_field q (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)
        ==> algebra_norm
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_beta_bar k0 N q)
             (ring_sub (modular_function_field_bar k0 hq (N * q))
                (ring_1 (modular_function_field_bar k0 hq (N * q)))
                (prolong_tuple_t_zero k0 hq N q)) =
            ring_mul (modular_function_field_bar k0 hq N)
             (ring_sum (modular_function_field_bar k0 hq N) (0..mc)
               (\a. ring_mul (modular_function_field_bar k0 hq N)
                     (ring_sum (modular_function_field_bar k0 hq N) (0..mc)
                       (\b. ring_mul (modular_function_field_bar k0 hq N)
                             (ring_of_int
                               (modular_function_field_bar k0 hq N) (c a b))
                             (ring_pow (modular_function_field_bar k0 hq N)
                                       (modular_jq k0) b)))
                     (ring_pow (modular_function_field_bar k0 hq N)
                       (ring_pow (modular_function_field_bar k0 hq N)
                                 (modular_jq k0) q) a)))
             (ring_pow (modular_function_field_bar k0 hq N)
                (ring_inv (modular_function_field_bar k0 hq N)
                          (modular_jq k0)) (q * (q + 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_BETA_FIBRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `dedekind_psi q <= mc` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi q) b =
          if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    UNDISCH_TAC `!a b. mc < a \/ mc < b ==> (c:num->num->int) a b = &0` THEN
    DISCH_THEN(MP_TAC o SPECL [`dedekind_psi q`; `0`]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?z:B. z IN ring_carrier k0 /\ ring_order k0 z = q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `q:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SIDE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `c:num->num->int`; `mc:num`]
    MINPOLY_HECKE_ALPHA_BAR_ALONG_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[hecke_alpha_bar] THEN
  MP_TAC(ISPECL [`k0:B ring`; `c:num->num->int`; `mc:num`; `dedekind_psi q`;
                 `modular_jq (k0:B ring)`] LAURENT_ZPOLY2_SLICE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `c:num->num->int`; `mc:num`; `dedekind_psi q`;
                 `modular_jq (k0:B ring)`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  ABBREV_TAC
   `P = \v:1->num. ring_sum (laurent_field (k0:B ring)) (0..mc)
          (\b. ring_mul (laurent_field k0)
                (laurent_const k0
                  (ring_of_int k0 ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k0) (modular_jq k0) b))` THEN
  DISCH_TAC THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "MP") THEN
  SUBGOAL_THEN
   `(!p x. p IN ring_carrier
                 (poly_ring (modular_function_field_bar (k0:B ring) hq N)
                            (:1)) /\
           x IN ring_carrier(modular_function_field_bar k0 hq N)
           ==> poly_eval (modular_function_field_bar k0 hq N) p x =
               poly_eval (laurent_field k0) p x) /\
    (!p:(1->num)->((1->num)->B)#((1->num)->B)->bool.
           poly_deg (modular_function_field_bar (k0:B ring) hq N) p =
           poly_deg (laurent_field k0) p) /\
    (!x. x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)
         ==> x IN ring_carrier(laurent_field k0)) /\
    (!x y. x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
           y IN ring_carrier(modular_function_field_bar k0 hq N)
           ==> laurent_zpoly2 k0 c mc x y =
               ring_sum (modular_function_field_bar k0 hq N) (0..mc)
                (\a. ring_mul (modular_function_field_bar k0 hq N)
                      (ring_sum (modular_function_field_bar k0 hq N) (0..mc)
                        (\b. ring_mul (modular_function_field_bar k0 hq N)
                              (ring_of_int
                                (modular_function_field_bar k0 hq N)
                                ((c:num->num->int) a b))
                              (ring_pow (modular_function_field_bar k0 hq N)
                                        x b)))
                      (ring_pow (modular_function_field_bar k0 hq N) y a)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC POLY_EVAL_SUBFIELD_GENERATED;
      REWRITE_TAC[poly_deg; SUBFIELD_GENERATED];
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ASM_SIMP_TAC[LAURENT_ZPOLY2_SUBFIELD_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (k0:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg (laurent_field (k0:B ring))
      (P:(1->num)->((1->num)->B)#((1->num)->B)->bool) = dedekind_psi q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_FROM_LE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_POLY_RING_CARRIER];
      ASM_SMT_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_PSI_PRIME) THEN
  ABBREV_TAC `FN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `FF = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `bt = hecke_beta_bar (k0:B ring) N q` THEN
  ABBREV_TAC `J = modular_jq (k0:B ring)` THEN
  ABBREV_TAC `tz = prolong_tuple_t_zero (k0:B ring) hq N q` THEN
  SUBGOAL_THEN
   `field FN /\ field (FF:(((1->num)->B)#((1->num)->B)->bool)ring) /\
    ring_homomorphism (FN,FF) bt /\
    ~((J:((1->num)->B)#((1->num)->B)->bool) = ring_0 FN)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[field_extension];
      ASM_SMT_TAC[field_extension];
      ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION;
                    FIELD_EXTENSION_IMP_HOMOMORPHISM];
      SUBGOAL_THEN
       `laurent_const k0 (ring_0 k0:B) =
        ring_0 (FN:(((1->num)->B)#((1->num)->B)->bool)ring)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_0];
        ASM_SMT_TAC[RING_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv FN (J:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier FN /\
    ring_mul FN (ring_inv FN J) J = ring_1 FN`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  ABBREV_TAC `z = ring_inv FN (J:((1->num)->B)#((1->num)->B)->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `bt (ring_pow FN z q) IN ring_carrier FF /\
    bt (ring_pow FN (J:((1->num)->B)#((1->num)->B)->bool) q) IN
    ring_carrier FF /\
    ring_mul FF (bt (ring_pow FN z q)) (bt (ring_pow FN J q)) = ring_1 FF /\
    ring_mul FF tz (bt (ring_pow FN J q)) = J`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_POW;
                     GSYM RING_MUL_POW; RING_POW_ONE;
                     MATCH_MP RING_HOMOMORPHISM_1 th] THEN NO_TAC);
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th] THEN NO_TAC)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub FF (ring_1 FF) tz =
    ring_mul FF (bt (ring_pow FN z q))
     (ring_sub FF (bt (ring_pow FN J q))
                  (J:((1->num)->B)#((1->num)->B)->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CUSPFIBRE_ONE_SUB_LEMMA THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ALGEBRA_NORM_MUL o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:num->((1->num)->B)#((1->num)->B)->bool`) THEN
  MP_TAC(ISPECL
   [`bt:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `FF:(((1->num)->B)#((1->num)->B)->bool)ring`; `q + 1`;
    `g:num->((1->num)->B)#((1->num)->B)->bool`;
    `ring_pow FN (z:((1->num)->B)#((1->num)->B)->bool) q`]
   ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `algebra_norm (FN,FF) bt
      (ring_sub FF (bt (ring_pow FN J q))
                   (J:((1->num)->B)#((1->num)->B)->bool)) =
    poly_eval FN P (ring_pow FN J q)`
  SUBST1_TAC THENL
   [USE_THEN "MP" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ALGEBRA_NORM_SUB_MINIMAL_POLYNOMIAL THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval FN P
      (ring_pow FN (J:((1->num)->B)#((1->num)->B)->bool) q) =
    ring_sum FN (0..mc)
     (\a. ring_mul FN
           (ring_sum FN (0..mc)
             (\b. ring_mul FN (ring_of_int FN ((c:num->num->int) a b))
                              (ring_pow FN J b)))
           (ring_pow FN (ring_pow FN J q) a))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `P IN ring_carrier
            (poly_ring (FN:(((1->num)->B)#((1->num)->B)->bool)ring) (:1))`
    ASSUME_TAC THENL
     [USE_THEN "MP" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MINIMAL_POLYNOMIAL_IN_CARRIER THEN
      ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The modular polynomial against the array of (X - Y^q) (X^q - Y).          *)
(* ------------------------------------------------------------------------- *)

(* The array of (X - Y^q) (X^q - Y) vanishes where q (q + 1) < q a + b.      *)
let CUSPFIBRE_KRONECKER_SUPPORT = prove
 (`!q a b.
        2 <= q /\ q * (q + 1) < q * a + b
        ==> ((if a = q + 1 /\ b = 0 then &1 else &0) +
             (if a = 0 /\ b = q + 1 then &1 else &0)) -
            ((if a = 1 /\ b = 1 then &1 else &0) +
             (if a = q /\ b = q then &1 else &0)) = &0:int`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 * q <= q * q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(a = q + 1 /\ b = 0) /\ ~(a = 0 /\ b = q + 1) /\
    ~(a = 1 /\ b = 1) /\ ~(a = q /\ b = q)`
   (fun th -> REWRITE_TAC[th] THEN INT_ARITH_TAC) THEN
  REPEAT CONJ_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; ADD_CLAUSES] THEN
  SPEC_TAC(`q * q`,`u:num`) THEN ARITH_TAC);;

(* For modular polynomial data c, mc of prime level q: the difference of c   *)
(* and the array of (X - Y^q) (X^q - Y) vanishes where q (q + 1) < q a + b   *)
(* and is 0 in every ring of characteristic q; q + 1 <= mc.                  *)
let CUSPFIBRE_ARRAY_DIFFERENCE = prove
 (`!q (c:num->num->int) mc.
        prime q /\
        (!a b. mc < a \/ mc < b ==> c a b = &0) /\
        (!b. c (dedekind_psi q) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi q < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c mc (modular_jq rational_field)
         (laurent_qexpand rational_field q (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)
        ==> (!a b. q * (q + 1) < q * a + b
                   ==> c a b -
                       (((if a = q + 1 /\ b = 0 then &1 else &0) +
                         (if a = 0 /\ b = q + 1 then &1 else &0)) -
                        ((if a = 1 /\ b = 1 then &1 else &0) +
                         (if a = q /\ b = q then &1 else &0))) = &0) /\
            (!(r:A ring) a b.
                   ring_char r = q
                   ==> ring_of_int r
                        (c a b -
                         (((if a = q + 1 /\ b = 0 then &1 else &0) +
                           (if a = 0 /\ b = q + 1 then &1 else &0)) -
                          ((if a = 1 /\ b = 1 then &1 else &0) +
                           (if a = q /\ b = q then &1 else &0)))) =
                       ring_0 r) /\
            q + 1 <= mc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CUSPFIBRE_KRONECKER_SUPPORT] THEN
    REWRITE_TAC[INT_SUB_RZERO] THEN
    ASM_CASES_TAC `dedekind_psi q < a` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `c:num->num->int`; `mc:num`]
      MODULAR_POLYNOMIAL_DATA_NATDEGREE_COEFF_LE_MUL_PSI_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `q * (q + 1) < q * a + b` THEN
    UNDISCH_TAC `~(dedekind_psi q < a)` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP DEDEKIND_PSI_PRIME) THEN
    REWRITE_TAC[NOT_LT; LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    REWRITE_TAC[ADD_SUB2; LEFT_ADD_DISTRIB; LT_ADD_LCANCEL];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `c:num->num->int`; `mc:num`; `r:A ring`]
      MODULAR_POLYNOMIAL_DATA_MAP_INT_CAST_EQ_OF_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUB] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN SIMP_TAC[RING_SUB; RING_OF_INT];
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DEDEKIND_PSI_PRIME) THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi q) b =
          if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    UNDISCH_TAC `!a b. mc < a \/ mc < b ==> (c:num->num->int) a b = &0` THEN
    DISCH_THEN(MP_TAC o SPECL [`dedekind_psi q`; `0`]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The value of the norm of 1 - t' at a place of the level N where j has no  *)
(* value in v.                                                               *)
(* ------------------------------------------------------------------------- *)

(* A homomorphism f on the subring generated by s that kills the integer n   *)
(* kills n x^e for x in s.                                                   *)
let CUSPFIBRE_SUBRING_KERNEL_TERM = prove
 (`!(r:A ring) s (kk:D ring) (f:A->D) n x e.
        ring_homomorphism (subring_generated r s,kk) f /\
        s SUBSET ring_carrier r /\ x IN s /\
        ring_of_int kk n = ring_0 kk
        ==> ring_mul r (ring_of_int r n) (ring_pow r x e) IN
            ring_carrier (subring_generated r s) /\
            f (ring_mul r (ring_of_int r n) (ring_pow r x e)) = ring_0 kk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_of_int r n) (ring_pow r (x:A) e) =
    ring_mul (subring_generated r s)
     (ring_of_int (subring_generated r s) n)
     (ring_pow (subring_generated r s) x e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier(subring_generated r s)`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBRING_GENERATED_INC]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_POW]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_INT; RING_POW;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]);;

(* At a place w of the level N where j has no value in v, red kills the      *)
(* value of the norm of 1 - t' along beta. (The norm is the double sum at    *)
(* (j, j^q) of the modular polynomial minus the array of (X - Y^q)(X^q - Y), *)
(* times (1/j)^(q (q + 1)): a sum of terms n (1/j)^e with n divisible by q,  *)
(* and 1/j has at w a value in v.)                                           *)
let X0NQ_BETA_NORM_VALUE_RED_ZERO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) w.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ~(q divides N) /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jq k0) (laurent_const k0 a)) <= &0)
        ==> red (curve_eval (k0,modular_function_field_bar k0 hq N)
                   (laurent_const k0) w
                   (algebra_norm
                     (modular_function_field_bar k0 hq N,
                      modular_function_field_bar k0 hq (N * q))
                     (hecke_beta_bar k0 N q)
                     (ring_sub (modular_function_field_bar k0 hq (N * q))
                        (ring_1 (modular_function_field_bar k0 hq (N * q)))
                        (prolong_tuple_t_zero k0 hq N q)))) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_BETA_FIBRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPEC `q:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `mc:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `c:num->num->int`; `mc:num`]
    X0NQ_BETA_NORM_ONE_SUB_T_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->num->int`; `mc:num`]
    CUSPFIBRE_ARRAY_DIFFERENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (MP_TAC o SPEC `k:A ring`) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jq (k0:B ring)`] CURVE_PLACE_INFINITE_INV_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `v:B->bool`;
    `k:A ring`; `red:B->A`] CURVE_EVAL_REDUCTION_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM o_THM] THEN
  ABBREV_TAC `FN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `J = modular_jq (k0:B ring)` THEN
  SUBGOAL_THEN
   `ring_pow FN (J:((1->num)->B)#((1->num)->B)->bool) q IN ring_carrier FN`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field FN /\
    ring_inv FN (J:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier FN /\
    ring_mul FN J (ring_inv FN J) = ring_1 FN`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_inv FN (J:((1->num)->B)#((1->num)->B)->bool)` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `Aw = {y | y IN w /\
              curve_eval (k0:B ring,FN) (laurent_const k0) w y IN v}` THEN
  ABBREV_TAC
   `Rw = (red:B->A) o curve_eval (k0:B ring,FN) (laurent_const k0) w` THEN
  SUBGOAL_THEN
   `Aw SUBSET ring_carrier FN /\
    (z:((1->num)->B)#((1->num)->B)->bool) IN Aw`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Aw" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[CURVE_PLACE_IMP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum FN (0..mc)
     (\a. ring_mul FN
           (ring_sum FN (0..mc)
             (\b. ring_mul FN (ring_of_int FN ((c:num->num->int) a b))
                    (ring_pow FN
                      (J:((1->num)->B)#((1->num)->B)->bool) b)))
           (ring_pow FN (ring_pow FN J q) a)) =
    ring_sum FN (0..mc)
     (\a. ring_mul FN
           (ring_sum FN (0..mc)
             (\b. ring_mul FN
                   (ring_of_int FN
                     (c a b -
                      (((if a = q + 1 /\ b = 0 then &1 else &0) +
                        (if a = 0 /\ b = q + 1 then &1 else &0)) -
                       ((if a = 1 /\ b = 1 then &1 else &0) +
                        (if a = q /\ b = q then &1 else &0)))))
                   (ring_pow FN J b)))
           (ring_pow FN (ring_pow FN J q) a))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`FN:(((1->num)->B)#((1->num)->B)->bool)ring`; `mc:num`;
      `J:((1->num)->B)#((1->num)->B)->bool`;
      `ring_pow FN (J:((1->num)->B)#((1->num)->B)->bool) q`;
      `c:num->num->int`;
      `\(a:num) (b:num).
          ((if a = q + 1 /\ b = 0 then &1 else &0) +
           (if a = 0 /\ b = q + 1 then &1 else &0)) -
          ((if a = 1 /\ b = 1 then &1 else &0) +
           (if a = q /\ b = q then &1 else &0)):int`]
     RING_ZPOLY2_SUM_SUB) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`FN:(((1->num)->B)#((1->num)->B)->bool)ring`; `q:num`; `mc:num`;
      `J:((1->num)->B)#((1->num)->B)->bool`;
      `ring_pow FN (J:((1->num)->B)#((1->num)->B)->bool) q`]
     RING_ZPOLY2_KRONECKER_ARRAY) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO; RING_SUB; RING_POW;
                 RING_SUB_RZERO; RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `{x:((1->num)->B)#((1->num)->B)->bool |
        x IN ring_carrier(subring_generated FN Aw) /\
        (Rw:(((1->num)->B)#((1->num)->B)->bool)->A) x = ring_0 k}`;
    `\(a:num) (b:num).
        (c:num->num->int) a b -
        (((if a = q + 1 /\ b = 0 then &1 else &0) +
          (if a = 0 /\ b = q + 1 then &1 else &0)) -
         ((if a = 1 /\ b = 1 then &1 else &0) +
          (if a = q /\ b = q then &1 else &0)))`;
    `mc:num`; `J:((1->num)->B)#((1->num)->B)->bool`;
    `ring_pow FN (J:((1->num)->B)#((1->num)->B)->bool) q`;
    `ring_pow FN (z:((1->num)->B)#((1->num)->B)->bool) (q * (q + 1))`]
   RING_ZPOLY2_SUM_MUL_CLOSED) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[RING_POW];
    ASM_SIMP_TAC[RING_POW];
    MESON_TAC[RING_0; CONJUNCT2 SUBRING_GENERATED];
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; CONJUNCT2 SUBRING_GENERATED];
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->B)#((1->num)->B)->bool`;
      `y:((1->num)->B)#((1->num)->B)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add FN (x:((1->num)->B)#((1->num)->B)->bool) y =
      ring_add (subring_generated FN Aw) x y`
    SUBST1_TAC THENL
     [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD_LZERO;
                   RING_0] THEN NO_TAC);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `q * a + b <= q * (q + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`] o check (fun th ->
    can (find_term ((=) `ring_of_int (k:A ring)`)) (concl th))) THEN
  W(fun (asl,w) -> SPEC_TAC(rand(lhand(lhand w)),`n:int`)) THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul FN
     (ring_mul FN
       (ring_pow FN (J:((1->num)->B)#((1->num)->B)->bool) b)
       (ring_pow FN (ring_pow FN J q) a))
     (ring_pow FN z (q * (q + 1))) =
    ring_pow FN z (q * (q + 1) - (q * a + b))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW; GSYM RING_POW_ADD] THEN
    REWRITE_TAC[SPECL [`b:num`; `q * a`] ADD_SYM] THEN
    MATCH_MP_TAC RING_POW_CANCEL_INVERSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CUSPFIBRE_SUBRING_KERNEL_TERM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of t' at the places of the two sides.                           *)
(* ------------------------------------------------------------------------- *)

(* The value of 1 - t at a rational place where t has a value in a           *)
(* subring v of the constants.                                               *)
let CURVE_EVAL_ONE_SUB = prove
 (`!k l (h:A->B) w v t.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ v subring_of k /\
        t IN w /\ curve_eval (k,l) h w t IN v
        ==> ring_sub l (ring_1 l) t IN w /\
            curve_eval (k,l) h w (ring_sub l (ring_1 l) t) =
            ring_sub k (ring_1 k) (curve_eval (k,l) h w t) /\
            ring_sub k (ring_1 k) (curve_eval (k,l) h w t) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_EVAL_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l (w:B->bool)) = w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_SUB];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_1 l:B`; `t:B`]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED];
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[IN_SUBRING_1]]);;

(* At a place of the infinity side t' is regular with a value in v that red  *)
(* kills (the first half of the proof of X0NQ_NOT_INFTY_SIDE_OF_ZERO_SIDE).  *)
let X0NQ_INFTY_SIDE_T_ZERO_SMALL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) W.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        prolong_tuple_is_infty_side k k0 hq N q v red W
        ==> prolong_tuple_t_zero k0 hq N q IN W /\
            curve_eval (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W (prolong_tuple_t_zero k0 hq N q) IN v /\
            red (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) W (prolong_tuple_t_zero k0 hq N q)) =
            ring_0 k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_INFTY_SIDE; PROLONG_TUPLE_IS_CUSPIDAL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_RED_ZERO_IFF_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?r. q * q = SUC r /\ ~(r = 0)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `q * q - 1` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    MP_TAC(SPECL [`2`; `q:num`; `2`; `q:num`] LE_MULT2) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`q * q`,`u:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SIDE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `FF = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `FF:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`; `k:A ring`; `red:B->A`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`;
    `prolong_tuple_t_zero (k0:B ring) hq N q`;
    `prolong_tuple_t_infty (k0:B ring) hq N q`; `q:num`; `r:num`]
    CURVE_PLACE_SMALL_VALUE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The places of the level N q over a place of the level N along beta.       *)
(* ------------------------------------------------------------------------- *)

(* A place C of the level N q whose restriction along beta is a place w at   *)
(* which j has no value in v is on one of the two sides (j has no value in   *)
(* v at the restriction of C along alpha either: X0NQ_KRONECKER_POLES).      *)
let X0NQ_BETA_FIBRE_SIDE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) w C.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        ~(q divides N) /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jq k0) (laurent_const k0 a)) <= &0) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) C /\
        {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
             hecke_beta_bar k0 N q x IN C} = w
        ==> prolong_tuple_is_zero_side k k0 hq N q v red C \/
            prolong_tuple_is_infty_side k k0 hq N q v red C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_BETA_FIBRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(SPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_INFTY_OR_ZERO_SIDE_OF_CUSPIDAL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_CUSPIDAL] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jq (k0:B ring)`] X0NQ_KRONECKER_POLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `hecke_alpha_bar (k0:B ring) N q o laurent_const k0 = laurent_const k0 /\
    ring_sub (modular_function_field_bar (k0:B ring) hq (N * q)) =
    ring_sub (modular_function_field_bar k0 hq N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar; ring_sub;
                modular_function_field_bar; laurent_base_change;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
    `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
          hecke_alpha_bar k0 N q x IN C}`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `ring_sub (modular_function_field_bar (k0:B ring) hq N)
       (modular_jq k0) (laurent_const k0 a)`] CURVE_ORD_RESTRICT) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET; valuation_subring; subring_of];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [hecke_alpha_bar] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(INT_ARITH `&0 <= (x:int) * --y ==> x * y <= &0`) THEN
  MATCH_MP_TAC INT_LE_MUL THEN
  ASM_SIMP_TAC[INT_POS; INT_NEG_GE0]);;

(* At such a place C the function 1 - t' is regular with a value in v, and   *)
(* if red kills that value then C is on the zero side.                       *)
let X0NQ_BETA_FIBRE_VALUE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) w C.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        ~(q divides N) /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jq k0) (laurent_const k0 a)) <= &0) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) C /\
        {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
             hecke_beta_bar k0 N q x IN C} = w
        ==> ring_sub (modular_function_field_bar k0 hq (N * q))
              (ring_1 (modular_function_field_bar k0 hq (N * q)))
              (prolong_tuple_t_zero k0 hq N q) IN C /\
            curve_eval (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) C
              (ring_sub (modular_function_field_bar k0 hq (N * q))
                 (ring_1 (modular_function_field_bar k0 hq (N * q)))
                 (prolong_tuple_t_zero k0 hq N q)) IN v /\
            (red (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) C
                    (ring_sub (modular_function_field_bar k0 hq (N * q))
                       (ring_1 (modular_function_field_bar k0 hq (N * q)))
                       (prolong_tuple_t_zero k0 hq N q))) = ring_0 k
             ==> prolong_tuple_is_zero_side k k0 hq N q v red C)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP X0NQ_BETA_FIBRE_SIDE) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(rational_field,k0) (hq:real->B) /\
    (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; valuation_subring;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONG_TUPLE_IS_ZERO_SIDE]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `t0:B`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    SUBGOAL_THEN `(t0:B) IN ring_carrier k0` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `prolong_tuple_t_zero (k0:B ring) hq N q IN
      ring_carrier(modular_function_field_bar k0 hq (N * q))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_eval (k0:B ring,modular_function_field_bar k0 hq (N * q))
        (laurent_const k0) C (prolong_tuple_t_zero k0 hq N q) = t0`
    ASSUME_TAC THENL
     [ASM_CASES_TAC
       `prolong_tuple_t_zero (k0:B ring) hq N q = laurent_const k0 t0` THENL
       [ASM_SIMP_TAC[CURVE_EVAL_CONST]; ALL_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`;
        `C:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `prolong_tuple_t_zero (k0:B ring) hq N q`; `t0:B`]
       CURVE_EVAL_EQ_CONST) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`;
      `C:(((1->num)->B)#((1->num)->B)->bool)->bool`; `v:B->bool`;
      `prolong_tuple_t_zero (k0:B ring) hq N q`] CURVE_EVAL_ONE_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_INFTY_SIDE_T_ZERO_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`; `v:B->bool`;
    `prolong_tuple_t_zero (k0:B ring) hq N q`] CURVE_EVAL_ONE_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`; `red:B->A`]
    RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`; `red:B->A`]
    RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_SUBRING_1;
               RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED;
               RING_SUB_RZERO; RING_1; FIELD_NONTRIVIAL]);;

(* Over a place w of the level N at which j has no value in v there is a     *)
(* place of the zero side whose restriction along beta is w: red kills the   *)
(* value at w of the norm of 1 - t', which is the product of the values of   *)
(* 1 - t' at the places over w.                                              *)
let X0NQ_ZERO_SIDE_OVER_CUSPIDAL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) w.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        ~(q divides N) /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jq k0) (laurent_const k0 a)) <= &0)
        ==> ?C. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) C /\
                {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_beta_bar k0 N q x IN C} = w /\
                prolong_tuple_is_zero_side k k0 hq N q v red C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_BETA_FIBRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_BETA_NORM_VALUE_RED_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SIDE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `hecke_beta_bar (k0:B ring) N q o laurent_const k0`;
    `laurent_const (k0:B ring)`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `hecke_beta_bar (k0:B ring) N q o laurent_const k0`;
    `laurent_const (k0:B ring)`] CURVE_EVAL_STRUCTURE_MAP_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!C. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const (k0:B ring)) C
         ==> curve_place_degree (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) C = 1) /\
    (!C. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const (k0:B ring)) C /\
         (!y. y IN ring_carrier(modular_function_field_bar k0 hq N)
              ==> (hecke_beta_bar k0 N q y IN C <=> y IN w))
         ==> {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_beta_bar k0 N q x IN C} = w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
      ASM_REWRITE_TAC[MULT_EQ_0];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
       (ring_1 (modular_function_field_bar k0 hq (N * q)))
       (prolong_tuple_t_zero k0 hq N q)`;
    `v:B->bool`; `k:A ring`; `red:B->A`]
   CURVE_NORM_VALUE_KERNEL_PLACE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_1] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `C:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     X0NQ_BETA_FIBRE_VALUE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `C:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_BETA_FIBRE_VALUE) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution: from the zero side to the infinity side.     *)
(* ------------------------------------------------------------------------- *)

(* The involution exchanges the two maps of the level N (the Atkin-Lehner    *)
(* automorphism over the rationals exists: GEOM_AUT_ATKIN_LEHNER_COMP_LEGS). *)
let X0NQ_ATKIN_LEHNER_BAR_EXCHANGES_LEGS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N)
        ==> (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
                     hecke_beta_bar k0 N q x) /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
                     hecke_alpha_bar k0 N q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ATKIN_LEHNER_BAR; ATKIN_LEHNER_INVOLUTION_FULL] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SELECT_RULE) THEN
  W(fun (asl,w) ->
    let st = find_term is_select w in
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; st]
      GEOM_AUT_ATKIN_LEHNER_COMP_LEGS)) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  REWRITE_TAC[GSYM modular_function_field_bar]);;

(* The image under the involution of a place of the zero side is a place of  *)
(* the infinity side (the involution exchanges j and j(q^q), t' and t, and   *)
(* carries the orders).                                                      *)
let X0NQ_INFTY_SIDE_ATKIN_LEHNER_OF_ZERO_SIDE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) C.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N) /\ v SUBSET ring_carrier k0 /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) C /\
        prolong_tuple_is_zero_side k k0 hq N q v red C
        ==> prolong_tuple_is_infty_side k k0 hq N q v red
              (IMAGE (atkin_lehner_bar k0 hq N q) C)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_ZERO_SIDE; PROLONG_TUPLE_IS_INFTY_SIDE;
              PROLONG_TUPLE_IS_CUSPIDAL; PROLONG_TUPLE_IS_CUSPIDAL_SND] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t0:B`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `atkin_lehner_bar k0 hq N q (modular_jbar k0 hq) =
    modular_jnbar (k0:B ring) hq q /\
    atkin_lehner_bar k0 hq N q (modular_jnbar k0 hq q) = modular_jbar k0 hq`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_JQ_FACTS) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`] X0NQ_JQ_FACTS) THEN
    ASM_REWRITE_TAC[] THEN REPLICATE_TAC 2 (DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
      X0NQ_ATKIN_LEHNER_BAR_EXCHANGES_LEGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `modular_jq (k0:B ring)`)) THEN
    ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   ATKIN_LEHNER_BAR_PLACE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SIDE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k0
        ==> atkin_lehner_bar k0 hq N q (laurent_const (k0:B ring) c) =
            laurent_const k0 c`
  ASSUME_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_FIXES]; ALL_TAC] THEN
  ABBREV_TAC `FF = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `al = atkin_lehner_bar (k0:B ring) hq N q` THEN
  ABBREV_TAC `jj = modular_jbar (k0:B ring) hq` THEN
  ABBREV_TAC `jn = modular_jnbar (k0:B ring) hq q` THEN
  SUBGOAL_THEN
   `field FF /\ (!a:B. a IN v ==> a IN ring_carrier k0) /\
    (!c. c IN ring_carrier k0
         ==> laurent_const (k0:B ring) c IN ring_carrier FF) /\
    (!x. x IN ring_carrier FF
         ==> (al:(((1->num)->B)#((1->num)->B)->bool)->
                 (((1->num)->B)#((1->num)->B)->bool))
             (ring_inv FF x) = ring_inv FF (al x))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[field_extension]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[SUBSET; CURVE_PLACE_IMP];
      MATCH_MP_TAC FIELD_HOMOMORPHISM_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))
    (prolong_tuple_t_zero (k0:B ring) hq N q) =
    prolong_tuple_t_infty k0 hq N q`
  ASSUME_TAC THENL
   [REWRITE_TAC[PROLONG_TUPLE_T_ZERO; PROLONG_TUPLE_T_INFTY; ring_div] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_INV] THEN
      NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t0:B) IN ring_carrier k0 /\ laurent_const k0 t0 IN ring_carrier FF`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:B) IN ring_carrier k0 /\ laurent_const k0 a IN ring_carrier FF`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub FF jj (laurent_const (k0:B ring) a) =
      (al:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool))
      (ring_sub FF jn (laurent_const k0 a))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th] THEN NO_TAC);
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  EXISTS_TAC `t0:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `prolong_tuple_t_zero (k0:B ring) hq N q` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [DISJ1_TAC THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `ring_sub FF (prolong_tuple_t_infty (k0:B ring) hq N q)
                  (laurent_const k0 t0) =
      (al:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool))
      (ring_sub FF (prolong_tuple_t_zero k0 hq N q) (laurent_const k0 t0))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th] THEN NO_TAC);
      ASM_SIMP_TAC[RING_SUB]]]);;

(* ------------------------------------------------------------------------- *)
(* The two sides over a cusp.                                                *)
(* ------------------------------------------------------------------------- *)

let CUSPFIBRE_SUB_ADD_LEMMA = RING_RULE
 `!r (x:A) c.
      x IN ring_carrier r /\ c IN ring_carrier r
      ==> ring_add r (ring_sub r x c) c = x`;;

(* A place u of the residue curve that is not affine is sp w for a place w   *)
(* of the level N at which j has no value in v (the laws d4 and d0_j of a    *)
(* place specialization).                                                    *)
let X0NQ_SPEC_CUSPIDAL_OF_NOT_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) u.
        ~(N = 0) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~is_affine_geom_place k N u
        ==> ?w. curve_place (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) w /\
                sp w = u /\
                (!a. a IN v
                     ==> curve_ord (modular_function_field_bar k0 hq N) w
                           (ring_sub (modular_function_field_bar k0 hq N)
                              (modular_jbar k0 hq) (laurent_const k0 a)) <=
                         &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    SUBRING_HOMOMORPHISM_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PLACE_SPECIALIZATION_ALT]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "D0" (el 2 ths) THEN
    MP_TAC(SPEC `u:(((1->num)->A)#((1->num)->A)->bool)->bool` (el 8 ths))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  REMOVE_THEN "D0" (MP_TAC o SPECL
   [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `a:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    can (find_term ((=) `is_affine_geom_place (k:A ring)`)) (concl th) = false
    && can (find_term ((=) `x0_function_field (k:A ring) N`)) (concl th)
    && not (is_forall (concl th)) && not (is_neg (concl th)) &&
    not (is_binary "int_lt" (concl th)))) THEN
  ABBREV_TAC `L = x0_function_field (k:A ring) N` THEN
  ABBREV_TAC `cc = laurent_const k ((red:B->A) a)` THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier L /\ cc IN u /\
    cc IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "cc"] THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub L (modular_jq (k:A ring)) cc IN u` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `L:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k:A ring)`] THEN
    ASM_SIMP_TAC[RING_SUB; INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN u` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `modular_jq (k:A ring) = ring_add L (ring_sub L (modular_jq k) cc) cc`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CUSPFIBRE_SUB_ADD_LEMMA THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `laurent_const (k:A ring)`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`]
   CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let X0NQ_SIDES_OVER_A_CUSP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) u.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ ~(q
       divides N) /\ curve_place (k,x0_function_field k N) (laurent_const
       k) u /\
   ~is_affine_geom_place k N u
   ==> (?c. curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) c /\ prolong_tuple_is_infty_side k k0 hq N q v
       red c /\ place_spec_reduce_fst k0 hq N q sp c = u) /\
       (?c. curve_place (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0) c /\ prolong_tuple_is_zero_side k k0 hq N q v
           red c /\ place_spec_reduce_snd k0 hq N q sp c = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_BETA_FIBRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0NQ_SPEC_CUSPIDAL_OF_NOT_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_ZERO_SIDE_OVER_CUSPIDAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:(((1->num)->B)#((1->num)->B)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `C:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    ASM_REWRITE_TAC[place_spec_reduce_snd]] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   ATKIN_LEHNER_BAR_PLACE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`; `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_INFTY_SIDE_ATKIN_LEHNER_OF_ZERO_SIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_EXCHANGES_LEGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `C:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_ATKIN_LEHNER_REDUCE_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC
   `IMAGE (atkin_lehner_bar (k0:B ring) hq N q)
          (C:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
  ASM_REWRITE_TAC[place_spec_reduce_snd]);;

the_interface := mg_x0model_cuspfibre_saved_interface;;
type_invention_error := mg_x0model_cuspfibre_saved_tie;;
