(* ========================================================================= *)
(* Finiteness of the Hecke degeneracy maps for p prime, and inertia          *)
(* degrees of places of the function field of X_0(M) over an                 *)
(* algebraically closed field.                                               *)
(*                                                                           *)
(* After FLT/modcurve_heckefinite.ml. Write F n for                          *)
(* modular_function_field_bar l h n, the base change to l of the full        *)
(* function field x0_function_field_full of X_0(n).                          *)
(* For p prime, modular polynomial data of level p exist                     *)
(* (MODULAR_POLYNOMIAL_DATA_NONEMPTY) and their integer coefficients are     *)
(* symmetric (MODULAR_POLYNOMIAL_DATA_CX_COEFF and                           *)
(* MODULAR_POLYNOMIAL_SYMMETRIC), so Phi(x,y) = Phi(y,x) over Q((q));        *)
(* hence both degeneracy maps hecke_alpha_bar and hecke_beta_bar from F n    *)
(* to F (n p) are finite and integral, and the inputs of the Hecke           *)
(* correspondences hold (hecke_inputs_along).                                *)
(* Over an algebraically closed field every place of the base change of      *)
(* the function field of X_0(M), M nonzero, has degree 1, so the inertia     *)
(* degree of a place along an algebraic map from the base change for N,      *)
(* fixing the constants, is 1 (CURVE_INERTIA_DEGREE_RATIONAL). No new        *)
(* constants.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := true;;

let modcurve_heckeprime_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Inertia degrees along maps of the base-changed function fields.           *)
(* ------------------------------------------------------------------------- *)

(* For k algebraically closed with a ring                                    *)
(* homomorphism h from Q, M nonzero, j an algebraic extension map from       *)
(* the base change of x0_function_field_full Q N to that for M, fixing       *)
(* the constants, and w a place of the target, the residue degree of w       *)
(* over its restriction along j is 1. Proof: w has degree 1                  *)
(* (CURVE_OVER_LAURENT_BASE_CHANGE_X0_FUNCTION_FIELD_FULL, CURVE_OVER_IMP,   *)
(* CURVE_PLACE_DEGREE_ALGCLOSED), CURVE_PLACE_RESTRICT, CURVE_PLACE_CONG     *)
(* and CURVE_INERTIA_DEGREE_RATIONAL.                                        *)
let LAURENT_BASE_CHANGE_X0_FULL_INERTIA_DEGREE_ONE = prove
 (`!(k:A ring) (h:real->A) N M j w.
        algebraically_closed_field k /\
        ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        algebraic_extension
         (laurent_base_change (rational_field,k) h
            (x0_function_field_full rational_field N),
          laurent_base_change (rational_field,k) h
            (x0_function_field_full rational_field M)) j /\
        (!c. c IN ring_carrier k
             ==> j(laurent_const k c) = laurent_const k c) /\
        curve_place (k,laurent_base_change (rational_field,k) h
                          (x0_function_field_full rational_field M))
                    (laurent_const k) w
        ==> residue_degree
             (subring_generated
               (laurent_base_change (rational_field,k) h
                 (x0_function_field_full rational_field N))
               {y | y IN ring_carrier
                          (laurent_base_change (rational_field,k) h
                            (x0_function_field_full rational_field N)) /\
                    j y IN w},
              subring_generated
               (laurent_base_change (rational_field,k) h
                 (x0_function_field_full rational_field M)) w) j
             {y | y IN w /\
                  (y = ring_0 (laurent_base_change (rational_field,k) h
                                (x0_function_field_full rational_field M)) \/
                   ~(ring_inv (laurent_base_change (rational_field,k) h
                                (x0_function_field_full rational_field M)) y
                     IN w))} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. field_extension
         (k:A ring,laurent_base_change (rational_field,k) (h:real->A)
                     (x0_function_field_full rational_field n))
         (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_RATIONAL_BASE_CHANGE;
                 X0_FULL_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k:A ring,laurent_base_change (rational_field,k) (h:real->A)
                           (x0_function_field_full rational_field M))
               (laurent_const k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_LAURENT_BASE_CHANGE_X0_FUNCTION_FIELD_FULL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> (j o laurent_const (k:A ring)) c = laurent_const k c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ETA_AX] o
              MATCH_MP CURVE_PLACE_CONG) THEN
  SUBGOAL_THEN
   `curve_place_degree
     (k:A ring,laurent_base_change (rational_field,k) (h:real->A)
                 (x0_function_field_full rational_field M))
     (laurent_const k) w = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place
     (k:A ring,laurent_base_change (rational_field,k) (h:real->A)
                 (x0_function_field_full rational_field N))
     (laurent_const k)
     {y | y IN ring_carrier
                (laurent_base_change (rational_field,k) (h:real->A)
                  (x0_function_field_full rational_field N)) /\
          j y IN (w:(((1->num)->A)#((1->num)->A)->bool)->bool)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `laurent_base_change (rational_field,k) (h:real->A)
                  (x0_function_field_full rational_field M)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_INERTIA_DEGREE_RATIONAL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
  ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Symmetry of the modular polynomial.                                       *)
(* ------------------------------------------------------------------------- *)

(* LAURENT_ZPOLY2_SWAP_OF_COEFF_SWAP: if c a b = c b a for all a, b then     *)
(* laurent_zpoly2 k c m x y = laurent_zpoly2 k c m y x for x, y in the       *)
(* Laurent field of a field k.                                               *)
let LAURENT_ZPOLY2_SWAP_OF_COEFF_SWAP = prove
 (`!(k:A ring) (c:num->num->int) m x y.
     field k /\ (!a b. c a b = c b a) /\
     x IN ring_carrier(laurent_field k) /\
     y IN ring_carrier(laurent_field k)
     ==> laurent_zpoly2 k c m x y = laurent_zpoly2 k c m y x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAURENT_ZPOLY2] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. laurent_const k (ring_of_int k ((c:num->num->int) a b)) IN
          ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_SUM; RING_MUL; RING_POW;
               FINITE_NUMSEG] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; FINITE_NUMSEG];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
      DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[SPECL [`b:num`; `a:num`] th]) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_OF_INT] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]);;

(* MODULAR_POLYNOMIAL_DATA_COEFF_SWAP: for N > 1 the coefficients of         *)
(* modular polynomial data of level N are symmetric                          *)
(* (MODULAR_POLYNOMIAL_DATA_CX_COEFF, MODULAR_POLYNOMIAL_SYMMETRIC).         *)
let MODULAR_POLYNOMIAL_DATA_COEFF_SWAP = prove
 (`!N (c:num->num->int) m.
     1 < N /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field N (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> !a b. c a b = c b a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_CX_COEFF) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 < N ==> ~(N = 0)`] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[int_eq; GSYM CX_INJ] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_POLYNOMIAL_SYMMETRIC THEN
  ASM_REWRITE_TAC[]);;

(* For p prime there are modular                                             *)
(* polynomial data c, m of level p with the swap symmetry Phi(x,y) =         *)
(* Phi(y,x) on Q((q)) (MODULAR_POLYNOMIAL_DATA_NONEMPTY and the two          *)
(* lemmas above).                                                            *)
let EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM = prove
 (`!p. prime p
       ==> ?(c:num->num->int) m.
             (!a b. m < a \/ m < b ==> c a b = &0) /\
             (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
             (!a b. dedekind_psi p < a ==> c a b = &0) /\
             laurent_zpoly2 rational_field c m (modular_jq rational_field)
              (laurent_qexpand rational_field p
                (modular_jq rational_field)) =
             ring_0 (laurent_field rational_field) /\
             (!x y. x IN ring_carrier(laurent_field rational_field) /\
                    y IN ring_carrier(laurent_field rational_field)
                    ==> laurent_zpoly2 rational_field c m x y =
                        laurent_zpoly2 rational_field c m y x)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->num->int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_ZPOLY2_SWAP_OF_COEFF_SWAP THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_COEFF_SWAP THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC);;

(* For p prime, j is integral over the subring of K((q)) generated by the    *)
(* constants and j(q^p), by the symmetric relation                           *)
(* (MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_OF_MUL with d = 1).                 *)
let MODULAR_JQ_INTEGRAL_ADJOIN_JQN_PRIME = prove
 (`!(k:A ring) p.
     field k /\ prime p
     ==> integral_element
          (subring_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             {laurent_qexpand k p (modular_jq k)}),
           laurent_field k) I
          (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {laurent_qexpand k p (modular_jq (k:A ring))}`;
    `p:num`; `c:num->num->int`; `m:num`; `1`]
   MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_OF_MUL) THEN
  ASM_SIMP_TAC[MODULAR_JQN_ONE; MULT_CLAUSES; IN_UNION; IN_INSERT;
               ARITH_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
              NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The degeneracy maps are finite for p prime.                               *)
(* ------------------------------------------------------------------------- *)

(* For p prime and n nonzero, F (n p) is a                                   *)
(* finite extension of F n along hecke_alpha_bar                             *)
(* (FINITE_ALONG_HECKE_ALPHA_BAR_OF_MODULAR_POLYNOMIAL_DATA,                 *)
(* MODULAR_POLYNOMIAL_DATA_NONEMPTY).                                        *)
let FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME = prove
 (`!(l:B ring) (h:real->B) p n.
     field l /\ ring_homomorphism(rational_field,l) h /\ prime p /\
     ~(n = 0)
     ==> finite_extension
          (modular_function_field_bar l h n,
           modular_function_field_bar l h (n * p))
          (hecke_alpha_bar l n p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; STRIP_TAC] THEN
  MATCH_MP_TAC FINITE_ALONG_HECKE_ALPHA_BAR_OF_MODULAR_POLYNOMIAL_DATA THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[]);;

(* The same along hecke_beta_bar                                             *)
(* (FINITE_ALONG_HECKE_BETA_BAR_OF_MODULAR_POLYNOMIAL_DATA and               *)
(* EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM).                                *)
let FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME = prove
 (`!(l:B ring) (h:real->B) p n.
     field l /\ ring_homomorphism(rational_field,l) h /\ prime p /\
     ~(n = 0)
     ==> finite_extension
          (modular_function_field_bar l h n,
           modular_function_field_bar l h (n * p))
          (hecke_beta_bar l n p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_ALONG_HECKE_BETA_BAR_OF_MODULAR_POLYNOMIAL_DATA THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[]);;

(* Hence hecke_alpha_bar is integral                                         *)
(* (hecke_alpha_bar_integral) for p prime                                    *)
(* (HECKE_ALPHA_BAR_INTEGRAL_OF_MODULAR_POLYNOMIAL_DATA).                    *)
let HECKE_ALPHA_BAR_INTEGRAL_OF_PRIME = prove
 (`!(l:B ring) (h:real->B) p n.
     field l /\ ring_homomorphism(rational_field,l) h /\ prime p /\
     ~(n = 0)
     ==> hecke_alpha_bar_integral l h n p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; STRIP_TAC] THEN
  MATCH_MP_TAC HECKE_ALPHA_BAR_INTEGRAL_OF_MODULAR_POLYNOMIAL_DATA THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[]);;

(* So is hecke_beta_bar                                                      *)
(* (hecke_beta_bar_integral)                                                 *)
(* (HECKE_BETA_BAR_INTEGRAL_OF_MODULAR_POLYNOMIAL_DATA and                   *)
(* EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM).                                *)
let HECKE_BETA_BAR_INTEGRAL_OF_PRIME = prove
 (`!(l:B ring) (h:real->B) p n.
     field l /\ ring_homomorphism(rational_field,l) h /\ prime p /\
     ~(n = 0)
     ==> hecke_beta_bar_integral l h n p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_BETA_BAR_INTEGRAL_OF_MODULAR_POLYNOMIAL_DATA THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inputs of the Hecke correspondences for p prime.                      *)
(* ------------------------------------------------------------------------- *)

(* For l a field with a homomorphism from Q,                                 *)
(* n nonzero and p prime, hecke_inputs_along l h n p: both degeneracy        *)
(* maps are finite and separable (characteristic 0,                          *)
(* SEPARABLE_EXTENSION_CHAR0), so the fundamental identity holds along       *)
(* hecke_beta_bar (CURVE_FUNDAMENTAL_IDENTITY_DEGREE) and principal          *)
(* divisors push forward to principal divisors along hecke_alpha_bar         *)
(* (CURVE_PRINCIPAL_DIVISORS_PUSHFORWARD).                                   *)
let HECKE_INPUTS_ALONG_OF_PRIME = prove
 (`!(l:B ring) (h:real->B) n p.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     prime p
     ==> hecke_inputs_along l h n p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. field_extension (l:B ring,modular_function_field_bar l h m)
                        (laurent_const l)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 X0_FULL_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_char (modular_function_field_bar l (h:real->B) m) = 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(ISPECL [`l:B ring`;
                         `modular_function_field_bar l (h:real->B) m`;
                         `laurent_const (l:B ring)`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
                SPEC `m:num`) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_beta_bar (l:B ring) n p) /\
    finite_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_alpha_bar (l:B ring) n p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME;
                 FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_beta_bar (l:B ring) n p) /\
    separable_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_alpha_bar (l:B ring) n p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_inputs_along] THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
               CURVE_FUNDAMENTAL_IDENTITY_DEGREE;
               CURVE_PRINCIPAL_DIVISORS_PUSHFORWARD]);;

(* The transposed inputs, with the roles of                                  *)
(* the two degeneracy maps exchanged: both are integral, F (n p) has         *)
(* principal divisors (CURVE_OVER_IMP), hecke_beta_bar is finite, the        *)
(* fundamental identity holds along hecke_alpha_bar and principal            *)
(* divisors push forward along hecke_beta_bar. Stated for any field l with a *)
(* homomorphism from Q.                                                      *)
let HECKE_INPUTS_ALL_TRANSPOSE = prove
 (`!(l:B ring) (h:real->B) n p.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     prime p
     ==> hecke_alpha_bar_integral l h n p /\
         hecke_beta_bar_integral l h n p /\
         curve_has_principal_divisors
          (l,modular_function_field_bar l h (n * p)) (laurent_const l) /\
         finite_extension
          (modular_function_field_bar l h n,
           modular_function_field_bar l h (n * p))
          (hecke_beta_bar l n p) /\
         (!v. curve_place (l,modular_function_field_bar l h n)
                          (laurent_const l) v
              ==> nsum
                   {w | curve_place
                         (l,modular_function_field_bar l h (n * p))
                         (hecke_alpha_bar l n p o laurent_const l) w /\
                        !x. x IN ring_carrier
                                  (modular_function_field_bar l h n)
                            ==> (hecke_alpha_bar l n p x IN w <=> x IN v)}
                   (\w. ramification_index
                         (subring_generated
                           (modular_function_field_bar l h n) v,
                          subring_generated
                           (modular_function_field_bar l h (n * p)) w)
                         (hecke_alpha_bar l n p)
                         {y | y IN w /\
                              (y = ring_0
                                    (modular_function_field_bar l h (n * p)) \/
                               ~(ring_inv
                                  (modular_function_field_bar l h (n * p)) y
                                 IN w))} *
                        curve_place_degree
                         (l,modular_function_field_bar l h (n * p))
                         (hecke_alpha_bar l n p o laurent_const l) w) =
                  extension_degree
                   (modular_function_field_bar l h n,
                    modular_function_field_bar l h (n * p))
                   (hecke_alpha_bar l n p) *
                  curve_place_degree (l,modular_function_field_bar l h n)
                   (laurent_const l) v) /\
         (!d. d IN curve_principal_divisors
                    (l,modular_function_field_bar l h (n * p))
                    (hecke_beta_bar l n p o laurent_const l)
              ==> curve_divisor_pushforward
                   (modular_function_field_bar l h n,
                    modular_function_field_bar l h (n * p))
                   (hecke_beta_bar l n p) d IN
                  curve_principal_divisors
                   (l,modular_function_field_bar l h n) (laurent_const l))`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `~(p:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. field_extension (l:B ring,modular_function_field_bar l h m)
                        (laurent_const l)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 X0_FULL_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_char (modular_function_field_bar l (h:real->B) m) = 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(ISPECL [`l:B ring`;
                         `modular_function_field_bar l (h:real->B) m`;
                         `laurent_const (l:B ring)`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
                SPEC `m:num`) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_beta_bar (l:B ring) n p) /\
    finite_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_alpha_bar (l:B ring) n p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME;
                 FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_beta_bar (l:B ring) n p) /\
    separable_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_alpha_bar (l:B ring) n p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_ALPHA_BAR_INTEGRAL_OF_PRIME;
               HECKE_BETA_BAR_INTEGRAL_OF_PRIME;
               CURVE_FUNDAMENTAL_IDENTITY_DEGREE;
               CURVE_PRINCIPAL_DIVISORS_PUSHFORWARD] THEN
  REWRITE_TAC[modular_function_field_bar] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n * p:num`]
    CURVE_OVER_LAURENT_BASE_CHANGE_X0_FUNCTION_FIELD_FULL) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN MESON_TAC[CURVE_OVER_IMP]);;

the_interface := modcurve_heckeprime_saved_interface;;
