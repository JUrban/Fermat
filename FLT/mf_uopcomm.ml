(* ========================================================================= *)
(* Commutation of the operators U_p, of U_q with T_p and of T_p with T_q     *)
(* for coprime p and q, and the closure of cusp forms for Gamma0 under U_q   *)
(* with a drop of level.                                                     *)
(*                                                                           *)
(* uop p k f (mf_level.ml) is the sum over j < p of f |[k] [1 j; 0 p] with   *)
(* the det^(k-1) slash (0 for p = 0), and for p <> 0 uop p k f plus Cx(&p)   *)
(* pow (k - 1) times f o fractional_linear (ring_mat2 (&p) (&0) (&0) (&1))   *)
(* is the form used in mf_arith.ml; for a prime p that is hecke p k f        *)
(* (HECKE_PRIME_UOP_DIAG below). The weight k is a num.                      *)
(*                                                                           *)
(* The last section gives the eigen-equation T_p f = c f of a form with T^1  *)
(* in its group as an identity of q-coefficients, a (n * p) + (if p divides  *)
(* n then p^(k-1) * a (n DIV p) else 0) = c a n, and the q-coefficients of   *)
(* T_p f; there 1 <= k.                                                      *)
(*                                                                           *)
(* GAMMA0_CHAR_LAW_UOP_ADD_DIAG and GAMMA1_LAW_UOP_ADD_DIAG, after           *)
(* HECKE_PRIME_UOP_DIAG: for a prime p not dividing a nonzero N and a        *)
(* Dirichlet character chi mod N, if modular_slash (&k) A f z =              *)
(* chi (num_of_int (A$2$2 rem &N)) * f z for A in Gamma0(N) and z in the     *)
(* upper half plane, then the same law holds for                             *)
(* uop p k f + chi p * Cx(&p) pow (k - 1) *                                  *)
(* f o fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)); and if             *)
(* modular_slash (&k) A f z = f z for A in Gamma1(N) and S in Gamma0(N) has  *)
(* S$2$2 == p (mod N), then uop p k f + Cx(&p) pow (k - 1) *                 *)
(* (modular_slash (&k) S f) o                                                *)
(* fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) has the same Gamma1(N)  *)
(* law. These are law-only forms: modular forms enter only through           *)
(* their slash laws on the upper half plane. Local lets:                     *)
(* HECKEW_CHAR_TERM_LAW, HECKEW_INVARIANT_CHAR_LAW                           *)
(* (law-only forms of mf_heckechar.ml's HECKEW_CHAR_TERM and                 *)
(* HECKEW_INVARIANT_CHAR) and HECKEW_PRIME_UOP_DIAG_CHAR; GAMMA1_TWIST_W,    *)
(* GAMMA1_TWIST_TERM and GAMMA1_TWIST_SUM (the twist by S on the             *)
(* hecke_matrices p terms with upper left entry <> 1).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 15 theorems of this file are kept.   *)

needs "FLT/mf_level.ml";;
needs "FLT/mf_leancore.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_arith.ml";;

let HECKE_PRIME_UOP_DIAG = prove
 (`!p k f z.
        prime p
        ==> hecke p k f z =
            uop p k f z +
            Cx(&p) pow (k - 1) *
                f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~((ring_mat2 (&p) (&0) (&0) (&1):mat2) IN upmats p)` ASSUME_TAC
  THENL
   [REWRITE_TAC[IN_UPMATS; MAT2_EQ; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hecke; uop; HNF_PRIME; VSUM_CLAUSES; FINITE_UPMATS] THEN
  REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2; int_of_num_th;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_POW_ONE;
              COMPLEX_INV_1; COMPLEX_MUL_LID] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* T_p eigen-equations and the q-coefficients of T_p.                        *)
(* ------------------------------------------------------------------------- *)

let QEXP1_UOP_ADD_DIAG = prove
 (`!p k f. ~(p = 0) /\ 1 <= k /\ qexp1 f
     ==> qexp1 (\z. uop p k f z +
                    Cx(&p) pow (k - 1) *
                        f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z))
                            /\
         !n. qcoefficient (&1)
               (\z. uop p k f z +
                    Cx(&p) pow (k - 1) *
                        f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z))
                            n =
             qcoefficient (&1) f (n * p) +
             (if p divides
              n then Cx(&p) pow (k - 1) * qcoefficient (&1) f (n DIV p)
              else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (uop p k f)` ASSUME_TAC THENL
   [REWRITE_TAC[qexp1] THEN ASM_SIMP_TAC[UOP_QCOEFF_QEXP1] THEN
    MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[qexp1];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1
      (\z. f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MOEBIUS_HECKE_DIAG_MATRIX; QEXP1_DILATE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`uop p k f`;
                 `\z.
                     (f:complex->complex)(fractional_linear
                         (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
                 `Cx(&1)`; `Cx(&p) pow (k - 1)`] QEXP1_LINEAR) THEN
  MP_TAC(ISPECL [`uop p k f`;
                 `\z.
                     (f:complex->complex)(fractional_linear
                         (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
                 `Cx(&1)`; `Cx(&p) pow (k - 1)`] QCOEFF_QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[UOP_QCOEFF_QEXP1; QCOEFF_COMP_HECKE_DIAG_MATRIX; qexpand] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[MULT_SYM]);;

let HECKE_PRIME_QCOEFF = prove
 (`!k G f p n.
     prime p /\ ring_mat2 (&1) (&1) (&0) (&1) IN G /\ modular_form k G f /\
         1 <= k
     ==> qcoefficient (&1) (hecke p k f) n =
         qcoefficient (&1) f (n * p) +
         (if p divides
          n then Cx(&p) pow (k - 1) * qcoefficient (&1) f (n DIV p)
          else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke p k f =
    (\z. uop p k f z +
         Cx(&p) pow (k - 1) *
             f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[HECKE_PRIME_UOP_DIAG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `f:complex->complex`] QEXP1_UOP_ADD_DIAG) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; QEXP1_MODULAR_FORM_TPOW]; SIMP_TAC[]]);;
