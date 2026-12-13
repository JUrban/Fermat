(* ========================================================================= *)
(* REFINE, the second antecedent of the rung at p (COHCARRIER_RUNG_AT_P), at *)
(* the instance of the anemic Hecke algebras of the levels N and N * p0:     *)
(* lemmas for the statement that a class of the image Wp (N * r) H0 of the   *)
(* parabolic classes of Gamma_0(N * r) on which the operators T_l - [c_l]    *)
(* (l outside S0, l not dividing N * r) and U_q (q^2 dividing N) are         *)
(* topologically nilpotent lies in the corner cs.                            *)
(*                                                                           *)
(* The corner is cut out by the conditions at all the generators of gl: the  *)
(* T_l, the U_q for every q dividing N and the diamond operators. At a prime *)
(* q that divides N exactly once the residual representation rbar is         *)
(* ramified, every newform of the class has q exactly once in its level,     *)
(* U_q is the sign a_q of the newform on the part of its system (ML_DSCALAR  *)
(* of FLT/ml_aut_mult.ml), and that sign is the same for all newforms        *)
(* of the class: the representation of a newform has a line fixed by the     *)
(* inertia group at q with the Frobenius elements acting on the quotient by  *)
(* a_q, the reduction of this line is the image of rbar(s) - 1 for an        *)
(* inertia element s with rbar(s) <> 1, and so the sign is fixed by rbar.    *)
(*                                                                           *)
(* Section 1: general lemmas (rings, matrices). Section 2: the Galois side   *)
(* of a system of the class: the reduction of a representation with the      *)
(* Frobenius traces of rbar is conjugate to rbar (MLRR_RESIDUAL_EQUIV), a    *)
(* prime at which rbar is ramified divides the level of the newform          *)
(* (MLRR_NEWFORM_LEVEL_RAMIFIED), the line at q (MLRR_ORDQ_LINE_RESIDUAL,    *)
(* MLRR_NEWFORM_SIGN_LINE) and the equality of the signs                     *)
(* (MLRR_SIGN_UNIQUE, MLRR_NEWFORM_SIGN_EQ). Section 3: a ring with an       *)
(* idempotent splitting acting on a module of classes (MLRR_SPLITTING_UNIT,  *)
(* MLRR_SPAN_KERNEL_TRANSFER). Section 4: the classes of a level L in a      *)
(* corner of the Hecke ring (MLRR_WP_STABLE, MLRR_TOML_NONZERO,              *)
(* MLRR_CORNER_TRANSFER, MLRR_WP_FIELD, MLRR_I_DEG_ONE_EIGEN).               *)
(*                                                                           *)
(* The representations at the points of the Hecke algebras are a theorem:    *)
(* MG_ES0_OF_G1_LEVEL of FLT/mg_es0_of_g1.ml. The                            *)
(* local shape at a prime dividing the level once is a theorem:              *)
(* MG_G5_ORDQ_SELF of FLT/mg_g5_ordq.ml (its ring on the type of the         *)
(* coefficient ring).                                                        *)
(*                                                                           *)
(* Needs lines with what the file cites:                                     *)
(* ml_p_refine_coh.ml (the lemmas MLRC_ on the classes Wp);                  *)
(* ml_p_points.ml (MLPT_LINE_MAP,                                            *)
(* MLPT_LINE_CONJUGATE, MLPT_LINE_VALUATION_DESCENT,                         *)
(* MLPT_RESIDUE_MAP_EMBEDDING); ml_aut_point.ml (MLPT_POINT_OF_NEWFORM);     *)
(* ml_aut_lift.ml (the lemmas MLLIFT_COEFF_MAP_ on the change of             *)
(* coefficients); ml_aut_raisecomb.ml (MLRCOMB_OP_SUBALGEBRA_INDUCT,         *)
(* _APPLY); mg_g5_ordq.ml (MG_G5_ORDQ_SELF); mg_es0_of_g1.ml (MG_ES0_OF_G1_  *)
(* LEVEL). No theorem of                                                     *)
(* cohcarriereigen.ml or of ml_aut_mult.ml is cited by name.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 31 theorems of this file are kept.  *)

(* Loading. The files do not pin their numeral priorities. The
   needs lines below stand in an order, and with calls of prioritize_<type>
   between them, such that a fresh load of this file reads every file of its
   closure under the priorities of a fresh load of the needs line that
   brings it (where that load has not yet met the complex numbers: the same
   order with complex last). Nine lines are for theorems cited in the text
   (named at the line); six lines, marked "order", are there for the order
   of the load only. *)

let ml_p_refine_sign_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* order: the first line of the load *)
needs "FLT/ml_p_refine_trace.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_p_refine_coh.ml *)
needs "FLT/cohrungp.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_p_refine_coh.ml *)
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* MLRC_WP_SUBMODULE, MLRC_WP_HECKE_T, MLRC_PARABOLIC_HOMS_ALT *)
needs "FLT/ml_p_refine_coh.ml";;
(* priorities for the next line: real, num, complex, int *)
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_inputs.ml *)
needs "Elliptic/freypkg.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_p_points.ml *)
needs "FLT/ml_inputs.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* MLPT_LINE_MAP, MLPT_LINE_CONJUGATE, MLPT_RESIDUE_MAP_EMBEDDING *)
needs "FLT/ml_p_points.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_point.ml *)
needs "FLT/coheigenclass.ml";;
(* priorities for the next line: real, num, complex, int *)
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* ML_DICT_P, MLPT_POINT_OF_NEWFORM *)
needs "FLT/ml_aut_point.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* COHCARRIER_HECKEDATA_EXISTS_EIGENVECTOR_H1_OF_TOML_NE_ZERO *)
needs "FLT/cohbasechange.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* MLLIFT_COEFF_MAP_IN_H1, MLLIFT_COEFF_MAP_SMUL, MLLIFT_COEFF_MAP_HECKE_T *)
needs "FLT/ml_aut_lift.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* MLRCOMB_OP_SUBALGEBRA_INDUCT, MLRCOMB_OP_SUBALGEBRA_APPLY *)
needs "FLT/ml_aut_raisecomb.ml";;
(* priorities for the next line: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
(* ML_DSCALAR *)
needs "FLT/ml_aut_mult.ml";;
type_invention_error := false;;
(* MG_G5_ORDQ_SELF *)
needs "FLT/mg_g5_ordq.ml";;
type_invention_error := false;;
(* MG_ES0_OF_G1_LEVEL *)
needs "FLT/mg_es0_of_g1.ml";;
type_invention_error := true;;

let ml_p_refine_sign_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. Rings and matrices.                                            *)
(* ========================================================================= *)

(* A ring homomorphism from a field to a nontrivial ring is injective, and   *)
(* so is the map of matrices that it induces.                                *)

let MLRR_FIELD_HOMOMORPHISM_INJECTIVE = prove
 (`!(r:A ring) (r':B ring) f x y.
        field r /\ ~(ring_1 r' = ring_0 r') /\
        ring_homomorphism(r,r') f /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ f x = f y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`;
                 `ring_sub r x y:A`] MLPT_FIELD_HOMOMORPHISM_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;

let MLRR_MATRIX_MAP_INJECTIVE = prove
 (`!(r:A ring) (r':B ring) f (m1:A^N^M) (m2:A^N^M).
        field r /\ ~(ring_1 r' = ring_0 r') /\
        ring_homomorphism(r,r') f /\
        ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_map f m1 = ring_matrix_map f m2
        ==> m1 = m2`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC MLRR_FIELD_HOMOMORPHISM_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `r':B ring`; `f:A->B`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ring_matrix (r:A ring) (m1:A^N^M)` THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_matrix (r:A ring) (m2:A^N^M)` THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:B^N^M. m$i$j` o
      check (is_eq o concl)) THEN
    BETA_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]]);;

(* ========================================================================= *)
(* Section 2. The Galois side of a system of the class of rbar.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The reduction of an adic representation rb over b modulo the maximal      *)
(* ideal jb is conjugate to (the base change along em of) an absolutely      *)
(* irreducible residual representation rbar with the same traces and         *)
(* determinants at the Frobenius elements outside a finite set of primes     *)
(* (GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND).                          *)
(* ------------------------------------------------------------------------- *)

let MLRR_RESIDUAL_EQUIV = prove
 (`!(k:A ring) (b:C ring) jb (rb:(A->A)->C^2^2) (kf:K ring)
    (rbar:(A->A)->K^2^2) (em:K->C->bool) sx.
     qbar_setting k /\ maximal_ideal b jb /\
     galois_rep_adic (subfield_generated k {},k) I b jb rb /\
     residual_galois_rep (subfield_generated k {},k) I kf rbar /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
       rbar /\
     ring_homomorphism(kf,quotient_ring b jb) em /\
     FINITE sx /\
     (!l v m sg.
          prime l /\ ~(l IN sx) /\ valuation_lies_over k (v,m) l /\
          is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
          ==> ring_coset b jb (ring_matrix_trace b (rb sg)) =
              em(ring_matrix_trace kf (rbar sg)) /\
              ring_coset b jb (ring_matrix_det b (rb sg)) =
              em(ring_matrix_det kf (rbar sg)))
     ==> galois_rep_equiv (subfield_generated k {},k) I
           (quotient_ring b jb)
           (\s. ring_matrix_map (ring_coset b jb) (rb s))
           (\s. ring_matrix_map em (rbar s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "tr" o check (is_forall o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [galois_rep_adic])
  THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:C ring,quotient_ring b jb) (ring_coset b jb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `b:C ring`;
    `jb:C->bool`; `rb:(A->A)->C^2^2`] GALOIS_REP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `kf:K ring`;
    `quotient_ring (b:C ring) jb`; `em:K->C->bool`; `rbar:(A->A)->K^2^2`]
   RESIDUAL_GALOIS_REP_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `kf:K ring`;
    `quotient_ring (b:C ring) jb`; `em:K->C->bool`; `rbar:(A->A)->K^2^2`]
   GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; DISCH_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
  EXISTS_TAC `sx:num->bool` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (kf:K ring) ((rbar:(A->A)->K^2^2) t) /\
    ring_matrix (b:C ring) ((rb:(A->A)->C^2^2) t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_CHARPOLY_EQ_2 o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THENL
     [EXISTS_TAC `kf:K ring`; EXISTS_TAC `b:C ring`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (b:C ring) jb`;
                 `em:K->C->bool`; `(rbar:(A->A)->K^2^2) t`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (b:C ring) jb`;
                 `em:K->C->bool`; `(rbar:(A->A)->K^2^2) t`]
    RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL [`b:C ring`; `quotient_ring (b:C ring) jb`;
                 `ring_coset (b:C ring) jb`; `(rb:(A->A)->C^2^2) t`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`b:C ring`; `quotient_ring (b:C ring) jb`;
                 `ring_coset (b:C ring) jb`; `(rb:(A->A)->C^2^2) t`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  USE_THEN "tr" (MP_TAC o SPECL
   [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If rb is unramified at q, so is rbar: on an inertia element the conjugate *)
(* of the reduction of rb is the identity, and em is injective.              *)
(* ------------------------------------------------------------------------- *)

let MLRR_UNRAMIFIED_RESIDUAL = prove
 (`!(k:A ring) (b:C ring) jb (rb:(A->A)->C^2^2) (kf:K ring)
    (rbar:(A->A)->K^2^2) (em:K->C->bool) sx q.
     qbar_setting k /\ maximal_ideal b jb /\
     galois_rep_adic (subfield_generated k {},k) I b jb rb /\
     residual_galois_rep (subfield_generated k {},k) I kf rbar /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
       rbar /\
     ring_homomorphism(kf,quotient_ring b jb) em /\
     FINITE sx /\
     (!l v m sg.
          prime l /\ ~(l IN sx) /\ valuation_lies_over k (v,m) l /\
          is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
          ==> ring_coset b jb (ring_matrix_trace b (rb sg)) =
              em(ring_matrix_trace kf (rbar sg)) /\
              ring_coset b jb (ring_matrix_det b (rb sg)) =
              em(ring_matrix_det kf (rbar sg))) /\
     galois_rep_unramified_at (subfield_generated k {},k) I
       (general_linear_group b) rb q
     ==> galois_rep_unramified_at (subfield_generated k {},k) I
           (general_linear_group kf) rbar q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `b:C ring`; `jb:C->bool`; `rb:(A->A)->C^2^2`; `kf:K ring`;
    `rbar:(A->A)->K^2^2`; `em:K->C->bool`; `sx:num->bool`]
   MLRR_RESIDUAL_EQUIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_equiv] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(C->bool)^2^2` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM])
   (LABEL_TAC "cj"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:C ring,quotient_ring b jb) (ring_coset b jb) /\
    field (quotient_ring (b:C ring) jb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `s:A->A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `s:A->A`] o
    GEN_REWRITE_RULE I [galois_rep_unramified_at]) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`kf:K ring`; `quotient_ring (b:C ring) jb`; `em:K->C->bool`]
   MLRR_MATRIX_MAP_INJECTIVE) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_MATRIX_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cj" (MP_TAC o SPEC `s:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[
    MATCH_MP RING_MATRIX_MAP_1 (ASSUME
     `ring_homomorphism(b:C ring,quotient_ring b jb) (ring_coset b jb)`);
    MATCH_MP RING_MATRIX_MAP_1 (ASSUME
     `ring_homomorphism(kf,quotient_ring b jb) (em:K->C->bool)`)] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_INV] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_RINV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The representation of a newform at a prime q that divides its level       *)
(* exactly once (MG_G5_ORDQ_SELF of FLT/mg_g5_ordq.ml), in residual          *)
(* form: MLRR_ORDQ_LINE_RESIDUAL. It gives rb over a DVR b over O with a     *)
(* line;                                                                     *)
(* modulo the maximal ideal jb this is a line for rb mod jb (MLPT_LINE_MAP); *)
(* em o rbar is conjugate to rb mod jb (MLRR_RESIDUAL_EQUIV); the line goes  *)
(* over to em o rbar (MLPT_LINE_CONJUGATE) and descends to kf                *)
(* (MLPT_LINE_VALUATION_DESCENT), because the inertia element s0 does not    *)
(* act trivially. This is the analogue at q of ML_NEWFORM_MULT_LINE_RESIDUAL *)
(* of FLT/ml_p_split.ml, with the same steps. The ring b of                  *)
(* MG_G5_ORDQ_SELF stands on the type of O.                                  *)
(* ------------------------------------------------------------------------- *)

let mlrr_ordq_line_tm =
 `!(k:A ring) M (f:complex->complex) lam sx (O:B ring) j
   (iota:complex->B) (kf:K ring) pl q v m (rbar:(A->A)->K^2^2) s0.
     qbar_setting k /\ ~(M = 0) /\ newform M 2 f /\
     qcoefficient (&1) f 1 = Cx(&1) /\ prime lam /\ FINITE sx /\
     DVR O /\ maximal_ideal O j /\ adically_complete O j /\
     FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
     ring_of_num O lam IN j /\
     ring_homomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f l | prime l /\ ~(l divides M) /\ ~(l IN sx)},O)
      iota /\
     prime q /\ ~(q = lam) /\ q divides M /\ ~(q EXP 2 divides M) /\
     valuation_lies_over k (v,m) q /\
     residue_map (O,kf) pl /\
     residual_galois_rep (subfield_generated k {},k) I kf rbar /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
       rbar /\
     (!l v' m' sg.
          prime l /\ ~(l divides M) /\ ~(l IN sx) /\ ~(l = lam) /\
          valuation_lies_over k (v',m') l /\
          is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
          ==> ring_matrix_trace kf (rbar sg) =
              pl(iota(qcoefficient (&1) f l)) /\
              ring_matrix_det kf (rbar sg) = ring_of_num kf l) /\
     s0 IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) m) /\
     ~(rbar s0 = ring_matrix_1 kf)
     ==> ?(P:K^2^2) ep.
           ((qcoefficient (&1) f q = Cx(&1) /\ ep = ring_1 kf) \/
            (qcoefficient (&1) f q = --Cx(&1) /\ ep = ring_neg kf (ring_1 kf)))
                /\
           ring_matrix kf P /\ ring_unit kf (ring_matrix_det kf P) /\
           (!sg x. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
                   ring_vector kf x
                   ==> ((lambda i. ring_sub kf
                           (ring_matrix_vector_mul kf (rbar sg) x$i)
                           (x$i)):K^2) IN
                       ring_vector_line kf (lambda i. P$i$1)) /\
           (!sg x. is_frobenius_at (subfield_generated k {},k) I
                     (v,m) q sg /\
                   ring_vector kf x
                   ==> ((lambda i. ring_sub kf
                           (ring_matrix_vector_mul kf (rbar sg) x$i)
                           (ring_mul kf ep (x$i))):K^2) IN
                       ring_vector_line kf (lambda i. P$i$1))`;;

let MLRR_ORDQ_LINE_RESIDUAL = prove
 (mlrr_ordq_line_tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "trk" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  (* 1 the representation rb over b with its line *)
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`] MG_G5_ORDQ_SELF) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`M:num`; `f:complex->complex`; `lam:num`; `sx:num->bool`;
    `j:B->bool`; `iota:complex->B`; `q:num`; `v:A->bool`; `m:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B ring` (X_CHOOSE_THEN `hh:B->B`
   (X_CHOOSE_THEN `jb:B->bool` (X_CHOOSE_THEN `rb:(A->A)->B^2^2`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "trb" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `rb:(A->A)->B^2^2`)) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Pb:B^2^2` (X_CHOOSE_THEN `eb:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "sign") STRIP_ASSUME_TAC)) o
   check (is_exists o concl)) THEN
  (* 2 ring facts; the quotient map of b; eb lies in b *)
  SUBGOAL_THEN
   `local_ring (O:B ring) /\ PID (b:B ring) /\ local_ring b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN MP_TAC(ASSUME `DVR (b:B ring)`) THEN
    REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (b:B ring) jb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [galois_rep_adic])
  THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:B ring,quotient_ring b jb) (ring_coset b jb) /\
    field (quotient_ring (b:B ring) jb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(eb:B) IN ring_carrier b` ASSUME_TAC THENL
   [USE_THEN "sign" (DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2)) THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  (* 3 the embedding em of kf into b/jb *)
  MP_TAC(ISPECL
   [`O:B ring`; `kf:K ring`; `pl:B->K`; `b:B ring`; `jb:B->bool`; `hh:B->B`]
   MLPT_RESIDUE_MAP_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:K->B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "emh") (LABEL_TAC "emi")))) THEN
  (* 4 rb mod jb is conjugate to em o rbar *)
  MP_TAC(ISPECL
   [`k:A ring`; `b:B ring`; `jb:B->bool`; `rb:(A->A)->B^2^2`; `kf:K ring`;
    `rbar:(A->A)->K^2^2`; `em:K->B->bool`;
    `(sx:num->bool) UNION {l | l divides M} UNION {lam}`]
   MLRR_RESIDUAL_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; FINITE_SING] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v':A->bool`; `m':A->bool`; `t:A->A`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_SING; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    USE_THEN "trk" (MP_TAC o SPECL
     [`l:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`l:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(b:B ring,quotient_ring b jb) (ring_coset b jb)`)]
    THEN CONV_TAC SYM_CONV THEN USE_THEN "emh" MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `subring_generated complex_ring
        {qcoefficient (&1) (f:complex->complex) l' | l' |
         prime l' /\ ~(l' divides M) /\ ~(l' IN sx)}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_equiv] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:(B->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "cj2"))) THEN
  (* 5 the line of rb modulo jb *)
  MP_TAC(ISPECL
   [`b:B ring`; `quotient_ring (b:B ring) jb`; `ring_coset (b:B ring) jb`;
    `rb:(A->A)->B^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) q s}`;
    `eb:B`; `Pb:B^2^2`] MLPT_LINE_MAP) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `rb:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `q:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  (* 6 the sign ep over kf, with em ep = eb mod jb *)
  SUBGOAL_THEN
   `?ep. ep IN ring_carrier kf /\
         (em:K->B->bool) ep = ring_coset b jb (eb:B) /\
         ((qcoefficient (&1) f q = Cx(&1) /\ ep = ring_1 kf) \/
          (qcoefficient (&1) f q = --Cx(&1) /\ ep = ring_neg kf (ring_1 kf)))`
  (X_CHOOSE_THEN `ep:K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "signk")))) THENL
   [USE_THEN "sign" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_1 kf:K` THEN
      ASM_REWRITE_TAC[RING_1;
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(b:B ring,quotient_ring b jb)
            (ring_coset b jb)`)];
      EXISTS_TAC `ring_neg kf (ring_1 kf):K` THEN
      ASM_SIMP_TAC[RING_NEG; RING_1;
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(b:B ring,quotient_ring b jb)
            (ring_coset b jb)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(b:B ring,quotient_ring b jb)
            (ring_coset b jb)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(em:K->B->bool) ep IN ring_carrier (quotient_ring b jb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 7 the line of em o rbar over b/jb *)
  MP_TAC(BETA_RULE(ISPECL
   [`quotient_ring (b:B ring) jb`; `c2:(B->bool)^2^2`;
    `\s:A->A. ring_matrix_map (ring_coset (b:B ring) jb)
               ((rb:(A->A)->B^2^2) s)`;
    `\s:A->A. ring_matrix_map (em:K->B->bool) ((rbar:(A->A)->K^2^2) s)`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) q s}`;
    `(em:K->B->bool) ep`;
    `ring_matrix_map (ring_coset (b:B ring) jb) (Pb:B^2^2)`]
   MLPT_LINE_CONJUGATE)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `rb:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `q:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:B ring` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cj2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REMOVE_THEN "cj2" (K ALL_TAC) THEN STRIP_TAC] THEN
  (* 8 the descent to kf *)
  SUBGOAL_THEN
   `valuation_ring (kf:K ring) /\
    integral_domain (quotient_ring (b:B ring) jb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MLPT_FIELD_IMP_VALUATION_RING;
      MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`kf:K ring`; `quotient_ring (b:B ring) jb`; `em:K->B->bool`;
    `rbar:(A->A)->K^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) q s}`;
    `s0:A->A`; `ep:K`;
    `ring_matrix_mul (quotient_ring (b:B ring) jb) (c2:(B->bool)^2^2)
       (ring_matrix_map (ring_coset b jb) (Pb:B^2^2))`]
   MLPT_LINE_VALUATION_DESCENT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `kf:K ring`; `rbar:(A->A)->K^2^2`;
                   `v:A->bool`; `m:A->bool`; `q:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:K^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P0:K^2^2`; `ep:K`] THEN
  USE_THEN "signk" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sign is fixed by the representation: two lines of one representation  *)
(* over a field in which 1 <> -1, on whose quotients a matrix m0 <> 1 acts   *)
(* trivially and a matrix mf acts by the scalars e1' and e2', have e1' =     *)
(* e2': the image of m0 - 1 is in both lines, so they are equal.             *)
(* The algebra, for the entries (MLRR_SIGN_CORE): c1 (v11,v12) = c2          *)
(* (v21,v22) = (u1,u2) <> 0 and the entries of mf - d1, mf - d2 on the two   *)
(* basis vectors as multiples of the two lines.                              *)
(* ------------------------------------------------------------------------- *)

let MLRR_SIGN_CORE = INTEGRAL_DOMAIN_RULE
 `!r u1 u2 v11 v12 v21 v22 c1 c2 a1 a2 b1 b2 d1 d2 x11 x21 x12 x22:A.
     integral_domain r /\
     u1 IN ring_carrier r /\ u2 IN ring_carrier r /\
     v11 IN ring_carrier r /\ v12 IN ring_carrier r /\
     v21 IN ring_carrier r /\ v22 IN ring_carrier r /\
     c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
     b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
     d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
     x11 IN ring_carrier r /\ x21 IN ring_carrier r /\
     x12 IN ring_carrier r /\ x22 IN ring_carrier r /\
     u1 = ring_mul r c1 v11 /\ u2 = ring_mul r c1 v12 /\
     u1 = ring_mul r c2 v21 /\ u2 = ring_mul r c2 v22 /\
     ~(u1 = ring_0 r /\ u2 = ring_0 r) /\
     ring_sub r x11 (ring_mul r d1 (ring_1 r)) = ring_mul r a1 v11 /\
     ring_sub r x21 (ring_mul r d1 (ring_0 r)) = ring_mul r a1 v12 /\
     ring_sub r x11 (ring_mul r d2 (ring_1 r)) = ring_mul r b1 v21 /\
     ring_sub r x21 (ring_mul r d2 (ring_0 r)) = ring_mul r b1 v22 /\
     ring_sub r x12 (ring_mul r d1 (ring_0 r)) = ring_mul r a2 v11 /\
     ring_sub r x22 (ring_mul r d1 (ring_1 r)) = ring_mul r a2 v12 /\
     ring_sub r x12 (ring_mul r d2 (ring_0 r)) = ring_mul r b2 v21 /\
     ring_sub r x22 (ring_mul r d2 (ring_1 r)) = ring_mul r b2 v22
     ==> d1 = d2`;;

(* The entries of the column j of a matrix, from a line condition at the     *)
(* basis vector j (h is the identity, or the multiplication by a scalar).    *)

let MLRR_LINE_COMPONENTS = prove
 (`!(r:A ring) (mx:A^2^2) (P:A^2^2) (h:A->A) j.
     ring_matrix r mx /\ (j = 1 \/ j = 2) /\
     ((lambda i. ring_sub r
         (ring_matrix_vector_mul r mx (ring_vector_basis r j:A^2)$i)
         (h ((ring_vector_basis r j:A^2)$i))):A^2) IN
     ring_vector_line r (lambda i. P$i$1)
     ==> ?c. c IN ring_carrier r /\
             ring_sub r (mx$1$j)
                        (h (if 1 = j then ring_1 r else ring_0 r)) =
             ring_mul r c (P$1$1) /\
             ring_sub r (mx$2$j)
                        (h (if 2 = j then ring_1 r else ring_0 r)) =
             ring_mul r c (P$2$1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; DIMINDEX_2; ARITH;
               ring_vector_basis; LAMBDA_BETA]);;

let MLRR_SIGN_UNIQUE = prove
 (`!(kf:K ring) (m0:K^2^2) (mf:K^2^2) (P1:K^2^2) e1' (P2:K^2^2) e2'.
     field kf /\ ring_matrix kf m0 /\ ring_matrix kf mf /\
     ~(m0 = ring_matrix_1 kf) /\
     ring_matrix kf P1 /\ ring_matrix kf P2 /\
     e1' IN ring_carrier kf /\ e2' IN ring_carrier kf /\
     (!x. ring_vector kf x
          ==> ((lambda i. ring_sub kf (ring_matrix_vector_mul kf m0 x$i)
                            (x$i)):K^2) IN
              ring_vector_line kf (lambda i. P1$i$1)) /\
     (!x. ring_vector kf x
          ==> ((lambda i. ring_sub kf (ring_matrix_vector_mul kf m0 x$i)
                            (x$i)):K^2) IN
              ring_vector_line kf (lambda i. P2$i$1)) /\
     (!x. ring_vector kf x
          ==> ((lambda i. ring_sub kf (ring_matrix_vector_mul kf mf x$i)
                            (ring_mul kf e1' (x$i))):K^2) IN
              ring_vector_line kf (lambda i. P1$i$1)) /\
     (!x. ring_vector kf x
          ==> ((lambda i. ring_sub kf (ring_matrix_vector_mul kf mf x$i)
                            (ring_mul kf e2' (x$i))):K^2) IN
              ring_vector_line kf (lambda i. P2$i$1))
     ==> e1' = e2'`,
  let comp (mx,pm,h,jt,cv) : tactic =
    MP_TAC(REWRITE_RULE[ARITH] (BETA_RULE(ISPECL
      [`kf:K ring`; mx; pm; h; jt] MLRR_LINE_COMPONENTS))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS];
      DISCH_THEN(X_CHOOSE_THEN cv STRIP_ASSUME_TAC)] in
  let fin jt : tactic =
    let d1,d2 = if jt = `1` then `ring_1 (kf:K ring)`,`ring_0 (kf:K ring)`
                else `ring_0 (kf:K ring)`,`ring_1 (kf:K ring)` in
    let u1 = vsubst [jt,`jx:num`; d1,`dx:K`]
               `ring_sub (kf:K ring) ((m0:K^2^2)$1$jx) dx`
    and u2 = vsubst [jt,`jx:num`; d2,`dx:K`]
               `ring_sub (kf:K ring) ((m0:K^2^2)$2$jx) dx` in
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH]) THEN
    comp (`m0:K^2^2`,`P1:K^2^2`,`\y:K. y`,jt,`c1:K`) THEN
    comp (`m0:K^2^2`,`P2:K^2^2`,`\y:K. y`,jt,`c2:K`) THEN
    comp (`mf:K^2^2`,`P1:K^2^2`,`\y:K. ring_mul kf e1' y`,`1`,`a1:K`) THEN
    comp (`mf:K^2^2`,`P2:K^2^2`,`\y:K. ring_mul kf e2' y`,`1`,`b1:K`) THEN
    comp (`mf:K^2^2`,`P1:K^2^2`,`\y:K. ring_mul kf e1' y`,`2`,`a2:K`) THEN
    comp (`mf:K^2^2`,`P2:K^2^2`,`\y:K. ring_mul kf e2' y`,`2`,`b2:K`) THEN
    MP_TAC(ISPECL
     [`kf:K ring`; u1; u2;
      `(P1:K^2^2)$1$1`; `(P1:K^2^2)$2$1`; `(P2:K^2^2)$1$1`;
      `(P2:K^2^2)$2$1`; `c1:K`; `c2:K`; `a1:K`; `a2:K`; `b1:K`; `b2:K`;
      `e1':K`; `e2':K`; `(mf:K^2^2)$1$1`; `(mf:K^2^2)$2$1`;
      `(mf:K^2^2)$1$2`; `(mf:K^2^2)$2$2`] MLRR_SIGN_CORE) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_0; RING_1] THEN
        NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_conj(rand(concl th)))) THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> ~p ==> ~q`) THEN
    BINOP_TAC THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
    ASM_REWRITE_TAC[RING_0; RING_1] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(m0:K^2^2)$1$1 IN ring_carrier kf /\ m0$1$2 IN ring_carrier kf /\
    m0$2$1 IN ring_carrier kf /\ m0$2$2 IN ring_carrier kf /\
    (mf:K^2^2)$1$1 IN ring_carrier kf /\ mf$1$2 IN ring_carrier kf /\
    mf$2$1 IN ring_carrier kf /\ mf$2$2 IN ring_carrier kf /\
    (P1:K^2^2)$1$1 IN ring_carrier kf /\ P1$2$1 IN ring_carrier kf /\
    (P2:K^2^2)$1$1 IN ring_carrier kf /\ P2$2$1 IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
    REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. (j = 1 \/ j = 2) /\
        ~((m0:K^2^2)$1$j = (if 1 = j then ring_1 kf else ring_0 kf) /\
          m0$2$j = (if 2 = j then ring_1 kf else ring_0 kf))`
  MP_TAC THENL
   [UNDISCH_TAC `~((m0:K^2^2) = ring_matrix_1 kf)` THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MATRIX_1_COMPONENT;
             ARITH] THEN
    DISCH_TAC THEN
    ASM_CASES_TAC
     `(m0:K^2^2)$1$1 = ring_1 kf /\ m0$2$1 = ring_0 kf` THENL
     [EXISTS_TAC `2` THEN REWRITE_TAC[ARITH] THEN ASM_SMT_TAC[];
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (fun th ->
    ASSUME_TAC(CONJUNCT2 th) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (CONJUNCT1 th))) THENL
   [fin `1`; fin `2`]);;

(* ------------------------------------------------------------------------- *)
(* A prime q <> lam at which rbar is ramified divides the level M0 of every  *)
(* newform of the class. The representations at the points of the Hecke      *)
(* algebras (MG_ES0_OF_G1_LEVEL of FLT/mg_es0_of_g1.ml) are                  *)
(* used at the level M0 of the newform and the set lam INSERT sp             *)
(* (finite, with lam and the primes of M0: no hypothesis "lam IN sp" is      *)
(* needed), at the point of the Hecke algebra away from lam INSERT sp that   *)
(* the restriction of e gives; there the theorem gives a representation with *)
(* the Frobenius traces of the newform that is unramified outside M0 * lam;  *)
(* then MLRR_UNRAMIFIED_RESIDUAL.                                            *)
(* The class condition: emA(tr rbar(Frob_l)) = e(a_l(f0)) modulo jA for the  *)
(* primes l outside the finite sets sx and sp, not dividing M0.              *)
(* ------------------------------------------------------------------------- *)

let MLRR_RESIDUE_MAP_COSET = prove
 (`!(r:A ring) j.
        local_ring r /\ maximal_ideal r j
        ==> residue_map (r,quotient_ring r j) (ring_coset r j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[residue_map; RING_EPIMORPHISM_RING_COSET;
               RING_KERNEL_RING_COSET] THEN
  ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]);;

let mlrr_newform_level_ramified_tm =
  `!(k:Q ring) lam (kf:K ring) (rbar:(Q->Q)->K^2^2) (Ap:P ring) jA
     (emA:K->P->bool) M0 (f0:complex->complex) sp (e:complex->P) sx q.
      qbar_setting k /\ prime lam /\
      residual_galois_rep (subfield_generated k {},k) I kf rbar /\
      galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
        rbar /\
      DVR Ap /\ maximal_ideal Ap jA /\ adically_complete Ap jA /\
      FINITE(ring_carrier(quotient_ring Ap jA)) /\ ring_char Ap = 0 /\
      ring_of_num Ap lam IN jA /\
      ring_homomorphism(kf,quotient_ring Ap jA) emA /\
      ~(M0 = 0) /\ FINITE sp /\
      (!q'. prime q' /\ q' divides M0 ==> q' IN sp) /\
      gamma0_normalized_eigenform M0 2 f0 /\
      ring_homomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\
          ~(l IN sp)},Ap)
       e /\
      FINITE sx /\
      (!l v m sg.
           prime l /\ ~(l IN sx) /\ ~(l IN sp) /\ ~(l divides M0) /\
           valuation_lies_over k (v,m) l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
           ==> emA(ring_matrix_trace kf (rbar sg)) =
               ring_coset Ap jA (e(qcoefficient (&1) f0 l)) /\
               ring_matrix_det kf (rbar sg) = ring_of_num kf l) /\
      prime q /\ ~(q = lam) /\
      ~galois_rep_unramified_at (subfield_generated k {},k) I
         (general_linear_group kf) rbar q
      ==> q divides M0`;;

let MLRR_NEWFORM_LEVEL_RAMIFIED = prove
 (mlrr_newform_level_ramified_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "trk" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  (* 1 the point of the Hecke algebra of level M0 away from lam INSERT sp *)
  SUBGOAL_THEN
   `!q'. prime q' /\ q' divides M0 ==> q' IN (lam:num) INSERT sp`
  ASSUME_TAC THENL
   [X_GEN_TAC `q':num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `q':num` (ASSUME
     `!q'. prime q' /\ q' divides M0 ==> q' IN (sp:num->bool)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_INSERT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) (f0:complex->complex) l | l |
        prime l /\ ~(l divides M0) /\ ~(l IN (lam:num) INSERT sp)},
      Ap:P ring)
     (e:complex->P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ]
         MLPT_RING_HOMOMORPHISM_SUBRING_GENERATED_MONO)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_INSERT; DE_MORGAN_THM] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M0:num`; `M0:num`; `(lam:num) INSERT sp`; `Ap:P ring`;
    `f0:complex->complex`; `e:complex->P`] MLPT_POINT_OF_NEWFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((complex->complex)->complex->complex)->P`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))) THEN
  (* 2 its representation, unramified at q: MG_ES0_OF_G1_LEVEL at the pair  *)
  (* (M0, lam INSERT sp), with its conditions                               *)
  MP_TAC(ISPECL
   [`k:Q ring`; `M0:num`; `(lam:num) INSERT sp`; `lam:num`]
   MG_ES0_OF_G1_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT] THEN REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`Ap:P ring`; `jA:P->bool`;
    `\l:num. (x:((complex->complex)->complex->complex)->P)
             (heckerest M0 (hecke l 2))`;
    `x:((complex->complex)->complex->complex)->P`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->P) ring` (X_CHOOSE_THEN `hh:P->(num->P)`
   (X_CHOOSE_THEN `jb:(num->P)->bool` (X_CHOOSE_THEN `rb:(Q->Q)->(num->P)^2^2`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "trb" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `rb:(Q->Q)->(num->P)^2^2`)) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `rb:(Q->Q)->(num->P)^2^2`)) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "galois_rep_unramified_at")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* 3 the residue fields: ebr from Ap/jA to b/jb, and em = ebr o emA *)
  SUBGOAL_THEN `local_ring (Ap:P ring) /\ local_ring (b:(num->P) ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (Ap:P ring)`) THEN
    MP_TAC(ASSUME `DVR (b:(num->P) ring)`) THEN
    REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (b:(num->P) ring) jb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:(num->P) ring,quotient_ring b jb) (ring_coset b jb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Ap:P ring`; `quotient_ring (Ap:P ring) jA`; `ring_coset (Ap:P ring) jA`;
    `b:(num->P) ring`; `jb:(num->P)->bool`; `hh:P->(num->P)`]
   MLPT_RESIDUE_MAP_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLRR_RESIDUE_MAP_COSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ebr:(P->bool)->(num->P)->bool` (CONJUNCTS_THEN2
   ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "e2h") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (kf:K ring,quotient_ring (b:(num->P) ring) jb)
      ((ebr:(P->bool)->(num->P)->bool) o (emA:K->P->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring (Ap:P ring) jA` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 4 rbar is unramified at q, against the hypothesis *)
  MP_TAC(ISPECL
   [`k:Q ring`; `b:(num->P) ring`; `jb:(num->P)->bool`;
    `rb:(Q->Q)->(num->P)^2^2`; `kf:K ring`;
    `rbar:(Q->Q)->K^2^2`; `(ebr:(P->bool)->(num->P)->bool) o (emA:K->P->bool)`;
    `(sx:num->bool) UNION (lam INSERT sp) UNION {l | l divides M0}`;
    `q:num`]
   MLRR_UNRAMIFIED_RESIDUAL) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[FINITE_UNION; FINITE_INSERT] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `t:Q->Q`] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; o_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) IN sp)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((l:num) IN lam INSERT sp)` THEN
    REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "trb" (MP_TAC o SPECL
   [`l:num`; `v:Q->bool`; `m:Q->bool`; `t:Q->Q`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  BETA_TAC THEN
  USE_THEN "trk" (MP_TAC o SPECL
   [`l:num`; `v:Q->bool`; `m:Q->bool`; `t:Q->Q`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  USE_THEN "xe" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
     `ring_homomorphism(kf:K ring,quotient_ring (Ap:P ring) jA)
        (emA:K->P->bool)`);
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
     `ring_homomorphism(quotient_ring (Ap:P ring) jA,
                        quotient_ring (b:(num->P) ring) jb)
        (ebr:(P->bool)->(num->P)->bool)`);
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
     `ring_homomorphism(b:(num->P) ring,quotient_ring b jb)
        (ring_coset b jb)`)]
  THEN CONV_TAC SYM_CONV THEN USE_THEN "e2h" MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC
   `subring_generated complex_ring
      {qcoefficient (&1) (f0:complex->complex) l' | l' |
       prime l' /\ ~(l' divides M0) /\ ~(l' IN sp)}` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The line at q for rbar itself, from a newform of the class with q exactly *)
(* once in its level and a homomorphism e of its coefficient ring into a DVR *)
(* Ap whose residue field contains kf by emA: MLRR_ORDQ_LINE_RESIDUAL for    *)
(* emA o rbar over the residue field of Ap, then the descent to kf.          *)
(* ------------------------------------------------------------------------- *)

let mlrr_newform_sign_line_tm =
 `!(k:A ring) lam (kf:K ring) (rbar:(A->A)->K^2^2) (Ap:B ring) jA
    (emA:K->B->bool) M0 (f0:complex->complex) sp (e:complex->B) sx q v m s0.
     qbar_setting k /\ prime lam /\
     residual_galois_rep (subfield_generated k {},k) I kf rbar /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
       rbar /\
     DVR Ap /\ maximal_ideal Ap jA /\ adically_complete Ap jA /\
     FINITE(ring_carrier(quotient_ring Ap jA)) /\ ring_char Ap = 0 /\
     ring_of_num Ap lam IN jA /\
     ring_homomorphism(kf,quotient_ring Ap jA) emA /\
     ~(M0 = 0) /\ FINITE sp /\ newform M0 2 f0 /\
     qcoefficient (&1) f0 1 = Cx(&1) /\
     ring_homomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},Ap)
      e /\
     FINITE sx /\
     (!l v' m' sg.
          prime l /\ ~(l IN sx) /\ ~(l IN sp) /\ ~(l divides M0) /\
          valuation_lies_over k (v',m') l /\
          is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
          ==> emA(ring_matrix_trace kf (rbar sg)) =
              ring_coset Ap jA (e(qcoefficient (&1) f0 l)) /\
              ring_matrix_det kf (rbar sg) = ring_of_num kf l) /\
     prime q /\ ~(q = lam) /\ q divides M0 /\ ~(q EXP 2 divides M0) /\
     valuation_lies_over k (v,m) q /\
     s0 IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) m) /\
     ~(rbar s0 = ring_matrix_1 kf)
     ==> ?(P:K^2^2) ep.
           ((qcoefficient (&1) f0 q = Cx(&1) /\ ep = ring_1 kf) \/
            (qcoefficient (&1) f0 q = --Cx(&1) /\
             ep = ring_neg kf (ring_1 kf))) /\
           ring_matrix kf P /\ ring_unit kf (ring_matrix_det kf P) /\
           (!sg x. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
                   ring_vector kf x
                   ==> ((lambda i. ring_sub kf
                           (ring_matrix_vector_mul kf (rbar sg) x$i)
                           (x$i)):K^2) IN
                       ring_vector_line kf (lambda i. P$i$1)) /\
           (!sg x. is_frobenius_at (subfield_generated k {},k) I
                     (v,m) q sg /\
                   ring_vector kf x
                   ==> ((lambda i. ring_sub kf
                           (ring_matrix_vector_mul kf (rbar sg) x$i)
                           (ring_mul kf ep (x$i))):K^2) IN
                       ring_vector_line kf (lambda i. P$i$1))`;;

let MLRR_NEWFORM_SIGN_LINE = prove
 (mlrr_newform_sign_line_tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "trk" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  (* 1 ring facts *)
  SUBGOAL_THEN `local_ring (Ap:B ring)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (Ap:B ring)`) THEN REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (Ap:B ring) jA` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (quotient_ring (Ap:B ring) jA) /\
    residue_map (Ap,quotient_ring Ap jA) (ring_coset Ap jA)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
    MATCH_MP_TAC MLRR_RESIDUE_MAP_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* 2 emA o rbar is residual and absolutely irreducible *)
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `kf:K ring`;
    `quotient_ring (Ap:B ring) jA`; `emA:K->B->bool`; `rbar:(A->A)->K^2^2`]
   RESIDUAL_GALOIS_REP_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `kf:K ring`;
    `quotient_ring (Ap:B ring) jA`; `emA:K->B->bool`; `rbar:(A->A)->K^2^2`]
   GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; DISCH_TAC] THEN
  (* 3 e on the smaller ring; the traces; emA(rbar s0) <> 1 *)
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) (f0:complex->complex) l | l |
        prime l /\ ~(l divides M0) /\ ~(l IN sp UNION sx)},Ap:B ring)
     (e:complex->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ]
         MLPT_RING_HOMOMORPHISM_SUBRING_GENERATED_MONO)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v' m' sg.
        prime l /\ ~(l divides M0) /\ ~(l IN sp UNION sx) /\ ~(l = lam) /\
        valuation_lies_over (k:A ring) (v',m') l /\
        is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
        ==> ring_matrix_trace (quotient_ring (Ap:B ring) jA)
              (ring_matrix_map (emA:K->B->bool) ((rbar:(A->A)->K^2^2) sg)) =
            ring_coset Ap jA ((e:complex->B) (qcoefficient (&1) f0 l)) /\
            ring_matrix_det (quotient_ring Ap jA)
              (ring_matrix_map emA (rbar sg)) =
            ring_of_num (quotient_ring Ap jA) l`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (kf:K ring) ((rbar:(A->A)->K^2^2) sg)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`]
        MLPT_GALOIS_SUBSETS) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (Ap:B ring) jA`;
                   `emA:K->B->bool`; `(rbar:(A->A)->K^2^2) sg`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (Ap:B ring) jA`;
                   `emA:K->B->bool`; `(rbar:(A->A)->K^2^2) sg`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    USE_THEN "trk" (MP_TAC o SPECL
     [`l:num`; `v':A->bool`; `m':A->bool`; `sg:A->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
     `ring_homomorphism(kf:K ring,quotient_ring (Ap:B ring) jA)
        (emA:K->B->bool)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_matrix_map (emA:K->B->bool) ((rbar:(A->A)->K^2^2) s0) =
      ring_matrix_1 (quotient_ring (Ap:B ring) jA))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((rbar:(A->A)->K^2^2) s0 = ring_matrix_1 kf)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(ISPECL
     [`kf:K ring`; `quotient_ring (Ap:B ring) jA`; `emA:K->B->bool`]
     MLRR_MATRIX_MAP_INJECTIVE) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_MATRIX_1] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 (ASSUME
       `ring_homomorphism(kf:K ring,quotient_ring (Ap:B ring) jA)
          (emA:K->B->bool)`)]];
    ALL_TAC] THEN
  (* 4 the line of emA o rbar over the residue field of Ap *)
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `M0:num`; `f0:complex->complex`; `lam:num`;
    `(sp:num->bool) UNION sx`; `Ap:B ring`; `jA:B->bool`; `e:complex->B`;
    `quotient_ring (Ap:B ring) jA`; `ring_coset (Ap:B ring) jA`; `q:num`;
    `v:A->bool`; `m:A->bool`;
    `\s:A->A. ring_matrix_map (emA:K->B->bool) ((rbar:(A->A)->K^2^2) s)`;
    `s0:A->A`] MLRR_ORDQ_LINE_RESIDUAL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Pq:(B->bool)^2^2` (X_CHOOSE_THEN `eq:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "sign") STRIP_ASSUME_TAC))) THEN
  (* 5 the sign ep over kf, with emA ep = eq *)
  SUBGOAL_THEN
   `?ep. ep IN ring_carrier kf /\
         (emA:K->B->bool) ep = eq /\
         ((qcoefficient (&1) f0 q = Cx(&1) /\ ep = ring_1 kf) \/
          (qcoefficient (&1) f0 q = --Cx(&1) /\ ep = ring_neg kf (ring_1 kf)))`
  (X_CHOOSE_THEN `ep:K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "signk")))) THENL
   [USE_THEN "sign" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_1 kf:K` THEN
      ASM_REWRITE_TAC[RING_1;
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf:K ring,quotient_ring (Ap:B ring) jA)
            (emA:K->B->bool)`)];
      EXISTS_TAC `ring_neg kf (ring_1 kf):K` THEN
      ASM_SIMP_TAC[RING_NEG; RING_1;
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(kf:K ring,quotient_ring (Ap:B ring) jA)
            (emA:K->B->bool)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf:K ring,quotient_ring (Ap:B ring) jA)
            (emA:K->B->bool)`)]];
    ALL_TAC] THEN
  (* 6 the descent to kf *)
  SUBGOAL_THEN
   `valuation_ring (kf:K ring) /\
    integral_domain (quotient_ring (Ap:B ring) jA) /\
    (!x. x IN ring_carrier kf /\
         (emA:K->B->bool) x = ring_0 (quotient_ring Ap jA)
         ==> x = ring_0 kf)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLPT_FIELD_IMP_VALUATION_RING THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`kf:K ring`; `quotient_ring (Ap:B ring) jA`; `emA:K->B->bool`]
       MLPT_FIELD_HOMOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`kf:K ring`; `quotient_ring (Ap:B ring) jA`; `emA:K->B->bool`;
    `rbar:(A->A)->K^2^2`; `{}:(A->A)->bool`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) q s}`;
    `s0:A->A`; `ep:K`; `Pq:(B->bool)^2^2`]
   MLPT_LINE_VALUATION_DESCENT)) THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY; UNION_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `kf:K ring`; `rbar:(A->A)->K^2^2`;
                   `v:A->bool`; `m:A->bool`; `q:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:K^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P0:K^2^2`; `ep:K`] THEN
  USE_THEN "signk" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two newforms of the class with q exactly once in their levels have the    *)
(* same sign at q, when rbar is ramified at q (and 1 <> -1 in kf).           *)
(* ------------------------------------------------------------------------- *)

let MLRR_RING_TWO = RING_RULE
 `!r x:A. x IN ring_carrier r /\ x = ring_neg r x
          ==> ring_add r (ring_add r (ring_0 r) x) x = ring_0 r`;;

let MLRR_FIELD_ONE_NE_NEG_ONE = prove
 (`!(kf:K ring) p.
        field kf /\ prime p /\ ~(p = 2) /\ ring_of_num kf p = ring_0 kf
        ==> ~(ring_1 kf = ring_neg kf (ring_1 kf))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP MLRR_RING_TWO o
    CONJ (ISPEC `kf:K ring` RING_1) o
    check (fun th -> is_eq(concl th) &&
                     lhs(concl th) = `ring_1 (kf:K ring)`)) THEN
  SUBGOAL_THEN `ring_of_num (kf:K ring) 2 = ring_0 kf` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; ring_of_num] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ring_of_num (kf:K ring) p = ring_0 kf` THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_char (kf:K ring) = 1` MP_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_ONE] THEN MATCH_MP_TAC(NUMBER_RULE
     `!c p q. c divides q /\ c divides p /\ coprime(q,p)
              ==> c divides 1`) THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `2`] THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    MP_TAC(SPECL [`p:num`; `2`] DISTINCT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[PRIME_2];
    REWRITE_TAC[RING_CHAR_EQ_1] THEN
    ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING]]);;

let mlrr_newform_sign_eq_tm =
 `!(k:A ring) lam (kf:K ring) (rbar:(A->A)->K^2^2) q
    (Ap1:B ring) jA1 (emA1:K->B->bool) M1 (f1:complex->complex) sp1
    (ea1:complex->B) sx1
    (Ap2:B ring) jA2 (emA2:K->B->bool) M2 (f2:complex->complex) sp2
    (ea2:complex->B) sx2.
     qbar_setting k /\ prime lam /\ ~(lam = 2) /\
     ring_of_num kf lam = ring_0 kf /\
     residual_galois_rep (subfield_generated k {},k) I kf rbar /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
       rbar /\
     prime q /\ ~(q = lam) /\
     ~galois_rep_unramified_at (subfield_generated k {},k) I
        (general_linear_group kf) rbar q /\
     (DVR Ap1 /\ maximal_ideal Ap1 jA1 /\ adically_complete Ap1 jA1 /\
      FINITE(ring_carrier(quotient_ring Ap1 jA1)) /\ ring_char Ap1 = 0 /\
      ring_of_num Ap1 lam IN jA1 /\
      ring_homomorphism(kf,quotient_ring Ap1 jA1) emA1 /\
      ~(M1 = 0) /\ FINITE sp1 /\ newform M1 2 f1 /\
      qcoefficient (&1) f1 1 = Cx(&1) /\
      ring_homomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f1 l | prime l /\ ~(l divides M1) /\
          ~(l IN sp1)},Ap1)
       ea1 /\
      FINITE sx1 /\
      (!l v' m' sg.
           prime l /\ ~(l IN sx1) /\ ~(l IN sp1) /\ ~(l divides M1) /\
           valuation_lies_over k (v',m') l /\
           is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
           ==> emA1(ring_matrix_trace kf (rbar sg)) =
               ring_coset Ap1 jA1 (ea1(qcoefficient (&1) f1 l)) /\
               ring_matrix_det kf (rbar sg) = ring_of_num kf l) /\
      q divides M1 /\ ~(q EXP 2 divides M1)) /\
     (DVR Ap2 /\ maximal_ideal Ap2 jA2 /\ adically_complete Ap2 jA2 /\
      FINITE(ring_carrier(quotient_ring Ap2 jA2)) /\ ring_char Ap2 = 0 /\
      ring_of_num Ap2 lam IN jA2 /\
      ring_homomorphism(kf,quotient_ring Ap2 jA2) emA2 /\
      ~(M2 = 0) /\ FINITE sp2 /\ newform M2 2 f2 /\
      qcoefficient (&1) f2 1 = Cx(&1) /\
      ring_homomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f2 l | prime l /\ ~(l divides M2) /\
          ~(l IN sp2)},Ap2)
       ea2 /\
      FINITE sx2 /\
      (!l v' m' sg.
           prime l /\ ~(l IN sx2) /\ ~(l IN sp2) /\ ~(l divides M2) /\
           valuation_lies_over k (v',m') l /\
           is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
           ==> emA2(ring_matrix_trace kf (rbar sg)) =
               ring_coset Ap2 jA2 (ea2(qcoefficient (&1) f2 l)) /\
               ring_matrix_det kf (rbar sg) = ring_of_num kf l) /\
      q divides M2 /\ ~(q EXP 2 divides M2))
     ==>
     (qcoefficient (&1) f1 q = Cx(&1) <=> qcoefficient (&1) f2 q = Cx(&1))`;;

let MLRR_NEWFORM_SIGN_EQ = prove
 (mlrr_newform_sign_eq_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let rest = funpow 9 CONJUNCT2 th in
    MAP_EVERY (fun i -> ASSUME_TAC(CONJUNCT1(funpow i CONJUNCT2 th)))
              (0--8) THEN
    LABEL_TAC "sy1" (CONJUNCT1 rest) THEN
    LABEL_TAC "sy2" (CONJUNCT2 rest)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  (* an inertia element s0 with rbar s0 <> 1, a Frobenius element frq *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
    [galois_rep_unramified_at] o check (is_neg o concl)) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `s0:A->A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `frq:A->A`) THEN
  (* the two lines of rbar over kf *)
  USE_THEN "sy1" (fun sy ->
    MP_TAC(ISPECL
     [`k:A ring`; `lam:num`; `kf:K ring`; `rbar:(A->A)->K^2^2`;
      `Ap1:B ring`; `jA1:B->bool`; `emA1:K->B->bool`; `M1:num`;
      `f1:complex->complex`; `sp1:num->bool`; `ea1:complex->B`;
      `sx1:num->bool`; `q:num`; `v:A->bool`; `m:A->bool`; `s0:A->A`]
     MLRR_NEWFORM_SIGN_LINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[sy]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:K^2^2` (X_CHOOSE_THEN `ep1:K`
   (CONJUNCTS_THEN2 (LABEL_TAC "sg1") STRIP_ASSUME_TAC))) THEN
  USE_THEN "sy2" (fun sy ->
    MP_TAC(ISPECL
     [`k:A ring`; `lam:num`; `kf:K ring`; `rbar:(A->A)->K^2^2`;
      `Ap2:B ring`; `jA2:B->bool`; `emA2:K->B->bool`; `M2:num`;
      `f2:complex->complex`; `sp2:num->bool`; `ea2:complex->B`;
      `sx2:num->bool`; `q:num`; `v:A->bool`; `m:A->bool`; `s0:A->A`]
     MLRR_NEWFORM_SIGN_LINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[sy]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `P2:K^2^2` (X_CHOOSE_THEN `ep2:K`
   (CONJUNCTS_THEN2 (LABEL_TAC "sg2") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(ep1:K) IN ring_carrier kf /\ (ep2:K) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "sg1" (DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2));
      USE_THEN "sg2" (DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2))] THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (kf:K ring) ((rbar:(A->A)->K^2^2) s0) /\
    ring_matrix kf (rbar frq)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `kf:K ring`; `rbar:(A->A)->K^2^2`;
                   `v:A->bool`; `m:A->bool`; `q:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> CONJ_TAC THENL
     [MP_TAC(SPEC `s0:A->A` th); MP_TAC(SPEC `frq:A->A` th)]) THEN
    ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `(rbar:(A->A)->K^2^2) s0`; `(rbar:(A->A)->K^2^2) frq`;
    `P1:K^2^2`; `ep1:K`; `P2:K^2^2`; `ep2:K`] MLRR_SIGN_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    X_GEN_TAC `x:K^2` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:K ring`; `lam:num`] MLRR_FIELD_ONE_NE_NEG_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "sg1" MP_TAC THEN REMOVE_THEN "sg2" MP_TAC THEN
  MP_TAC(prove(`~(Cx(&1) = --Cx(&1))`,
    REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC)) THEN
  MESON_TAC[]);;

(* ========================================================================= *)
(* Section 3. A ring with an idempotent splitting that acts on a module of   *)
(* classes: its corners, and classes with coefficients in a field.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A ring b of additive maps of a group G (module b (G,I)) that receives the *)
(* scalars of an r-module structure so on G: every element of b is r-linear. *)
(* ------------------------------------------------------------------------- *)

let MLRR_RING_ACTION_LINEAR = prove
 (`!(r:R ring) (b:(X->X) ring) hb (G:X group) (so:R->X->X) a.
        module b (G,I) /\ ring_homomorphism(r,b) hb /\
        (!c y. c IN ring_carrier r /\ y IN group_carrier G
               ==> hb c y = so c y) /\
        a IN ring_carrier b
        ==> module_homomorphism r ((G,so),(G,so)) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_def; I_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:R`; `y:X`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(hb:R->X->X) c IN ring_carrier b /\
                (a:X->X) y IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul b (a:X->X) ((hb:R->X->X) c) y` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul b ((hb:R->X->X) c) (a:X->X) y` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In a ring with an idempotent splitting an element outside the maximal     *)
(* ideal ms i is invertible on the corner of es i: with c = a * es i +       *)
(* (1 - es i), a maximal ideal that contains c is ms i (then a * es i lies   *)
(* in it, and a or es i) or another ms k (then es i, a * es i, 1 - es i and  *)
(* 1 lie in it); so c is a unit, and its inverse does it.                    *)
(* ------------------------------------------------------------------------- *)

let MLRR_IDEMPOTENT_COMPLEMENT_MUL = RING_RULE
 `!r e:A. e IN ring_carrier r /\ ring_mul r e e = e
          ==> ring_mul r (ring_sub r (ring_1 r) e) e = ring_0 r`;;

let MLRR_SPLIT_SUB_1 = RING_RULE
 `!r a e:A.
        a IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_mul r a e =
            ring_sub r (ring_add r (ring_mul r a e)
                                   (ring_sub r (ring_1 r) e))
                       (ring_sub r (ring_1 r) e)`;;

let MLRR_SPLIT_SUB_2 = RING_RULE
 `!r a e:A.
        a IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_1 r =
            ring_add r
             (ring_sub r (ring_add r (ring_mul r a e)
                                     (ring_sub r (ring_1 r) e))
                         (ring_mul r a e)) e`;;

let MLRR_SPLIT_UNIT_CORE = RING_RULE
 `!r a e c':A.
        a IN ring_carrier r /\ e IN ring_carrier r /\
        c' IN ring_carrier r /\ ring_mul r e e = e /\
        ring_mul r (ring_add r (ring_mul r a e) (ring_sub r (ring_1 r) e))
                   c' = ring_1 r
        ==> ring_mul r (ring_mul r c' a) e = e`;;

let MLRR_SPLITTING_UNIT = prove
 (`!(b:A ring) n es ms i a.
        ihara_idempotent_splitting b n es ms /\ i < n /\
        a IN ring_carrier b /\ ~(a IN ms i)
        ==> ?t. t IN ring_carrier b /\
                ring_mul b (ring_mul b t a) (es i) = es i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ihara_idempotent_splitting] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["sp1"; "sp2"; "sp3"; "sp4"; "sp5"; "sp6"] (CONJUNCTS th)))
   STRIP_ASSUME_TAC) THEN
  USE_THEN "sp1" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "sp6" (MP_TAC o SPECL [`i:num`; `i:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  ABBREV_TAC `c:A = ring_add b (ring_mul b a ((es:num->A) i))
                               (ring_sub b (ring_1 b) (es i))` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier b` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit b (c:A)` MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:A ring`; `c:A`] MAXIMAL_CONTAINING_IDEAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `jm:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "sp5" (MP_TAC o SPEC `jm:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST_ALL_TAC o SYM))) THEN
    SUBGOAL_THEN `ring_ideal b ((ms:num->A->bool) k) /\ ~(ring_1 b IN ms k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM PROPER_IDEAL] THEN
      ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL];
      ALL_TAC] THEN
    ASM_CASES_TAC `i:num = k` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      MP_TAC(ISPECL [`b:A ring`; `(ms:num->A->bool) i`]
        MAXIMAL_IMP_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[prime_ideal] THEN
      DISCH_THEN(LABEL_TAC "pr" o CONJUNCT2) THEN
      SUBGOAL_THEN `ring_sub b (ring_1 b) ((es:num->A) i) IN ms i`
      ASSUME_TAC THENL
       [USE_THEN "pr" (MP_TAC o SPECL
         [`ring_sub b (ring_1 b) ((es:num->A) i)`; `(es:num->A) i`]) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_SUB; RING_1] THEN
          MP_TAC(ISPECL [`b:A ring`; `(es:num->A) i`]
            MLRR_IDEMPOTENT_COMPLEMENT_MUL) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          ASM_SIMP_TAC[IN_RING_IDEAL_0];
          DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
            (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[]))];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul b a ((es:num->A) i) IN ms i` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_mul b a ((es:num->A) i) =
          ring_sub b c (ring_sub b (ring_1 b) (es i))`
        SUBST1_TAC THENL
         [EXPAND_TAC "c" THEN MATCH_MP_TAC MLRR_SPLIT_SUB_1 THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "pr" (MP_TAC o SPECL [`a:A`; `(es:num->A) i`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "sp6" (MP_TAC o SPECL [`i:num`; `k:num`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
      SUBGOAL_THEN `ring_1 b IN (ms:num->A->bool) k` MP_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `ring_1 b:A =
        ring_add b (ring_sub b c (ring_mul b a ((es:num->A) i))) (es i)`
      SUBST1_TAC THENL
       [EXPAND_TAC "c" THEN MATCH_MP_TAC MLRR_SPLIT_SUB_2 THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  EXPAND_TAC "c" THEN DISCH_TAC THEN
  EXISTS_TAC `c':A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLRR_SPLIT_UNIT_CORE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A parser for terms in the context of a list of typed variables.           *)
(* ------------------------------------------------------------------------- *)

let mlrr_parser (vars:term list) =
  let strip_colon s =
    if String.length s > 0 && String.get s 0 = ':'
    then String.sub s 1 (String.length s - 1) else s in
  let hdr = String.concat " "
    (map (fun v -> let n,ty = dest_var v in
                   "(" ^ n ^ ":" ^ strip_colon(string_of_type ty) ^ ")")
         vars) in
  let rec strip k t =
    if k = 0 then t else strip (k - 1) (snd(dest_abs t)) in
  fun s -> strip (length vars) (parse_term ("\\" ^ hdr ^ ". " ^ s));;

(* ------------------------------------------------------------------------- *)
(* The kernel transfer. ro a principal ideal domain, fa a field over it (h   *)
(* injective), pe, pa, pt ro-linear endomorphisms of the classes over ro     *)
(* with pt o pa o pe = pe, ps an fa-linear endomorphism of the classes over  *)
(* fa that is pa on the coefficient images, W a set of classes fixed by pe.  *)
(* A class in the fa-span of the coefficient images of W that ps kills is 0. *)
(* Proof: the span lies in the image, under the injective map U of the base  *)
(* change of the classes (COHCARRIER_BASE_CHANGE_COEFF_MAP), of the elements *)
(* fixed by the base change of pe; U intertwines the base change of pa with  *)
(* ps; the base changes compose (BASE_CHANGE_MAP_COMPOSE, _EQ).              *)
(* ------------------------------------------------------------------------- *)

let MLRR_SPAN_KERNEL_TRANSFER =
  let stm =
   `!(ro:R ring) (fa:E ring) (h:R->E) M (H:int->bool) pe pa pt ps W c.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        PID ro /\ field fa /\ ring_monomorphism(ro,fa) h /\
        module_homomorphism ro
         (cohcarrier_h1 M H (ring_module ro),
          cohcarrier_h1 M H (ring_module ro)) pe /\
        module_homomorphism ro
         (cohcarrier_h1 M H (ring_module ro),
          cohcarrier_h1 M H (ring_module ro)) pa /\
        module_homomorphism ro
         (cohcarrier_h1 M H (ring_module ro),
          cohcarrier_h1 M H (ring_module ro)) pt /\
        (!x. x IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
             ==> pt(pa(pe x)) = pe x) /\
        module_homomorphism fa
         (cohcarrier_h1 M H (ring_module fa),
          cohcarrier_h1 M H (ring_module fa)) ps /\
        (!f. f IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
             ==> ps(cohcarrier_coeff_map M H h f) =
                 cohcarrier_coeff_map M H h (pa f)) /\
        W SUBSET group_carrier(FST(cohcarrier_h1 M H (ring_module ro))) /\
        (!w. w IN W ==> pe w = w) /\
        c IN module_span fa (cohcarrier_h1 M H (ring_module fa))
               (IMAGE (cohcarrier_coeff_map M H h) W) /\
        ps c = group_id(FST(cohcarrier_h1 M H (ring_module fa)))
        ==> c = group_id(FST(cohcarrier_h1 M H (ring_module fa)))` in
  let vs = fst(strip_forall stm) in
  let hmot = `cohcarrier_h1 M (H:int->bool) (ring_module(ro:R ring))`
  and hmft = `cohcarrier_h1 M (H:int->bool) (ring_module(fa:E ring))`
  and bct = `base_change_module (ro:R ring,fa:E ring) (h:R->E)
               (cohcarrier_h1 M (H:int->bool) (ring_module ro))` in
  let tyt = hd(snd(dest_type(hd(snd(dest_type(type_of bct)))))) in
  let uv = mk_var("U",mk_fun_ty tyt `:int^2^2->E`)
  and wv = mk_var("w'",tyt) in
  let tm = mlrr_parser (vs @
    [mk_var("hmo",type_of hmot); mk_var("hmf",type_of hmft);
     mk_var("bc",type_of bct); uv; wv]) in
  let zt = tm {|IMAGE U {w | w IN group_carrier(FST bc) /\
                     base_change_map (ro,fa) h (hmo,hmo) pe w = w}|} in
  let facts l = USE_THEN l (fun th ->
    let f = MATCH_MP MLRC_MODULE_HOMOMORPHISM_FACTS th in
    ASSUME_TAC(CONJUNCT1 f) THEN ASSUME_TAC(last(CONJUNCTS f))) in
  let bcm (u,l1,l2) =
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [tm {|ro|}; tm {|fa|}; tm {|h|};
      tm {|FST(cohcarrier_h1 M H (ring_module ro))|};
      tm {|SND(cohcarrier_h1 M H (ring_module ro))|};
      tm {|FST(cohcarrier_h1 M H (ring_module ro))|};
      tm {|SND(cohcarrier_h1 M H (ring_module ro))|}; u] BASE_CHANGE_MAP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC l1) (LABEL_TAC l2)) in
  prove(stm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN (tm {|module ro (cohcarrier_h1 M H (ring_module ro)) /\
                     module fa (cohcarrier_h1 M H (ring_module fa))|})
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN (tm {|module fa (base_change_module (ro,fa) h
                       (cohcarrier_h1 M H (ring_module ro)))|})
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [tm {|ro|}; tm {|fa|}; tm {|h|}; tm {|M|}; tm {|H|}]
    COHCARRIER_BASE_CHANGE_COEFF_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN uv
   (CONJUNCTS_THEN2 (LABEL_TAC "uh") (CONJUNCTS_THEN2 (LABEL_TAC "ui")
     (CONJUNCTS_THEN2 (LABEL_TAC "ut") (LABEL_TAC "uw"))))) THEN
  bcm (tm {|pe|},"beh","bet") THEN bcm (tm {|pa|},"bah","bat") THEN
  bcm (tm {|pt|},"bth","btt") THEN
  (* the tensors c (x) y are elements of the base change *)
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [tm {|ro|}; tm {|FST(algebra_module (ro,fa) h)|};
    tm {|SND(algebra_module (ro,fa) h)|};
    tm {|FST(cohcarrier_h1 M H (ring_module ro))|};
    tm {|SND(cohcarrier_h1 M H (ring_module ro))|}]
   MODULE_TENSOR_BILINEAR)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM BASE_CHANGE_MODULE; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(LABEL_TAC "tin" o CONJUNCT1) THEN
  ABBREV_TAC (tm {|hmo = cohcarrier_h1 M H (ring_module ro)|}) THEN
  ABBREV_TAC (tm {|hmf = cohcarrier_h1 M H (ring_module fa)|}) THEN
  ABBREV_TAC (tm {|bc = base_change_module (ro,fa) h hmo|}) THEN
  facts "uh" THEN facts "beh" THEN facts "bah" THEN facts "bth" THEN
  (* the image under U of the part fixed by the base change of pe *)
  SUBGOAL_THEN (mk_comb(tm {|submodule fa hmf|},zt)) ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC (tm {|bc|}) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_EQUALIZER THEN
    EXISTS_TAC (tm {|bc|}) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(tm {|(IN) c|},zt)) MP_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [tm {|fa|}; tm {|FST hmf|}; tm {|SND hmf|};
      tm {|IMAGE (cohcarrier_coeff_map M H h) W|}; zt]
     MODULE_SPAN_MINIMAL)) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC (tm {|c|})) THEN
      ASM_REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
   `(s:A->bool) SUBSET t ==> u INTER s SUBSET t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC (tm {|w0:int^2^2->R|}) THEN DISCH_TAC THEN
    SUBGOAL_THEN (tm {|(w0:int^2^2->R) IN group_carrier(FST hmo)|})
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC (tm {|module_tensor ro (algebra_module (ro,fa) h,hmo)
                       (ring_1 fa) (w0:int^2^2->R)|}) THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "ut" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
      USE_THEN "bet" (fun th -> ASM_SIMP_TAC[th; RING_1])];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN wv
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  (* the base change of pa kills w' *)
  USE_THEN "uw" (MP_TAC o SPECL [tm {|pa|}; tm {|ps|}]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC wv) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (tm {|base_change_map (ro,fa) h (hmo,hmo) pa w' = group_id(FST bc)|})
  ASSUME_TAC THENL
   [USE_THEN "ui" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* pt o pa o pe = pe, and base change respects composition *)
  SUBGOAL_THEN (tm {|module_homomorphism ro (hmo,hmo) (pa o pe) /\
                     module_homomorphism ro (hmo,hmo) (pt o pa o pe)|})
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC (tm {|hmo|}) THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC (tm {|hmo|}) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [tm {|ro|}; tm {|fa|}; tm {|h|}; tm {|hmo|}; tm {|hmo|};
                 tm {|hmo|}; tm {|pe|}; tm {|pa|}]
    BASE_CHANGE_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC wv) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [tm {|ro|}; tm {|fa|}; tm {|h|}; tm {|hmo|}; tm {|hmo|};
                 tm {|hmo|}; tm {|pa o pe|}; tm {|pt|}]
    BASE_CHANGE_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC wv) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [tm {|ro|}; tm {|fa|}; tm {|h|}; tm {|hmo|}; tm {|hmo|};
                 tm {|pt o pa o pe|}; tm {|pe|}] BASE_CHANGE_MAP_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC wv) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transfer from a class over a field back to the corner. O a principal  *)
(* ideal domain, fa a field over it (h injective), ta a ring with an         *)
(* idempotent splitting that acts on the classes over O, W a set of classes  *)
(* fixed by es i, c <> 0 in the fa-span of the coefficient images of W. If   *)
(* T_q c = (h s) c over fa and tq in ta acts as T_q over O, then tq - sc s   *)
(* lies in ms i: otherwise it is invertible on the corner of es i            *)
(* (MLRR_SPLITTING_UNIT) and MLRR_SPAN_KERNEL_TRANSFER gives c = 0.          *)
(* ------------------------------------------------------------------------- *)

let MLRR_RING_HOMOMORPHISM_ADDITIVE = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism
              (ring_additive_group r,ring_additive_group r') f`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; ring_homomorphism] THEN
  SIMP_TAC[]);;

let MLRR_CORNER_TRANSFER =
  let stm =
   `!(O:B ring) (fa:E ring) (h:B->E) L (H0:int->bool)
     (ta:((int^2^2->B)->(int^2^2->B)) ring) sc n es ms i W c q s tq.
        ~(L = 0) /\ H0 subgroup_of unit_group(integer_mod_ring L) /\
        PID O /\ field fa /\ ring_monomorphism(O,fa) h /\
        ring_homomorphism(O,ta) sc /\
        module ta (FST(cohcarrier_h1 L H0 (ring_module O)),I) /\
        (!a y. a IN ring_carrier O /\
               y IN group_carrier(FST(cohcarrier_h1 L H0 (ring_module O)))
               ==> sc a y = SND(cohcarrier_h1 L H0 (ring_module O)) a y) /\
        ihara_idempotent_splitting ta n es ms /\ i < n /\
        W SUBSET group_carrier(FST(cohcarrier_h1 L H0 (ring_module O))) /\
        (!w. w IN W ==> es i w = w) /\
        c IN group_carrier(FST(cohcarrier_h1 L H0 (ring_module fa))) /\
        c IN module_span fa (cohcarrier_h1 L H0 (ring_module fa))
               (IMAGE (cohcarrier_coeff_map L H0 h) W) /\
        ~(c = group_id(FST(cohcarrier_h1 L H0 (ring_module fa)))) /\
        ~(q = 0) /\ s IN ring_carrier O /\ tq IN ring_carrier ta /\
        (!y. y IN group_carrier(FST(cohcarrier_h1 L H0 (ring_module O)))
             ==> tq y = cohcarrier_hecke_t L H0 q (ring_module O) y) /\
        cohcarrier_hecke_t L H0 q (ring_module fa) c =
        SND(cohcarrier_h1 L H0 (ring_module fa)) (h s) c
        ==> ring_sub ta tq (sc s) IN ms i` in
  let vs = fst(strip_forall stm) in
  let hmt = `cohcarrier_h1 L (H0:int->bool) (ring_module(O:B ring))`
  and hft = `cohcarrier_h1 L (H0:int->bool) (ring_module(fa:E ring))` in
  let tm = mlrr_parser (vs @
    [mk_var("hm",type_of hmt); mk_var("hmf",type_of hft);
     `t0:(int^2^2->B)->int^2^2->B`; `f:int^2^2->B`]) in
  let mta = ASSUME(tm {|module ta (FST hm,I)|}) in
  let tmul = REWRITE_RULE[I_THM] (MATCH_MP MODULE_MUL_SMUL mta)
  and tsm = REWRITE_RULE[I_THM] (MATCH_MP MODULE_SMUL mta)
  and tsub = REWRITE_RULE[I_THM] (MATCH_MP MODULE_SUB_SMUL mta) in
  let at = tm {|ring_sub ta tq (sc s)|} in
  let pst = tm {|\z. group_div (FST hmf)
                      (cohcarrier_hecke_t L H0 q (ring_module fa) z)
                      (SND hmf (h s) z)|} in
  let lin a_tm =
    MP_TAC(PURE_REWRITE_RULE[PAIR] (ISPECL
     [tm {|O|}; tm {|ta|}; tm {|sc|}; tm {|FST hm|}; tm {|SND hm|}; a_tm]
     MLRR_RING_ACTION_LINEAR)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] in
  prove(stm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   (tm {|module O (ring_module O) /\ module fa (ring_module fa) /\
         module O (cohcarrier_h1 L H0 (ring_module O)) /\
         module fa (cohcarrier_h1 L H0 (ring_module fa))|})
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_RING_MODULE] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  (* the coefficient map along h *)
  SUBGOAL_THEN
   (tm {|group_homomorphism (FST(ring_module O),FST(ring_module fa)) h|})
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; FST] THEN
    MATCH_MP_TAC MLRR_RING_HOMOMORPHISM_ADDITIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [tm {|O|}; tm {|fa|}; tm {|L|}; tm {|H0|};
                 tm {|ring_module O|}; tm {|ring_module fa|}; tm {|h|}]
    MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cmh")] THEN
  SUBGOAL_THEN
   (tm {|!y. y IN group_carrier(FST(cohcarrier_h1 L H0 (ring_module O)))
             ==> cohcarrier_hecke_t L H0 q (ring_module fa)
                   (cohcarrier_coeff_map L H0 h y) =
                 cohcarrier_coeff_map L H0 h
                   (cohcarrier_hecke_t L H0 q (ring_module O) y)|})
  (LABEL_TAC "cmt") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_HECKE_T THEN
    MAP_EVERY EXISTS_TAC [tm {|O|}; tm {|fa|}] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (tm {|!y. y IN group_carrier(FST(cohcarrier_h1 L H0 (ring_module O)))
             ==> cohcarrier_coeff_map L H0 h
                   (SND(cohcarrier_h1 L H0 (ring_module O)) s y) =
                 SND(cohcarrier_h1 L H0 (ring_module fa)) (h s)
                   (cohcarrier_coeff_map L H0 h y)|})
  (LABEL_TAC "cms") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN
    EXISTS_TAC (tm {|O|}) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (tm {|module_homomorphism fa
          (cohcarrier_h1 L H0 (ring_module fa),
           cohcarrier_h1 L H0 (ring_module fa))
          (cohcarrier_hecke_t L H0 q (ring_module fa)) /\
         module_homomorphism O
          (cohcarrier_h1 L H0 (ring_module O),
           cohcarrier_h1 L H0 (ring_module O))
          (cohcarrier_hecke_t L H0 q (ring_module O))|})
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(PURE_REWRITE_RULE[PAIR] (ISPECL
       [tm {|fa|}; tm {|L|}; tm {|H0|}; tm {|q|}; tm {|FST(ring_module fa)|};
        tm {|SND(ring_module fa)|}] COHCARRIER_HECKE_T_HOMOMORPHISM));
      MP_TAC(PURE_REWRITE_RULE[PAIR] (ISPECL
       [tm {|O|}; tm {|L|}; tm {|H0|}; tm {|q|}; tm {|FST(ring_module O)|};
        tm {|SND(ring_module O)|}] COHCARRIER_HECKE_T_HOMOMORPHISM))] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC (tm {|hm = cohcarrier_h1 L H0 (ring_module O)|}) THEN
  ABBREV_TAC (tm {|hmf = cohcarrier_h1 L H0 (ring_module fa)|}) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ihara_idempotent_splitting] th) in
    STRIP_ASSUME_TAC(MATCH_MP (el 0 cs) (ASSUME(tm {|i < n|})))) THEN
  SUBGOAL_THEN (tm {|sc s IN ring_carrier ta /\ h s IN ring_carrier fa|})
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC (tm {|O|}) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (tm {|ring_sub ta tq (sc s) IN ring_carrier ta|})
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [tm {|ta|}; tm {|n|}; tm {|es|}; tm {|ms|}; tm {|i|}; at]
    MLRR_SPLITTING_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN (tm {|t0|}) STRIP_ASSUME_TAC) THEN
  lin (tm {|es i|}) THEN lin at THEN lin (tm {|t0|}) THEN
  (* t0 o (tq - sc s) o es i = es i *)
  SUBGOAL_THEN
   (tm {|!x. x IN group_carrier(FST hm)
             ==> t0 (ring_sub ta tq (sc s) (es i x)) = es i x|})
  ASSUME_TAC THENL
   [X_GEN_TAC (tm {|f|}) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && free_in (tm {|t0|}) (concl th)
      then GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [SYM th]
      else NO_TAC) THEN
    ASM_SIMP_TAC[tmul; tsm; RING_MUL; ETA_AX];
    ALL_TAC] THEN
  (* the fa-linear map z |-> T_q z - (h s) z *)
  MP_TAC(ISPECL
   [tm {|fa|}; tm {|hmf|}; tm {|hmf|};
    tm {|cohcarrier_hecke_t L H0 q (ring_module fa)|};
    tm {|SND hmf (h s)|}] MODULE_HOMOMORPHISM_GROUP_DIV_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   (tm {|!f. f IN group_carrier(FST hm)
             ==> group_div (FST hmf)
                   (cohcarrier_hecke_t L H0 q (ring_module fa)
                      (cohcarrier_coeff_map L H0 h f))
                   (SND hmf (h s) (cohcarrier_coeff_map L H0 h f)) =
                 cohcarrier_coeff_map L H0 h (ring_sub ta tq (sc s) f)|})
  ASSUME_TAC THENL
   [X_GEN_TAC (tm {|f|}) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (tm {|cohcarrier_hecke_t L H0 q (ring_module O) f IN
           group_carrier(FST hm) /\
           SND hm s f IN group_carrier(FST hm)|})
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC(CONJUNCT1
          (MATCH_MP MLRC_MODULE_HOMOMORPHISM_FACTS th)));
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "cmh" (fun cmh -> USE_THEN "cmt" (fun cmt ->
      USE_THEN "cms" (fun cms ->
        ASM_SIMP_TAC[tsub; cmt; cms; MATCH_MP GROUP_HOMOMORPHISM_DIV cmh])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   (tm {|group_div (FST hmf)
           (cohcarrier_hecke_t L H0 q (ring_module fa) c)
           (SND hmf (h s) c) = group_id(FST hmf)|})
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN o check (fun th ->
      free_in (tm {|hmf|}) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [tm {|O|}; tm {|fa|}; tm {|h|}; tm {|L|}; tm {|H0|}; tm {|es i|}; at;
    tm {|t0|}; pst; tm {|W|}; tm {|c|}] MLRR_SPAN_KERNEL_TRANSFER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism e of a generated subring whose values on the          *)
(* generators lie in the image of a monomorphism j factors through j.        *)
(* ------------------------------------------------------------------------- *)

let MLRR_RING_HOMOMORPHISM_CORESTRICT =
  let rc th = REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]
                (ISPEC `subring_generated (r:A ring) s` th) in
  let r0 = rc RING_0 and r1 = rc RING_1 and rneg = rc RING_NEG
  and radd = rc RING_ADD and rmul = rc RING_MUL in
  let two ex cl =
    MAP_EVERY X_GEN_TAC [`x1:A`; `x2:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y1:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y2:B` STRIP_ASSUME_TAC)))
    THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[radd; rmul];
      EXISTS_TAC ex THEN ASM_SIMP_TAC[cl]] in
  prove
 (`!(r:A ring) (r':B ring) (r'':C ring) s (e:A->C) (j:B->C).
        ring_homomorphism(subring_generated r s,r'') e /\
        ring_monomorphism(r',r'') j /\
        (!x. x IN ring_carrier r /\ x IN s
             ==> ?y. y IN ring_carrier r' /\ e x = j y)
        ==> ?e'. ring_homomorphism(subring_generated r s,r') e' /\
                 !x. x IN ring_carrier(subring_generated r s)
                     ==> j(e' x) = e x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]
                (GEN_REWRITE_RULE I [ring_homomorphism] th)))
   (CONJUNCTS_THEN2
     (fun th ->
        let jh,inj = CONJ_PAIR(GEN_REWRITE_RULE I [ring_monomorphism] th) in
        LABEL_TAC "inj" inj THEN
        STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [ring_homomorphism] jh))
     (LABEL_TAC "gen"))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subring_generated r s)
        ==> x IN ring_carrier(subring_generated r s) /\
            ?y. y IN ring_carrier r' /\ (e:A->C) x = (j:B->C) y`
  (LABEL_TAC "im") THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[SUBRING_GENERATED_INC_GEN];
        USE_THEN "gen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ACCEPT_TAC r0;
      EXISTS_TAC `ring_0 r':B` THEN ASM_SIMP_TAC[RING_0];
      ACCEPT_TAC r1;
      EXISTS_TAC `ring_1 r':B` THEN ASM_SIMP_TAC[RING_1];
      X_GEN_TAC `x:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[rneg];
        EXISTS_TAC `ring_neg r' (y:B)` THEN ASM_SIMP_TAC[RING_NEG]];
      two `ring_add r' (y1:B) y2` RING_ADD;
      two `ring_mul r' (y1:B) y2` RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `e' = \x:A. @y:B. y IN ring_carrier r' /\ (j:B->C) y = (e:A->C) x` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subring_generated r s)
        ==> (e':A->B) x IN ring_carrier r' /\ (j:B->C) (e' x) = (e:A->C) x`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "e'" THEN
    CONV_TAC SELECT_CONV THEN
    USE_THEN "im" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `e':A->B` THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "sel" (fun th -> SIMP_TAC[th])] THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED; SUBSET;
              FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [USE_THEN "sel" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  USE_THEN "sel" (fun th ->
    ASM_SIMP_TAC[th; r0; r1; rneg; radd; rmul; RING_0; RING_1; RING_NEG;
                 RING_ADD; RING_MUL]));;

(* ------------------------------------------------------------------------- *)
(* The interface of the parser and the flag as they were before this file.   *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_refine_sign_saved_interface;;
type_invention_error := ml_p_refine_sign_saved_tie;;
