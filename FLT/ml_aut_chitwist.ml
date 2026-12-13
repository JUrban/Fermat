(* ========================================================================= *)
(* Modularity lifting, the automorphic side: forms with character by         *)
(* twisting: the twist operators on the carriers (Lemmas F1 to F4), and the  *)
(* twisted system of eigenvalues at Gamma_0(L v).                            *)
(*                                                                           *)
(* Setting: L a level, v a prime with v || L, H a subgroup of the units      *)
(* modulo L, Gamma = Gamma_H(L) = cohcarrier_gamma_h L H, k a field, z a     *)
(* class of H^1(L,H;k) = cohcarrier_h1 L H (ring_module k) on which the      *)
(* diamonds act through chi : <d> z = chi(d) z. tau_u = (1 u/v; 0 1).        *)
(*                                                                           *)
(* The six definitions:                                                      *)
(*   mlcht_shift v u w m = tau_u m tau_w^-1 (integer division; it is the     *)
(*   conjugation by tau_u for w = u); mlcht_tw v u w m n says that           *)
(*   (v u; 0 v) m = n (v w; 0 v), the same without division.                 *)
(*   mlcht_units L v H: the units x modulo L v with x mod L in H and         *)
(*   x = 1 or -1 modulo v; G2 = cohcarrier_gamma_h (L * v) (mlcht_units L v  *)
(*   H) is the group of Lemma F2.                                            *)
(*   mlcht_character k v psi: a Dirichlet character modulo v with values in  *)
(*   the ring k, as a function on the integers.                              *)
(*   mlcht_twist k L v H wt f: the function x |-> sum over u mod v of        *)
(*   wt(u) f(tau_u x tau_u^-1) on G2. R z = mlcht_twist k L v H psi z and    *)
(*   R' y = mlcht_twist k L v H (\u. ring_inv k (psi u)) y are the twist     *)
(*   operators of Lemma F3.                                                  *)
(*   mlcht_aw k L v H z w = A_w z, the transfer from G2 to Gamma of          *)
(*   z o c_(tau_w) (Lemma F4; defined in that section).                      *)
(*                                                                           *)
(* The main theorems:                                                        *)
(*   F1  MLCHT_TW_MUL, _INV, _UNIQUE, _SHIFT, _IN_SL2, _TRANSLATE, _ADD      *)
(*       (the calculus of the relation), MLCHT_F1_A, _B, _C, _D.             *)
(*   F2  MLCHT_F2 (with MLCHT_GAMMA2_NORMAL: Gamma_0(L) normalizes G2, and   *)
(*       the rules MLCHT_SHIFT_IN, _MUL, _SHIFT, _PERIODIC), MLCHT_F2_COSETS *)
(*       (the representatives (1 0; L j 1) of Gamma_0(L v) in Gamma).        *)
(*   F3  MLCHT_F3_A_SHIFT, MLCHT_F3_A, MLCHT_F3_A_DIAMOND (the diamonds of   *)
(*       level L v on R z), MLCHT_F3_B (R' R z = v z - sum over w of         *)
(*       z o c_(tau_w)), MLCHT_TWIST_PARABOLIC (at the end of the file).     *)
(*   F4  MLCHT_AW_0 (a), MLCHT_F4_B, MLCHT_F4_C, MLCHT_F4_D_SHIFT and        *)
(*       MLCHT_F4_D (d), MLCHT_F4 (e): tr(G2 -> Gamma)(R' R z) = (v - 1)     *)
(*       [Gamma : G2] z; R is injective in characteristic 0                  *)
(*       (MLCHT_TWIST_INJECTIVE, MLCHT_TWIST_NONZERO).                       *)
(*   The twisted system: MLCHT_TWIST_HECKE (T_l (R y) = psi(l)^-1 R (T_l     *)
(*       y) on H^1 of G2), MLCHT_TWISTED_CLASS (R z with its eigenvalues     *)
(*       and diamonds), MLCHT_TWISTED_SYSTEM_DIA and MLCHT_TWISTED_SYSTEM    *)
(*       (in the notions ml_h1_eigen_dia, ml_h1_eigen of ml_aut_defs.ml: the *)
(*       system l |-> th(T_l) / psi(l) occurs at Gamma_0(L v) if the         *)
(*       diamonds of th are psi^2).                                          *)
(*                                                                           *)
(* The first section holds general lemmas: sums over the residues modulo v,  *)
(* the sums of a character, and the descent of a class fixed by all          *)
(* diamonds to Gamma_0(M) (MLCHT_DESCENT_CLASS, MLCHT_EIGEN_DESCENT).        *)
(*                                                                           *)
(* How the proofs go. Everything about matrices is done with the relation    *)
(* mlcht_tw: it composes, inverts and determines its last argument, so       *)
(* that an identity between conjugates by tau_u is a chain of relations      *)
(* and one appeal to uniqueness; the integer divisions occur only in         *)
(* MLCHT_TW_SHIFT. The transfer from G2 to Gamma is cohcarrier_j_deg at d =  *)
(* 1; its naturality under an automorphism that preserves the subgroup is    *)
(* COHCARRIER_AL_TRANSFER_SUM_AUT. For F4 no smaller normal subgroup is      *)
(* needed: Gamma_0(L) normalizes G2 because v divides L; so F4 holds over    *)
(* every field, and only the injectivity of R needs characteristic 0. For    *)
(* the Hecke operators: tau_u alpha_l = alpha_l tau_(l u) on the upper       *)
(* group, so that T_l R = psi(l)^-1 R T_l by reindexing the sum over u. The  *)
(* descent to Gamma_0: the restriction of the transfer of a class fixed by   *)
(* the diamonds is the index times the class (the sum of diamond             *)
(* translates), and the restriction is injective and commutes with T_l.      *)
(* ========================================================================= *)
(* Pruned for this repository: 120 of 128 theorems of this file are kept.    *)

needs "FLT/ml_aut_defs.ml";;
needs "FLT/twheckeeigen.ml";;
needs "FLT/cohtransfersumaut.ml";;
needs "FLT/cohpairing.ml";;
needs "FLT/cohatkinlehner_card.ml";;

let ml_aut_chitwist_saved_interface = !the_interface;;
prioritize_num();;
let ml_aut_chitwist_saved_tie = !type_invention_error;;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let mlcht_shift = new_definition
 `mlcht_shift v (u:int) (w:int) (m:int^2^2) =
        ring_mat2 (m$1$1 + (m$2$1 * u) div &v)
                  (m$1$2 +
                   ((m$2$2 * u - m$1$1 * w) * &v - m$2$1 * u * w) div
                   (&v pow 2))
                  (m$2$1)
                  (m$2$2 - (m$2$1 * w) div &v)`;;

let mlcht_tw = new_definition
 `mlcht_tw v (u:int) (w:int) (m:int^2^2) (n:int^2^2) <=>
        &v * m$1$1 + u * m$2$1 = n$1$1 * &v /\
        &v * m$1$2 + u * m$2$2 = n$1$1 * w + n$1$2 * &v /\
        &v * m$2$1 = n$2$1 * &v /\
        &v * m$2$2 = n$2$1 * w + n$2$2 * &v`;;

let mlcht_units = new_definition
 `mlcht_units L v (H:int->bool) =
        {x:int | x IN group_carrier(unit_group(integer_mod_ring (L * v))) /\
                 x rem &L IN H /\
                 ((x == &1) (mod &v) \/ (x == -- &1) (mod &v))}`;;

let mlcht_character = new_definition
 `mlcht_character (k:K ring) v (psi:int->K) <=>
        (!x. psi x IN ring_carrier k) /\
        (!x. psi(x rem &v) = psi x) /\
        (!x. psi x = ring_0 k <=> ~coprime(x,&v)) /\
        (!x y. psi(x * y) = ring_mul k (psi x) (psi y))`;;

let mlcht_twist = new_definition
 `mlcht_twist (k:K ring) L v (H:int->bool) (wt:int->K) (f:int^2^2->K) =
        RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
          (\x. ring_sum k (ring_carrier(integer_mod_ring v))
                 (\u. ring_mul k (wt u) (f(mlcht_shift v u u x))))`;;

(* ------------------------------------------------------------------------- *)
(* Sums over the residues modulo v (the carrier of integer_mod_ring          *)
(* v), reindexed by a unit; the sum of a nontrivial character is 0.          *)
(* ------------------------------------------------------------------------- *)

let MLCHT_RING_SUM_RESIDUES_MUL = prove
 (`!(k:K ring) v (e:int) (f:int->K).
        coprime(e,&v)
        ==> ring_sum k (ring_carrier(integer_mod_ring v))
                     (\u. f((e * u) rem &v)) =
            ring_sum k (ring_carrier(integer_mod_ring v)) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?e':int. (e * e' == &1) (mod &v)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(e:int,&v)` THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\u:int. (e * u) rem &v` THEN
  EXISTS_TAC `\u:int. (e' * u) rem &v` THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
  CONJ_TAC THEN X_GEN_TAC `y:int` THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  UNDISCH_TAC `(e * e':int == &1) (mod &v)` THEN CONV_TAC INTEGER_RULE);;

let MLCHT_CHARACTER_SUM = prove
 (`!(k:K ring) v psi.
        integral_domain k /\ ~(v = 0) /\ mlcht_character k v psi /\
        (?x. coprime(x,&v) /\ ~(psi x = ring_1 k))
        ==> ring_sum k (ring_carrier(integer_mod_ring v)) psi = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mlcht_character] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:num`; `x:int`; `psi:int->K`]
    MLCHT_RING_SUM_RESIDUES_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `psi:int->K`; `(psi:int->K) x`;
                 `ring_carrier(integer_mod_ring v)`] RING_SUM_LMUL) THEN
  ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_sub k (psi(x:int)) (ring_1 k):K`;
                 `ring_sum k (ring_carrier(integer_mod_ring v))
                           (psi:int->K)`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUM; RING_SUB_RDISTRIB; RING_MUL_LID;
               RING_SUB_REFL; RING_SUB_EQ_0]);;

let MLCHT_RING_SUM_RESIDUES_NONZERO = prove
 (`!(k:K ring) v (f:int->K).
        ~(v = 0) /\ (!t. f t IN ring_carrier k)
        ==> ring_sum k (ring_carrier(integer_mod_ring v))
                     (\w. if w = &0 then ring_0 k else f w) =
            ring_sub k (ring_sum k (ring_carrier(integer_mod_ring v)) f)
                       (f(&0))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ring_carrier(integer_mod_ring v))
      (\w. ring_sub k ((f:int->K) w)
                      (if w = &0 then f(&0) else ring_0 k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_SUB_RZERO];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_LE_REFL; INT_OF_NUM_LT;
                  LT_NZ]);;

let MLCHT_RING_SUM_RESIDUES_DILATE_ZERO = prove
 (`!(k:K ring) v (zf:int->K) (e:int).
        ~(v = 0) /\ (!t. zf(t rem &v) = zf t) /\
        zf(&0) IN ring_carrier k /\ &v divides e
        ==> ring_sum k (ring_carrier(integer_mod_ring v)) (\w. zf(w * e)) =
            ring_mul k (ring_of_num k v) (zf(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w:int. (zf:int->K)(w * e) = zf(&0)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [GSYM th]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `(&v:int) divides e` THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_INTEGER_MOD_RING;
                 CARD_INTEGER_MOD_RING]]);;

let MLCHT_RING_SUM_RESIDUES_DILATE = prove
 (`!(k:K ring) v (zf:int->K) (e:int).
        (!t. zf(t rem &v) = zf t) /\ coprime(e,&v)
        ==> ring_sum k (ring_carrier(integer_mod_ring v)) (\w. zf(w * e)) =
            ring_sum k (ring_carrier(integer_mod_ring v)) zf`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:num`; `e:int`; `zf:int->K`]
    MLCHT_RING_SUM_RESIDUES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC INT_MUL_SYM);;

let MLCHT_CHARACTER_DOUBLE_SUM_INNER = prove
 (`!(k:K ring) v psi (zf:int->K) (w:int).
        field k /\ ~(v = 0) /\ mlcht_character k v psi /\
        (!t. zf t IN ring_carrier k) /\ (!t. zf(t rem &v) = zf t) /\
        coprime(w,&v)
        ==> ring_mul k (ring_inv k (psi w))
                (ring_sum k (ring_carrier(integer_mod_ring v))
                   (\u. ring_mul k (psi u) (zf(w + u)))) =
            ring_sum k (ring_carrier(integer_mod_ring v))
                   (\u. ring_mul k (psi u) (zf(w * (u + &1))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mlcht_character] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier(integer_mod_ring v))
       (\u. ring_mul k (psi u) ((zf:int->K)(w + u))) =
    ring_mul k (psi w)
     (ring_sum k (ring_carrier(integer_mod_ring v))
        (\u. ring_mul k (psi u) (zf(w * (u + &1)))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `v:num`; `w:int`;
                   `\u:int. ring_mul k (psi u) ((zf:int->K)(w + u))`]
      MLCHT_RING_SUM_RESIDUES_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(zf:int->K)(w + (w * u) rem &v) = zf(w * (u + &1))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [GSYM th]) THEN
      AP_TERM_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[RING_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((psi:int->K) w = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_SUM; FIELD_MUL_LINV;
               RING_MUL_LID]);;

let MLCHT_CHARACTER_DOUBLE_SUM = prove
 (`!(k:K ring) v psi (zf:int->K).
        field k /\ prime v /\ mlcht_character k v psi /\
        psi(-- &1) = ring_1 k /\
        (?x. coprime(x,&v) /\ ~(psi x = ring_1 k)) /\
        (!t. zf t IN ring_carrier k) /\ (!t. zf(t rem &v) = zf t)
        ==> ring_sum k (ring_carrier(integer_mod_ring v))
              (\w. ring_mul k (ring_inv k (psi w))
                    (ring_sum k (ring_carrier(integer_mod_ring v))
                       (\u. ring_mul k (psi u) (zf(w + u))))) =
            ring_sub k (ring_mul k (ring_of_num k v) (zf(&0)))
                       (ring_sum k (ring_carrier(integer_mod_ring v)) zf)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(v = 0) /\ ~(v = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&v:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:num`; `psi:int->K`] MLCHT_CHARACTER_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  SUBGOAL_THEN `&v - &1 IN ring_carrier(integer_mod_ring v)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN
    MP_TAC(SPEC `v:num` INT_POS) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:int. w IN ring_carrier(integer_mod_ring v)
        ==> ring_mul k (ring_inv k (psi w))
              (ring_sum k (ring_carrier(integer_mod_ring v))
                 (\u. ring_mul k (psi u) ((zf:int->K)(w + u)))) =
            ring_sum k (ring_carrier(integer_mod_ring v))
              (\s. ring_mul k (psi s)
                    (if w = &0 then ring_0 k else zf(w * (s + &1))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:int` THEN REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `w:int = &0` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(psi:int->K)(&0) = ring_0 k` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[INT_COPRIME_0; GSYM num_divides; DIVIDES_ONE];
        ASM_SIMP_TAC[RING_INV_0; RING_MUL_LZERO; RING_SUM; RING_MUL_RZERO;
                     RING_SUM_0]];
      MATCH_MP_TAC MLCHT_CHARACTER_DOUBLE_SUM_INNER THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_PRIME_COPRIME_LT THEN
      ASM_REWRITE_TAC[INT_PRIME; INT_ABS_NUM] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ring_carrier(integer_mod_ring v))
     (\w. ring_sum k (ring_carrier(integer_mod_ring v))
           (\s. ring_mul k (psi s)
                 (if w = &0 then ring_0 k
                  else (zf:int->K)(w * (s + &1)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!s:int. s IN ring_carrier(integer_mod_ring v)
        ==> ring_sum k (ring_carrier(integer_mod_ring v))
              (\w. ring_mul k (psi s)
                    (if w = &0 then ring_0 k
                     else (zf:int->K)(w * (s + &1)))) =
            ring_add k
             (ring_mul k (psi s)
               (ring_sub k (ring_sum k (ring_carrier(integer_mod_ring v)) zf)
                           (zf(&0))))
             (if s = &v - &1
              then ring_sub k (ring_mul k (ring_of_num k v) (zf(&0)))
                     (ring_sum k (ring_carrier(integer_mod_ring v)) zf)
              else ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:int` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN GEN_TAC THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:K ring`; `v:num`; `\w:int. (zf:int->K)(w * (s + &1))`]
     MLCHT_RING_SUM_RESIDUES_NONZERO)) THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `s:int = &v - &1` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(psi:int->K)(&v - &1) = ring_1 k` SUBST1_TAC THENL
       [UNDISCH_THEN `(psi:int->K)(-- &1) = ring_1 k` (SUBST1_TAC o SYM) THEN
        FIRST_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [GSYM th]) THEN
        AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `v:num`; `zf:int->K`; `&v - &1 + &1:int`]
        MLCHT_RING_SUM_RESIDUES_DILATE_ZERO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `ring_mul k (ring_of_num k v) ((zf:int->K)(&0))`;
        `ring_sum k (ring_carrier(integer_mod_ring v)) (zf:int->K)`;
        `(zf:int->K)(&0)`]
       (RING_RULE
         `!r a s t:A.
            ring_mul r (ring_1 r) (ring_sub r a t) =
            ring_add r (ring_mul r (ring_1 r) (ring_sub r s t))
                       (ring_sub r a s)`)) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_SUM];
      MP_TAC(ISPECL [`k:K ring`; `v:num`; `zf:int->K`; `s + &1:int`]
        MLCHT_RING_SUM_RESIDUES_DILATE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_PRIME_COPRIME_LT THEN
        ASM_REWRITE_TAC[INT_PRIME; INT_ABS_NUM] THEN
        UNDISCH_TAC `(s:int) IN ring_carrier(integer_mod_ring v)` THEN
        REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN ASM_INT_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL; RING_SUB; RING_SUM]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ring_carrier(integer_mod_ring v))
     (\s. ring_add k
           (ring_mul k (psi s)
             (ring_sub k (ring_sum k (ring_carrier(integer_mod_ring v)) zf)
                         ((zf:int->K)(&0))))
           (if s = &v - &1
            then ring_sub k (ring_mul k (ring_of_num k v) (zf(&0)))
                   (ring_sum k (ring_carrier(integer_mod_ring v)) zf)
            else ring_0 k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN GEN_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL [ALL_TAC; COND_CASES_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_SUM; RING_OF_NUM; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o lhand o lhand o
    snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; RING_SUB; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_SUB; RING_SUM; RING_MUL;
               RING_OF_NUM]);;

(* A sum over the nonzero residues that is multiplied by c on the one hand   *)
(* and by another scalar on the other vanishes.                              *)
let MLCHT_RING_SUM_NONZERO_LMUL = prove
 (`!(k:K ring) v a (f:int->K).
        ~(v = 0) /\ a IN ring_carrier k /\ (!w. f w IN ring_carrier k)
        ==> ring_mul k a
              (ring_sum k (ring_carrier(integer_mod_ring v))
                 (\w. if w = &0 then ring_0 k else f w)) =
            ring_sum k (ring_carrier(integer_mod_ring v))
               (\w. if w = &0 then ring_0 k else ring_mul k a (f w))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:int` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]);;

let MLCHT_F4_D_SUM = prove
 (`!(k:K ring) v (fw:int->K) c c' (n:int).
        field k /\ prime v /\ (!w. fw w IN ring_carrier k) /\
        (!w. fw(w rem &v) = fw w) /\
        c IN ring_carrier k /\ c' IN ring_carrier k /\ ~(c = c') /\
        coprime(n,&v) /\
        (!w. coprime(w,&v)
             ==> ring_mul k c (fw(w * n)) = ring_mul k c' (fw w))
        ==> ring_sum k (ring_carrier(integer_mod_ring v))
              (\w. if w = &0 then ring_0 k else fw w) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&v:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier(integer_mod_ring v))
      (\w. if w = &0 then ring_0 k else (fw:int->K) w) =
    ring_sum k (ring_carrier(integer_mod_ring v))
      (\w. if w = &0 then ring_0 k else fw(w * n))`
  (LABEL_TAC "SE") THENL
   [MP_TAC(ISPECL [`k:K ring`; `v:num`; `fw:int->K`]
      MLCHT_RING_SUM_RESIDUES_NONZERO) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:K ring`; `v:num`; `\w:int. (fw:int->K)(w * n)`]
     MLCHT_RING_SUM_RESIDUES_NONZERO)) THEN
    MP_TAC(ISPECL [`k:K ring`; `v:num`; `fw:int->K`; `n:int`]
      MLCHT_RING_SUM_RESIDUES_DILATE) THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k c
      (ring_sum k (ring_carrier(integer_mod_ring v))
         (\w. if w = &0 then ring_0 k else (fw:int->K) w)) =
    ring_mul k c'
      (ring_sum k (ring_carrier(integer_mod_ring v))
         (\w. if w = &0 then ring_0 k else fw w))`
  MP_TAC THENL
   [REMOVE_THEN "SE" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:K ring`; `v:num`; `c:K`; `\w:int. (fw:int->K)(w * n)`]
     MLCHT_RING_SUM_NONZERO_LMUL)) THEN
    MP_TAC(ISPECL [`k:K ring`; `v:num`; `c':K`; `fw:int->K`]
      MLCHT_RING_SUM_NONZERO_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:int` THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC INT_PRIME_COPRIME_LT THEN
    ASM_REWRITE_TAC[INT_PRIME; INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN REMOVE_THEN "SE" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ring_sub k c c':K`;
    `ring_sum k (ring_carrier(integer_mod_ring v))
       (\w. if w = &0 then ring_0 k else (fw:int->K) w)`]
   INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_SUM;
               RING_SUB_RDISTRIB; RING_SUB_EQ_0; RING_MUL]);;

(* Values of a character: congruent arguments, the value at 1.               *)
let MLCHT_CHARACTER_CONG = prove
 (`!(k:K ring) v psi x y.
        mlcht_character k v psi /\ (x == y) (mod &v) ==> psi x = psi y`,
  REWRITE_TAC[mlcht_character; GSYM INT_REM_EQ] THEN MESON_TAC[]);;

let MLCHT_FIELD_IDEMPOTENT = prove
 (`!(f:A ring) p.
        field f /\ p IN ring_carrier f /\ ~(p = ring_0 f) /\
        ring_mul f p p = p
        ==> p = ring_1 f`,
  FIELD_TAC);;

let MLCHT_CHARACTER_1 = prove
 (`!(k:K ring) v psi.
        field k /\ mlcht_character k v psi ==> psi(&1) = ring_1 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mlcht_character] THEN STRIP_TAC THEN
  MATCH_MP_TAC MLCHT_FIELD_IDEMPOTENT THEN
  ASM_REWRITE_TAC[INT_COPRIME_LNEG; INT_COPRIME_1] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&1:int`; `&1:int`]) THEN
  REWRITE_TAC[INT_MUL_LID] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The descent to the full group of units. A class of level (M, H) that      *)
(* is fixed by all diamonds is, up to the index, the restriction of its      *)
(* transfer to Gamma_0(M) (the tree has the first two lemmas outside         *)
(* the files that this file needs: COHCARRIER_LEVEL_LE_TOP_SELF in           *)
(* cohrungp.ml and a local lemma of cohleveldiamond.ml, whose proof is       *)
(* followed).                                                                *)
(* ------------------------------------------------------------------------- *)

let MLCHT_LEVEL_LE_TOP = prove
 (`!M (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> cohcarrier_level_le M M
              (group_carrier(unit_group(integer_mod_ring M))) H 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_level_le; DIVIDES_REFL; DIVIDES_1] THEN
  X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:int) IN group_carrier(unit_group(integer_mod_ring M))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:int) rem &M = u` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
  UNDISCH_TAC `(u:int) IN group_carrier(unit_group(integer_mod_ring M))` THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit] THEN MESON_TAC[]);;

let MLCHT_UNITS_FINITE = prove
 (`!M. ~(M = 0) ==> FINITE(group_carrier(unit_group(integer_mod_ring M)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `ring_carrier(integer_mod_ring M)` THEN
  ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
  REWRITE_TAC[UNIT_GROUP; ring_unit] THEN SET_TAC[]);;

let MLCHT_UNITS_INDEX_NONZERO = prove
 (`!M (H:int->bool).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> ~(CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
              CARD H = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `H:int->bool`]
    LAGRANGE_THEOREM_LEFT_DIV) THEN
  ASM_SIMP_TAC[MLCHT_UNITS_FINITE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_EQ_0 o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_SIMP_TAC[MLCHT_UNITS_FINITE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`left_coset (unit_group(integer_mod_ring M))
       (group_id(unit_group(integer_mod_ring M))) (H:int->bool)`;
    `group_id(unit_group(integer_mod_ring M))`] THEN
  REWRITE_TAC[GROUP_ID]);;

let MLCHT_I_DEG_J_DEG_INVARIANT = prove
 (`!(r:R ring) M (H:int->bool) (vg:B group) (e:R->B->B) (f:int^2^2->B).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (vg,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (vg,e))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> cohcarrier_diamond M H d f = f)
        ==> cohcarrier_i_deg M H 1
             (cohcarrier_j_deg M
               (group_carrier(unit_group(integer_mod_ring M))) M H 1
               (vg,e) f) =
            SND(cohcarrier_h1 M H (vg,e))
             (ring_of_num r
               (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
                CARD H)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
    `group_carrier(unit_group(integer_mod_ring M))`; `vg:B group`;
    `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_I_DEG_J_DEG_ONE_SUM_DIAMOND) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; MLCHT_LEVEL_LE_TOP] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring M)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MLCHT_UNITS_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(cohcarrier_h1 M H (vg:B group,e:R->B->B)))
     {left_coset (unit_group(integer_mod_ring M)) u H |u|
      u IN group_carrier(unit_group(integer_mod_ring M))}
     (\co. cohcarrier_diamond M H (@u. u IN co) (f:int^2^2->B)) =
    group_sum (FST(cohcarrier_h1 M H (vg,e)))
     {left_coset (unit_group(integer_mod_ring M)) u H |u|
      u IN group_carrier(unit_group(integer_mod_ring M))}
     (\co. f)` SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `u:int` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `(@w. w IN left_coset (unit_group(integer_mod_ring M)) u H) IN
      left_coset (unit_group(integer_mod_ring M)) u H` MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `u:int` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
      ALL_TAC] THEN
    SPEC_TAC(`@w. w IN left_coset (unit_group(integer_mod_ring M)) u H`,
             `w:int`) THEN
    GEN_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (r:R ring) (cohcarrier_h1 M H (vg:B group,e:R->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(cohcarrier_h1 M H (vg:B group,e:R->B->B))`;
    `{left_coset (unit_group(integer_mod_ring M)) u H |u|
      u IN group_carrier(unit_group(integer_mod_ring M))}`;
    `f:int^2^2->B`] GROUP_SUM_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`;
        `FST(cohcarrier_h1 M H (vg:B group,e:R->B->B))`;
        `SND(cohcarrier_h1 M H (vg:B group,e:R->B->B))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `H:int->bool`]
    LAGRANGE_THEOREM_LEFT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 M H (vg:B group,e:R->B->B))`;
    `SND(cohcarrier_h1 M H (vg:B group,e:R->B->B))`] MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* A class y of level (M, H) fixed by all diamonds is, in characteristic 0,  *)
(* the restriction of a class x of Gamma_0(M): x = index^-1 * transfer of y  *)
(* (the restriction is injective and commutes with T_l and U_q, so that x    *)
(* has the eigenvalues of y).                                                *)
let MLCHT_DESCENT_CLASS = prove
 (`!(k:K ring) M (H:int->bool) y.
        field k /\ ring_char k = 0 /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        y IN group_carrier(FST(cohcarrier_h1 M H (ring_module k))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> cohcarrier_diamond M H d y = y)
        ==> ?x. x IN group_carrier(FST(cohcarrier_h1 M
                  (group_carrier(unit_group(integer_mod_ring M)))
                  (ring_module k))) /\
                cohcarrier_i_deg M H 1 x = y /\
                (x = group_id(FST(cohcarrier_h1 M
                       (group_carrier(unit_group(integer_mod_ring M)))
                       (ring_module k))) <=>
                 y = group_id(FST(cohcarrier_h1 M H (ring_module k)))) /\
                (!l c. ~(l = 0) /\ (prime l \/ l divides M) /\
                       c IN ring_carrier k /\
                       cohcarrier_hecke_t M H l (ring_module k) y =
                       SND(cohcarrier_h1 M H (ring_module k)) c y
                       ==> cohcarrier_hecke_t M
                            (group_carrier(unit_group(integer_mod_ring M)))
                            l (ring_module k) x =
                           SND(cohcarrier_h1 M
                                (group_carrier(unit_group(integer_mod_ring M)))
                                (ring_module k)) c x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (k:K ring) (cohcarrier_h1 M H (ring_module k)) /\
    module k (cohcarrier_h1 M
               (group_carrier(unit_group(integer_mod_ring M)))
               (ring_module k)) /\
    cohcarrier_level_le M M
      (group_carrier(unit_group(integer_mod_ring M))) H 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MLCHT_LEVEL_LE_TOP] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
      M H 1 (ring_module k) (y:int^2^2->K) IN
    group_carrier(FST(cohcarrier_h1 M
      (group_carrier(unit_group(integer_mod_ring M))) (ring_module k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `M:num`; `H:int->bool`; `1`; `ring_additive_group (k:K ring)`;
      `ring_mul (k:K ring)`; `y:int^2^2->K`] COHCARRIER_J_DEG_IN_H1) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; ARITH_EQ;
                    CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg M H 1
     (cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
        M H 1 (ring_module k) (y:int^2^2->K)) =
    SND(cohcarrier_h1 M H (ring_module k))
     (ring_of_num k
       (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
        CARD(H:int->bool))) y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `M:num`; `H:int->bool`; `ring_additive_group (k:K ring)`;
      `ring_mul (k:K ring)`; `y:int^2^2->K`]
     MLCHT_I_DEG_J_DEG_INVARIANT) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (k:K ring)
      (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
       CARD(H:int->bool)) IN ring_carrier k /\
    ring_unit k (ring_of_num k
      (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
       CARD(H:int->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    MATCH_MP_TAC MLCHT_UNITS_INDEX_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_of_num (k:K ring)
          (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
           CARD(H:int->bool))` THEN
  ABBREV_TAC
   `w = cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
          M H 1 (ring_module k) (y:int^2^2->K)` THEN
  SUBGOAL_THEN
   `ring_inv k (u:K) IN ring_carrier k /\
    ring_mul k (ring_inv k u) u = ring_1 k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `M:num`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`; `H:int->bool`; `1`;
    `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`]
   COHCARRIER_I_DEG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; ARITH_EQ;
                  CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module k)) (ring_inv k u) (w:int^2^2->K) IN
    group_carrier(FST(cohcarrier_h1 M
      (group_carrier(unit_group(integer_mod_ring M))) (ring_module k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`;
      `cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
         (ring_module (k:K ring))`] MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg M H 1
     (SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module k)) (ring_inv k u) (w:int^2^2->K)) = y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `cohcarrier_h1 M H (ring_module (k:K ring))`]
      MODULE_MUL_SMUL_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv k (u:K)`; `u:K`; `y:int^2^2->K`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:K ring`; `cohcarrier_h1 M H (ring_module (k:K ring))`]
      MODULE_1_SMUL_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `x = SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
              (ring_module k)) (ring_inv k u) (w:int^2^2->K)` THEN
  EXISTS_TAC `x:int^2^2->K` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `M:num`; `H:int->bool`;
    `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`]
   COHCARRIER_I_DEG_ONE_INJECTIVE_RANGE_OF_UNIT_INDEX) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  DISCH_THEN(LABEL_TAC "inj" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg M H 1
     (group_id(FST(cohcarrier_h1 M
        (group_carrier(unit_group(integer_mod_ring M)))
        (ring_module (k:K ring))))) =
    group_id(FST(cohcarrier_h1 M H (ring_module k)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `cohcarrier_i_deg M H 1 (x:int^2^2->K) = y`)) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `c:K`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `l:num`; `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`;
      `x:int^2^2->K`] COHCARRIER_HECKE_T_IN_H1) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                    CARRIER_SUBGROUP_OF];
    MP_TAC(ISPECL
     [`k:K ring`;
      `cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
         (ring_module (k:K ring))`] MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `M:num`; `H:int->bool`;
    `group_carrier(unit_group(integer_mod_ring M))`; `l:num`;
    `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`;
    `x:int^2^2->K`] COHCARRIER_I_DEG_ONE_HECKE_T) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma F1: the calculus of the relation mlcht_tw v u w m n, that is        *)
(* (v u; 0 v) m = n (v w; 0 v), or n = tau_u m tau_w^-1. It composes         *)
(* (MLCHT_TW_MUL), inverts (MLCHT_TW_INV), determines n (MLCHT_TW_UNIQUE)    *)
(* and keeps the determinant (MLCHT_TW_IN_SL2); n is mlcht_shift v u w m     *)
(* whenever the divisions are exact (MLCHT_TW_SHIFT).                        *)
(* ------------------------------------------------------------------------- *)

let MLCHT_TW_MATRIX = prove
 (`!v u w m n.
        mlcht_tw v u w m n <=>
        ring_matrix_mul integer_ring (ring_mat2 (&v) u (&0) (&v)) m =
        ring_matrix_mul integer_ring n (ring_mat2 (&v) w (&0) (&v))`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[mlcht_tw; RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID]);;

let MLCHT_TW_MUL = prove
 (`!v u w x m1 m2 n1 n2.
        mlcht_tw v u w m1 n1 /\ mlcht_tw v w x m2 n2
        ==> mlcht_tw v u x
             (group_mul (special_linear_group integer_ring) m1 m2)
             (group_mul (special_linear_group integer_ring) n1 n2)`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; mlcht_tw;
              RING_MAT2_COMPONENT] THEN
  CONV_TAC INT_RING);;

let MLCHT_TW_INV = prove
 (`!v u w m n.
        m IN group_carrier(special_linear_group integer_ring) /\
        n IN group_carrier(special_linear_group integer_ring) /\
        mlcht_tw v u w m n
        ==> mlcht_tw v w u
             (group_inv (special_linear_group integer_ring) m)
             (group_inv (special_linear_group integer_ring) n)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `a':int`; `b':int`; `c':int`; `d':int`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[mlcht_tw; RING_MAT2_COMPONENT] THEN CONV_TAC INT_RING);;

let MLCHT_TW_UNIQUE = prove
 (`!v u w m n n'.
        ~(v = 0) /\ mlcht_tw v u w m n /\ mlcht_tw v u w m n' ==> n = n'`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[mlcht_tw; RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN CONV_TAC INT_RING);;

let MLCHT_TW_IN_SL2 = prove
 (`!v u w m n.
        ~(v = 0) /\ m IN group_carrier(special_linear_group integer_ring) /\
        mlcht_tw v u w m n
        ==> n IN group_carrier(special_linear_group integer_ring)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; mlcht_tw;
              RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN CONV_TAC INT_RING);;

let MLCHT_TW_TRANSLATE = prove
 (`!v u w j j' m n.
        mlcht_tw v u w m n
        ==> mlcht_tw v (u + &v * j) (w + &v * j') m
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (&1) j (&0) (&1))
               (group_mul (special_linear_group integer_ring) n
                 (ring_mat2 (&1) (--j') (&0) (&1))))`,
  REPLICATE_TAC 5 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; mlcht_tw;
              RING_MAT2_COMPONENT] THEN
  CONV_TAC INT_RING);;

let MLCHT_TW_ADD = prove
 (`!v u w m n p.
        ~(v = 0) /\ mlcht_tw v u u m n /\ mlcht_tw v w w n p
        ==> mlcht_tw v (u + w) (u + w) m p`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[mlcht_tw; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN CONV_TAC INT_RING);;

let MLCHT_TW_SHIFT = prove
 (`!v u w m.
        ~(v = 0) /\ &v divides m$2$1 * u /\ &v divides m$2$1 * w /\
        &v pow 2 divides (m$2$2 * u - m$1$1 * w) * &v - m$2$1 * u * w
        ==> mlcht_tw v u w m (mlcht_shift v u w m)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[mlcht_tw; mlcht_shift; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `x:int`) (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `y:int`) (X_CHOOSE_TAC `z:int`)))) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; INT_POW_EQ_0; ARITH_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  UNDISCH_TAC `~(v = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  CONV_TAC INT_RING);;

(* (a): conjugation by tau_u of a matrix with v^2 | c and a = d mod v.      *)
let MLCHT_F1_A = prove
 (`!v u m.
        ~(v = 0) /\ m IN group_carrier(special_linear_group integer_ring) /\
        &v pow 2 divides m$2$1 /\ (m$1$1 == m$2$2) (mod &v)
        ==> mlcht_shift v u u m IN
            group_carrier(special_linear_group integer_ring) /\
            mlcht_tw v u u m (mlcht_shift v u u m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLCHT_TW_SHIFT THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ASM_MESON_TAC[MLCHT_TW_IN_SL2]]);;

(* (b): tau_u m tau_w^-1 for v^2 | c and w = d^2 u mod v.                   *)
let MLCHT_F1_B = prove
 (`!v u w m.
        ~(v = 0) /\ m IN group_carrier(special_linear_group integer_ring) /\
        &v pow 2 divides m$2$1 /\ (w == m$2$2 pow 2 * u) (mod &v)
        ==> mlcht_shift v u w m IN
            group_carrier(special_linear_group integer_ring) /\
            mlcht_tw v u w m (mlcht_shift v u w m)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLCHT_TW_SHIFT THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2]) THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ASM_MESON_TAC[MLCHT_TW_IN_SL2]]);;

(* (c): conjugation by tau_w of a matrix with c = v q, d - a = q w mod v.   *)
let MLCHT_F1_C = prove
 (`!v w m q.
        ~(v = 0) /\ m IN group_carrier(special_linear_group integer_ring) /\
        m$2$1 = &v * q /\ (m$2$2 - m$1$1 == q * w) (mod &v)
        ==> mlcht_shift v w w m IN
            group_carrier(special_linear_group integer_ring) /\
            mlcht_tw v w w m (mlcht_shift v w w m) /\
            ((mlcht_shift v w w m)$2$2 == m$1$1) (mod &v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `mlcht_tw v w w m (mlcht_shift v w w m)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHT_TW_SHIFT THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MLCHT_TW_IN_SL2]; ALL_TAC] THEN
  SUBGOAL_THEN `(mlcht_shift v w w m)$2$2 = m$2$2 - q * w` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mlcht_tw]) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(v = 0)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN CONV_TAC INT_RING;
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `(x:int == y) (mod n)`) o concl)) THEN
    CONV_TAC INTEGER_RULE]);;

(* (d): for a unit d modulo L and w prime to v there is a matrix of         *)
(* Gamma_0(L) with lower right entry d modulo L and the hypothesis of (c):  *)
(* a matrix with lower right entry d times a suitable (1 0; L j 1).         *)
let MLCHT_F1_D = prove
 (`!L v d (w:int).
        ~(L = 0) /\ prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        coprime(w,&v)
        ==> ?m q. m IN congruence_subgroup_0 L /\ m$2$2 rem &L = d /\
                  m$2$1 = &v * q /\ (m$2$2 - m$1$1 == q * w) (mod &v) /\
                  (q == &0) (mod &(L DIV v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(v:num) divides L` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&m':int,&v)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(v EXP 2 divides v * m')` THEN REWRITE_TAC[EXP_2] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`v * m':num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:int^2^2` MP_TAC) THEN
  SPEC_TAC(`s0:int^2^2`,`s0:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a0:int`; `b0:int`; `c0:int`; `d0:int`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; int_divides; GSYM INT_MUL_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k0:int` SUBST_ALL_TAC)) ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(d0:int,&v)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j:int. ((&m' * d0 * w) * j == d0 - a0 - &m' * k0 * w) (mod &v)`
  (X_CHOOSE_TAC `j:int`) THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!x y n:int. coprime(x,n) ==> ?j. (x * j == y) (mod n)`) THEN
    MAP_EVERY UNDISCH_TAC
     [`coprime(&m':int,&v)`; `coprime(d0:int,&v)`; `coprime(w:int,&v)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (a0 + b0 * (&v * &m') * j) b0
                        (&v * &m' * k0 + d0 * (&v * &m') * j) (d0:int)` THEN
  EXISTS_TAC `&m' * (k0 + d0 * j):int` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    CONV_TAC INT_RING;
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Lemma F2: the group G2 = cohcarrier_gamma_h (L * v) (mlcht_units L v H):  *)
(* the matrices of Gamma_0(L v) with d mod L in H and d = 1 or -1 mod v.     *)
(* ------------------------------------------------------------------------- *)

let MLCHT_PM_INV = prove
 (`!v x y:int.
        ((x == &1) (mod v) \/ (x == -- &1) (mod v)) /\ (x * y == &1) (mod v)
        ==> (y == &1) (mod v) \/ (y == -- &1) (mod v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let MLCHT_PM_MUL = prove
 (`!v x y z:int.
        ((x == &1) (mod v) \/ (x == -- &1) (mod v)) /\
        ((y == &1) (mod v) \/ (y == -- &1) (mod v)) /\
        (z == x * y) (mod v)
        ==> (z == &1) (mod v) \/ (z == -- &1) (mod v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC; DISJ2_TAC; DISJ2_TAC; DISJ1_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let MLCHT_PM_CONG = prove
 (`!v x y:int.
        ((x == &1) (mod v) \/ (x == -- &1) (mod v)) /\ (y == x) (mod v)
        ==> (y == &1) (mod v) \/ (y == -- &1) (mod v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let MLCHT_REM_IN = prove
 (`!L (H:int->bool) x y.
        (x == y) (mod &L) /\ y rem &L IN H ==> x rem &L IN H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN SIMP_TAC[]);;

let MLCHT_UNITS_SUBGROUP = prove
 (`!L v (H:int->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> mlcht_units L v H subgroup_of
            unit_group(integer_mod_ring (L * v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mlcht_units L v H =
    cohcarrier_pre_h L v H INTER
    {x:int | x IN group_carrier(unit_group(integer_mod_ring (L * v))) /\
             ((x == &1) (mod &v) \/ (x == -- &1) (mod &v))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[mlcht_units; cohcarrier_pre_h; EXTENSION; IN_INTER;
                IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_INTER THEN
  ASM_SIMP_TAC[COHCARRIER_PRE_H_SUBGROUP] THEN
  SUBGOAL_THEN `(&v:int) divides &(L * v)` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SPEC_TAC(`L * v:num`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[subgroup_of; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [SET_TAC[];
    REWRITE_TAC[GROUP_ID];
    DISJ1_TAC THEN REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN
    SUBGOAL_THEN `(&1 rem &n == &1:int) (mod &n)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `(&v:int) divides &n` THEN CONV_TAC INTEGER_RULE;
    X_GEN_TAC `x:int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC MLCHT_PM_INV THEN
    EXISTS_TAC `x:int` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:int) IN group_carrier(unit_group(integer_mod_ring n))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
    REWRITE_TAC[INTEGER_MOD_RING; INT_REM_EQ] THEN
    UNDISCH_TAC `(&v:int) divides &n` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
                               (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN MATCH_MP_TAC MLCHT_PM_MUL THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN
    SUBGOAL_THEN `(((x:int) * y) rem &n == x * y) (mod &n)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `(&v:int) divides &n` THEN CONV_TAC INTEGER_RULE]);;

let IN_MLCHT_GAMMA2_MAT2 = prove
 (`!L v (H:int->bool) a b c d.
        ring_mat2 a b c d IN
        cohcarrier_gamma_h (L * v) (mlcht_units L v H) <=>
        a * d - b * c = &1 /\ &(L * v) divides c /\ d rem &L IN H /\
        ((d == &1) (mod &v) \/ (d == -- &1) (mod &v))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; mlcht_units; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM INT_REM_EQ; GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
  REWRITE_TAC[INT_OF_NUM_MUL] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COHCARRIER_UNIT_OF_LOWER_ENTRY THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`] THEN ASM_REWRITE_TAC[]);;

let IN_MLCHT_GAMMA2 = prove
 (`!L v (H:int->bool) m.
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) <=>
        m IN group_carrier(special_linear_group integer_ring) /\
        &(L * v) divides m$2$1 /\ m$2$2 rem &L IN H /\
        ((m$2$2 == &1) (mod &v) \/ (m$2$2 == -- &1) (mod &v))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MLCHT_GAMMA2_MAT2; RING_MAT2_COMPONENT;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let MLCHT_GAMMA2_SUBGROUP = prove
 (`!L v (H:int->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> cohcarrier_gamma_h (L * v) (mlcht_units L v H) subgroup_of
            special_linear_group integer_ring`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN
  ASM_SIMP_TAC[MLCHT_UNITS_SUBGROUP]);;

let MLCHT_LEVEL_LE = prove
 (`!L v (H:int->bool).
        cohcarrier_level_le L (L * v) H (mlcht_units L v H) 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_level_le; mlcht_units; IN_ELIM_THM; DIVIDES_1] THEN
  SIMP_TAC[] THEN CONV_TAC NUMBER_RULE);;

let MLCHT_GAMMA2_SUBSET = prove
 (`!L v (H:int->bool).
        cohcarrier_gamma_h (L * v) (mlcht_units L v H) SUBSET
        cohcarrier_gamma_h L H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_MLCHT_GAMMA2_MAT2; IN_COHCARRIER_GAMMA_H_MAT2] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (ASSUME_TAC o CONJUNCT1))) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

(* The lower row of n = tau_u m tau_w^-1.                                   *)
let MLCHT_TW_LOWER_ROW = prove
 (`!v u w m n.
        ~(v = 0) /\ mlcht_tw v u w m n
        ==> n$2$1 = m$2$1 /\ &v * (m$2$2 - n$2$2) = m$2$1 * w`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[mlcht_tw; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN CONV_TAC INT_RING);;

(* G2 is closed under m |-> tau_u m tau_w^-1 whenever this is integral.     *)
let MLCHT_TW_IN_GAMMA2 = prove
 (`!L v (H:int->bool) u w m n.
        ~(v = 0) /\ v divides L /\
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) /\
        mlcht_tw v u w m n
        ==> n IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MLCHT_GAMMA2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) ASSUME_TAC))) THEN
  MP_TAC(SPECL [`v:num`; `u:int`; `w:int`; `m:int^2^2`; `n:int^2^2`]
    MLCHT_TW_LOWER_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((n:int^2^2)$2$2 == (m:int^2^2)$2$2) (mod &L)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&(L * v) divides (m:int^2^2)$2$1` THEN
    REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
    SUBGOAL_THEN `(m:int^2^2)$2$2 - (n:int^2^2)$2$2 = &L * k * w`
    MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      UNDISCH_TAC `~(v = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MLCHT_TW_IN_SL2];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLCHT_REM_IN THEN EXISTS_TAC `(m:int^2^2)$2$2` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLCHT_PM_CONG THEN EXISTS_TAC `(m:int^2^2)$2$2` THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
    UNDISCH_TAC `(v:num) divides L` THEN REWRITE_TAC[num_divides] THEN
    CONV_TAC INTEGER_RULE]);;

(* On G2 the conjugation by tau_u is integral, lands in G2, is a            *)
(* homomorphism, and tau_u tau_w = tau_(u+w).                                *)
let MLCHT_SHIFT_TW = prove
 (`!L v (H:int->bool) u m.
        ~(v = 0) /\ v divides L /\
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> mlcht_tw v u u m (mlcht_shift v u u m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`v:num`; `u:int`; `m:int^2^2`] MLCHT_F1_A) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  UNDISCH_TAC `m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)` THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_THEN `~(v = 0)` (K ALL_TAC) THEN
  SPEC_TAC(`m:int^2^2`,`m:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MLCHT_GAMMA2_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  UNDISCH_TAC `(v:num) divides L` THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let MLCHT_SHIFT_IN = prove
 (`!L v (H:int->bool) u m.
        ~(v = 0) /\ v divides L /\
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> mlcht_shift v u u m IN
            cohcarrier_gamma_h (L * v) (mlcht_units L v H)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_TW_IN_GAMMA2 THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `u:int`; `m:int^2^2`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLCHT_SHIFT_TW THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[]);;

let MLCHT_SHIFT_UNIQUE = prove
 (`!L v (H:int->bool) u m n.
        ~(v = 0) /\ v divides L /\
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) /\
        mlcht_tw v u u m n
        ==> mlcht_shift v u u m = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_TW_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`v:num`; `u:int`; `u:int`; `m:int^2^2`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLCHT_SHIFT_TW THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[]);;

let MLCHT_SHIFT_MUL = prove
 (`!L v (H:int->bool) u m1 m2.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        m1 IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) /\
        m2 IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> mlcht_shift v u u
              (group_mul (special_linear_group integer_ring) m1 m2) =
            group_mul (special_linear_group integer_ring)
              (mlcht_shift v u u m1) (mlcht_shift v u u m2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_GAMMA2_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC MLCHT_TW_MUL THEN EXISTS_TAC `u:int` THEN
    CONJ_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_TW THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[]]);;

let MLCHT_SHIFT_SHIFT = prove
 (`!L v (H:int->bool) u w m.
        ~(v = 0) /\ v divides L /\
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> mlcht_shift v w w (mlcht_shift v u u m) =
            mlcht_shift v (u + w) (u + w) m`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLCHT_SHIFT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLCHT_TW_ADD THEN
  EXISTS_TAC `mlcht_shift v u u m` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_TW THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN
  ASM_SIMP_TAC[MLCHT_SHIFT_IN]);;

let MLCHT_SHIFT_0 = prove
 (`!v m. mlcht_shift v (&0) (&0) m = m`,
  REWRITE_TAC[mlcht_shift; INT_MUL_RZERO; INT_MUL_LZERO; INT_SUB_REFL;
              INT_DIV_ZERO; INT_ADD_RID; INT_SUB_RZERO;
              GSYM RING_MAT2_EXPAND]);;

let MLCHT_TRANSLATION_INV = prove
 (`!j. group_inv (special_linear_group integer_ring)
                 (ring_mat2 (&1) j (&0) (&1)) =
       ring_mat2 (&1) (--j) (&0) (&1)`,
  GEN_TAC THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
           INT_ARITH `&1 * &1 - j * &0:int = &1`; INT_NEG_0]);;

let MLCHT_TRANSLATION_IN = prove
 (`!L v (H:int->bool) j.
        H subgroup_of unit_group(integer_mod_ring L)
        ==> ring_mat2 (&1) j (&0) (&1) IN
            cohcarrier_gamma_h (L * v) (mlcht_units L v H)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_MLCHT_GAMMA2_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    REWRITE_TAC[INT_DIVIDES_0];
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_ONE_REM_IN];
    DISJ1_TAC THEN CONV_TAC INTEGER_RULE]);;

(* tau_(u + v j) = (1 j; 0 1) tau_u: a homomorphism of G2 to an abelian     *)
(* group composed with the conjugation by tau_u depends on u mod v only.    *)
let MLCHT_SHIFT_PERIODIC = prove
 (`!L v (H:int->bool) (ab:B group) (f:int^2^2->B) u u' m.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        abelian_group ab /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h (L * v) (mlcht_units L v H)),ab) f /\
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) /\
        (u == u') (mod &v)
        ==> f(mlcht_shift v u u m) = f(mlcht_shift v u' u' m)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_congruent]) THEN
  DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
  SUBGOAL_THEN `u:int = u' + &v * j` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `mlcht_shift v (u' + &v * j) (u' + &v * j) m =
    group_mul (special_linear_group integer_ring)
      (ring_mat2 (&1) j (&0) (&1))
      (group_mul (special_linear_group integer_ring)
        (mlcht_shift v u' u' m)
        (group_inv (special_linear_group integer_ring)
          (ring_mat2 (&1) j (&0) (&1))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLCHT_SHIFT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[MLCHT_TRANSLATION_INV] THEN
    MATCH_MP_TAC MLCHT_TW_TRANSLATE THEN MATCH_MP_TAC MLCHT_SHIFT_TW THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h (L * v) (mlcht_units L v H))`;
    `ab:B group`; `f:int^2^2->B`; `ring_mat2 (&1) (j:int) (&0) (&1)`;
    `mlcht_shift v u' u' m`] COHCARRIER_AL_HOM_CONJ_ABELIAN) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; MLCHT_GAMMA2_SUBGROUP;
               MLCHT_TRANSLATION_IN; MLCHT_SHIFT_IN]);;

(* Gamma_0(L) normalizes G2; this uses that v divides L.                    *)
let MLCHT_GAMMA2_NORMAL = prove
 (`!L v (H:int->bool) s m.
        v divides L /\ s IN congruence_subgroup_0 L /\
        m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> group_mul (special_linear_group integer_ring) s
             (group_mul (special_linear_group integer_ring) m
               (group_inv (special_linear_group integer_ring) s))
            IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `a':int`; `b':int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_MLCHT_GAMMA2_MAT2] THEN
  REWRITE_TAC[num_divides; int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `l1:int` (ASSUME_TAC o SYM)) (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k1:int` SUBST_ALL_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k3:int` SUBST_ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN `?k2:int. a' - d' = &v * k2` (X_CHOOSE_TAC `k2:int`) THENL
   [REWRITE_TAC[GSYM int_congruent] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    POP_ASSUM MP_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && free_in `b':int` (concl th))) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; IN_MLCHT_GAMMA2_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
    EXISTS_TAC `k1 * d * k2 - l1 * k1 * k1 * b' + k3 * d * d:int` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    MATCH_MP_TAC MLCHT_REM_IN THEN EXISTS_TAC `d':int` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC MLCHT_PM_CONG THEN EXISTS_TAC `d':int` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Lemma F3: the twist operators. First H^1 with coefficients in the ring    *)
(* k itself, written out; then the key lemma on the chi-part: if s, s' are   *)
(* in Gamma_0(L) with tau_u s = s' tau_w, then z o c_(tau_u) o c_s =         *)
(* chi(s') z o c_(tau_w) on G2.                                              *)
(* ------------------------------------------------------------------------- *)

let MLCHT_IN_H1 = prove
 (`!(k:K ring) M (H:int->bool) f.
        H subgroup_of unit_group(integer_mod_ring M)
        ==> (f IN group_carrier(FST(cohcarrier_h1 M H (ring_module k))) <=>
             f IN EXTENSIONAL (cohcarrier_gamma_h M H) /\
             (!x. x IN cohcarrier_gamma_h M H ==> f x IN ring_carrier k) /\
             (!x y. x IN cohcarrier_gamma_h M H /\
                    y IN cohcarrier_gamma_h M H
                    ==> f(group_mul (special_linear_group integer_ring) x y) =
                        ring_add k (f x) (f y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `M:num`; `H:int->bool`; `ring_module (k:K ring)`]
    CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; GROUP_HOMOMORPHISM; ring_module; FST] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED;
               RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]);;

let MLCHT_H1_HOM = prove
 (`!(k:K ring) M (H:int->bool) f.
        H subgroup_of unit_group(integer_mod_ring M) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (ring_module k)))
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),ring_additive_group k) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `M:num`; `H:int->bool`; `ring_module (k:K ring)`]
    CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SIMP_TAC[IN_ELIM_THM; ring_module; FST]);;

let MLCHT_H1_OPS = prove
 (`!(k:K ring) M (H:int->bool).
        group_id(FST(cohcarrier_h1 M H (ring_module k))) =
        RESTRICTION (cohcarrier_gamma_h M H) (\x. ring_0 k) /\
        (!a f. SND(cohcarrier_h1 M H (ring_module k)) a f =
               RESTRICTION (cohcarrier_gamma_h M H)
                           (\x. ring_mul k a (f x)))`,
  REWRITE_TAC[ring_module; COHCARRIER_H1_OPS; RING_ADDITIVE_GROUP]);;

(* A class of level (L,H) restricted to G2 is a homomorphism of G2.         *)
let MLCHT_H1_HOM_GAMMA2 = prove
 (`!(k:K ring) L v (H:int->bool) z.
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H)),
              ring_additive_group k) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`; `z:int^2^2->K`]
    MLCHT_H1_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `cohcarrier_gamma_h (L * v) (mlcht_units L v H)` o
    MATCH_MP GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED) THEN
  SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; MLCHT_GAMMA2_SUBSET]);;

let MLCHT_CHI_PART_CONJ = prove
 (`!(k:K ring) L (H:int->bool) chi z s x.
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        s IN congruence_subgroup_0 L /\ x IN cohcarrier_gamma_h L H
        ==> z(group_mul (special_linear_group integer_ring) s
               (group_mul (special_linear_group integer_ring) x
                 (group_inv (special_linear_group integer_ring) s))) =
            ring_mul k (chi(s$2$2 rem &L)) (z x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2)$2$2 rem &L IN
    group_carrier(unit_group(integer_mod_ring L))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `L:num` COHCARRIER_GAMMA0_UNITS) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o CONJUNCT1) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
                 INTEGER_MOD_RING_OF_INT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(s:int^2^2)$2$2 rem &L`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `H:int->bool`; `ring_additive_group (k:K ring)`;
    `ring_mul (k:K ring)`; `(s:int^2^2)$2$2 rem &L`; `s:int^2^2`;
    `z:int^2^2->K`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:int^2^2`) THEN
  ASM_REWRITE_TAC[cohcarrier_diamond_raw; MLCHT_H1_OPS; RESTRICTION]);;

let MLCHT_CHI_PART_SHIFT = prove
 (`!(k:K ring) L v (H:int->bool) chi z u w s s' t.
        ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        s IN congruence_subgroup_0 L /\ s' IN congruence_subgroup_0 L /\
        mlcht_tw v u w s s' /\
        t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> z(mlcht_shift v u u
               (group_mul (special_linear_group integer_ring) s
                 (group_mul (special_linear_group integer_ring) t
                   (group_inv (special_linear_group integer_ring) s)))) =
            ring_mul k (chi(s'$2$2 rem &L)) (z(mlcht_shift v w w t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mlcht_shift v u u
     (group_mul (special_linear_group integer_ring) s
       (group_mul (special_linear_group integer_ring) t
         (group_inv (special_linear_group integer_ring) s))) =
    group_mul (special_linear_group integer_ring) s'
     (group_mul (special_linear_group integer_ring) (mlcht_shift v w w t)
       (group_inv (special_linear_group integer_ring) s'))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLCHT_SHIFT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MLCHT_GAMMA2_NORMAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MLCHT_TW_MUL THEN EXISTS_TAC `w:int` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLCHT_TW_MUL THEN EXISTS_TAC `w:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLCHT_SHIFT_TW THEN
      MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCHT_TW_INV THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0; subgroup_of; SUBSET]];
    MATCH_MP_TAC MLCHT_CHI_PART_CONJ THEN
    EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_GAMMA2_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MLCHT_SHIFT_IN]]);;

let MLCHT_TWIST_APPLY = prove
 (`!(k:K ring) L v (H:int->bool) wt f x.
        x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> mlcht_twist k L v H wt f x =
            ring_sum k (ring_carrier(integer_mod_ring v))
                     (\u. ring_mul k (wt u) (f(mlcht_shift v u u x)))`,
  SIMP_TAC[mlcht_twist; RESTRICTION]);;

(* The twist depends on the restriction to G2 only.                         *)
let MLCHT_TWIST_RESTRICT = prove
 (`!(k:K ring) L v (H:int->bool) wt f.
        ~(v = 0) /\ v divides L
        ==> mlcht_twist k L v H wt
              (cohcarrier_i_deg (L * v) (mlcht_units L v H) 1 f) =
            mlcht_twist k L v H wt f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlcht_twist; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  REWRITE_TAC[cohcarrier_i_deg; COHCARRIER_CONJ_LOWER_1; I_O_ID] THEN
  ASM_SIMP_TAC[RESTRICTION; MLCHT_SHIFT_IN]);;

let MLCHT_TWIST_IN_H1 = prove
 (`!(k:K ring) L v (H:int->bool) wt y.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!u. wt u IN ring_carrier k) /\
        y IN group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k)))
        ==> mlcht_twist k L v H wt y IN
            group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  ASM_SIMP_TAC[MLCHT_IN_H1; MLCHT_UNITS_SUBGROUP] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[mlcht_twist; RESTRICTION_IN_EXTENSIONAL];
    SIMP_TAC[mlcht_twist; RESTRICTION; RING_SUM];
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `x':int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) x x' IN
      cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`]
        MLCHT_GAMMA2_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[mlcht_twist; RESTRICTION] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; RING_MUL; MLCHT_SHIFT_IN];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`; `u:int`; `x:int^2^2`;
                  `x':int^2^2`] MLCHT_SHIFT_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MLCHT_SHIFT_IN; RING_ADD_LDISTRIB]]);;

let MLCHT_SHIFT_IN_CARRIER = prove
 (`!(k:K ring) L v (H:int->bool) z x t.
        ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> z(mlcht_shift v x x t) IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`; `z:int^2^2->K`]
    MLCHT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_GAMMA2_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MLCHT_SHIFT_IN]);;

let MLCHT_SHIFT_PERIODIC_H1 = prove
 (`!(k:K ring) L v (H:int->bool) z x t.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> z(mlcht_shift v (x rem &v) (x rem &v) t) =
            z(mlcht_shift v x x t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_PERIODIC THEN
  MAP_EVERY EXISTS_TAC
   [`L:num`; `H:int->bool`; `ring_additive_group (k:K ring)`] THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; INT_REM_MOD_SELF] THEN
  MATCH_MP_TAC MLCHT_H1_HOM_GAMMA2 THEN ASM_REWRITE_TAC[]);;

(* (b) of F1 for a matrix of Gamma_0(L v): the result is in Gamma_0(L) and  *)
(* has the same lower right entry modulo L.                                 *)
let MLCHT_F1_B_LEVEL = prove
 (`!L v u w s.
        ~(v = 0) /\ v divides L /\ s IN congruence_subgroup_0 (L * v) /\
        (w == s$2$2 pow 2 * u) (mod &v)
        ==> mlcht_shift v u w s IN congruence_subgroup_0 L /\
            mlcht_tw v u w s (mlcht_shift v u w s) /\
            (mlcht_shift v u w s)$2$2 rem &L = s$2$2 rem &L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`v:num`; `u:int`; `w:int`; `s:int^2^2`] MLCHT_F1_B) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `s IN congruence_subgroup_0 (L * v)` THEN
    REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
    UNDISCH_TAC `(v:num) divides L` THEN
    REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(&v:int) divides &L` THEN CONV_TAC INTEGER_RULE;
    STRIP_TAC] THEN
  MP_TAC(SPECL [`v:num`; `u:int`; `w:int`; `s:int^2^2`;
                `mlcht_shift v u w s`] MLCHT_TW_LOWER_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(L * v) divides (s:int^2^2)$2$1` MP_TAC THENL
   [UNDISCH_TAC `s IN congruence_subgroup_0 (L * v)` THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[INT_REM_EQ] THEN
    SUBGOAL_THEN
     `(s:int^2^2)$2$2 - (mlcht_shift v u w s)$2$2 = &L * k * w`
    MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      UNDISCH_TAC `~(v = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE]]);;

let MLCHT_FIELD_TWIST_LEMMA = prove
 (`!(f:A ring) a b c p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ p IN ring_carrier f /\ ~(p = ring_0 f)
        ==> ring_mul f a (ring_mul f c b) =
            ring_mul f (ring_div f c (ring_pow f p 2))
                       (ring_mul f (ring_mul f (ring_mul f p p) a) b)`,
  FIELD_TAC);;

(* Lemma F3 (a): conjugation by s in Gamma_0(L v) with lower right entry e  *)
(* multiplies the twist R z by chi(e) / psi(e)^2.                           *)
let MLCHT_F3_A = prove
 (`!(k:K ring) L v (H:int->bool) chi psi z s.
        field k /\ ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        s IN congruence_subgroup_0 (L * v)
        ==> cohcarrier_diamond_raw (L * v) (mlcht_units L v H) s
              (mlcht_twist k L v H psi z) =
            SND(cohcarrier_h1 (L * v) (mlcht_units L v H) (ring_module k))
              (ring_div k (chi(s$2$2 rem &L)) (ring_pow k (psi(s$2$2)) 2))
              (mlcht_twist k L v H psi z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_diamond_raw; MLCHT_H1_OPS;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s IN congruence_subgroup_0 L` ASSUME_TAC THENL
   [UNDISCH_TAC `s IN congruence_subgroup_0 (L * v)` THEN
    REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime((s:int^2^2)$2$2,&v)` ASSUME_TAC THENL
   [UNDISCH_TAC `s IN congruence_subgroup_0 (L * v)` THEN
    SPEC_TAC(`s:int^2^2`,`s:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) s
     (group_mul (special_linear_group integer_ring) t
       (group_inv (special_linear_group integer_ring) s)) IN
    cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHT_GAMMA2_NORMAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int. (z:int^2^2->K)(mlcht_shift v x x t) IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLCHT_TWIST_APPLY] THEN
  SUBGOAL_THEN
   `!u:int. z(mlcht_shift v u u
               (group_mul (special_linear_group integer_ring) s
                 (group_mul (special_linear_group integer_ring) t
                   (group_inv (special_linear_group integer_ring) s)))) =
            ring_mul k (chi((s:int^2^2)$2$2 rem &L))
                       ((z:int^2^2->K)
                        (mlcht_shift v (s$2$2 pow 2 * u)
                                       (s$2$2 pow 2 * u) t))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `u:int` THEN
    MP_TAC(SPECL [`L:num`; `v:num`; `u:int`; `(s:int^2^2)$2$2 pow 2 * u`;
                  `s:int^2^2`] MLCHT_F1_B_LEVEL) THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
      `z:int^2^2->K`; `u:int`; `(s:int^2^2)$2$2 pow 2 * u`; `s:int^2^2`;
      `mlcht_shift v u ((s:int^2^2)$2$2 pow 2 * u) s`; `t:int^2^2`]
     MLCHT_CHI_PART_SHIFT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:num`; `(s:int^2^2)$2$2 pow 2`;
                 `\x:int. ring_mul k (psi x)
                            ((z:int^2^2->K)(mlcht_shift v x x t))`]
    MLCHT_RING_SUM_RESIDUES_MUL) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `coprime((s:int^2^2)$2$2,&v)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; RING_DIV; RING_POW; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `z:int^2^2->K`;
                 `(s:int^2^2)$2$2 pow 2 * u`; `t:int^2^2`]
    MLCHT_SHIFT_PERIODIC_H1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[INT_POW_2] THEN
  MATCH_MP_TAC MLCHT_FIELD_TWIST_LEMMA THEN ASM_REWRITE_TAC[]);;

let MLCHT_I_DEG_IN_H1 = prove
 (`!(k:K ring) L v (H:int->bool) z.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> cohcarrier_i_deg (L * v) (mlcht_units L v H) 1 z IN
            group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `L * v:num`; `H:int->bool`; `mlcht_units L v H`;
    `1`; `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`]
   COHCARRIER_I_DEG_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE; MLCHT_LEVEL_LE;
               MLCHT_UNITS_SUBGROUP; ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[]);;

let MLCHT_TWIST_IN_H1_LEVEL = prove
 (`!(k:K ring) L v (H:int->bool) wt z.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!u. wt u IN ring_carrier k) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> mlcht_twist k L v H wt z IN
            group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `wt:int->K`;
                 `z:int^2^2->K`] MLCHT_TWIST_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MLCHT_TWIST_IN_H1 THEN ASM_SIMP_TAC[MLCHT_I_DEG_IN_H1]);;

(* The same for the diamond operators of level L v: R z lies in the part    *)
(* with character d |-> chi(d) / psi(d)^2.                                  *)
let MLCHT_F3_A_DIAMOND = prove
 (`!(k:K ring) L v (H:int->bool) chi psi z d.
        field k /\ ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        d IN group_carrier(unit_group(integer_mod_ring (L * v)))
        ==> cohcarrier_diamond (L * v) (mlcht_units L v H) d
              (mlcht_twist k L v H psi z) =
            SND(cohcarrier_h1 (L * v) (mlcht_units L v H) (ring_module k))
              (ring_div k (chi(d rem &L)) (ring_pow k (psi d) 2))
              (mlcht_twist k L v H psi z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  MP_TAC(SPECL [`L * v:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L * v:num`; `mlcht_units L v H`;
    `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`; `d:int`;
    `s:int^2^2`; `mlcht_twist k L v H psi (z:int^2^2->K)`]
   COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE; INTEGER_MOD_RING_OF_INT;
               MLCHT_UNITS_SUBGROUP; MLCHT_TWIST_IN_H1_LEVEL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
                 `psi:int->K`; `z:int^2^2->K`; `s:int^2^2`] MLCHT_F3_A) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `d:int`)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
  SUBGOAL_THEN `(psi:int->K)((s:int^2^2)$2$2 rem (&L * &v)) = psi(s$2$2)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [GSYM th]) THEN
    REWRITE_TAC[INT_REM_REM_MUL];
    REFL_TAC]);;

(* Lemma F3 (b): R' R z = v z - (the twist of z by the constant 1), that    *)
(* is, the sum over w of J(w) z o c_(tau_w) with J(0) = v - 1, J(w) = -1.   *)
let MLCHT_F3_B = prove
 (`!(k:K ring) L v (H:int->bool) psi z x.
        field k /\ ~(L = 0) /\ prime v /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\ psi(-- &1) = ring_1 k /\
        (?e. coprime(e,&v) /\ ~(psi e = ring_1 k)) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> mlcht_twist k L v H (\u. ring_inv k (psi u))
              (mlcht_twist k L v H psi z) x =
            ring_sub k (ring_mul k (ring_of_num k v) (z x))
                       (mlcht_twist k L v H (\u. ring_1 k) z x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:int. (z:int^2^2->K)(mlcht_shift v t t x) IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:int. (z:int^2^2->K)(mlcht_shift v (t rem &v) (t rem &v) x) =
            z(mlcht_shift v t t x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_PERIODIC_H1 THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `L:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w u:int. mlcht_shift v u u (mlcht_shift v w w x) =
              mlcht_shift v (w + u) (w + u) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_SHIFT THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLCHT_TWIST_APPLY; MLCHT_SHIFT_IN; RING_MUL_LID] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:num`; `psi:int->K`;
    `\t:int. (z:int^2^2->K)(mlcht_shift v t t x)`]
   MLCHT_CHARACTER_DOUBLE_SUM) THEN
  ASM_REWRITE_TAC[MLCHT_SHIFT_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma F4: the transfer from G2 to Gamma = Gamma_H(L) (cohcarrier_j_deg at *)
(* d = 1) of the classes z o c_(tau_u), and the key identity tr(R' R z) = (v *)
(* - 1) [Gamma : G2] z.                                                      *)
(* ------------------------------------------------------------------------- *)

let MLCHT_CONJ_UPPER_1 = prove
 (`!m. cohcarrier_conj_upper 1 m = m`,
  REWRITE_TAC[FORALL_RING_MAT2; COHCARRIER_CONJ_UPPER_MAT2; INT_DIV_1;
              INT_MUL_RID]);;

let MLCHT_TRANSFER_FACTS = prove
 (`!L v (H:int->bool).
        ~(L = 0) /\ ~(v = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> FINITE {left_coset (subgroup_generated
                                 (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h L H)) y
                      (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
                    y IN cohcarrier_gamma_h L H} /\
            !x co. x IN cohcarrier_gamma_h L H /\
                   co IN {left_coset (subgroup_generated
                                       (special_linear_group integer_ring)
                                       (cohcarrier_gamma_h L H)) y
                            (cohcarrier_gamma_h (L * v)
                              (mlcht_units L v H)) |y|
                          y IN cohcarrier_gamma_h L H}
                   ==> group_transfer_element
                        (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h L H)) x co IN
                       cohcarrier_gamma_h (L * v) (mlcht_units L v H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `L * v:num`;
                `mlcht_units L v H`; `1`] COHCARRIER_J_DEG_COSETS) THEN
  ASM_SIMP_TAC[MLCHT_LEVEL_LE; MLCHT_UNITS_SUBGROUP; MULT_EQ_0; ARITH_EQ;
               COHCARRIER_CONJ_LOWER_1; IMAGE_I; MLCHT_CONJ_UPPER_1]);;

let MLCHT_TRANSFER_APPLY = prove
 (`!(k:K ring) L v (H:int->bool) f x.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        x IN cohcarrier_gamma_h L H
        ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
              (ring_module k) f x =
            ring_sum k
             {left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h L H)) y
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
              y IN cohcarrier_gamma_h L H}
             (\co. f(group_transfer_element
                      (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h L H)) x co))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY; COHCARRIER_CONJ_LOWER_1; IMAGE_I;
               MLCHT_CONJ_UPPER_1] THEN
  REWRITE_TAC[ring_module; FST] THEN
  MATCH_MP_TAC GROUP_SUM_RING_ADDITIVE_GROUP THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_FACTS]);;

let MLCHT_GAMMA2_SUBGROUP_OF = prove
 (`!L v (H:int->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> cohcarrier_gamma_h (L * v) (mlcht_units L v H) subgroup_of
            subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h L H)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
  ASM_SIMP_TAC[MLCHT_GAMMA2_SUBGROUP; MLCHT_GAMMA2_SUBSET]);;

let MLCHT_GAMMA2_NORMAL_IFF = prove
 (`!L v (H:int->bool) s m.
        v divides L /\ s IN congruence_subgroup_0 L /\
        m IN group_carrier(special_linear_group integer_ring)
        ==> (group_mul (special_linear_group integer_ring) s
              (group_mul (special_linear_group integer_ring) m
                (group_inv (special_linear_group integer_ring) s)) IN
             cohcarrier_gamma_h (L * v) (mlcht_units L v H) <=>
             m IN cohcarrier_gamma_h (L * v) (mlcht_units L v H))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC; MATCH_MP_TAC MLCHT_GAMMA2_NORMAL THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_inv (special_linear_group integer_ring) s IN
    congruence_subgroup_0 L`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `L:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `v:num`; `H:int->bool`;
    `group_inv (special_linear_group integer_ring) (s:int^2^2)`;
    `group_mul (special_linear_group integer_ring) (s:int^2^2)
      (group_mul (special_linear_group integer_ring) (m:int^2^2)
        (group_inv (special_linear_group integer_ring) s))`]
   MLCHT_GAMMA2_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
    `(m:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
  REWRITE_TAC[IMP_IMP] THEN GROUP_TAC);;

(* The class y_u = z o c_(tau_u) of G2.                                     *)
let MLCHT_SHIFT_CLASS_IN_H1 = prove
 (`!(k:K ring) L v (H:int->bool) z u.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
                        (\t. z(mlcht_shift v u u t)) IN
            group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLCHT_IN_H1; MLCHT_UNITS_SUBGROUP;
               RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC MLCHT_SHIFT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:int^2^2`; `t':int^2^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) t t' IN
    cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_GAMMA2_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`; `u:int`; `t:int^2^2`;
                `t':int^2^2`] MLCHT_SHIFT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`; `z:int^2^2->K`]
    MLCHT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_GAMMA2_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MLCHT_SHIFT_IN]);;

let MLCHT_SHIFT_CLASS_HOM = prove
 (`!(k:K ring) L v (H:int->bool) z u.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H)),
              ring_additive_group k)
             (RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
                          (\t. z(mlcht_shift v u u t)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_H1_HOM THEN
  ASM_SIMP_TAC[MLCHT_UNITS_SUBGROUP; MLCHT_SHIFT_CLASS_IN_H1]);;

let MLCHT_CONJ_HOM = prove
 (`!L (H:int->bool) s.
        H subgroup_of unit_group(integer_mod_ring L) /\
        s IN congruence_subgroup_0 L
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h L H),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h L H))
             (\x. group_mul (special_linear_group integer_ring) s
                   (group_mul (special_linear_group integer_ring) x
                     (group_inv (special_linear_group integer_ring) s)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    cohcarrier_gamma_h L H SUBSET
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `H:int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 L` THEN
    REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[COHCARRIER_GAMMA_H_NORMAL];
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
      (y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
    REWRITE_TAC[IMP_IMP] THEN GROUP_TAC]);;

(* (b) and (c) of Lemma F4 in one statement: for s, s' in Gamma_0(L) with   *)
(* tau_u s = s' tau_w, the conjugation by s carries tr(z o c_(tau_u)) to    *)
(* chi(s') tr(z o c_(tau_w)).                                               *)
let MLCHT_TRANSFER_SHIFT_DIAMOND_RAW = prove
 (`!(k:K ring) L v (H:int->bool) chi z u w s s'.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        s IN congruence_subgroup_0 L /\ s' IN congruence_subgroup_0 L /\
        mlcht_tw v u w s s'
        ==> cohcarrier_diamond_raw L H s
             (cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
               (ring_module k)
               (RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
                            (\t. z(mlcht_shift v u u t)))) =
            SND(cohcarrier_h1 L H (ring_module k)) (chi(s'$2$2 rem &L))
             (cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
               (ring_module k)
               (RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
                            (\t. z(mlcht_shift v w w t))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_diamond_raw; MLCHT_H1_OPS;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) s
     (group_mul (special_linear_group integer_ring) x
       (group_inv (special_linear_group integer_ring) s)) IN
    cohcarrier_gamma_h L H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_APPLY] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h L (H:int->bool))`;
    `cohcarrier_gamma_h (L * v) (mlcht_units L v H)`;
    `ring_additive_group (k:K ring)`;
    `RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
                 (\t. (z:int^2^2->K)(mlcht_shift v u u t))`;
    `\x:int^2^2. group_mul (special_linear_group integer_ring) s
                  (group_mul (special_linear_group integer_ring) x
                    (group_inv (special_linear_group integer_ring) s))`;
    `x:int^2^2`] COHCARRIER_AL_TRANSFER_SUM_AUT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP;
                 MLCHT_GAMMA2_SUBGROUP_OF; MLCHT_TRANSFER_FACTS;
                 MLCHT_CONJ_HOM; SUBGROUP_GENERATED_IDEMPOT;
                 MLCHT_GAMMA2_SUBSET; MLCHT_SHIFT_CLASS_HOM] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLCHT_GAMMA2_NORMAL_IFF THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; GROUP_SUM_RING_ADDITIVE_GROUP;
               MLCHT_TRANSFER_FACTS] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MLCHT_TRANSFER_FACTS] THEN
    X_GEN_TAC `co:(int^2^2)->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_TRANSFER_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:int^2^2`; `co:(int^2^2)->bool`] o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC MLCHT_SHIFT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_TRANSFER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:int^2^2`; `co:(int^2^2)->bool`] o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) s
     (group_mul (special_linear_group integer_ring)
       (group_transfer_element
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h L H)) x co)
       (group_inv (special_linear_group integer_ring) s)) IN
    cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHT_GAMMA2_NORMAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC MLCHT_CHI_PART_SHIFT THEN
  EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[]);;

(* (a): the class of w = 0 is the restriction, and tr o res = the index.    *)
let MLCHT_F4_A = prove
 (`!(k:K ring) L v (H:int->bool) z.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
              (ring_module k)
              (RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
                           (\t. z(mlcht_shift v (&0) (&0) t))) =
            SND(cohcarrier_h1 L H (ring_module k))
             (ring_of_num k
               (CARD {left_coset (subgroup_generated
                                   (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h L H)) y
                        (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
                      y IN cohcarrier_gamma_h L H}))
             z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `H:int->bool`; `L * v:num`; `mlcht_units L v H`;
    `1`; `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`;
    `z:int^2^2->K`] COHCARRIER_J_DEG_I_DEG_SELF) THEN
  ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE; MLCHT_LEVEL_LE;
               MLCHT_UNITS_SUBGROUP; MULT_EQ_0; ARITH_EQ;
               COHCARRIER_CONJ_LOWER_1; IMAGE_I] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[cohcarrier_i_deg; COHCARRIER_CONJ_LOWER_1; I_O_ID;
              MLCHT_SHIFT_0; ETA_AX]);;

(* A_w z = tr(G2 -> Gamma)(z o c_(tau_w)), the classes of Lemma F4.         *)
let mlcht_aw = new_definition
 `mlcht_aw (k:K ring) L v (H:int->bool) (z:int^2^2->K) (w:int) =
        cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1 (ring_module k)
          (RESTRICTION (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
                       (\t. z(mlcht_shift v w w t)))`;;

let MLCHT_AW_DIAMOND_RAW = prove
 (`!(k:K ring) L v (H:int->bool) chi z u w s s'.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        s IN congruence_subgroup_0 L /\ s' IN congruence_subgroup_0 L /\
        mlcht_tw v u w s s'
        ==> cohcarrier_diamond_raw L H s (mlcht_aw k L v H z u) =
            SND(cohcarrier_h1 L H (ring_module k)) (chi(s'$2$2 rem &L))
               (mlcht_aw k L v H z w)`,
  REWRITE_TAC[mlcht_aw] THEN
  MATCH_ACCEPT_TAC MLCHT_TRANSFER_SHIFT_DIAMOND_RAW);;

(* Lemma F4 (a).                                                            *)
let MLCHT_AW_0 = prove
 (`!(k:K ring) L v (H:int->bool) z.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> mlcht_aw k L v H z (&0) =
            SND(cohcarrier_h1 L H (ring_module k))
             (ring_of_num k
               (CARD {left_coset (subgroup_generated
                                   (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h L H)) y
                        (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
                      y IN cohcarrier_gamma_h L H}))
             z`,
  REWRITE_TAC[mlcht_aw] THEN MATCH_ACCEPT_TAC MLCHT_F4_A);;

let MLCHT_TRANSFER_IN_H1 = prove
 (`!(k:K ring) L v (H:int->bool) y.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        y IN group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k)))
        ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
              (ring_module k) y IN
            group_carrier(FST(cohcarrier_h1 L H (ring_module k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `H:int->bool`; `L * v:num`; `mlcht_units L v H`;
    `1`; `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`;
    `y:int^2^2->K`] COHCARRIER_J_DEG_IN_H1) THEN
  ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE; MLCHT_LEVEL_LE;
               MLCHT_UNITS_SUBGROUP; MULT_EQ_0; ARITH_EQ]);;

let MLCHT_AW_IN_H1 = prove
 (`!(k:K ring) L v (H:int->bool) z w.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> mlcht_aw k L v H z w IN
            group_carrier(FST(cohcarrier_h1 L H (ring_module k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlcht_aw] THEN
  MATCH_MP_TAC MLCHT_TRANSFER_IN_H1 THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLCHT_SHIFT_CLASS_IN_H1 THEN ASM_REWRITE_TAC[]);;

let MLCHT_AW_PERIODIC = prove
 (`!(k:K ring) L v (H:int->bool) z w.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> mlcht_aw k L v H z (w rem &v) = mlcht_aw k L v H z w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlcht_aw] THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC MLCHT_SHIFT_PERIODIC_H1 THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `L:num`; `H:int->bool`] THEN
  ASM_REWRITE_TAC[]);;

let MLCHT_SL2_DET = prove
 (`!m:int^2^2.
        m IN group_carrier(special_linear_group integer_ring) <=>
        m$1$1 * m$2$2 - m$1$2 * m$2$1 = &1`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_COMPONENT]);;

let MLCHT_LEVEL_SPLIT = prove
 (`!L v. prime v /\ v divides L /\ ~(v EXP 2 divides L)
         ==> &L:int = &v * &(L DIV v) /\ coprime(&(L DIV v):int,&v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(v:num) divides L` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT; INT_OF_NUM_MUL] THEN
  REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(v EXP 2 divides v * m')` THEN REWRITE_TAC[EXP_2] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE);;

let MLCHT_F4_B_CORE = prove
 (`!v m (d:int) d' sh r11 r12 r22 q w.
        ~(v = &0) /\ coprime(m,v) /\
        r11 * r22 - r12 * (v * q) = &1 /\
        v * (r22 - sh) = (v * q) * w /\
        (q == &0) (mod m) /\ (r22 == d) (mod (v * m)) /\
        (d' == d) (mod m) /\ (sh == r11) (mod v) /\
        (d * d' == &1) (mod v)
        ==> (sh == d') (mod (v * m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r22 - sh:int = q * w` ASSUME_TAC THENL
   [UNDISCH_TAC `v * (r22 - sh):int = (v * q) * w` THEN
    UNDISCH_TAC `~(v:int = &0)` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!x y m n:int. (x == y) (mod m) /\ (x == y) (mod n) /\ coprime(n,m)
                  ==> (x == y) (mod (m * n))`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(sh:int == r11) (mod v)`; `r11 * r22 - r12 * (v * q):int = &1`;
      `(r22:int == d) (mod (v * m))`; `(d * d':int == &1) (mod v)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`r22 - sh:int = q * w`; `(q:int == &0) (mod m)`;
      `(r22:int == d) (mod (v * m))`; `(d':int == d) (mod m)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* (c): <e> A_w z = chi(e) A_u z for u = e^2 w modulo v.                    *)
let MLCHT_F4_C = prove
 (`!(k:K ring) L v (H:int->bool) chi z e w u.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        e IN group_carrier(unit_group(integer_mod_ring L)) /\
        (u == e pow 2 * w) (mod &v)
        ==> cohcarrier_diamond L H e (mlcht_aw k L v H z w) =
            SND(cohcarrier_h1 L H (ring_module k)) (chi e)
               (mlcht_aw k L v H z u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `e:int`]
    COHCARRIER_EXISTS_GAMMA0_LIFT_DVD) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `s IN congruence_subgroup_0 (L * v)` ASSUME_TAC THENL
   [UNDISCH_TAC `s IN congruence_subgroup_0 L` THEN
    REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `w:int`; `u:int`; `s:int^2^2`]
    MLCHT_F1_B_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`(s:int^2^2)$2$2`; `&L:int`] INT_REM_MOD_SELF) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(u:int == e pow 2 * w) (mod &v)` THEN
    UNDISCH_TAC `(v:num) divides L` THEN REWRITE_TAC[num_divides] THEN
    CONV_TAC INTEGER_RULE;
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
    `z:int^2^2->K`; `w:int`; `u:int`; `s:int^2^2`; `mlcht_shift v w u s`]
   MLCHT_AW_DIAMOND_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `H:int->bool`; `ring_additive_group (k:K ring)`;
    `ring_mul (k:K ring)`; `e:int`; `s:int^2^2`;
    `mlcht_aw k L v H (z:int^2^2->K) w`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MLCHT_AW_IN_H1 THEN ASM_REWRITE_TAC[]);;

(* (b): for w prime to v, <d> A_w z = chi(d') A_w z, where d' = d modulo    *)
(* L/v and d' = d^-1 modulo v.                                              *)
let MLCHT_F4_B = prove
 (`!(k:K ring) L v (H:int->bool) chi z d d' w.
        ~(L = 0) /\ prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        d' IN group_carrier(unit_group(integer_mod_ring L)) /\
        (d' == d) (mod &(L DIV v)) /\ (d * d' == &1) (mod &v) /\
        coprime(w,&v)
        ==> cohcarrier_diamond L H d (mlcht_aw k L v H z w) =
            SND(cohcarrier_h1 L H (ring_module k)) (chi d')
               (mlcht_aw k L v H z w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `d:int`; `w:int`] MLCHT_F1_D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:int^2^2`
   (X_CHOOSE_THEN `q:int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(rho:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `rho IN congruence_subgroup_0 L` THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC `rho:int^2^2` MLCHT_SL2_DET) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`v:num`; `w:int`; `rho:int^2^2`; `q:int`] MLCHT_F1_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`v:num`; `w:int`; `w:int`; `rho:int^2^2`;
                `mlcht_shift v w w rho`] MLCHT_TW_LOWER_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `mlcht_shift v w w rho IN congruence_subgroup_0 L`
  ASSUME_TAC THENL
   [UNDISCH_TAC `rho IN congruence_subgroup_0 L` THEN
    ASM_REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mlcht_shift v w w rho)$2$2 rem &L = d'` ASSUME_TAC THENL
   [SUBGOAL_THEN `d' rem &L = d'` (SUBST1_TAC o SYM) THENL
     [UNDISCH_TAC `d' IN group_carrier(unit_group(integer_mod_ring L))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                  INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    MP_TAC(SPECL [`L:num`; `v:num`] MLCHT_LEVEL_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)] THEN
    MATCH_MP_TAC MLCHT_F4_B_CORE THEN
    MAP_EVERY EXISTS_TAC
     [`d:int`; `(rho:int^2^2)$1$1`; `(rho:int^2^2)$1$2`;
      `(rho:int^2^2)$2$2`; `q:int`; `w:int`] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MP_TAC(SPECL [`L:num`; `v:num`] MLCHT_LEVEL_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    MP_TAC(SPECL [`(rho:int^2^2)$2$2`; `&L:int`] INT_REM_MOD_SELF) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
    `z:int^2^2->K`; `w:int`; `w:int`; `rho:int^2^2`;
    `mlcht_shift v w w rho`] MLCHT_AW_DIAMOND_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `H:int->bool`; `ring_additive_group (k:K ring)`;
    `ring_mul (k:K ring)`; `d:int`; `rho:int^2^2`;
    `mlcht_aw k L v H (z:int^2^2->K) w`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MLCHT_AW_IN_H1 THEN ASM_REWRITE_TAC[]);;

let MLCHT_AW_IN_CARRIER = prove
 (`!(k:K ring) L v (H:int->bool) z w x.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        x IN cohcarrier_gamma_h L H
        ==> mlcht_aw k L v H z w x IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `z:int^2^2->K`;
                 `w:int`] MLCHT_AW_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLCHT_IN_H1]);;

(* (d): the sum of the A_w z over the w <> 0 modulo v vanishes.             *)
let MLCHT_F4_D = prove
 (`!(k:K ring) L v (H:int->bool) chi z x.
        field k /\ ~(L = 0) /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        (?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                ~(chi e = chi e')) /\
        x IN cohcarrier_gamma_h L H
        ==> ring_sum k (ring_carrier(integer_mod_ring v))
              (\w. if w = &0 then ring_0 k else mlcht_aw k L v H z w x) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:num`; `\w:int. mlcht_aw (k:K ring) L v H z w x`;
    `(chi:int->K) e`; `(chi:int->K) e'`; `(e:int) pow 2`]
   MLCHT_F4_D_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MLCHT_AW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN AP_THM_TAC THEN MATCH_MP_TAC MLCHT_AW_PERIODIC THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `e IN group_carrier(unit_group(integer_mod_ring L))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `(v:num) divides L` THEN REWRITE_TAC[num_divides] THEN
    CONV_TAC INTEGER_RULE;
    X_GEN_TAC `w:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
      `z:int^2^2->K`; `e:int`; `w:int`; `(w:int) * e pow 2`] MLCHT_F4_C) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
      `z:int^2^2->K`; `e:int`; `e':int`; `w:int`] MLCHT_F4_B) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:int^2^2`) THEN
    ASM_REWRITE_TAC[MLCHT_H1_OPS; RESTRICTION] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let MLCHT_J_DEG_EXTENSION = prove
 (`!(k:K ring) L v (H:int->bool) f c z.
        (!x. x IN cohcarrier_gamma_h L H
             ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
                   (ring_module k) f x = ring_mul k c (z x))
        ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
              (ring_module k) f =
            SND(cohcarrier_h1 L H (ring_module k)) c z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MLCHT_H1_OPS; FUN_EQ_THM] THEN
  X_GEN_TAC `x:int^2^2` THEN REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION]);;

let MLCHT_TRANSFER_ELEMENT_IN = prove
 (`!L v (H:int->bool) x co.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        x IN cohcarrier_gamma_h L H /\
        co IN {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h L H)) y
                 (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
               y IN cohcarrier_gamma_h L H}
        ==> group_transfer_element
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h L H)) x co IN
            cohcarrier_gamma_h (L * v) (mlcht_units L v H)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_TRANSFER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let MLCHT_AW_APPLY = prove
 (`!(k:K ring) L v (H:int->bool) z w x.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        x IN cohcarrier_gamma_h L H
        ==> mlcht_aw k L v H z w x =
            ring_sum k
             {left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h L H)) y
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
              y IN cohcarrier_gamma_h L H}
             (\co. z(mlcht_shift v w w
                      (group_transfer_element
                        (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h L H)) x co)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlcht_aw] THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_APPLY] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`; `x:int^2^2`;
                `co:(int^2^2)->bool`] MLCHT_TRANSFER_ELEMENT_IN) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[RESTRICTION]);;

let MLCHT_TRANSFER_TWIST_APPLY = prove
 (`!(k:K ring) L v (H:int->bool) wt f x.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        x IN cohcarrier_gamma_h L H
        ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
              (ring_module k) (mlcht_twist k L v H wt f) x =
            ring_sum k
             {left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h L H)) y
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
              y IN cohcarrier_gamma_h L H}
             (\co. ring_sum k (ring_carrier(integer_mod_ring v))
                    (\u. ring_mul k (wt u)
                          (f(mlcht_shift v u u
                              (group_transfer_element
                                (subgroup_generated
                                  (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h L H)) x co)))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MLCHT_TRANSFER_APPLY] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MLCHT_TWIST_APPLY THEN
  MATCH_MP_TAC MLCHT_TRANSFER_ELEMENT_IN THEN ASM_REWRITE_TAC[]);;

(* The transfer of the twist by the constant 1 is the index times z.        *)
let MLCHT_F4_TWIST_ONE = prove
 (`!(k:K ring) L v (H:int->bool) chi z.
        field k /\ ~(L = 0) /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        (?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                ~(chi e = chi e'))
        ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
              (ring_module k) (mlcht_twist k L v H (\u. ring_1 k) z) =
            SND(cohcarrier_h1 L H (ring_module k))
             (ring_of_num k
               (CARD {left_coset (subgroup_generated
                                   (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h L H)) y
                        (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
                      y IN cohcarrier_gamma_h L H}))
             z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC MLCHT_J_DEG_EXTENSION THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_TWIST_APPLY] THEN
  SUBGOAL_THEN
   `!w co. co IN {left_coset (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h L H)) y
                    (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
                  y IN cohcarrier_gamma_h L H}
           ==> (z:int^2^2->K)
               (mlcht_shift v w w
                 (group_transfer_element
                   (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h L H)) x co)) IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLCHT_TRANSFER_ELEMENT_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; MLCHT_TRANSFER_FACTS; RING_MUL;
                 RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ring_carrier(integer_mod_ring v))
      (\w. mlcht_aw (k:K ring) L v H z w x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[MLCHT_AW_APPLY] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
                 `z:int^2^2->K`; `x:int^2^2`] MLCHT_F4_D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:K ring`; `v:num`; `\w:int. mlcht_aw (k:K ring) L v H z w x`]
   MLCHT_RING_SUM_RESIDUES_NONZERO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC MLCHT_AW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUB_EQ_0 o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC MLCHT_AW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MLCHT_AW_0; MLCHT_H1_OPS; RESTRICTION]);;

(* Lemma F4 (e), the key identity: tr(G2 -> Gamma)(R' R z) = (v - 1)        *)
(* [Gamma : G2] z on the chi-part, for a character chi whose restriction    *)
(* to the units = 1 mod L/v is not of order dividing 2 (the hypothesis on   *)
(* e, e').                                                                  *)
let MLCHT_F4 = prove
 (`!(k:K ring) L v (H:int->bool) chi psi z.
        field k /\ ~(L = 0) /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\ psi(-- &1) = ring_1 k /\
        (?a. coprime(a,&v) /\ ~(psi a = ring_1 k)) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        (?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                ~(chi e = chi e'))
        ==> cohcarrier_j_deg L H (L * v) (mlcht_units L v H) 1
              (ring_module k)
              (mlcht_twist k L v H (\u. ring_inv k (psi u))
                 (mlcht_twist k L v H psi z)) =
            SND(cohcarrier_h1 L H (ring_module k))
             (ring_of_num k
               ((v - 1) *
                CARD {left_coset (subgroup_generated
                                   (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h L H)) y
                        (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
                      y IN cohcarrier_gamma_h L H}))
             z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC MLCHT_J_DEG_EXTENSION THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_APPLY] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_TRANSFER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:int^2^2`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:int^2^2->K) x IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`; `z:int^2^2->K`]
      MLCHT_IN_H1) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
                 `z:int^2^2->K`] MLCHT_F4_TWIST_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:int^2^2`) THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_APPLY; MLCHT_H1_OPS; RESTRICTION] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `z:int^2^2->K`;
                 `&0:int`; `x:int^2^2`] MLCHT_AW_APPLY) THEN
  ASM_SIMP_TAC[MLCHT_SHIFT_0; MLCHT_AW_0; MLCHT_H1_OPS; RESTRICTION] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  ABBREV_TAC
   `cs = {left_coset (subgroup_generated
                       (special_linear_group integer_ring)
                       (cohcarrier_gamma_h L H)) y
            (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
          y IN cohcarrier_gamma_h L (H:int->bool)}` THEN
  ABBREV_TAC
   `te = group_transfer_element
          (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h L (H:int->bool))) x` THEN
  SUBGOAL_THEN
   `!co. co IN cs
         ==> (z:int^2^2->K)((te:((int^2^2)->bool)->int^2^2) co) IN
             ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `co:(int^2^2)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`; `z:int^2^2->K`]
      MLCHT_IN_H1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_GAMMA2_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (cs:((int^2^2)->bool)->bool)
      (\co. ring_sub k
             (ring_mul k (ring_of_num k v) ((z:int^2^2->K)(te co)))
             (mlcht_twist k L v H (\u. ring_1 k) z (te co)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MLCHT_F3_B THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; MLCHT_TWIST_APPLY; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o lhand o
    snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_of_num (k:K ring) v =
    ring_add k (ring_of_num k (v - 1)) (ring_1 k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `~(v = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ring_of_num (k:K ring) (v - 1)`;
    `ring_of_num (k:K ring) (CARD(cs:((int^2^2)->bool)->bool))`;
    `(z:int^2^2->K) x`]
   (RING_RULE
     `!r a n y:A.
        ring_sub r (ring_mul r (ring_add r a (ring_1 r)) (ring_mul r n y))
                   (ring_mul r n y) =
        ring_mul r (ring_mul r a n) y`)) THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

(* R is injective on the chi-part when the characteristic is 0.             *)
let MLCHT_TWIST_INJECTIVE = prove
 (`!(k:K ring) L v (H:int->bool) chi psi z.
        field k /\ ring_char k = 0 /\ ~(L = 0) /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\ psi(-- &1) = ring_1 k /\
        (?a. coprime(a,&v) /\ ~(psi a = ring_1 k)) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        (?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                ~(chi e = chi e')) /\
        mlcht_twist k L v H psi z =
        group_id(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                        (ring_module k)))
        ==> z = group_id(FST(cohcarrier_h1 L H (ring_module k)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `mlcht_twist (k:K ring) L v H wt f = y`)
        (concl th))) THEN
  REWRITE_TAC[MLCHT_H1_OPS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(v = 0) /\ 2 <= v` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0; PRIME_GE_2]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`; `z:int^2^2->K`]
    MLCHT_IN_H1) THEN
  ASM_REWRITE_TAC[IN_EXTENSIONAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h L H ==> (z:int^2^2->K) x = ring_0 k`
  ASSUME_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:int^2^2` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
                 `psi:int->K`; `z:int^2^2->K`] MLCHT_F4) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:int^2^2`) THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_TWIST_APPLY; MLCHT_H1_OPS; RESTRICTION] THEN
  W(fun (asl,w) ->
      SUBGOAL_THEN (mk_eq(lhand(lhand w),`ring_0 (k:K ring)`))
      SUBST1_TAC) THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `u:int` THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `mlcht_shift v u u
       (group_transfer_element
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h L H)) x co) IN
      cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLCHT_SHIFT_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MLCHT_TRANSFER_ELEMENT_IN THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  W(fun (asl,w) ->
      let t = lhand(lhand w) in
      MP_TAC(ISPECL [`k:K ring`; lhand t; rand t]
        INTEGRAL_DOMAIN_MUL_EQ_0)) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC `2 <= v` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_0; MLCHT_TRANSFER_FACTS] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  EXISTS_TAC
   `left_coset (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h L H)) (x:int^2^2)
               (cohcarrier_gamma_h (L * v) (mlcht_units L v H))` THEN
  EXISTS_TAC `x:int^2^2` THEN ASM_REWRITE_TAC[]);;

let MLCHT_TWIST_NONZERO = prove
 (`!(k:K ring) L v (H:int->bool) chi psi z.
        field k /\ ring_char k = 0 /\ ~(L = 0) /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\ psi(-- &1) = ring_1 k /\
        (?a. coprime(a,&v) /\ ~(psi a = ring_1 k)) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        (?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                ~(chi e = chi e')) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module k))))
        ==> ~(mlcht_twist k L v H psi z =
              group_id(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                              (ring_module k))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->K`;
                 `psi:int->K`; `z:int^2^2->K`] MLCHT_TWIST_INJECTIVE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist and the Hecke operators: tau_u alpha_l = alpha_l tau_(l u) for  *)
(* alpha_l = diag(1,l), so that T_l (R y) = psi(l)^-1 R (T_l y) on the       *)
(* classes of G2, for l prime to v.                                          *)
(* ------------------------------------------------------------------------- *)

let MLCHT_TW_CONJ_UPPER = prove
 (`!v l u t n.
        ~(l = 0) /\ ~(v = 0) /\ coprime(&l:int,&v) /\ &l divides t$1$2 /\
        mlcht_tw v (&l * u) (&l * u) t n
        ==> &l divides n$1$2 /\
            mlcht_tw v u u (cohcarrier_conj_upper l t)
                           (cohcarrier_conj_upper l n)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  REWRITE_TAC[COHCARRIER_CONJ_UPPER_MAT2; RING_MAT2_COMPONENT; mlcht_tw] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(&l:int) divides b1` ASSUME_TAC THENL
   [EVERY_ASSUM(fun th ->
      if is_eq(concl th) ||
         can (term_match [] `(x:int) divides y`) (concl th) ||
         can (term_match [] `coprime(x:int,y)`) (concl th)
      then MP_TAC th else ALL_TAC) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(&l:int) divides b1` THEN UNDISCH_TAC `(&l:int) divides b` THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:int` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:int` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  UNDISCH_TAC `~(l = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  CONV_TAC INT_RING);;

let MLCHT_TW_UPPER_IFF = prove
 (`!v l u t n.
        coprime(&l:int,&v) /\ mlcht_tw v (&l * u) (&l * u) t n
        ==> (&l divides n$1$2 <=> &l divides t$1$2)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; mlcht_tw] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o CONJUNCT1 o CONJUNCT2)) THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_TAC THEN EQ_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let MLCHT_SHIFT_UPPER_IFF = prove
 (`!L v (H:int->bool) l u t.
        ~(v = 0) /\ v divides L /\ coprime(l,v) /\
        t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> (mlcht_shift v (&l * u) (&l * u) t IN cohcarrier_gamma0_upper l <=>
             t IN cohcarrier_gamma0_upper l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`; `&l * u:int`; `t:int^2^2`]
    MLCHT_SHIFT_TW) THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`; `&l * u:int`; `t:int^2^2`]
    MLCHT_SHIFT_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`v:num`; `l:num`; `u:int`; `t:int^2^2`;
                `mlcht_shift v (&l * u) (&l * u) t`] MLCHT_TW_UPPER_IFF) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN
  REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(t:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    mlcht_shift v (&l * u) (&l * u) t IN
    group_carrier(special_linear_group integer_ring)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)`;
    UNDISCH_TAC `mlcht_shift v (&l * u) (&l * u) t IN
                 cohcarrier_gamma_h (L * v) (mlcht_units L v H)`] THEN
  SIMP_TAC[IN_MLCHT_GAMMA2]);;

let MLCHT_SHIFT_CONJ_UPPER = prove
 (`!L v (H:int->bool) l u t.
        ~(l = 0) /\ ~(v = 0) /\ v divides L /\ coprime(l,v) /\
        t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) /\
        t IN cohcarrier_gamma0_upper l
        ==> cohcarrier_conj_upper l (mlcht_shift v (&l * u) (&l * u) t) =
            mlcht_shift v u u (cohcarrier_conj_upper l t)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLCHT_SHIFT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:num`; `l:num`; `u:int`; `t:int^2^2`;
                `mlcht_shift v (&l * u) (&l * u) t`] MLCHT_TW_CONJ_UPPER) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN CONJ_TAC THENL
   [UNDISCH_TAC `t IN cohcarrier_gamma0_upper l` THEN
    SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM];
    MATCH_MP_TAC MLCHT_SHIFT_TW THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[]]);;

let MLCHT_SHIFT_HOM = prove
 (`!L v (H:int->bool) u.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L)
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H)),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H)))
             (mlcht_shift v u u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; MLCHT_GAMMA2_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MLCHT_SHIFT_IN];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_SHIFT_MUL THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[]]);;

let MLCHT_HECKE_T_APPLY = prove
 (`!(k:K ring) M (H:int->bool) l f x.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        x IN cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H l (ring_module k) f x =
            ring_sum k
             {left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h M H)) y
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |y|
              y IN cohcarrier_gamma_h M H}
             (\co. f(cohcarrier_conj_upper l
                      (group_transfer_element
                        (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h M H)) x co)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  REWRITE_TAC[ring_module; FST] THEN
  MATCH_MP_TAC GROUP_SUM_RING_ADDITIVE_GROUP THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE]);;

let MLCHT_HECKE_T_EXTENSION = prove
 (`!(k:K ring) M (H:int->bool) l f c h.
        (!x. x IN cohcarrier_gamma_h M H
             ==> cohcarrier_hecke_t M H l (ring_module k) f x =
                 ring_mul k c (h x))
        ==> cohcarrier_hecke_t M H l (ring_module k) f =
            SND(cohcarrier_h1 M H (ring_module k)) c h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MLCHT_H1_OPS; FUN_EQ_THM] THEN
  X_GEN_TAC `x:int^2^2` THEN REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]);;

let MLCHT_H1_VALUE = prove
 (`!(k:K ring) M (H:int->bool) f x.
        H subgroup_of unit_group(integer_mod_ring M) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (ring_module k))) /\
        x IN cohcarrier_gamma_h M H
        ==> f x IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `M:num`; `H:int->bool`; `f:int^2^2->K`]
    MLCHT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

let MLCHT_HECKE_ELEMENT_IN = prove
 (`!M (H:int->bool) l x co.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        x IN cohcarrier_gamma_h M H /\
        co IN {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) y
                 (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |y|
               y IN cohcarrier_gamma_h M H}
        ==> group_transfer_element
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)) x co IN cohcarrier_gamma_h M H /\
            group_transfer_element
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)) x co IN cohcarrier_gamma0_upper l /\
            cohcarrier_conj_upper l
             (group_transfer_element
               (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) x co) IN cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `x:int^2^2`; `co:(int^2^2)->bool`] GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; IN_INTER] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[]);;

let MLCHT_HECKE_TWIST_APPLY = prove
 (`!(k:K ring) L v (H:int->bool) l wt f x.
        ~(L = 0) /\ ~(l = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> cohcarrier_hecke_t (L * v) (mlcht_units L v H) l (ring_module k)
              (mlcht_twist k L v H wt f) x =
            ring_sum k
             {left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h (L * v) (mlcht_units L v H))) y
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H) INTER
                 cohcarrier_gamma0_upper l) |y|
              y IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)}
             (\co. ring_sum k (ring_carrier(integer_mod_ring v))
                    (\u. ring_mul k (wt u)
                          (f(mlcht_shift v u u
                              (cohcarrier_conj_upper l
                                (group_transfer_element
                                  (subgroup_generated
                                    (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h (L * v)
                                      (mlcht_units L v H))) x co))))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLCHT_HECKE_T_APPLY; MLCHT_UNITS_SUBGROUP] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC MLCHT_TWIST_APPLY THEN
  MP_TAC(SPECL [`L * v:num`; `mlcht_units L v H`; `l:num`; `x:int^2^2`;
                `co:(int^2^2)->bool`] MLCHT_HECKE_ELEMENT_IN) THEN
  ASM_SIMP_TAC[MLCHT_UNITS_SUBGROUP]);;

(* The naturality of T_l under the conjugation by tau_(l u).                *)
let MLCHT_HECKE_SHIFT = prove
 (`!(k:K ring) L v (H:int->bool) y l u x.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        ~(l = 0) /\ coprime(l,v) /\
        y IN group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k))) /\
        x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> cohcarrier_hecke_t (L * v) (mlcht_units L v H) l (ring_module k)
              y (mlcht_shift v (&l * u) (&l * u) x) =
            ring_sum k
             {left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h (L * v) (mlcht_units L v H))) t
                (cohcarrier_gamma_h (L * v) (mlcht_units L v H) INTER
                 cohcarrier_gamma0_upper l) |t|
              t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)}
             (\co. y(mlcht_shift v u u
                      (cohcarrier_conj_upper l
                        (group_transfer_element
                          (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h (L * v)
                              (mlcht_units L v H))) x co))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mlcht_units L v H subgroup_of unit_group(integer_mod_ring (L * v))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MLCHT_UNITS_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `mlcht_shift v (&l * u) (&l * u) x IN
    cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MLCHT_SHIFT_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[MLCHT_HECKE_T_APPLY] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h (L * v) (mlcht_units L v H))`;
    `cohcarrier_gamma_h (L * v) (mlcht_units L v H) INTER
     cohcarrier_gamma0_upper l`;
    `ring_additive_group (k:K ring)`;
    `(y:int^2^2->K) o cohcarrier_conj_upper l`;
    `mlcht_shift v (&l * u) (&l * u)`;
    `x:int^2^2`] COHCARRIER_AL_TRANSFER_SUM_AUT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
                 ABELIAN_RING_ADDITIVE_GROUP; MLCHT_SHIFT_HOM;
                 SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h (L * v) (mlcht_units L v H))` THEN
      ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM; MLCHT_H1_HOM];
      X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[IN_INTER] THEN
      ASM_SIMP_TAC[MLCHT_SHIFT_IN] THEN
      MATCH_MP_TAC MLCHT_SHIFT_UPPER_IFF THEN
      MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; GROUP_SUM_RING_ADDITIVE_GROUP;
               COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE; o_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:(int^2^2)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MLCHT_SHIFT_CONJ_UPPER THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L * v:num`; `mlcht_units L v H`; `l:num`; `x:int^2^2`;
                `co:(int^2^2)->bool`] MLCHT_HECKE_ELEMENT_IN) THEN
  ASM_SIMP_TAC[]);;

let MLCHT_FIELD_HECKE_LEMMA = prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        p IN ring_carrier f /\ ~(p = ring_0 f)
        ==> ring_mul f (ring_inv f p) (ring_mul f (ring_mul f p a) b) =
            ring_mul f a b`,
  FIELD_TAC);;

(* T_l (R y) = psi(l)^-1 R (T_l y) on the classes of G2, l prime to v.      *)
let MLCHT_TWIST_HECKE = prove
 (`!(k:K ring) L v (H:int->bool) psi y l.
        field k /\ ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\ ~(l = 0) /\ coprime(l,v) /\
        y IN group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k)))
        ==> cohcarrier_hecke_t (L * v) (mlcht_units L v H) l (ring_module k)
              (mlcht_twist k L v H psi y) =
            SND(cohcarrier_h1 (L * v) (mlcht_units L v H) (ring_module k))
              (ring_inv k (psi(&l)))
              (mlcht_twist k L v H psi
                (cohcarrier_hecke_t (L * v) (mlcht_units L v H) l
                   (ring_module k) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MLCHT_HECKE_T_EXTENSION THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  SUBGOAL_THEN
   `mlcht_units L v H subgroup_of unit_group(integer_mod_ring (L * v))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MLCHT_UNITS_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&l:int,&v)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t (L * v) (mlcht_units L v H) l (ring_module k)
      (y:int^2^2->K) IN
    group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                         (ring_module k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `L * v:num`; `mlcht_units L v H`; `l:num`;
      `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`;
      `y:int^2^2->K`] COHCARRIER_HECKE_T_IN_H1) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = cohcarrier_hecke_t (L * v) (mlcht_units L v H) l (ring_module k)
          (y:int^2^2->K)` THEN
  ASM_SIMP_TAC[MLCHT_HECKE_TWIST_APPLY; MLCHT_TWIST_APPLY] THEN
  SUBGOAL_THEN
   `!u co. co IN {left_coset (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h (L * v)
                                 (mlcht_units L v H))) t
                    (cohcarrier_gamma_h (L * v) (mlcht_units L v H) INTER
                     cohcarrier_gamma0_upper l) |t|
                  t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)}
           ==> (y:int^2^2->K)
               (mlcht_shift v u u
                 (cohcarrier_conj_upper l
                   (group_transfer_element
                     (subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h (L * v) (mlcht_units L v H)))
                     x co))) IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_H1_VALUE THEN
    MAP_EVERY EXISTS_TAC [`L * v:num`; `mlcht_units L v H`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLCHT_SHIFT_IN THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`L * v:num`; `mlcht_units L v H`; `l:num`; `x:int^2^2`;
                  `co:(int^2^2)->bool`] MLCHT_HECKE_ELEMENT_IN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t:int. (w:int^2^2->K)(mlcht_shift v t t x) IN ring_carrier k) /\
    (!t:int. (w:int^2^2->K)(mlcht_shift v (t rem &v) (t rem &v) x) =
             w(mlcht_shift v t t x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THENL
     [MATCH_MP_TAC MLCHT_H1_VALUE THEN
      MAP_EVERY EXISTS_TAC [`L * v:num`; `mlcht_units L v H`] THEN
      ASM_SIMP_TAC[MLCHT_SHIFT_IN];
      MATCH_MP_TAC MLCHT_SHIFT_PERIODIC THEN
      MAP_EVERY EXISTS_TAC
       [`L:num`; `H:int->bool`; `ring_additive_group (k:K ring)`] THEN
      ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; INT_REM_MOD_SELF] THEN
      MATCH_MP_TAC MLCHT_H1_HOM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:num`; `&l:int`;
    `\t:int. ring_mul k (psi t) ((w:int^2^2->K)(mlcht_shift v t t x))`]
   MLCHT_RING_SUM_RESIDUES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; RING_INV; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `y:int^2^2->K`; `l:num`;
    `u:int`; `x:int^2^2`] MLCHT_HECKE_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLCHT_FIELD_HECKE_LEMMA THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted system. The twist is linear for the scalars of k; an          *)
(* eigenclass z of T_l at level L with value c gives the eigenclass R z of   *)
(* T_l at level (L v, G2) with value c / psi(l).                             *)
(* ------------------------------------------------------------------------- *)

let MLCHT_TWIST_SMUL = prove
 (`!(k:K ring) L v (H:int->bool) wt c z.
        ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!u. wt u IN ring_carrier k) /\ c IN ring_carrier k /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k)))
        ==> mlcht_twist k L v H wt
              (SND(cohcarrier_h1 L H (ring_module k)) c z) =
            SND(cohcarrier_h1 (L * v) (mlcht_units L v H) (ring_module k)) c
               (mlcht_twist k L v H wt z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MLCHT_H1_OPS; mlcht_twist; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u. mlcht_shift v u u x IN cohcarrier_gamma_h L H /\
        (z:int^2^2->K)(mlcht_shift v u u x) IN ring_carrier k`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] MLCHT_GAMMA2_SUBSET) THEN
      EXISTS_TAC `v:num` THEN MATCH_MP_TAC MLCHT_SHIFT_IN THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCHT_SHIFT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `(wt:int->K) u`; `(z:int^2^2->K)(mlcht_shift v u u x)`;
    `c:K`]
   (RING_RULE
     `!r a b c:A. ring_mul r a (ring_mul r c b) =
                  ring_mul r c (ring_mul r a b)`)) THEN
  ASM_SIMP_TAC[]);;

let MLCHT_H1_SMUL_DIV = prove
 (`!(k:K ring) M (H:int->bool) p c f.
        H subgroup_of unit_group(integer_mod_ring M) /\
        p IN ring_carrier k /\ c IN ring_carrier k /\
        f IN group_carrier(FST(cohcarrier_h1 M H (ring_module k)))
        ==> SND(cohcarrier_h1 M H (ring_module k)) (ring_inv k p)
              (SND(cohcarrier_h1 M H (ring_module k)) c f) =
            SND(cohcarrier_h1 M H (ring_module k)) (ring_div k c p) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MLCHT_H1_OPS; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(f:int^2^2->K) x IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHT_H1_VALUE THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ring_inv k (p:K)`; `(f:int^2^2->K) x`; `c:K`]
   (RING_RULE
     `!r a b c:A. ring_mul r a (ring_mul r c b) =
                  ring_mul r (ring_mul r c a) b`)) THEN
  ASM_SIMP_TAC[RING_INV]);;

let MLCHT_TWIST_EIGEN = prove
 (`!(k:K ring) L v (H:int->bool) psi z l c.
        field k /\ ~(L = 0) /\ prime v /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        prime l /\ ~(l divides L * v) /\ c IN ring_carrier k /\
        cohcarrier_hecke_t L H l (ring_module k) z =
        SND(cohcarrier_h1 L H (ring_module k)) c z
        ==> cohcarrier_hecke_t (L * v) (mlcht_units L v H) l (ring_module k)
              (mlcht_twist k L v H psi z) =
            SND(cohcarrier_h1 (L * v) (mlcht_units L v H) (ring_module k))
              (ring_div k c (psi(&l))) (mlcht_twist k L v H psi z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(v = 0) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(l:num,v)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    UNDISCH_TAC `~(l divides L * v)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  SUBGOAL_THEN
   `mlcht_units L v H subgroup_of unit_group(integer_mod_ring (L * v))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MLCHT_UNITS_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`;
                 `z:int^2^2->K`] MLCHT_I_DEG_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `L * v:num`; `H:int->bool`; `mlcht_units L v H`;
    `1`; `l:num`; `ring_additive_group (k:K ring)`; `ring_mul (k:K ring)`;
    `z:int^2^2->K`] COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; MLCHT_LEVEL_LE;
                  ARITH_EQ; COPRIME_1] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `psi:int->K`;
    `cohcarrier_i_deg (L * v) (mlcht_units L v H) 1 (z:int^2^2->K)`;
    `l:num`] MLCHT_TWIST_HECKE) THEN
  ASM_SIMP_TAC[MLCHT_TWIST_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MLCHT_TWIST_SMUL] THEN
  MATCH_MP_TAC MLCHT_H1_SMUL_DIV THEN
  ASM_SIMP_TAC[MLCHT_TWIST_IN_H1_LEVEL]);;

(* The class R z: nonzero, with its Hecke eigenvalues and its diamonds.      *)
let MLCHT_TWISTED_CLASS = prove
 (`!(k:K ring) L v (H:int->bool) chi psi z.
        field k /\ ring_char k = 0 /\ ~(L = 0) /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character k v psi /\ psi(-- &1) = ring_1 k /\
        (?a. coprime(a,&v) /\ ~(psi a = ring_1 k)) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module k)))) /\
        (!d. chi d IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k)) (chi d) z) /\
        (?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                ~(chi e = chi e'))
        ==> mlcht_twist k L v H psi z IN
            group_carrier(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                                 (ring_module k))) /\
            ~(mlcht_twist k L v H psi z =
              group_id(FST(cohcarrier_h1 (L * v) (mlcht_units L v H)
                              (ring_module k)))) /\
            (!l c. prime l /\ ~(l divides L * v) /\ c IN ring_carrier k /\
                   cohcarrier_hecke_t L H l (ring_module k) z =
                   SND(cohcarrier_h1 L H (ring_module k)) c z
                   ==> cohcarrier_hecke_t (L * v) (mlcht_units L v H) l
                         (ring_module k) (mlcht_twist k L v H psi z) =
                       SND(cohcarrier_h1 (L * v) (mlcht_units L v H)
                              (ring_module k))
                         (ring_div k c (psi(&l)))
                         (mlcht_twist k L v H psi z)) /\
            (!d. d IN group_carrier(unit_group(integer_mod_ring (L * v)))
                 ==> cohcarrier_diamond (L * v) (mlcht_units L v H) d
                       (mlcht_twist k L v H psi z) =
                     SND(cohcarrier_h1 (L * v) (mlcht_units L v H)
                            (ring_module k))
                       (ring_div k (chi(d rem &L)) (ring_pow k (psi d) 2))
                       (mlcht_twist k L v H psi z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLCHT_TWIST_IN_H1_LEVEL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLCHT_TWIST_NONZERO THEN EXISTS_TAC `chi:int->K` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_TWIST_EIGEN THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_F3_A_DIAMOND THEN
    ASM_REWRITE_TAC[]]);;

(* A unit mod L with prescribed residue mod v that is 1 mod L / v.           *)
let MLCHT_UNITS_CRT = prove
 (`!L v a.
        ~(L = 0) /\ prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
        coprime(a,&v)
        ==> ?e. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e == a) (mod &v) /\ (e == &1) (mod &(L DIV v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `v:num`] MLCHT_LEVEL_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?x:int. (x == a) (mod &v) /\ (x == &1) (mod &(L DIV v))`
  (X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `coprime(&(L DIV v):int,&v)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x rem &L /\ x rem &L < &L /\ (x rem &L == x) (mod &L)`
  MP_TAC THENL
   [ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT; LE_1;
                 INT_REM_MOD_SELF];
    ALL_TAC] THEN
  SPEC_TAC(`x rem &L`,`e:int`) THEN X_GEN_TAC `e:int` THEN STRIP_TAC THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC `e:int` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(e:int == x) (mod &L)` THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_COPRIME_RMUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x:int == &1) (mod &(L DIV v))`; `(x:int == a) (mod &v)`;
    `coprime(a:int,&v)`] THEN
  CONV_TAC INTEGER_RULE);;

let MLCHT_FIELD_SQUARES_LEMMA = prove
 (`!(f:A ring) p q.
        field f /\ p IN ring_carrier f /\ q IN ring_carrier f /\
        ring_mul f p q = ring_1 f /\ ring_pow f p 2 = ring_pow f q 2
        ==> ring_pow f p 4 = ring_1 f`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The twist of a parabolic class is parabolic: the conjugation by tau_u     *)
(* preserves traces (step 1 of the proof of Theorem C of r3).                *)
(* ------------------------------------------------------------------------- *)

let MLCHT_SHIFT_TRACE = prove
 (`!v u m. ring_matrix_trace integer_ring (mlcht_shift v u u m) =
           ring_matrix_trace integer_ring m`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; mlcht_shift; RING_MAT2_COMPONENT;
              RING_MATRIX_TRACE_INTEGER_MAT2] THEN
  INT_ARITH_TAC);;

let MLCHT_TWIST_PARABOLIC = prove
 (`!(k:K ring) L v (H:int->bool) wt z.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!u. wt u IN ring_carrier k) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H) (ring_module k)
        ==> mlcht_twist k L v H wt z IN
            period_parabolic_homs
              (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
              (ring_module k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `z IN group_carrier(FST(cohcarrier_h1 L H (ring_module (k:K ring)))) /\
    period_parabolic_hom (cohcarrier_gamma_h L H) (ring_additive_group k) z`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`;
                   `ring_module (k:K ring)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                 (ring_module (k:K ring))` THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; ring_module; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `H:int->bool`; `wt:int->K`;
                 `z:int^2^2->K`] MLCHT_TWIST_IN_H1_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `L * v:num`; `mlcht_units L v H`;
                 `ring_module (k:K ring)`] CARRIER_COHCARRIER_H1) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MLCHT_UNITS_SUBGROUP] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[period_parabolic_hom; ring_module; FST;
              RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MLCHT_TWIST_APPLY] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(z:int^2^2->K)(mlcht_shift v u u x) = ring_0 k`
  (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO]) THEN
  UNDISCH_TAC
   `period_parabolic_hom (cohcarrier_gamma_h L H)
      (ring_additive_group (k:K ring)) z` THEN
  REWRITE_TAC[period_parabolic_hom; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLCHT_SHIFT_TRACE] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] MLCHT_GAMMA2_SUBSET) THEN
  EXISTS_TAC `v:num` THEN MATCH_MP_TAC MLCHT_SHIFT_IN THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* End of the file: the state of the parser is restored.                     *)
(* ------------------------------------------------------------------------- *)

type_invention_error := ml_aut_chitwist_saved_tie;;
the_interface := ml_aut_chitwist_saved_interface;;
