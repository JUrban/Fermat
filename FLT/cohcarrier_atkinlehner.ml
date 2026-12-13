(* ========================================================================= *)
(* The Atkin-Lehner operator at a prime q exactly dividing the level, with   *)
(* explicit data, on the H^1 carriers.                                       *)
(*                                                                           *)
(* Let G = Gamma_H(M), G' = Gamma_H'(M q) with H' the preimage of H, q a     *)
(* prime not dividing M, and u0 q + v M = 1. The matrix                      *)
(*                                                                           *)
(*     alpha = [1, -v; M, u0 q]                                              *)
(*                                                                           *)
(* lies in G, and c = (conjugation by alpha) o conj_lower q maps G' into     *)
(* itself. The operator w f = f o c on H^1(G') is the Atkin-Lehner           *)
(* involution up to a diamond: with u = (u0 u0 q - v M) rem M q, a unit      *)
(* congruent to u0 modulo M (the inverse of q modulo M),                     *)
(*                                                                           *)
(*     w w = <u>,   w <d> = <d> w,   w T_l = T_l w  (l prime, not q),        *)
(*     j i = q + 1,                  j w i = T_q <u>,                        *)
(*     w i = i T_q <u> - T_q i <u>,  i j = 1 + T_q w,                        *)
(*                                                                           *)
(* where i = i_deg 1 and j = j_deg 1 are restriction to G' and the transfer  *)
(* to G. This is COHCARRIER_ATKIN_LEHNER_FIVE_IDENTITIES_EXPLICIT.           *)
(*                                                                           *)
(* The proofs. The first two identities are computations with matrices       *)
(* (c o c is the conjugation by a matrix of Gamma_0(M q); c commutes with    *)
(* the conjugation by s of Gamma_0(M q) up to an element of G'). For T_l the *)
(* operator w does not depend on the pair (u0,v): with a pair for which l    *)
(* divides v the map c1 carries G' INTER Gamma^0(l) onto itself, so the      *)
(* transfer from that group is natural along c1 (GROUP_TRANSFER_NATURAL,     *)
(* GROUP_HOMOMORPHISM_MEETS_COSETS), and conj_upper l o c1 = c2 o            *)
(* conj_upper l. The two identities with j are the index of G' in G and the  *)
(* lowered Hecke operator; w i = i_deg q, and the formula for it is the      *)
(* identity T_q i_deg 1 = i_deg 1 T_q - i_deg q <s>. The last identity is    *)
(* Mackey's formula for the two double cosets                                *)
(*                                                                           *)
(*     G = G' UNION G' alpha^-1 G'                                           *)
(*                                                                           *)
(* (GROUP_TRANSFER_MACKEY_2): the stabiliser of the second one in G' is      *)
(* G' INTER Gamma^0(q), the group of the Hecke operator T_q at level M q.    *)
(* ========================================================================= *)

let cohcarrier_atkinlehner_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohcarrier_commute.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_index.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_levels.ml";;
type_invention_error := cohcarrier_atkinlehner_saved_tie;;

let cohcarrier_atkinlehner_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The matrices. With u0 q + v M = 1: alpha = [1, -v; M, u0 q] lies in       *)
(* Gamma_H(M); [q, -v; M, u0] times a matrix of Gamma_0(M) with lower right  *)
(* entry q lies in Gamma_H(M); the square of c = (conjugation by alpha) o    *)
(* conj_lower q is the conjugation by a matrix of Gamma_0(M q); c(s) s^-1    *)
(* lies in Gamma_H'(M q) for s in Gamma_0(M q); a matrix [a, b; c, d] with   *)
(* M | c, q | d and a = 1 mod M differs from alpha by an element of          *)
(* Gamma_H'(M q); for a pair with l | v the map c respects Gamma^0(l) and    *)
(* commutes with conj_upper l up to the pair; Gamma_H(M) is the union of     *)
(* Gamma_H'(M q) and Gamma_H'(M q) alpha^-1 Gamma_H'(M q); an element z of   *)
(* Gamma_H'(M q) lies in Gamma^0(q) exactly when alpha z alpha^-1 lies in    *)
(* Gamma_H'(M q); the unit u0 u0 q - v M.                                    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_MAT_IN_GAMMA_H = prove
 (`!M:num q:num (H:int->bool) (u0:int) (v:int).
        H subgroup_of unit_group(integer_mod_ring M) /\
        u0 * &q + v * &M = &1
        ==> ring_mat2 (&1) (--v) (&M) (u0 * &q) IN cohcarrier_gamma_h M H`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN INT_ARITH_TAC;
      REWRITE_TAC[INT_DIVIDES_REFL]];
    SUBGOAL_THEN `(u0 * &q) rem &M:int = &1 rem &M` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[COHCARRIER_GAMMA_H_ONE_REM_IN]]]);;

let COHCARRIER_AL_S_SM_IN = prove
 (`!M q (H:int->bool) u0 v sm.
        H subgroup_of unit_group(integer_mod_ring M) /\
        u0 * &q + v * &M = &1 /\
        sm IN congruence_subgroup_0 M /\ sm$2$2 = &q
        ==> group_mul (special_linear_group integer_ring)
             (ring_mat2 (&q) (--v) (&M) u0) sm IN cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`sm:int^2^2`,`sm:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!z:int. (z == &1) (mod &M) ==> z rem &M IN H`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_REM_EQ] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT; RING_OF_INT_1] THEN
    ASM_MESON_TAC[subgroup_of; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&q * u0 - --v * &M:int = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&q * u0 - --v * &M:int = &1`; `a * d - b * c:int = &1`;
      `d:int = &q`] THEN
    CONV_TAC INT_RING;
    UNDISCH_TAC `&M divides c:int` THEN CONV_TAC INTEGER_RULE;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN
    UNDISCH_TAC `d:int = &q` THEN CONV_TAC INTEGER_RULE]);;

let COHCARRIER_AL_TW_REM = prove
 (`!M q u0 v tw.
        u0 * &q + v * &M = &1 /\ tw IN congruence_subgroup_0 M /\
        tw$1$1 = &q
        ==> ring_of_int (integer_mod_ring M) (tw$2$2) = u0 rem &M`,
  REPEAT GEN_TAC THEN SPEC_TAC(`tw:int^2^2`,`tw:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT; INT_REM_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`u0 * &q + v * &M:int = &1`; `a * d - b * c:int = &1`;
    `&M divides c:int`; `a:int = &q`] THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_AL_ALPHA_ALPHA = prove
 (`!M q (H':int->bool) u0 v g.
        ~(q = 0) /\ u0 * &q + v * &M = &1 /\
        g IN cohcarrier_gamma_h (M * q) H'
        ==> group_conjugation (special_linear_group integer_ring)
             (ring_mat2 (&1) (--v) (&M) (u0 * &q))
             (cohcarrier_conj_lower q
               (group_conjugation (special_linear_group integer_ring)
                 (ring_mat2 (&1) (--v) (&M) (u0 * &q))
                 (cohcarrier_conj_lower q g))) =
            group_conjugation (special_linear_group integer_ring)
             (ring_mat2 (&q - v * &M) (--v * (&1 + u0))
                        (&M * &q * (&1 + u0)) (u0 * u0 * &q - v * &M)) g`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; cohcarrier_gamma_h; IN_ELIM_THM;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; int_divides] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN
   `&1 * u0 * &q - --v * &M:int = &1 /\
    (&q - v * &M) * (u0 * u0 * &q - v * &M) -
    (--v * (&1 + u0)) * (&M * &q * (&1 + u0)):int = &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[group_conjugation; COHCARRIER_CONJ_LOWER_MAT2] THEN
  SUBGOAL_THEN `(&(M * q) * c1) div &q = &M * c1:int` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_ARITH
     `(&M * &q) * c1:int = (&M * c1) * &q`] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
               RING_MAT2_COMPONENT] THEN
  W(fun (asl,w) ->
    let tm = find_term (fun t ->
      try fst(dest_const(fst(strip_comb t))) = "div" &&
          rand t = `&q:int` with Failure _ -> false) w in
    let y = `&M * (a * u0 - b * &M + u0 * u0 * &q * c1 - u0 * d):int` in
    SUBGOAL_THEN (mk_eq(tm,y)) SUBST1_TAC THENL
     [SUBGOAL_THEN (mk_eq(lhand tm,
                     mk_binop `( * ):int->int->int` y `&q:int`))
      SUBST1_TAC THENL
       [CONV_TAC INT_RING; ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]];
      ALL_TAC]) THEN
  REWRITE_TAC[RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN REPEAT CONJ_TAC THEN
  UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING);;

let COHCARRIER_AL_ALPHA_GAMMA0_QUOT = prove
 (`!M q (H:int->bool) (H':int->bool) u0 v s.
        ~(M = 0) /\ ~(q = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ s IN congruence_subgroup_0 (M * q)
        ==> group_mul (special_linear_group integer_ring)
             (group_conjugation (special_linear_group integer_ring)
               (ring_mat2 (&1) (--v) (&M) (u0 * &q))
               (cohcarrier_conj_lower q s))
             (group_inv (special_linear_group integer_ring) s) IN
            cohcarrier_gamma_h (M * q) H'`,
  REPEAT GEN_TAC THEN SPEC_TAC(`s:int^2^2`,`s:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              int_divides] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN `&1 * u0 * &q - --v * &M:int = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[group_conjugation; COHCARRIER_CONJ_LOWER_MAT2] THEN
  SUBGOAL_THEN `(&(M * q) * c1) div &q = &M * c1:int` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_ARITH
     `(&M * &q) * c1:int = (&M * c1) * &q`] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`u0 * &q + v * &M:int = &1`;
        `a * d - b * &(M * q) * c1:int = &1`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; int_divides] THEN
      EXISTS_TAC
       `(a * u0 - b * &M + u0 * u0 * &q * c1 - u0 * d) * d -
        (&M * (a * v + b * &q) + u0 * &q * (&M * c1 * v + d)) * c1:int` THEN
      CONV_TAC INT_RING];
    STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_AL_PRE_H_REM_IN THEN
    MAP_EVERY EXISTS_TAC [`H:int->bool`; `&1:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT; RING_OF_INT_1] THEN
      ASM_MESON_TAC[subgroup_of; UNIT_GROUP];
      ASM_MESON_TAC[INTEGER_RULE
       `!a b c d n:int. a * d - b * c = &1 /\ n divides c ==> coprime(d,n)`];
      MAP_EVERY UNDISCH_TAC
       [`u0 * &q + v * &M:int = &1`;
        `a * d - b * &(M * q) * c1:int = &1`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]]);;

let COHCARRIER_AL_HOM_CONJ_MOVE = prove
 (`!G K (h:A->B) s x.
        group_homomorphism(G,K) h /\
        s IN group_carrier G /\ x IN group_carrier G
        ==> h(group_mul G s (group_mul G x (group_inv G s))) =
            group_mul K (h s) (group_mul K (h x) (group_inv K (h s)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
    MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_MUL; GROUP_INV]));;

let COHCARRIER_AL_LEVEL_LE_Q = prove
 (`!M q (H:int->bool) (H':int->bool).
        ~(M = 0) /\ cohcarrier_level_le M (M * q) H H' 1
        ==> cohcarrier_level_le M (M * q) H H' q`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[cohcarrier_level_le; DIV_MULT; DIVIDES_REFL]);;

let COHCARRIER_AL_RHO_IN = prove
 (`!M:num q:num (H:int->bool) (H':int->bool) (u0:int) (v:int) a b c d.
        ~(M = 0) /\ ~(q = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ a * d - b * c = &1 /\
        &M divides c /\ &q divides d /\ (a == &1) (mod &M)
        ==> group_mul (special_linear_group integer_ring) (ring_mat2 a b c d)
             (group_inv (special_linear_group integer_ring)
               (ring_mat2 (&1) (--v) (&M) (u0 * &q))) IN
            cohcarrier_gamma_h (M * q) H'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `&M divides (c:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `&q divides (d:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:int` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `(a:int == &1) (mod &M)` THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `a1:int`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (INT_RING
    `u0 * &q + v * &M:int = &1 ==> &1 * u0 * &q - --v * &M = &1`)) THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; int_divides] THEN
    EXISTS_TAC `c1 * u0 - d1:int` THEN CONV_TAC INT_RING;
    MATCH_MP_TAC COHCARRIER_AL_PRE_H_REM_IN THEN
    MAP_EVERY EXISTS_TAC [`H:int->bool`; `&1:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `H' subgroup_of unit_group(integer_mod_ring (M * q))` THEN
      SIMP_TAC[subgroup_of; UNIT_GROUP; INTEGER_MOD_RING_CLAUSES];
      MATCH_MP_TAC(INTEGER_RULE
       `!u w. u * x - w * n = &1 ==> coprime(x:int,n)`) THEN
      MAP_EVERY EXISTS_TAC
       [`a * u0 * &q - b * &M:int`; `(a * v + b) * (c1 * u0 - d1):int`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[int_congruent] THEN
      EXISTS_TAC `c1 * v - &q * d1 * a1 + b * c1:int` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING]]);;

let COHCARRIER_AL_UPPER_IFF = prove
 (`!M:num q:num l:num u0 v1 x.
        ~(q = 0) /\ x IN group_carrier(special_linear_group integer_ring) /\
        &q divides x$2$1 /\ u0 * &q + (v1 * &l) * &M = &1
        ==> (&l divides
              (group_conjugation (special_linear_group integer_ring)
                (ring_mat2 (&1) (--(v1 * &l)) (&M) (u0 * &q))
                (cohcarrier_conj_lower q x))$1$2 <=>
             &l divides x$1$2)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `&q divides (c:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC) THEN
  REWRITE_TAC[GSYM int_divides] THEN
  REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN `(&q * c1) div &q = c1:int` SUBST1_TAC THENL
   [ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (INT_RING
    `u0 * &q + (v1 * &l) * &M:int = &1
     ==> &1 * u0 * &q - --(v1 * &l) * &M = &1`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (INT_RING
    `a * d - b * &q * c1:int = &1 ==> a * d - (b * &q) * c1 = &1`) o
    check (fun th -> free_in `c1:int` (concl th) && is_eq (concl th))) THEN
  ASM_SIMP_TAC[group_conjugation; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
               RING_MAT2_COMPONENT] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!l q e b u w k. u * q + w * l = &1 /\ e = b * q + l * k
            ==> (l divides e <=> l divides b:int)`) THEN
  MAP_EVERY EXISTS_TAC
   [`&q:int`; `u0:int`; `v1 * &M:int`; `v1 * (a - v1 * &l * c1 - d):int`] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `u0 * &q + (v1 * &l) * &M:int = &1` THEN CONV_TAC INT_RING;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING]);;

let COHCARRIER_AL_CONJ_UPPER_COMM = prove
 (`!M:num q:num l:num (u0:int) (v1:int) k.
        ~(q = 0) /\ ~(l = 0) /\
        k IN group_carrier(special_linear_group integer_ring) /\
        &q divides k$2$1 /\ &l divides k$1$2 /\ u0 * &q + v1 * &l * &M = &1
        ==> cohcarrier_conj_upper l
             (group_conjugation (special_linear_group integer_ring)
               (ring_mat2 (&1) (--(v1 * &l)) (&M) (u0 * &q))
               (cohcarrier_conj_lower q k)) =
            group_conjugation (special_linear_group integer_ring)
             (ring_mat2 (&1) (--v1) (&l * &M) (u0 * &q))
             (cohcarrier_conj_lower q (cohcarrier_conj_upper l k))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`k:int^2^2`,`k:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `&q divides (c:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `&l divides (b:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:int` SUBST_ALL_TAC) THEN
  REWRITE_TAC[cohcarrier_conj_lower; cohcarrier_conj_upper;
              RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `(&q * c1) div &q = c1:int /\ (&l * b1) div &l = b1:int /\
    ((&q * c1) * &l) div &q = c1 * &l:int`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM INT_MUL_ASSOC] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 * u0 * &q - --(v1 * &l) * &M = &1:int /\
    &1 * u0 * &q - --v1 * &l * &M = &1:int /\
    a * d - ((&l * b1) * &q) * c1 = &1:int /\
    a * d - (b1 * &q) * c1 * &l = &1:int`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_conjugation; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
               RING_MAT2_COMPONENT] THEN
  W(fun (_,w) ->
    let t = find_term (fun t -> try
                         let f,_ = strip_comb t in
                         fst(dest_const f) = "div" with Failure _ -> false) w
                             in
    let x = lhand t in
    SUBGOAL_THEN
     (mk_eq(t,`b1 * &q + v1 * (a - v1 * &l * c1 - d):int`)) SUBST1_TAC THENL
     [SUBGOAL_THEN
       (mk_eq(x,`&l * (b1 * &q + v1 * (a - v1 * &l * c1 - d)):int`))
      SUBST1_TAC THENL
       [CONV_TAC INT_RING; ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]];
      ALL_TAC]) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let COHCARRIER_AL_REM_IN_PRE_H = prove
 (`!M:num q:num (H:int->bool) (H':int->bool) (x:int).
        ~(M = 0) /\ ~(q = 0) /\
        (!z. z IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (z IN H' <=> z rem &M IN H)) /\
        coprime(x,&(M * q)) /\ x rem &M IN H
        ==> x rem &(M * q) IN H'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x rem &(M * q) == x) (mod &(M * q))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_REM]; ALL_TAC] THEN
  SUBGOAL_THEN `x rem &(M * q):int IN
                group_carrier(unit_group(integer_mod_ring (M * q)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                INTEGER_MOD_RING_CARRIER_REM] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `(a == x) (mod n) /\ coprime(x,n) ==> coprime(a:int,n)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL]);;

let COHCARRIER_AL_BRUHAT = prove
 (`!M:num q:num (H:int->bool) (H':int->bool) (u0:int) (v:int) (g:int^2^2).
        prime q /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ g IN cohcarrier_gamma_h M H
        ==> g IN cohcarrier_gamma_h (M * q) H' \/
            ?l. l IN cohcarrier_gamma_h (M * q) H' /\
                group_mul (special_linear_group integer_ring)
                 (ring_mat2 (&1) (--v) (&M) (u0 * &q))
                 (group_mul (special_linear_group integer_ring)
                   (group_inv (special_linear_group integer_ring) l) g) IN
                cohcarrier_gamma_h (M * q) H'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?a b c d:int. g = ring_mat2 a b c d` STRIP_ASSUME_TAC THENL
   [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(a * d - b * c:int = &1 /\ &M divides c) /\ d rem &M IN H`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mat2 (a:int) b c d IN cohcarrier_gamma_h M H` THEN
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM;
        IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:int. coprime(x,&(M * q)) /\ x rem &M IN H
                        ==> x rem &(M * q) IN H'` (LABEL_TAC "remin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_AL_REM_IN_PRE_H THEN
    EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a' b' c' d':int.
        a' * d' - b' * c' = &1 /\ &(M * q) divides c' /\ d' rem &M IN H
        ==> ring_mat2 a' b' c' d' IN cohcarrier_gamma_h (M * q) H'`
  (LABEL_TAC "gin") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM;
        IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "remin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b c d n:int. a * d - b * c = &1 /\ n divides c ==> coprime(d,n)`)
         THEN
    MAP_EVERY EXISTS_TAC [`a':int`; `b':int`; `c':int`] THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&q:int) divides c` THENL
   [DISJ1_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!u0 v q m c:int. u0 * q + v * m = &1 /\ m divides c /\ q divides c
                       ==> (m * q) divides c`) THEN
    MAP_EVERY EXISTS_TAC [`u0:int`; `v:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `?j:int. (&q:int) divides (a - j * c)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:int`; `&q:int`] INT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[INT_PRIME; INT_COPRIME_BEZOUT] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:int` (X_CHOOSE_TAC `y1:int`)) THEN
    EXISTS_TAC `a * y1:int` THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `a * x1:int` THEN UNDISCH_TAC `&q * x1 + c * y1:int = &1` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (&1) (j:int) (&0) (&1)` THEN
  SUBGOAL_THEN `&1 * &1 - (j:int) * &0 = &1 /\
                &1 * u0 * &q - --v * &M:int = &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
           ASSUME `&1 * &1 - (j:int) * &0 = &1`;
           ASSUME `&1 * u0 * &q - --v * &M:int = &1`;
           ASSUME `a * d - b * c:int = &1`] THEN
  CONJ_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    REWRITE_TAC[INT_DIVIDES_0];
    UNDISCH_TAC `H subgroup_of unit_group(integer_mod_ring M)` THEN
    SIMP_TAC[subgroup_of; UNIT_GROUP; INTEGER_MOD_RING_CLAUSES];
    UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `(&q:int) divides a - j * c` THEN
    UNDISCH_TAC `&M divides (c:int)` THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN
     `(&M * (&1 * b + --j * d) + (u0 * &q) * (-- &0 * b + &1 * d)) rem &M =
      (d:int) rem &M`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INTEGER_RULE]);;

let COHCARRIER_AL_KT_IFF = prove
 (`!M:num q:num (H:int->bool) (H':int->bool) (u0:int) (v:int) (l:int^2^2).
        prime q /\ ~(M = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ l IN cohcarrier_gamma_h (M * q) H'
        ==> (l IN cohcarrier_gamma0_upper q <=>
             group_mul (special_linear_group integer_ring)
              (ring_mat2 (&1) (--v) (&M) (u0 * &q))
              (group_mul (special_linear_group integer_ring) l
                (group_inv (special_linear_group integer_ring)
                  (ring_mat2 (&1) (--v) (&M) (u0 * &q)))) IN
             cohcarrier_gamma_h (M * q) H')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?a b c d:int. l = ring_mat2 a b c d` STRIP_ASSUME_TAC THENL
   [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(a * d - b * c:int = &1 /\ &(M * q) divides c) /\ d rem &(M * q) IN H'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mat2 (a:int) b c d IN cohcarrier_gamma_h (M * q) H'`
       THEN
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM;
        IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:int) rem &M IN H` ASSUME_TAC THENL
   [SUBGOAL_THEN `d rem &(M * q):int IN
                  group_carrier(unit_group(integer_mod_ring (M * q)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `d rem &(M * q) rem &M IN (H:int->bool)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a' b' c' d':int.
        a' * d' - b' * c' = &1 /\ &(M * q) divides c' /\ d' rem &M IN H
        ==> ring_mat2 a' b' c' d' IN cohcarrier_gamma_h (M * q) H'`
  (LABEL_TAC "gin") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM;
        IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_AL_REM_IN_PRE_H THEN
    EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b c d n:int. a * d - b * c = &1 /\ n divides c ==> coprime(d,n)`)
         THEN
    MAP_EVERY EXISTS_TAC [`a':int`; `b':int`; `c':int`] THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 * u0 * &q - --v * &M:int = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
           ASSUME `&1 * u0 * &q - --v * &M:int = &1`;
           ASSUME `a * d - b * c:int = &1`] THEN
  REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM; RING_MAT2_COMPONENT;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `a * d - b * c:int = &1` THEN
      UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      UNDISCH_TAC `(&q:int) divides b` THEN
      UNDISCH_TAC `&(M * q) divides (c:int)` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
      SUBGOAL_THEN
       `(&M * (a * -- --v + b * &1) + (u0 * &q) * (c * -- --v + d * &1)) rem
        &M = (d:int) rem &M` (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `&(M * q) divides (c:int)` THEN
      UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE];
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM;
        IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!M q u0 v b:int. u0 * q + v * M = &1 /\ q divides M * b
                       ==> q divides b`) THEN
    MAP_EVERY EXISTS_TAC [`&M:int`; `u0:int`; `v:int`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_DIVIDES_CMUL2 THEN EXISTS_TAC `&M:int` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `&(M * q) divides
      &M * (a * u0 * &q + b * -- &M) + (u0 * &q) * (c * u0 * &q + d * -- &M)`
          THEN
    UNDISCH_TAC `&(M * q) divides (c:int)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]);;

let COHCARRIER_AL_U_UNIT = prove
 (`!M q (u0:int) (v:int).
        ~(M = 0) /\ ~(q = 0) /\ u0 * &q + v * &M = &1
        ==> (u0 * u0 * &q - v * &M) rem &(M * q) IN
            group_carrier(unit_group(integer_mod_ring (M * q))) /\
            ((u0 * u0 * &q - v * &M) rem &(M * q)) rem &M = u0 rem &M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                INTEGER_MOD_RING_CARRIER_REM] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a x n:int. (a == x) (mod n) /\ coprime(x,n) ==> coprime(a,n)`) THEN
    EXISTS_TAC `u0 * u0 * &q - v * &M:int` THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL; GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The operator w f = f o c on H^1 of Gamma_H'(M q): it is a module          *)
(* homomorphism, it does not depend on the choice of alpha, and on the       *)
(* image of i_deg 1 it is i_deg q.                                           *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_W_HOMOMORPHISM = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) u0 v.
        ~(M = 0) /\ ~(q = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ module r (V,e)
        ==> module_homomorphism r
             (cohcarrier_h1 (M * q) H' (V,e),cohcarrier_h1 (M * q) H' (V,e))
             (\f. RESTRICTION (cohcarrier_gamma_h (M * q) H')
                (f o (group_conjugation (special_linear_group integer_ring)
                        (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                      cohcarrier_conj_lower q)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_H1_PRECOMPOSE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_AL_A_HOM THEN
  EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_AL_W_INDEP = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) u0 v
    a b c d f g.
        ~(M = 0) /\ ~(q = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        a * d - b * c = &1 /\ &M divides c /\ &q divides d /\
        (a == &1) (mod &M) /\
        f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e))) /\
        g IN cohcarrier_gamma_h (M * q) H'
        ==> f(group_conjugation (special_linear_group integer_ring)
               (ring_mat2 a b c d) (cohcarrier_conj_lower q g)) =
            f(group_conjugation (special_linear_group integer_ring)
               (ring_mat2 (&1) (--v) (&M) (u0 * &q))
               (cohcarrier_conj_lower q g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M * q:num`; `H':int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower q g IN
    group_carrier(special_linear_group integer_ring)`
  MP_TAC THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_LOWER_IN_SL2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_OF_DIVIDES THEN
    EXISTS_TAC `M * q:num` THEN
    REWRITE_TAC[NUMBER_RULE `(q:num) divides M * q`] THEN
    MP_TAC(ISPECL [`M * q:num`; `H':int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `q:num`; `H:int->bool`; `H':int->bool`;
                 `u0:int`; `v:int`; `g:int^2^2`] COHCARRIER_AL_ALPHA_IN) THEN
  MP_TAC(ISPECL [`M:num`; `q:num`; `H:int->bool`; `H':int->bool`;
                 `u0:int`; `v:int`; `a:int`; `b:int`; `c:int`; `d:int`]
    COHCARRIER_AL_RHO_IN) THEN
  ASM_REWRITE_TAC[group_conjugation] THEN
  SUBGOAL_THEN
   `ring_mat2 a b c d IN group_carrier(special_linear_group integer_ring) /\
    ring_mat2 (&1) (--v) (&M) (u0 * &q) IN
    group_carrier(special_linear_group integer_ring)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SPEC_TAC(`cohcarrier_conj_lower q g`,`y:int^2^2`) THEN
  SPEC_TAC(`ring_mat2 (&1) (--v) (&M) (u0 * &q):int^2^2`,`al:int^2^2`) THEN
  SPEC_TAC(`ring_mat2 a b c d:int^2^2`,`be:int^2^2`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h (M * q) (H':int->bool))`;
    `V:B group`; `f:int^2^2->B`;
    `group_mul (special_linear_group integer_ring) (be:int^2^2)
      (group_inv (special_linear_group integer_ring) al)`;
    `group_mul (special_linear_group integer_ring) (al:int^2^2)
      (group_mul (special_linear_group integer_ring) y
        (group_inv (special_linear_group integer_ring) al))`]
   COHCARRIER_AL_HOM_CONJ_ABELIAN) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(be:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
    `(al:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
    `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
  REWRITE_TAC[IMP_IMP] THEN GROUP_TAC);;

let COHCARRIER_AL_W_I_DEG = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) u0 v f.
        ~(M = 0) /\ ~(q = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        cohcarrier_level_le M (M * q) H H' q /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> RESTRICTION (cohcarrier_gamma_h (M * q) H')
             (cohcarrier_i_deg (M * q) H' 1 f o
              (group_conjugation (special_linear_group integer_ring)
                 (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
               cohcarrier_conj_lower q)) =
            cohcarrier_i_deg (M * q) H' q f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[cohcarrier_i_deg; COHCARRIER_CONJ_LOWER_1; I_O_ID] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_conjugation (special_linear_group integer_ring)
     (ring_mat2 (&1) (--v) (&M) (u0 * &q))
     (cohcarrier_conj_lower q g) IN cohcarrier_gamma_h (M * q) H'`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC COHCARRIER_AL_ALPHA_IN THEN EXISTS_TAC `H:int->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (V:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_conj_lower q g IN cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC [`M * q:num`; `H':int->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (&1) (--v) (&M) (u0 * &q) IN cohcarrier_gamma_h M H`
  ASSUME_TAC THENL [ASM_MESON_TAC[COHCARRIER_AL_MAT_IN_GAMMA_H]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H)`;
    `V:B group`; `f:int^2^2->B`;
    `ring_mat2 (&1) (--v) (&M) (u0 * &q):int^2^2`;
    `cohcarrier_conj_lower q g`] COHCARRIER_AL_HOM_CONJ_ABELIAN) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; group_conjugation] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* w w is the diamond of u0 u0 q - v M, and w commutes with the diamonds.    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_W_W = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) u0 v f.
        ~(M = 0) /\ ~(q = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
        ==> RESTRICTION (cohcarrier_gamma_h (M * q) H')
             (RESTRICTION (cohcarrier_gamma_h (M * q) H')
               (f o (group_conjugation (special_linear_group integer_ring)
                       (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                     cohcarrier_conj_lower q)) o
              (group_conjugation (special_linear_group integer_ring)
                 (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
               cohcarrier_conj_lower q)) =
            cohcarrier_diamond (M * q) H'
             ((u0 * u0 * &q - v * &M) rem &(M * q)) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_diamond (M * q) H' ((u0 * u0 * &q - v * &M) rem &(M * q))
      (f:int^2^2->B) =
    cohcarrier_diamond_raw (M * q) H'
     (ring_mat2 (&q - v * &M) (--v * (&1 + u0))
                (&M * &q * (&1 + u0)) (u0 * u0 * &q - v * &M)) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COHCARRIER_DIAMOND_EQ_RAW THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT; RING_MAT2_COMPONENT;
                    IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_diamond_raw; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_conjugation (special_linear_group integer_ring)
     (ring_mat2 (&1) (--v) (&M) (u0 * &q))
     (cohcarrier_conj_lower q g) IN cohcarrier_gamma_h (M * q) H'`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC COHCARRIER_AL_ALPHA_IN THEN EXISTS_TAC `H:int->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`M:num`; `q:num`; `H':int->bool`; `u0:int`; `v:int`;
                 `g:int^2^2`] COHCARRIER_AL_ALPHA_ALPHA) THEN
  ASM_REWRITE_TAC[group_conjugation]);;

let COHCARRIER_AL_W_DIAMOND = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) u0 v d f.
        ~(M = 0) /\ ~(q = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        d IN group_carrier(unit_group(integer_mod_ring (M * q))) /\
        f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
        ==> RESTRICTION (cohcarrier_gamma_h (M * q) H')
             (cohcarrier_diamond (M * q) H' d f o
              (group_conjugation (special_linear_group integer_ring)
                  (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                  cohcarrier_conj_lower q)) =
            cohcarrier_diamond (M * q) H' d
             (RESTRICTION (cohcarrier_gamma_h (M * q) H')
               (f o (group_conjugation (special_linear_group integer_ring)
                   (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                     cohcarrier_conj_lower q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M * q:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE)
      THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_h1 (M * q) H' (V:B group,e:R->B->B)`;
                 `cohcarrier_h1 (M * q) H' (V:B group,e:R->B->B)`;
                 `\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h (M * q) H')
                    (f o (group_conjugation (special_linear_group
                        integer_ring) (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                          cohcarrier_conj_lower q))`;
                 `f:int^2^2->B`]
     (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
       MODULE_HOMOMORPHISM_IN_CARRIER)) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_AL_W_HOMOMORPHISM THEN
    EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!h:int^2^2->B.
      h IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V:B group,e:R->B->B)))
      ==> cohcarrier_diamond (M * q) H' d h =
          cohcarrier_diamond_raw (M * q) H' s h`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_DIAMOND_EQ_RAW THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_diamond_raw; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  BETA_TAC THEN
  X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN congruence_subgroup_0 q /\
    (g:int^2^2) IN congruence_subgroup_0 q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M * q:num`; `H':int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    SUBGOAL_THEN `!x. x IN congruence_subgroup_0 (M * q)
                      ==> x IN congruence_subgroup_0 q` MP_TAC THENL
     [REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  GSYM INT_OF_NUM_MUL] THEN
      MESON_TAC[INTEGER_RULE `!m q c:int. (m * q) divides c ==> q divides c`];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_conjugation (special_linear_group integer_ring)
      (ring_mat2 (&1) (--v) (&M) (u0 * &q)) (cohcarrier_conj_lower q g)) IN
      cohcarrier_gamma_h (M * q) H'` ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_AL_ALPHA_IN THEN EXISTS_TAC `H:int->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_NORMAL] THEN
  SUBGOAL_THEN `ring_mat2 (&1) (--v) (&M) (u0 * &q) IN
      group_carrier(special_linear_group integer_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `q:num`; `H:int->bool`; `u0:int`; `v:int`]
      COHCARRIER_AL_MAT_IN_GAMMA_H) THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    ASM_REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
         (congruence_subgroup_0 q),special_linear_group integer_ring)
     (group_conjugation (special_linear_group integer_ring) (ring_mat2 (&1)
         (--v) (&M) (u0 * &q)) o cohcarrier_conj_lower q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `special_linear_group integer_ring:(int^2^2)group` THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_HOMOMORPHISM_GAMMA0;
                 GROUP_HOMOMORPHISM_CONJUGATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (congruence_subgroup_0 q)`; `special_linear_group
       integer_ring:(int^2^2)group`;
    `group_conjugation (special_linear_group integer_ring) (ring_mat2 (&1)
        (--v) (&M) (u0 * &q)) o cohcarrier_conj_lower q`;
    `s:int^2^2`; `g:int^2^2`] COHCARRIER_AL_HOM_CONJ_MOVE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
               CONJUNCT2 SUBGROUP_GENERATED; o_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`r:R ring`; `M * q:num`; `H':int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`M:num`; `q:num`; `H:int->bool`; `H':int->bool`;
                 `u0:int`; `v:int`; `s:int^2^2`]
    COHCARRIER_AL_ALPHA_GAMMA0_QUOT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_conjugation (special_linear_group integer_ring)
     (ring_mat2 (&1) (--v) (&M) (u0 * &q)) (cohcarrier_conj_lower q s) IN
    group_carrier(special_linear_group integer_ring)`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 (M * q)` THEN
      SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
      DISCH_TAC THEN
      ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV;
                   COHCARRIER_CONJ_LOWER_IN_SL2]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_conjugation (special_linear_group integer_ring)
     (ring_mat2 (&1) (--v) (&M) (u0 * &q)) (cohcarrier_conj_lower q g) IN
    cohcarrier_gamma_h (M * q) H'` THEN
  SPEC_TAC(`group_conjugation (special_linear_group integer_ring)
             (ring_mat2 (&1) (--v) (&M) (u0 * &q))
             (cohcarrier_conj_lower q g)`,`y:int^2^2`) THEN
  SPEC_TAC(`group_conjugation (special_linear_group integer_ring)
             (ring_mat2 (&1) (--v) (&M) (u0 * &q))
             (cohcarrier_conj_lower q s)`,`z:int^2^2`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M * q:num`; `H':int->bool`]
      COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h (M * q) (H':int->bool))`;
    `V:B group`; `f:int^2^2->B`;
    `group_mul (special_linear_group integer_ring) (z:int^2^2)
      (group_inv (special_linear_group integer_ring) s)`;
    `group_mul (special_linear_group integer_ring) (s:int^2^2)
      (group_mul (special_linear_group integer_ring) y
        (group_inv (special_linear_group integer_ring) s))`]
   COHCARRIER_AL_HOM_CONJ_ABELIAN) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED;
               COHCARRIER_GAMMA_H_NORMAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
    `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
    `(z:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
  REWRITE_TAC[IMP_IMP] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* w commutes with T_l for a prime l other than q: for a pair (u1, v1 l)     *)
(* the map c1 is an endomorphism of Gamma_H'(M q) under which the group      *)
(* Gamma_H'(M q) INTER Gamma^0(l) is its own preimage, so the transfer from  *)
(* that group is carried along c1 (COHCARRIER_AL_TRANSFER_SUM_AUT), and      *)
(* conj_upper l o c1 = c2 o conj_upper l for the pair (u1, v1) at M l.       *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_W_HECKE = prove
 (`!r M q l (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
    (u0:int) (v:int) f.
        prime q /\ prime l /\ ~(l = q) /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
        ==> RESTRICTION (cohcarrier_gamma_h (M * q) H')
             (cohcarrier_hecke_t (M * q) H' l (V,e) f o
              (group_conjugation (special_linear_group integer_ring)
                 (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
               cohcarrier_conj_lower q)) =
            cohcarrier_hecke_t (M * q) H' l (V,e)
             (RESTRICTION (cohcarrier_gamma_h (M * q) H')
               (f o (group_conjugation (special_linear_group integer_ring)
                       (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                     cohcarrier_conj_lower q)))`,
  let ktm = `group_transfer_element
              (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h (M * q) (H':int->bool)))
              (g:int^2^2) (X:int^2^2->bool)` in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?u1 v1:int. u1 * &q + v1 * &l * &M = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`; `l:num`] DISTINCT_PRIME_COPRIME) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[num_coprime; int_coprime] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`u0 * x * &q + u0 * y * &l + v * &M * x:int`; `v * y:int`] THEN
    POP_ASSUM MP_TAC THEN UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u1:int) * &q + ((v1:int) * &l) * &M = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(u1:int) * &q + (v1:int) * &l * &M = &1` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t (M * q) H' l (V,e:R->B->B) f IN
    group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M * q:num`; `H':int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(SPECL [`M * q:num`; `H':int->bool`; `l:num`]
    COHCARRIER_HECKE_T_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cos")) THEN
  MP_TAC(SPECL [`M * q:num`; `H':int->bool`; `l:num`]
    COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`; `H:int->bool`; `H':int->bool`;
                `u1:int`; `(v1:int) * &l`] COHCARRIER_AL_A_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN cohcarrier_gamma_h (M * q) H'
        ==> y IN group_carrier(special_linear_group integer_ring) /\
            &q divides y$2$1`
  (LABEL_TAC "gq") THENL
   [REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
                IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT;
                GSYM INT_OF_NUM_MUL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `!m q c:int. (m * q) divides c ==> q divides c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h (M * q) H'
        ==> (group_conjugation (special_linear_group integer_ring)
               (ring_mat2 (&1) (--((v1:int) * &l)) (&M) ((u1:int) * &q))
               (cohcarrier_conj_lower q x) IN
             cohcarrier_gamma_h (M * q) H' INTER cohcarrier_gamma0_upper l <=>
             x IN cohcarrier_gamma_h (M * q) H' INTER
                  cohcarrier_gamma0_upper l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_conjugation (special_linear_group integer_ring)
        (ring_mat2 (&1) (--((v1:int) * &l)) (&M) ((u1:int) * &q))
        (cohcarrier_conj_lower q x) IN cohcarrier_gamma_h (M * q) H'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_AL_ALPHA_IN THEN EXISTS_TAC `H:int->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
      &q divides (x:int^2^2)$2$1`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "gq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_conjugation (special_linear_group integer_ring)
        (ring_mat2 (&1) (--((v1:int) * &l)) (&M) ((u1:int) * &q))
        (cohcarrier_conj_lower q x) IN
      group_carrier(special_linear_group integer_ring)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
    MATCH_MP_TAC COHCARRIER_AL_UPPER_IFF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h (M * q) H'))
       (cohcarrier_gamma_h (M * q) H' INTER cohcarrier_gamma0_upper l),V)
     ((f:int^2^2->B) o cohcarrier_conj_upper l)`
  ASSUME_TAC THENL
   [SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h (M * q) (H':int->bool))` THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h (M * q) H'` THENL
   [ALL_TAC; ASM_REWRITE_TAC[RESTRICTION; cohcarrier_hecke_t]] THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
                 `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`;
                 `v:int`; `&1:int`; `--((v1:int) * &l)`; `&M:int`;
                 `(u1:int) * &q`;
                 `cohcarrier_hecke_t (M * q) H' l (V,e:R->B->B) f`;
                 `g:int^2^2`] COHCARRIER_AL_W_INDEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC INTEGER_RULE) THEN
    UNDISCH_TAC `(u1:int) * &q + (v1:int) * &l * &M = &1` THEN
    CONV_TAC INT_RING;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `group_conjugation (special_linear_group integer_ring)
      (ring_mat2 (&1) (--((v1:int) * &l)) (&M) ((u1:int) * &q))
      (cohcarrier_conj_lower q g) IN cohcarrier_gamma_h (M * q) H'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_AL_ALPHA_IN THEN EXISTS_TAC `H:int->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; FST] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h (M * q) (H':int->bool))`;
    `cohcarrier_gamma_h (M * q) (H':int->bool) INTER
     cohcarrier_gamma0_upper l`;
    `V:B group`; `(f:int^2^2->B) o cohcarrier_conj_upper l`;
    `group_conjugation (special_linear_group integer_ring)
       (ring_mat2 (&1) (--((v1:int) * &l)) (&M) ((u1:int) * &q)) o
     cohcarrier_conj_lower q`;
    `g:int^2^2`] COHCARRIER_AL_TRANSFER_SUM_AUT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; o_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `(group_transfer_element
      (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h (M * q) H')) g X) IN cohcarrier_gamma_h (M * q)
             H' /\
    &l divides (group_transfer_element
      (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h (M * q) H')) g X)$1$2 /\
    cohcarrier_conj_upper l
     (group_transfer_element
      (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h (M * q) H')) g X)
    IN cohcarrier_gamma_h (M * q) H'`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h (M * q) (H':int->bool))`;
      `cohcarrier_gamma_h (M * q) (H':int->bool) INTER
       cohcarrier_gamma0_upper l`;
      `g:int^2^2`; `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; IN_INTER] THEN
    REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
  MP_TAC(SPECL [`M:num`; `q:num`; `l:num`; `u1:int`; `v1:int`; ktm]
    COHCARRIER_AL_CONJ_UPPER_COMM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "gq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
                 `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`;
                 `v:int`; `&1:int`; `--(v1:int)`; `&l * &M:int`;
                 `(u1:int) * &q`; `f:int^2^2->B`;
                 mk_comb(`cohcarrier_conj_upper l`,ktm)] COHCARRIER_AL_W_INDEP)
                   THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC INTEGER_RULE) THEN
    UNDISCH_TAC `(u1:int) * &q + (v1:int) * &l * &M = &1` THEN
    CONV_TAC INT_RING;
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The identities with the transfer j = j_deg 1 from Gamma_H'(M q) to        *)
(* Gamma_H(M) after i = i_deg 1: j i is the index q + 1; w i = i_deg q, so   *)
(* j w i is the lowered Hecke operator, which is T_q after a diamond, and    *)
(* w i is expressed by T_q i and i T_q.                                      *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_J_DEG_I_DEG_1 = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) f.
        prime q /\ ~(q divides M) /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        cohcarrier_level_le M (M * q) H H' 1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_j_deg M H (M * q) H' 1 (V,e)
              (cohcarrier_i_deg (M * q) H' 1 f) =
            SND(cohcarrier_h1 M H (V,e)) (ring_of_num r (q + 1)) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `H':int->bool = cohcarrier_pre_h M q H` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; cohcarrier_pre_h; IN_ELIM_THM] THEN
    ASM_MESON_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `M * q:num`;
                 `cohcarrier_pre_h M q H`; `1:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_J_DEG_I_DEG_SELF)
                     THEN
  ASM_SIMP_TAC[MULT_EQ_0; ARITH_EQ; COHCARRIER_IOTA_DEG_RANGE_PRE_H_1;
               COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME]);;

let COHCARRIER_AL_W_I_DEG_HECKE = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) u0 v f.
        prime q /\ ~(q divides M) /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        cohcarrier_level_le M (M * q) H H' 1 /\
        cohcarrier_level_le M (M * q) H H' q /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> RESTRICTION (cohcarrier_gamma_h (M * q) H')
             (cohcarrier_i_deg (M * q) H' 1 f o
              (group_conjugation (special_linear_group integer_ring)
                 (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
               cohcarrier_conj_lower q)) =
            group_mul (FST(cohcarrier_h1 (M * q) H' (V,e)))
             (cohcarrier_i_deg (M * q) H' 1
               (cohcarrier_hecke_t M H q (V,e)
                 (cohcarrier_diamond M H (u0 rem &M) f)))
             (group_inv (FST(cohcarrier_h1 (M * q) H' (V,e)))
               (cohcarrier_hecke_t (M * q) H' q (V,e)
                 (cohcarrier_i_deg (M * q) H' 1
                   (cohcarrier_diamond M H (u0 rem &M) f))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
                 `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`;
                 `v:int`; `f:int^2^2->B`] COHCARRIER_AL_W_I_DEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
                 `H':int->bool`; `V:B group`; `e:R->B->B`]
    COHCARRIER_EXISTS_HECKE_T_I_DEG_INTERCHANGE_DIAMOND_RAW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sm:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `s = ring_mat2 (&q) (--v) (&M) u0:int^2^2` THEN
  SUBGOAL_THEN `(s:int^2^2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_diamond M H (u0 rem &M) (f:int^2^2->B) =
                cohcarrier_diamond_raw M H s f` SUBST1_TAC THENL
   [MATCH_MP_TAC COHCARRIER_DIAMOND_EQ_RAW THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_diamond_raw M H s (f:int^2^2->B) IN
                group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B)))`
                    ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN EXISTS_TAC `r:R ring` THEN
    EXISTS_TAC `cohcarrier_h1 M H (V:B group,e:R->B->B)` THEN
    ASM_SIMP_TAC[COHCARRIER_DIAMOND_RAW_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cohcarrier_diamond_raw M H s (f:int^2^2->B)`)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `cohcarrier_diamond_raw M H sm
                 (cohcarrier_diamond_raw M H s (f:int^2^2->B)) = f`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM COHCARRIER_DIAMOND_RAW_MUL] THEN
    MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
    MATCH_MP_TAC COHCARRIER_AL_S_SM_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d (f:int^2^2->B).
      cohcarrier_level_le M (M * q) H H' d /\ ~(d = 0) /\
      f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
      ==> cohcarrier_i_deg (M * q) H' d f IN
          group_carrier(FST(cohcarrier_h1 (M * q) H' (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE
      [RIGHT_IMP_FORALL_THM; IMP_IMP] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `cohcarrier_h1 M H (V:B
        group,e:R->B->B)`] THEN
    ASM_SIMP_TAC[COHCARRIER_I_DEG_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(FST(cohcarrier_h1 (M * q) H' (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `FST(cohcarrier_h1 (M * q) H' (V:B group,e:R->B->B))`;
      `SND(cohcarrier_h1 (M * q) H' (V:B group,e:R->B->B))`]
     MODULE_IMP_ABELIAN_GROUP) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_COHCARRIER_H1];
    ALL_TAC] THEN
  MATCH_MP_TAC(prove
   (`!G x y:A. abelian_group G /\ x IN group_carrier G /\
               y IN group_carrier G
               ==> y = group_mul G (group_mul G x y) (group_inv G x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G x y:A = group_mul G y x` SUBST1_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_MUL_AC]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:A) IN group_carrier G`; `(y:A) IN group_carrier G`] THEN
    REWRITE_TAC[IMP_IMP] THEN GROUP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[ARITH_EQ];
    ASM_SIMP_TAC[]]);;

let COHCARRIER_AL_J_DEG_W_I_DEG = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) u0 v f.
        prime q /\ ~(q divides M) /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        cohcarrier_level_le M (M * q) H H' 1 /\
        cohcarrier_level_le M (M * q) H H' q /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_j_deg M H (M * q) H' 1 (V,e)
             (RESTRICTION (cohcarrier_gamma_h (M * q) H')
               (cohcarrier_i_deg (M * q) H' 1 f o
                (group_conjugation (special_linear_group integer_ring)
                   (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                 cohcarrier_conj_lower q))) =
            cohcarrier_hecke_t M H q (V,e)
             (cohcarrier_diamond M H (u0 rem &M) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
                 `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`;
                 `v:int`; `f:int^2^2->B`] COHCARRIER_AL_W_I_DEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&q divides &(M * q):int` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `M * q:num`;
                 `H':int->bool`; `1:num`; `q:num`; `q:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `CARD {left_coset (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H)) x
           (IMAGE (cohcarrier_conj_lower 1) (cohcarrier_gamma_h (M * q) H'))
          |x| x IN cohcarrier_gamma_h M H INTER
                   congruence_subgroup_0 (q * M)} = 1`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M) =
                  cohcarrier_gamma_h (M * q) H'` SUBST1_TAC THENL
     [SUBGOAL_THEN `H':int->bool = cohcarrier_pre_h M q H` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; cohcarrier_pre_h; IN_ELIM_THM] THEN
        ASM_MESON_TAC[subgroup_of; SUBSET];
        REWRITE_TAC[GSYM COHCARRIER_IOTA_DEG_RANGE_PRE_H_1;
                    COHCARRIER_CONJ_LOWER_1; IMAGE_I]];
      ALL_TAC] THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; IMAGE_I] THEN
    MATCH_MP_TAC CARD_LEFT_COSETS_SELF THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:num`; `M * q:num`; `H:int->bool`; `H':int->bool`;
                   `1:num`; `g:int^2^2`] COHCARRIER_LEVEL_LE_CONJ_LOWER_IN)
                       THEN
    ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`]
    COHCARRIER_EXISTS_HECKE_LOWER_EQ_HECKE_T_DIAMOND_RAW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `cohcarrier_diamond M H (u0 rem &M) (f:int^2^2->B) =
                cohcarrier_diamond_raw M H tw f` SUBST1_TAC THENL
   [MATCH_MP_TAC COHCARRIER_DIAMOND_EQ_RAW THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_AL_TW_REM THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `v:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H q (V,e) (cohcarrier_diamond_raw M H tw f) IN
    group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN EXISTS_TAC `r:R ring` THEN
    EXISTS_TAC `cohcarrier_h1 M H (V:B group,e:R->B->B)` THEN
    ASM_SIMP_TAC[COHCARRIER_DIAMOND_RAW_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_h1 M H (V:B group,e:R->B->B)`]
    MODULE_1_SMUL_GEN) THEN
  ASM_SIMP_TAC[MODULE_COHCARRIER_H1; RING_OF_NUM_1]);;

(* ------------------------------------------------------------------------- *)
(* i j = 1 + T_q w on H^1 of G' = Gamma_H'(M q). The left side is the        *)
(* transfer from G' to G = Gamma_H(M), restricted to G'. G is the union of   *)
(* the two double cosets G' and G' alpha^-1 G', which are distinct since     *)
(* alpha is not in G'. By Mackey's formula the restricted transfer is the    *)
(* product of two transfers inside G': from G' itself, which is the          *)
(* identity, and from {z | alpha z alpha^-1 in G'} = G' INTER Gamma^0(q) of  *)
(* z |-> f(alpha z alpha^-1), which is T_q (w f).                            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_I_DEG_J_DEG_H1 = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
    (u0:int) (v:int) psi.
        prime q /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        cohcarrier_level_le M (M * q) H H' 1 /\
        u0 * &q + v * &M = &1 /\ module r (V,e) /\
        psi IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
        ==> cohcarrier_i_deg (M * q) H' 1
              (cohcarrier_j_deg M H (M * q) H' 1 (V,e) psi) =
            group_mul (FST(cohcarrier_h1 (M * q) H' (V,e))) psi
             (cohcarrier_hecke_t (M * q) H' q (V,e)
               (RESTRICTION (cohcarrier_gamma_h (M * q) H')
                 (psi o (group_conjugation (special_linear_group integer_ring)
                          (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                        cohcarrier_conj_lower q))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:R ring`; `M * q:num`; `H':int->bool`; `V:B group`;
                 `e:R->B->B`; `psi:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M H subgroup_of special_linear_group integer_ring /\
    cohcarrier_gamma_h (M * q) H' subgroup_of
    special_linear_group integer_ring /\
    cohcarrier_gamma_h (M * q) H' SUBSET cohcarrier_gamma_h M H`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:num`; `M * q:num`; `H:int->bool`; `H':int->bool`;
                   `1`; `x:int^2^2`] COHCARRIER_LEVEL_LE_CONJ_LOWER_IN) THEN
    ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H)) = cohcarrier_gamma_h M H /\
    group_carrier (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h (M * q) H')) = cohcarrier_gamma_h (M * q) H' /\
    (!x:int^2^2. x IN cohcarrier_gamma_h (M * q) H'
                 ==> x IN cohcarrier_gamma_h M H) /\
    (!x:int^2^2. x IN cohcarrier_gamma_h M H
                 ==> x IN group_carrier(special_linear_group integer_ring)) /\
    (!x:int^2^2. x IN cohcarrier_gamma_h (M * q) H'
                 ==> x IN group_carrier(special_linear_group integer_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SIMP_TAC[GSYM SUBSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `al:int^2^2 = ring_mat2 (&1) (--v) (&M) (u0 * &q)` THEN
  SUBGOAL_THEN
   `(al:int^2^2) IN cohcarrier_gamma_h M H /\
    ~(al IN cohcarrier_gamma_h (M * q) H')`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_AL_MAT_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
      MATCH_MP_TAC(TAUT `~b ==> ~(a /\ b /\ c)`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&q:int) divides &1` MP_TAC THENL
       [MATCH_MP_TAC INT_DIVIDES_CMUL2 THEN EXISTS_TAC `&M:int` THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
        REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ;
                    INT_ARITH `~(&q:int = -- &1)`] THEN
        ASM_MESON_TAC[PRIME_1]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_inv (special_linear_group integer_ring) al IN
    group_carrier(special_linear_group integer_ring) /\
    group_inv (special_linear_group integer_ring) al IN
    cohcarrier_gamma_h M H /\
    group_id (special_linear_group integer_ring) IN cohcarrier_gamma_h M H /\
    cohcarrier_gamma_h (M * q) H' subgroup_of
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H) /\
    cohcarrier_gamma_h (M * q) H' subgroup_of
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h (M * q) H') /\
    subgroup_generated
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)) (cohcarrier_gamma_h (M * q) H') =
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h (M * q) H') /\
    group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h (M * q) H'),
      subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H))
     (\x:int^2^2. x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; IN_SUBGROUP_ID; IN_SUBGROUP_INV;
                 SUBGROUP_OF_SUBGROUP_GENERATED; SUBSET_REFL;
                 SUBGROUP_GENERATED_IDEMPOT] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
             GROUP_HOMOMORPHISM_ID] THEN
    ASM_REWRITE_TAC[IMAGE_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `M * q:num`; `H':int->bool`; `1`]
    COHCARRIER_J_DEG_COSETS) THEN
  ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; IMAGE_I; MULT_EQ_0; ARITH_EQ;
                  LEFT_COSET_SUBGROUP_GENERATED] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`M * q:num`; `H':int->bool`; `q:num`]
    COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[COHCARRIER_J_DEG_CORES; COHCARRIER_HECKE_T_CORES] THEN
  ASM_SIMP_TAC[COHCARRIER_CORES_TRANSFER_PULLBACK; FST] THEN
  REWRITE_TAC[group_transfer_pullback; cohcarrier_i_deg;
              COHCARRIER_H1_OPS] THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; COHCARRIER_CONJ_LOWER_1; I_O_ID;
                  IMAGE_I] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:int^2^2) IN cohcarrier_gamma_h M H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `(psi:int^2^2->B) o cohcarrier_conj_upper 1 = psi`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; COHCARRIER_CONJ_UPPER_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h (M * q) (H':int->bool))`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `\x:int^2^2. x`;
    `cohcarrier_gamma_h (M * q) (H':int->bool)`;
    `V:B group`; `psi:int^2^2->B`;
    `group_id (special_linear_group integer_ring):int^2^2`;
    `group_inv (special_linear_group integer_ring) (al:int^2^2)`;
    `g:int^2^2`] GROUP_TRANSFER_MACKEY_2) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                  LEFT_COSET_SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`M:num`; `q:num`; `H:int->bool`; `H':int->bool`;
                     `u0:int`; `v:int`; `y:int^2^2`] COHCARRIER_AL_BRUHAT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `l:int^2^2` STRIP_ASSUME_TAC)) THENL
       [EXISTS_TAC `y:int^2^2` THEN
        ASM_SIMP_TAC[GROUP_MUL_RID; IN_LEFT_COSET_SELF];
        EXISTS_TAC `l:int^2^2` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
        SUBGOAL_THEN
         `(y:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
          (l:int^2^2) IN group_carrier(special_linear_group integer_ring)`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET; GROUP_MUL] THEN
        SUBGOAL_THEN
         `group_mul (special_linear_group integer_ring)
           (group_inv (special_linear_group integer_ring) (y:int^2^2))
           (group_mul (special_linear_group integer_ring) l
             (group_inv (special_linear_group integer_ring) al)) =
          group_inv (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) al
             (group_mul (special_linear_group integer_ring)
               (group_inv (special_linear_group integer_ring) l) y))`
        SUBST1_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`(al:int^2^2) IN
             group_carrier(special_linear_group integer_ring)`;
            `(y:int^2^2) IN
             group_carrier(special_linear_group integer_ring)`;
            `(l:int^2^2) IN
             group_carrier(special_linear_group integer_ring)`] THEN
          REWRITE_TAC[IMP_IMP] THEN GROUP_TAC;
          ASM_SIMP_TAC[IN_SUBGROUP_INV]]];
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:int^2^2) IN group_carrier(special_linear_group integer_ring)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET;
                   GROUP_INV_INV] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(al:int^2^2) IN cohcarrier_gamma_h (M * q) H'`
      MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `(al:int^2^2) =
        group_mul (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) al x)
              (group_inv (special_linear_group integer_ring) x)`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(al:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
          `(x:int^2^2) IN
           group_carrier(special_linear_group integer_ring)`] THEN
        REWRITE_TAC[IMP_IMP] THEN GROUP_TAC;
        ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]]];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [SUBGOAL_THEN
     `{z | z IN cohcarrier_gamma_h (M * q) H' /\
           group_mul (special_linear_group integer_ring)
            (group_inv (special_linear_group integer_ring)
              (group_id (special_linear_group integer_ring)))
            (group_mul (special_linear_group integer_ring) z
              (group_id (special_linear_group integer_ring))) IN
           cohcarrier_gamma_h (M * q) H'} =
      cohcarrier_gamma_h (M * q) H'`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:int^2^2` THEN
      ASM_CASES_TAC `(z:int^2^2) IN cohcarrier_gamma_h (M * q) H'` THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `group_transfer
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h (M * q) H'))
       (cohcarrier_gamma_h (M * q) H') V (psi:int^2^2->B) g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
      MP_TAC(ISPECL
       [`subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h (M * q) (H':int->bool))`;
        `V:B group`; `psi:int^2^2->B`; `g:int^2^2`]
       GROUP_TRANSFER_WHOLE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN cohcarrier_gamma_h (M * q) H' /\
         group_mul (special_linear_group integer_ring)
          (group_inv (special_linear_group integer_ring)
            (group_inv (special_linear_group integer_ring) al))
          (group_mul (special_linear_group integer_ring) z
            (group_inv (special_linear_group integer_ring) al)) IN
         cohcarrier_gamma_h (M * q) H'} =
    cohcarrier_gamma_h (M * q) H' INTER cohcarrier_gamma0_upper q`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `z:int^2^2` THEN
    ASM_CASES_TAC `(z:int^2^2) IN cohcarrier_gamma_h (M * q) H'` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_INV_INV] THEN
    MP_TAC(ISPECL [`M:num`; `q:num`; `H:int->bool`; `H':int->bool`;
                   `u0:int`; `v:int`; `z:int^2^2`] COHCARRIER_AL_KT_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[IN_INTER] THEN
  X_GEN_TAC `z:int^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_conj_upper q z IN cohcarrier_gamma_h (M * q) H' /\
    cohcarrier_conj_lower q (cohcarrier_conj_upper q z) = z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_UPPER THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(z:int^2^2) IN cohcarrier_gamma0_upper q` THEN
      SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM; RESTRICTION; group_conjugation; GROUP_INV_INV]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ATKIN_LEHNER_FIVE_IDENTITIES_EXPLICIT = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
     (u0:int) (v:int).
          prime q /\ ~(q divides M) /\ ~(M = 0) /\
          H subgroup_of unit_group(integer_mod_ring M) /\
          H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
          (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
               ==> (x IN H' <=> x rem &M IN H)) /\
          cohcarrier_level_le M (M * q) H H' 1 /\ module r (V,e) /\
          u0 * &q + v * &M = &1
          ==> ((u0 * u0 * &q - v * &M) rem &(M * q)) IN
            group_carrier(unit_group(integer_mod_ring (M * q))) /\
                module_homomorphism r
                 (cohcarrier_h1 (M * q) H' (V,e),
                  cohcarrier_h1 (M * q) H' (V,e)) (\f:int^2^2->B. RESTRICTION
                    (cohcarrier_gamma_h (M * q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) /\
                ring_mul (integer_mod_ring M) (((u0 * u0 * &q - v * &M) rem &(M
                  * q)) rem &M)
                 (ring_of_num (integer_mod_ring M) q) =
                ring_1 (integer_mod_ring M) /\
                (!f. f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
                     ==> (\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h (M *
                       q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) (cohcarrier_i_deg (M * q) H'
                         1 f) =
                         group_mul (FST(cohcarrier_h1 (M * q) H' (V,e)))
                          (cohcarrier_i_deg (M * q) H' 1
                            (cohcarrier_hecke_t M H q (V,e)
                              (cohcarrier_diamond M H (((u0 * u0 * &q - v * &M)
                                rem &(M * q)) rem &M) f)))
                          (group_inv (FST(cohcarrier_h1 (M * q) H' (V,e)))
                            (cohcarrier_hecke_t (M * q) H' q (V,e)
                              (cohcarrier_i_deg (M * q) H' 1
                                (cohcarrier_diamond M H (((u0 * u0 * &q - v *
                                  &M) rem &(M * q)) rem &M) f))))) /\
                (!f. f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
                     ==> cohcarrier_j_deg M H (M * q) H' 1 (V,e)
                           (cohcarrier_i_deg (M * q) H' 1 f) =
                         SND(cohcarrier_h1 M H (V,e))
                          (ring_of_num r (q + 1)) f)
                             /\
                (!f. f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
                     ==> cohcarrier_j_deg M H (M * q) H' 1 (V,e)
                           ((\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h (M
                             * q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) (cohcarrier_i_deg (M * q) H'
                         1 f)) =
                         cohcarrier_hecke_t M H q (V,e)
                           (cohcarrier_diamond M H (((u0 * u0 * &q - v * &M)
                             rem &(M * q)) rem &M) f)) /\
                (!f. f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                     ==> cohcarrier_i_deg (M * q) H' 1
                           (cohcarrier_j_deg M H (M * q) H' 1 (V,e) f) =
                         group_mul (FST(cohcarrier_h1 (M * q) H' (V,e))) f
                           (cohcarrier_hecke_t (M * q) H' q (V,e)
                             ((\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h
                               (M * q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) f))) /\
                (!f. f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                     ==> (\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h (M *
                       q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) ((\f:int^2^2->B. RESTRICTION
                         (cohcarrier_gamma_h (M * q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) f) = cohcarrier_diamond (M *
                         q) H' ((u0 * u0 * &q - v * &M) rem &(M * q)) f) /\
                (!l f. prime l /\ ~(l = q) /\
                       f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                       ==> (\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h (M *
                         q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) (cohcarrier_hecke_t (M * q)
                         H' l (V,e) f) =
                           cohcarrier_hecke_t (M * q) H' l (V,e)
                             ((\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h
                               (M * q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) f)) /\
                (!d f. d IN group_carrier(unit_group(integer_mod_ring (M * q)))
                    /\
                       f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                       ==> (\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h (M *
                         q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) (cohcarrier_diamond (M * q)
                         H' d f) =
                           cohcarrier_diamond (M * q) H' d ((\f:int^2^2->B.
                             RESTRICTION (cohcarrier_gamma_h (M * q) H')
                  (f o (group_conjugation (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
                       cohcarrier_conj_lower q))) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_level_le M (M * q) H H' q` ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_AL_LEVEL_LE_Q THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `q:num`; `u0:int`; `v:int`] COHCARRIER_AL_U_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`]
      COHCARRIER_AL_W_HOMOMORPHISM) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_MUL_REM; INT_REM_EQ] THEN
    UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INTEGER_RULE;
    X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`;
      `f:int^2^2->B`] COHCARRIER_AL_W_I_DEG_HECKE) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`;
      `f:int^2^2->B`] COHCARRIER_AL_J_DEG_I_DEG_1) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`;
      `f:int^2^2->B`] COHCARRIER_AL_J_DEG_W_I_DEG) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`;
      `f:int^2^2->B`] COHCARRIER_AL_I_DEG_J_DEG_H1) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`;
      `f:int^2^2->B`] COHCARRIER_AL_W_W) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`l:num`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `l:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`;
      `f:int^2^2->B`] COHCARRIER_AL_W_HECKE) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`d:int`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
      `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`;
      `d:int`; `f:int^2^2->B`] COHCARRIER_AL_W_DIAMOND) THEN
        ASM_REWRITE_TAC[]]);;

the_interface := cohcarrier_atkinlehner_saved_interface;;
type_invention_error := cohcarrier_atkinlehner_saved_tie;;
