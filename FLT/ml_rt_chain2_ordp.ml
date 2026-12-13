(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE LEVEL N p ABOVE A LEVEL N   *)
(* PRIME TO p, the upper level of the rung at the residue characteristic.    *)
(*                                                                           *)
(* The data of a level are those of FLT/ml_rt_chain2_data.ml: the            *)
(* system thetabar of residual eigenvalues, the character theta of the Hecke *)
(* algebra, a corner realization of the localized cohomology, the            *)
(* representation rT over the local Hecke algebra, and the image ring: the   *)
(* quotient Ti of the local Hecke algebra by the annihilator of the          *)
(* localized module, with its coset map sT, its action eI and its residue    *)
(* map pTi. LT is the set of the primes of line type of the level N.         *)
(*                                                                           *)
(* MAIN STATEMENTS, in the letters of the rung of line type (FLT/            *)
(* ml_aut_rungln_tside.ml: unprimed letters at N, primed letters at N p).    *)
(*  MLC6_LEVEL_P: let p not divide N, let the level N have its corner        *)
(*    realization and a representation rT that is flat at p, let the         *)
(*    residual representation r be ordinary at p and absolutely irreducible, *)
(*    and let an eigenform of a level dividing N have the system of N        *)
(*    outside sp. Then there are elements tq, a of the local Hecke algebra   *)
(*    of N (tq acts as T_p, a is the root of X^2 - tq X + p over the unit    *)
(*    residue of tq), and the data of the level N p for the system that has  *)
(*    the residue of a at p: the character, the corner realization, a        *)
(*    representation with the six clauses of a datum, the image ring with    *)
(*    its residue map, and the four clauses on the level with p INSERT LT    *)
(*    as its set of primes of line type.                                     *)
(*  MLC6_POINT_P: the image ring of the level N p has a point over the       *)
(*    coefficient ring with the eigenvalues of the eigenform of a point of   *)
(*    the image ring of N.                                                   *)
(*                                                                           *)
(* How the proofs go. By rules, as the theorems on a rung of line type: tq   *)
(* and a come from MLRLP_HECKE_PAIR_AT_P; the localized module of N p is not *)
(* zero by MLRLN_MODULAR_LEVEL_LN at the prime p; the corner realization is  *)
(* ML_T1_CORNER, the representation MLSD_RHO_DATUM_LEVEL, the image ring     *)
(* MLC2_IMAGE_RING_EXISTS; the clause on the primes that divide N p once is  *)
(* ML_T1_LEVEL_L3_LT, void at p. The point: the eigenform gives a point of   *)
(* the local Hecke algebra of N p (MLJD_LEVEL_POINT); it kills the           *)
(* annihilator of the localized module by MLC3_POINT_TRANSFER along the      *)
(* injective map of MLRLN_RUNG_MAPS at the prime p.                          *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_ordp_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLC3_POINT_TRANSFER, MLC3_IMAGE_POINT_EXISTS, MLC3_LEVEL_PRIMES,          *)
(* mlc3_piu, mlc3_vals; in its closure the blocks and rules of the line      *)
(* chain, the lemmas on levels and image rings, ML_T1_LEVEL_L3_LT (FLT/      *)
(* ml_rt_chain2_data.ml, ml_rt_chain2_rungs.ml), MLJD_LEVEL_POINT, the       *)
(* corner theorem and the texts of the inputs (FLT/                          *)
(* ml_rt_chain_data.ml), MLRLN_MODULAR_LEVEL_LN (FLT/                        *)
(* ml_aut_rungln_level.ml), MLRLN_RUNG_MAPS (FLT/ml_aut_rungln.ml).          *)
needs "FLT/ml_rt_chain2_point.ml";;
type_invention_error := false;;
(* MLRLP_HECKE_PAIR_AT_P, mlrlp_at_p.                                        *)
needs "FLT/ml_aut_rungln_tside_p.ml";;
type_invention_error := false;;
(* MLSD_RHO_DATUM_LEVEL.                                                     *)
needs "FLT/ml_rt_chain2_datum.ml";;

let ml_rt_chain2_ordp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* A system with the value zp at INL p, 1 at the diamonds, and the values of *)
(* thetabar at the other primes.                                             *)

let MLC6_SYSTEM_VALUES = prove
 (`!(k:K ring) (thetabar:num+int->K) p zp.
        ?tb:num+int->K.
          tb (INL p) = zp /\
          (!l1. ~(l1 = p) ==> tb (INL l1) = thetabar (INL l1)) /\
          (!d. tb (INR d) = ring_1 k)`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC
   `\t:num+int. if t = INL p then (zp:K)
                else if ?d:int. t = INR d then ring_1 (k:K ring)
                else (thetabar:num+int->K) t` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[];
    X_GEN_TAC `l1:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[injectivity "sum"; distinctness "sum"];
    X_GEN_TAC `d:int` THEN
    REWRITE_TAC[injectivity "sum"; distinctness "sum"] THEN
    COND_CASES_TAC THENL [REFL_TAC; ASM_MESON_TAC[]]]);;

(* A prime p that does not divide N divides N p exactly once.                *)

let MLC6_ONCE_AT_P = prove
 (`!N p. prime p /\ ~(p divides N)
         ==> p divides N * p /\ ~(p EXP 2 divides N * p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((p:num) divides N)` THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `N:num`; `p:num`] DIVIDES_RMUL2_EQ) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* A prime t other than p that divides N p exactly once and is not in        *)
(* p INSERT LT divides N exactly once and is not in LT.                      *)

let MLC6_ONCE_DOWN = prove
 (`!N p (LT:num->bool) t.
        prime p /\ prime t /\ t divides N * p /\
        ~(t EXP 2 divides N * p) /\ ~(t = p) /\ ~(t IN p INSERT LT)
        ==> t divides N /\ ~(t EXP 2 divides N) /\ ~(t IN LT)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `p:num`; `t:num`] MLRLNT_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN UNDISCH_TAC `~(t EXP 2 divides N * p)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* The clauses of MLC6_SYSTEM_AT_P (below), under its hypotheses with their  *)
(* labels and the facts "v1", "v2", "v3" (the values of the system tb),      *)
(* "o1", "o2" (p divides N p exactly once), "dn" (a divisor of N is not p)   *)
(* and "sn" (a number outside sp is not p). First: tb has its values in k on *)
(* the generators of the level N p.                                          *)

let mlc6_sys_tac_2 : tactic =
  X_GEN_TAC `i:num+int` THEN REWRITE_TAC[MLRCOMB_GENS_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "qc"))))
   (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)))) THENL
   [ALL_TAC; USE_THEN "v3" (fun th -> REWRITE_TAC[th; RING_1])] THEN
  ASM_CASES_TAC `q:num = p` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN USE_THEN "v1" SUBST1_TAC THEN
    USE_THEN "zi" ACCEPT_TAC;
    FIRST_X_ASSUM(LABEL_TAC "qp")] THEN
  USE_THEN "v2" (fun th -> USE_THEN "qp" (fun qp ->
    SUBST1_TAC(MATCH_MP th qp))) THEN
  USE_THEN "gn" MATCH_MP_TAC THEN
  REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum"; distinctness "sum";
              UNWIND_THM1] THEN
  CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `q:num`] MLRLNT_PRIME_DIVIDES_MUL) THEN
  USE_THEN "pq" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "qp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "qc" MP_TAC THEN MESON_TAC[DIVIDES_RMUL];;

(* The values at the primes outside sp and at the primes of N; the diamonds; *)
(* the clause on the squares; the clause at l0.                              *)

let mlc6_sys_tac_3 : tactic =
  X_GEN_TAC `l1:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ls")) THEN
  USE_THEN "v2" MATCH_MP_TAC THEN USE_THEN "sn" MATCH_MP_TAC THEN
  USE_THEN "ls" ACCEPT_TAC;;

let mlc6_sys_tac_4 : tactic =
  X_GEN_TAC `l1:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ld")) THEN
  USE_THEN "v2" MATCH_MP_TAC THEN USE_THEN "dn" MATCH_MP_TAC THEN
  USE_THEN "ld" ACCEPT_TAC;;

let mlc6_sys_tac_5 : tactic =
  X_GEN_TAC `d:int` THEN DISCH_THEN(K ALL_TAC) THEN
  USE_THEN "v3" MATCH_ACCEPT_TAC;;

let mlc6_sys_tac_6 : tactic =
  X_GEN_TAC `t:num` THEN DISCH_THEN(LABEL_TAC "tt") THEN
  USE_THEN "sq" MATCH_MP_TAC THEN
  MATCH_MP_TAC MLC2_SQUARE_DIVIDES_MUL THEN EXISTS_TAC `p:num` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pp" ACCEPT_TAC; USE_THEN "pn" ACCEPT_TAC;
    USE_THEN "tt" ACCEPT_TAC];;

let mlc6_sys_tac_7 : tactic =
  USE_THEN "v2" (MP_TAC o SPEC `l0:num`) THEN ANTS_TAC THENL
   [USE_THEN "sn" MATCH_MP_TAC THEN USE_THEN "l0s" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN USE_THEN "ne" ACCEPT_TAC];;

(* The clause on the squares of the level N p: a prime whose square divides  *)
(* N p has its square in N, and its cube does not divide N p.                *)

let mlc6_sys_tac_8 : tactic =
  X_GEN_TAC `t:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pt") (LABEL_TAC "t2")) THEN
  SUBGOAL_THEN `t EXP 2 divides N` (LABEL_TAC "tn") THENL
   [REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC MLC2_SQUARE_DIVIDES_MUL THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[GSYM EXP_2] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pp" ACCEPT_TAC; USE_THEN "pn" ACCEPT_TAC;
      USE_THEN "t2" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "l1" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "pt" ACCEPT_TAC; USE_THEN "tn" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t3")
    (CONJUNCTS_THEN2 (LABEL_TAC "tp") (LABEL_TAC "t0"))) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "t3p") THEN USE_THEN "t3" MP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MLC2_CUBE_DIVIDES_MUL THEN
    EXISTS_TAC `p:num` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "pp" ACCEPT_TAC; USE_THEN "pt" ACCEPT_TAC;
      USE_THEN "pn" ACCEPT_TAC; USE_THEN "t3p" ACCEPT_TAC];
    USE_THEN "tp" ACCEPT_TAC;
    USE_THEN "v2" (fun th -> USE_THEN "tp" (fun tp ->
      SUBST1_TAC(MATCH_MP th tp))) THEN
    USE_THEN "t0" ACCEPT_TAC];;

(* The clause on the primes of line type of the level N p: p itself, with    *)
(* the value zp, which is not 0; and the primes of line type of N.           *)

let mlc6_sys_tac_9 : tactic =
  X_GEN_TAC `r1:num` THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (LABEL_TAC "rin")) THENL
   [USE_THEN "v1" SUBST1_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "pp" ACCEPT_TAC; USE_THEN "o1" ACCEPT_TAC;
      USE_THEN "o2" ACCEPT_TAC; USE_THEN "zn" ACCEPT_TAC;
      REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "lt" (fun th -> USE_THEN "rin" (fun ri ->
    EVERY (map2 LABEL_TAC ["r1"; "r2"; "r3"; "r4"; "r5"]
                (CONJUNCTS(MATCH_MP th ri))))) THEN
  USE_THEN "dn" (fun th -> USE_THEN "r2" (fun r2 ->
    LABEL_TAC "rp" (MATCH_MP th r2))) THEN
  USE_THEN "v2" (fun th -> USE_THEN "rp" (fun rp ->
    SUBST1_TAC(MATCH_MP th rp))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "r1" ACCEPT_TAC;
    MATCH_MP_TAC DIVIDES_RMUL THEN USE_THEN "r2" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "rr") THEN USE_THEN "r3" MP_TAC THEN
    REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC MLC2_SQUARE_DIVIDES_MUL THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[GSYM EXP_2] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pp" ACCEPT_TAC; USE_THEN "pn" ACCEPT_TAC;
      USE_THEN "rr" ACCEPT_TAC];
    USE_THEN "r4" ACCEPT_TAC; USE_THEN "r5" ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* THE SYSTEM OF THE LEVEL N p. p is a prime of sp that does not divide N,   *)
(* zp a nonzero element of k, thetabar the system of N with its values in k  *)
(* on the generators of N, l0 the auxiliary prime, LT the primes of line     *)
(* type of N. Then there is a system tb with tb (INL p) = zp, the five       *)
(* clauses that tie it to thetabar, the clause at l0, the clause on the      *)
(* squares, and the clause on the primes of line type for p INSERT LT; and p *)
(* divides N p exactly once.                                                 *)
(* ------------------------------------------------------------------------- *)

let MLC6_SYSTEM_AT_P = prove
 (`!(k:K ring) (thetabar:num+int->K) N p (sp:num->bool) l0
    (LT:num->bool) zp.
        prime p /\ ~(p divides N) /\ p IN sp /\
        zp IN ring_carrier k /\ ~(zp = ring_0 k) /\
        (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
        ~(l0 IN sp) /\
        (!t. t * t divides N ==> (l0 == 1) (mod t)) /\
        ~(thetabar (INL l0) = ring_of_num k (l0 + 1)) /\
        (!t. prime t /\ t EXP 2 divides N
             ==> ~(t EXP 3 divides N) /\ ~(t = p) /\
                 thetabar (INL t) = ring_0 k) /\
        (!r1. r1 IN LT
              ==> prime r1 /\ r1 divides N /\ ~(r1 EXP 2 divides N) /\
                  ~(thetabar (INL r1) = ring_0 k) /\
                  (~(r1 = p)
                   ==> ~(ring_pow k (thetabar (INL r1)) 2 =
                         ring_of_num k r1)))
        ==> ?tb:num+int->K.
              tb (INL p) = zp /\
              (!i. i IN cohcarrier_gens (N * p) sp
                   ==> tb i IN ring_carrier k) /\
              (!l1. prime l1 /\ ~(l1 IN sp)
                    ==> tb (INL l1) = thetabar (INL l1)) /\
              (!l1. prime l1 /\ l1 divides N
                    ==> tb (INL l1) = thetabar (INL l1)) /\
              (!d. d IN group_carrier
                         (unit_group (integer_mod_ring (N * p)))
                   ==> tb (INR d) = ring_1 k) /\
              (!t. t * t divides N * p ==> (l0 == 1) (mod t)) /\
              ~(tb (INL l0) = ring_of_num k (l0 + 1)) /\
              (!t. prime t /\ t EXP 2 divides N * p
                   ==> ~(t EXP 3 divides N * p) /\ ~(t = p) /\
                       tb (INL t) = ring_0 k) /\
              (!r1. r1 IN p INSERT LT
                    ==> prime r1 /\ r1 divides N * p /\
                        ~(r1 EXP 2 divides N * p) /\
                        ~(tb (INL r1) = ring_0 k) /\
                        (~(r1 = p)
                         ==> ~(ring_pow k (tb (INL r1)) 2 =
                               ring_of_num k r1))) /\
              p divides N * p /\ ~(p EXP 2 divides N * p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["pp"; "pn"; "ps"; "zi"; "zn"; "gn"; "l0s"; "sq"; "ne"; "l1"; "lt"]
    (CONJUNCTS th))) THEN
  X_CHOOSE_THEN `tb:num+int->K`
   (CONJUNCTS_THEN2 (LABEL_TAC "v1")
     (CONJUNCTS_THEN2 (LABEL_TAC "v2") (LABEL_TAC "v3")))
   (ISPECL [`k:K ring`; `thetabar:num+int->K`; `p:num`; `zp:K`]
     MLC6_SYSTEM_VALUES) THEN
  MP_TAC(SPECL [`N:num`; `p:num`] MLC6_ONCE_AT_P) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "pp" ACCEPT_TAC; USE_THEN "pn" ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o1") (LABEL_TAC "o2"))] THEN
  SUBGOAL_THEN `!l1. l1 divides N ==> ~(l1 = p)` (LABEL_TAC "dn") THENL
   [X_GEN_TAC `l1:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pn" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!l1. ~(l1 IN (sp:num->bool)) ==> ~(l1 = p)`
  (LABEL_TAC "sn") THENL
   [X_GEN_TAC `l1:num` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "ps" ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `tb:num+int->K` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "v1" ACCEPT_TAC; mlc6_sys_tac_2; mlc6_sys_tac_3;
    mlc6_sys_tac_4; mlc6_sys_tac_5; mlc6_sys_tac_6; mlc6_sys_tac_7;
    mlc6_sys_tac_8; mlc6_sys_tac_9; USE_THEN "o1" ACCEPT_TAC;
    USE_THEN "o2" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 2. The terms of the level N p: the blocks of the rung of line     *)
(* type (mlc2_blocks of FLT/ml_rt_chain2_data.ml) with the prime p in        *)
(* the place of tl jx. The primed letters belong to the level N p.           *)
(* ========================================================================= *)

let mlc6_upt (tm:term) = mlrlp_at_p (mlrlnt_upt tm);;

let mlc6_lev' = map mlrlp_at_p (el 2 mlc2_blocks)
and mlc6_link = map mlrlp_at_p mlc2_link
and mlc6_tie' = mlrlp_at_p (el 1 (el 4 mlc2_blocks))
and mlc6_rho6' = map (fun i -> mlrlp_at_p (el i (el 6 mlc2_blocks))) (0--5)
and mlc6_red' = mlrlp_at_p (el 1 (el 7 mlc2_blocks))
and mlc6_atq = map (fun i -> mlrlp_at_p (el i (el 10 mlc2_blocks))) (0--4);;

if not(length mlc6_lev' = 47 && length mlc6_link = 10)
then failwith "mlc6: the blocks of the rung at p" else ();;

(* The parts of the 47 antecedents of the level N p, as mlc2_ant0 and the    *)
(* other parts of a level in FLT/ml_rt_chain2_data.ml.                       *)

let mlc6_ant0' = mlc2_slice 2 18 mlc6_lev'
and mlc6_levcl' = mlc2_slice 19 22 mlc6_lev'
and mlc6_corner' = mlc2_slice 23 41 mlc6_lev'
and mlc6_img' = mlc2_slice 42 44 mlc6_lev'
and mlc6_pti' = mlc2_slice 45 46 mlc6_lev';;

(* The primes of line type of the level N p; an eigenform f0 of a level M0   *)
(* with a homomorphism e0 of its coefficients; the values of a point of the  *)
(* image ring of N at the T_l, l outside sp, are its eigenvalues.            *)

let mlc6_ltp = `(p:num) INSERT (LT:num->bool)`;;

let mlc6_nvs = [`M0:num`; `f0:complex->complex`; `e0:complex->L`];;

let mlc6_vals =
  vsubst [el 2 mlc6_nvs,`e0J:complex->L`;
          el 1 mlc6_nvs,`f0J:complex->complex`] mlc3_vals;;

(* ========================================================================= *)
(* Section 3. THE DATA OF THE LEVEL N p. Hypotheses, in the letters of the   *)
(* level N: the context of the line chain above N (mlc2_ctx) without its     *)
(* clauses on the primes tl j; r is                                          *)
(* ordinary at p; the clause on the squares and the clause on the primes of  *)
(* line type of N; r is ramified at the primes other than p that divide N    *)
(* once and are not of line type.                                            *)
(* ========================================================================= *)

(* The pair theorem at the letters; the clause                               *)
(* on the primes that divide a level once at given letters; the              *)
(* hypotheses.                                                               *)

let mlc6_level_parts =
  let v = mlc2_ov in
  let l = v "l" and r = v "r" in
  let pr0 = mlrsqt_spec mlc2_outer ["O",l; "rbar",r]
    MLRLP_HECKE_PAIR_AT_P in
  let hp = conjuncts(lhand(concl pr0)) in
  let l3 (names:(string*term) list) =
    mlrsqt_spec mlc2_outer names
      (INST_TYPE [`:A`,`:Q`; `:L`,`:R`] ML_T1_LEVEL_L3_LT) in
  let hn = conjuncts(lhand(concl(l3 ["O",l; "rbar",r]))) in
  if length hp <> 48 || length hn <> 45 || length(hyp pr0) <> 0
  then failwith "mlc6: the shapes of the cited theorems" else
  let hyps = mlrlnt_uniq
    (map (fun i -> el i mlc2_ctx) ((0--9) @ (13--61)) @
     [el 46 hp; el 0 mlc2_levcl; el 3 mlc2_levcl; el 44 hn]) in
  (pr0,l3,el 44 hn,hyps);;

(* The first half of the derivation, from the conjuncts pool0 of the         *)
(* hypotheses and the pair theorem pr0: the elements tq and a; the system of *)
(* N p with the residue of a at p; the character of the Hecke algebra of N p *)
(* (the eigenform, at the level N p: MLPT_POINT_OF_NEWFORM) with the values  *)
(* of the system; the localized module of N p is not zero (MLRLN_MODULAR_    *)
(* LEVEL_LN at the prime p). Result: the existence theorems with the clauses *)
(* under their assumptions, and the pool of the facts of the level N p.      *)

let mlc6_level_first (pr0:thm) (pool0:thm list) =
  let v = mlc2_ov in
  let get = mlrsqt_from_pool pool0 in
  let a i = get (el i mlc2_ant0) and ctx i = get (el i mlc2_ctx) in
  let l = v "l" and k = v "k" and p = v "p" and nN = v "N"
  and sp = v "sp" in
  let tq = el (length mlc2_outer - 2) mlc2_outer and av = last mlc2_outer in
  (* the pair tq, a *)
  let flat = MP (get (el 7 mlc2_rho)) (ctx 13) in
  let pex = mlrsqt_mp (flat :: pool0) pr0 in
  let tq0,b1 = dest_exists(concl pex) in
  let a0,b2 = dest_exists b1 in
  let pths = CONJUNCTS(ASSUME(vsubst [tq,tq0; av,a0] b2)) in
  (* the residue of a lies in k *)
  let ring = CONJUNCTS(mlrsqt_use mlc2_outer pool0 ["O",l] ML_T1_RING) in
  let rhom = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
    (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (el 0 ring))) in
  let zin = MP (SPEC av (MATCH_MP MLJD_HOM_CARRIER rhom)) (el 0 pths) in
  (* the system of N p *)
  let sex = mlrsqt_use [] (zin :: el 5 pths :: pool0)
    ["k",k; "thetabar",v "thetabar"; "N",nN; "p",p; "sp",sp; "l0",v "l0";
     "LT",v "LT"; "zp",rand(rator(concl zin))] MLC6_SYSTEM_AT_P in
  let tb0,sb = dest_exists(concl sex) in
  let sths = CONJUNCTS(ASSUME(vsubst [v "thetabar'",tb0] sb)) in
  (* N p is not 0 and its primes are in sp; the character of N p *)
  let nU = mlc6_upt nN in
  let nzU = mlrsqt_use [] pool0 ["N",nN; "t",p] MLRLNT_LEVEL_NONZERO
  and prU = mlrsqt_use [] pool0 ["N",nN; "t",p; "sp",sp]
              MLC3_LEVEL_PRIMES in
  let plh = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
    (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (a 4))) in
  let comp = MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (ctx 60) plh) in
  let m0U = MP (SPECL [el 0 mlc6_nvs; nN; p] DIVIDES_RMUL) (ctx 58) in
  let tex = mlrsqt_use [] (comp :: nzU :: m0U :: prU :: pool0)
    ["N",nU; "M0",el 0 mlc6_nvs; "sp",sp; "rk",k; "f0",el 1 mlc6_nvs;
     "e",rand(concl comp)] MLPT_POINT_OF_NEWFORM in
  let th0,tb = dest_exists(concl tex) in
  let tths = CONJUNCTS(ASSUME(vsubst [v "theta'",th0] tb)) in
  (* its values at the T_l are the values of the system *)
  let lv,lb = dest_forall(concl(el 2 sths)) in
  let h3 = ASSUME(lhand lb) in
  let e1 = CONV_RULE(RAND_CONV(REWR_CONV o_THM))
             (MP (SPEC lv (el 1 tths)) h3)
  and e2 = MP (SPEC lv (ctx 61)) h3
  and e3 = MP (SPEC lv (el 2 sths)) h3 in
  let a9U = GEN lv (DISCH (concl h3) (TRANS (TRANS e1 e2) (SYM e3))) in
  (* the localized module of N p is not zero *)
  let poolS = [a9U; nzU; prU] @ sths @ tths @ pths @ pool0 in
  let ia = mlrsqt_mp (SYM(el 0 sths) :: poolS)
    (mlrsqt_spec mlc2_outer ["O",l; "q",p] MLRLN_MODULAR_LEVEL_LN) in
  ((pex,pths),(sex,sths),(tex,tths),ia :: poolS);;

(* The second half, part 1: the corner realization of N p (ML_T1_CORNER),    *)
(* the traces of r in the values of the character of N p, the representation *)
(* over the local Hecke algebra of N p with the six clauses of a datum       *)
(* (MLSD_RHO_DATUM_LEVEL), the image ring and its residue                    *)
(* map.                                                                      *)
(* poolU = the facts of the level N p, sths = the clauses of its system.     *)

let mlc6_level_objects (pool0:thm list) (poolU:thm list) (sths:thm list) =
  let v = mlc2_ov in
  let get = mlrsqt_from_pool pool0 in
  let ctx i = get (el i mlc2_ctx) in
  let l = v "l" and k = v "k" and p = v "p" and nN = v "N" and sp = v "sp"
  and r = v "r" and qb = v "qb" and pl = v "pl" in
  let nU = mlc6_upt nN and thU = v "theta'" and tbU = v "thetabar'" in
  let a9U = mlrsqt_from_pool poolU (el 8 mlc6_ant0') in
  (* the corner realization *)
  let cex = mlrsqt_mp poolU
    (INST [nU,nN; thU,v "theta"; tbU,v "thetabar"] mljd_corner_th) in
  let cvs = map (fun s -> v (s ^ "'")) mlc2_corner_names in
  let cx,cb = strip_exists(concl cex) in
  let cths = CONJUNCTS(ASSUME(vsubst (zip cvs cx) cb)) in
  (* the traces of r *)
  let avs,b = strip_forall(concl(ctx 8)) in
  let hq = ASSUME(lhand b) in
  let cj = CONJUNCTS hq in
  let trq = MP (SPECL avs (ctx 8)) hq in
  let pq = CONJ (el 0 cj) (el 1 cj) in
  let q1 = MP (SPEC (hd avs) a9U) pq
  and q2 = MP (SPEC (hd avs) (el 2 sths)) pq in
  let trU = GENL avs (DISCH (lhand b)
    (CONJ (TRANS (CONJUNCT1 trq) (SYM(TRANS q1 q2))) (CONJUNCT2 trq))) in
  (* the representation *)
  let rex = mlrsqt_mp (trU :: sths @ poolU)
    (mlrsqt_spec []
      ["N",nU; "sp",sp; "k",qb; "O",l; "kf",k; "pl",pl; "theta",thU;
       "rbar",r; "lam",p] MLSD_RHO_DATUM_LEVEL) in
  let r0,rb = dest_exists(concl rex) in
  let rths = CONJUNCTS(ASSUME(vsubst [v "rT'",r0] rb)) in
  (* the image ring and its residue map *)
  let ringU = CONJUNCTS(mlrsqt_use mlc2_outer poolU
    ["O",l; "N",nU; "theta",thU; "thetabar",tbU] ML_T1_RING) in
  let thT = mlc6_upt mlrsqt_th_n and ptT = mlc6_upt mlrsqt_pt_n
  and moT = mlc6_upt mlrsqt_mo_n in
  let iex = mlrsqt_use [] (cths @ poolU) ["a",thT; "G",moT; "s",hd cvs]
              MLC2_IMAGE_RING_EXISTS in
  let ivs = [v "Ti'"; v "sT'"; v "eI'"] in
  let ix3,ib = strip_exists(concl iex) in
  let iths = CONJUNCTS(ASSUME(vsubst (zip ivs ix3) ib)) in
  let qex = mlrsqt_use [] (iths @ ringU @ cths @ poolU)
    ["a",thT; "b",v "Ti'"; "k",k; "f",v "sT'"; "pa",ptT; "G",moT;
     "s",hd cvs] MLC2_IMAGE_RESIDUE in
  let q0,qb0 = dest_exists(concl qex) in
  let qth = ASSUME(vsubst [v "pTi'",q0] qb0) in
  ((cex,cvs,cths),(rex,rths),(iex,ivs,iths),(qex,qth),trU);;

(* The second half, part 2: THE CLAUSE ON THE PRIMES THAT DIVIDE N p ONCE    *)
(* AND ARE NOT OF LINE TYPE (ML_T1_LEVEL_L3_LT at the letters of N p and the *)
(* set p INSERT LT). Its clause at p is void, p being of line type; the      *)
(* traces                                                                    *)
(* of r are trU; r is ramified at such a prime, which divides N once and is  *)
(* not of line type there (MLC6_ONCE_DOWN, the hypothesis rb4n at N). l3 =   *)
(* the clause theorem at given letters, cvs and cths = the corner            *)
(* realization of N p.                                                       *)

let mlc6_level_l3 (l3:(string*term) list->thm) (rb4n:term)
      (pool0:thm list) (poolU:thm list) (cvs:term list) (cths:thm list)
      (trU:thm) =
  let v = mlc2_ov in
  let get = mlrsqt_from_pool pool0 in
  let l = v "l" and p = v "p" and nN = v "N" and r = v "r" in
  let l3u = l3 (["N",mlc6_upt nN; "theta",v "theta'";
                 "thetabar",v "thetabar'"; "LT",mlc6_ltp; "O",l;
                 "rbar",r] @ zip mlc2_corner_names cvs) in
  let hu = conjuncts(lhand(concl l3u)) in
  if length hu <> 45 then failwith "mlc6_level_l3: 45 hypotheses" else
  let pin = prove
   (mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,p),mlc6_ltp),
    REWRITE_TAC[IN_INSERT]) in
  let l3p =
    let vs,bd = strip_forall(el 21 hu) in
    let ha = ASSUME(lhand bd) in
    GENL vs (DISCH (lhand bd)
      (CONTR (rand bd) (MP (NOT_ELIM(el 3 (CONJUNCTS ha))) pin))) in
  let rb3 =
    let vs,bd = strip_forall(el 43 hu) in
    let cs = CONJUNCTS(ASSUME(lhand bd)) in
    GENL vs (DISCH (lhand bd) (MP (SPECL vs trU)
      (end_itlist CONJ (map (fun i -> el i cs) [0; 2; 3; 4])))) in
  let rb4 =
    let t,bd = dest_forall(el 44 hu) in
    let cs = CONJUNCTS(ASSUME(lhand bd)) in
    let dn = mlrsqt_use [] (get (el 14 mlc2_ant0) :: cs)
      ["N",nN; "p",p; "LT",v "LT"; "t",t] MLC6_ONCE_DOWN in
    GEN t (DISCH (lhand bd)
      (mlrsqt_mp (CONJUNCTS dn @ cs) (SPEC t (get rb4n)))) in
  mlrsqt_mp ([l3p; rb3; rb4] @ cths @ poolU) l3u;;

(* THE DATA OF THE LEVEL N p.                                                *)

let MLC6_LEVEL_P =
  let (pr0,l3,rb4n,hyps) = mlc6_level_parts in
  let v = mlc2_ov in
  let hyp_tm = list_mk_conj hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let ((pex,pths),(sex,sths),(tex,tths),poolU) =
    mlc6_level_first pr0 pool0 in
  let ((cex,cvs,cths),(rex,rths),(iex,ivs,iths),(qex,qth),trU) =
    mlc6_level_objects pool0 poolU sths in
  let l3th = mlc6_level_l3 l3 rb4n pool0 poolU cvs cths trU in
  let tq = el (length mlc2_outer - 2) mlc2_outer and av = last mlc2_outer in
  let ltu = vsubst [mlc6_ltp,v "LT'"] in
  let body = list_mk_conj(mlrlnt_uniq
    (mlc6_atq @ mlc6_link @ mlc6_ant0' @ map ltu mlc6_levcl' @
     mlc6_corner' @ mlc6_img' @ [mlc6_tie'] @ mlc6_rho6')) in
  let all = mlrsqt_from_pool
    ([SYM(el 0 sths); l3th; qth] @ iths @ rths @ cths @ poolU)
    body in
  let wvs = [tq; av; v "thetabar'"; v "theta'"] @ cvs @ [v "rT'"] @ ivs @
            [v "pTi'"] in
  let th1 = mlc2_exists_intro (list_mk_exists(wvs,body)) wvs all in
  let th2 = mlc2_chooses ivs iex (CHOOSE (v "pTi'",qex) th1) in
  let th3 = mlc2_chooses cvs cex (CHOOSE (v "rT'",rex) th2) in
  let th4 = CHOOSE (v "thetabar'",sex) (CHOOSE (v "theta'",tex) th3) in
  let th5 = mlc2_chooses [tq; av] pex th4 in
  let stm0 = mk_imp(hyp_tm,concl th5) in
  let vars = filter (fun x -> vfree_in x stm0) (mlc2_outer @ mlc6_nvs) in
  let th6 = GENL vars (DISCH hyp_tm th5) in
  if hyp th6 = [] && frees(concl th6) = [] then th6
  else failwith "MLC6_LEVEL_P: hypotheses or free variables";;

(* ========================================================================= *)
(* Section 4. THE POINT OF THE IMAGE RING OF N p. Hypotheses: the setting;   *)
(* the 47 clauses of the level N with a point piTi of its image ring whose   *)
(* values at the T_l, l outside sp, are the eigenvalues of an eigenform f0   *)
(* (under e0) of a level M0 dividing N whose residues are the system of N;   *)
(* of the level N p: the common antecedent, the corner realization, the      *)
(* image ring, the ten clauses that                                          *)
(* tie it to N, and the five clauses on the elements tq, a. Conclusion: a    *)
(* point piTi' of the image ring of N p: a homomorphism to l, the identity   *)
(* on l, reducing to the character of N p, with the same eigenvalues.        *)
(* ========================================================================= *)

let mlc6_point_hyps =
  mlrlnt_uniq
   (mlc2_setting @ mlc2_lev @ [mlc6_vals] @
    map (fun i -> el i mlc2_ctx) (58--61) @
    mlc6_ant0' @ mlc6_corner' @ mlc6_img' @ mlc6_link @ mlc6_atq);;

(* From the conjuncts pool0 of the hypotheses: the point piU of the local    *)
(* Hecke algebra of N p with the eigenvalues (MLJD_LEVEL_POINT), the maps of *)
(* the rung at p (MLRLN_RUNG_MAPS), and "piU kills the annihilator of the    *)
(* localized module of N p" (MLC3_POINT_TRANSFER: the eigenspace of piTi is  *)
(* not zero by ML_T1_CORNER_RANK_LN; the local algebra of N p is generated   *)
(* by l and the T_l, MLRSQ_HECKE_LOCAL_FACTS).                               *)

let mlc6_point_kill (pool0:thm list) =
  let v = mlc2_ov in
  let get = mlrsqt_from_pool pool0 in
  let l = v "l" and k = v "k" and p = v "p" and nN = v "N" and sp = v "sp"
  and pl = v "pl" in
  let nU = mlc6_upt nN and thU = v "theta'" in
  let th = mlrsqt_th_n and ht = mlrsqt_ht_n and mo = mlrsqt_mo_n
  and pj = mlrsqt_pj_n in
  let eig = CONJUNCT1(mlrsqt_use mlc2_outer pool0 ["O",l]
                        ML_T1_CORNER_RANK_LN) in
  let ring = CONJUNCTS(mlrsqt_use mlc2_outer pool0 ["O",l] ML_T1_RING) in
  (* the point of the local Hecke algebra of N p *)
  let lv,lb = dest_forall mlc6_vals in
  let h3 = ASSUME(lhand lb) in
  let nf3U = GEN lv (DISCH (concl h3)
    (TRANS (MP (SPEC lv (get (el 61 mlc2_ctx))) h3)
      (TRANS (SYM(MP (SPEC lv (get (el 4 mlc6_link))) h3))
             (SYM(MP (SPEC lv (get (el 8 mlc6_ant0'))) h3))))) in
  let m0U = MP (SPECL [el 0 mlc6_nvs; nN; p] DIVIDES_RMUL)
               (get (el 58 mlc2_ctx)) in
  let pex = mlrsqt_use mlc2_outer (m0U :: nf3U :: pool0)
    ["O",l; "N",nU; "sp",sp; "theta",thU; "thetabar",v "thetabar'";
     "M0",el 0 mlc6_nvs; "f1",el 1 mlc6_nvs; "e1",el 2 mlc6_nvs]
    MLJD_LEVEL_POINT in
  let p0,pb = dest_exists(concl pex) in
  let pths = CONJUNCTS(ASSUME(vsubst [mlc3_piu,p0] pb)) in
  (* the maps of the rung at p; the local Hecke algebra of N p *)
  let maps = mlrsqt_mp pool0
    (mlrsqt_spec mlc2_outer ["O",l; "q",p] MLRLN_RUNG_MAPS) in
  let io0,mb1 = dest_exists(concl maps) in
  let jo0,mb2 = dest_exists mb1 in
  let iov = mk_var("ioS",type_of io0) and jov = mk_var("joS",type_of jo0) in
  let mths = CONJUNCTS(ASSUME(vsubst [iov,io0; jov,jo0] mb2)) in
  let hlU = CONJUNCTS(mlrsqt_use [] pool0
    ["O",l; "k",k; "pl",pl; "L",nU; "sp",sp; "theta",thU]
    MLRSQ_HECKE_LOCAL_FACTS) in
  (* the T_l of N in the local algebra; io commutes with the T_l *)
  let i = `i:num` in
  let pI = `prime i /\ ~(i IN (sp:num->bool))` in
  let teq = MP (SPECL [nN; sp; i] MLT1_TTL) (ASSUME pI) in
  let car = SUBS [teq]
    (MP (SPECL [nN; sp; i] MLT1_TTL_CARRIER) (get (el 3 mlc2_lev))) in
  let g1 = GEN i (DISCH pI (MP (SPEC (rand(rator(concl car)))
             (MATCH_MP MLJD_HOM_CARRIER (el 6 ring))) car)) in
  let x = fst(dest_forall(snd(dest_forall(concl(el 3 mths))))) in
  let c3i = SPECL [i; x] (el 3 mths) in
  let h3i = mk_conj(pI,last(conjuncts(lhand(concl c3i)))) in
  let g3 = GENL [i; x]
    (DISCH h3i (mlrsqt_mp (CONJUNCTS(ASSUME h3i)) c3i)) in
  (* the transfer of the point *)
  let dom = MATCH_MP PID_IMP_INTEGRAL_DOMAIN
    (CONJUNCT1(GEN_REWRITE_RULE I [DVR] (get (el 4 mlc2_lev)))) in
  let pv = GEN lv (DISCH (concl h3)
    (TRANS (MP (SPEC lv (el 3 pths)) h3)
           (SYM(MP (SPEC lv (get mlc6_vals)) h3)))) in
  let sub =
   ["l",l; "a",th; "h",ht; "G",mo; "s",v "eT"; "b",v "Ti"; "f",v "sT";
    "sI",v "eI"; "pt",v "piTi"; "a'",mlc6_upt th; "h'",mlc6_upt ht;
    "G'",mlc6_upt mo; "s'",v "eT'"; "pj",mlc6_upt pj;
    "tt",`\i. heckerest (N * p) (hecke i 2)`;
    "P",`\i. prime i /\ ~(i IN (sp:num->bool))`;
    "gl",mk_abs(i,mk_comb(pj,`heckerest N (hecke i 2)`));
    "pt'",mlc3_piu; "io",iov] in
  let kill = mlrsqt_mp
    ([dom; eig; pv; el 1 ring; el 0 hlU; el 2 hlU; el 0 mths; el 6 mths;
      g1; g3] @ pths @ pool0)
    (BETA_RULE(mlrsqt_spec [] sub MLC3_POINT_TRANSFER)) in
  ((pex,pths),(maps,[iov; jov]),kill);;

(* THE POINT OF THE IMAGE RING OF N p. The point piU of the local Hecke      *)
(* algebra factors through the coset map (MLC3_IMAGE_POINT_EXISTS); the four *)
(* clauses of the factor.                                                    *)

let MLC6_POINT_P =
  let v = mlc2_ov in
  let hyp_tm = list_mk_conj mlc6_point_hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let get = mlrsqt_from_pool pool0 in
  let ((pex,pths),(maps,mvs),kill) = mlc6_point_kill pool0 in
  let l = v "l" and nN = v "N" and sp = v "sp" in
  let nU = mlc6_upt nN in
  let thT = mlc6_upt mlrsqt_th_n and htT = mlc6_upt mlrsqt_ht_n
  and pjT = mlc6_upt mlrsqt_pj_n and moT = mlc6_upt mlrsqt_mo_n in
  let piU = mlc3_piu and piB = v "piTi'" in
  let ringU = CONJUNCTS(mlrsqt_use mlc2_outer pool0
    ["O",l; "N",nU; "theta",v "theta'"; "thetabar",v "thetabar'"]
    ML_T1_RING) in
  (* the point factors through the coset map *)
  let fex = mlrsqt_use [] (kill :: pths @ pool0)
    ["a",thT; "b",v "Ti'"; "l",l; "f",v "sT'"; "pt",piU; "G",moT;
     "s",v "eT'"] MLC3_IMAGE_POINT_EXISTS in
  let q0,qb0 = dest_exists(concl fex) in
  let qths = CONJUNCTS(ASSUME(vsubst [piB,q0] qb0)) in
  let fac = el 1 qths in
  let car hom tm inth = MP (SPEC tm (MATCH_MP MLJD_HOM_CARRIER hom)) inth in
  (* the identity on l *)
  let cv = `c:L` in
  let hc = ASSUME `(c:L) IN ring_carrier l` in
  let c47 = GEN cv (DISCH (concl hc)
    (TRANS (MP (SPEC (mk_comb(htT,cv)) fac) (car (el 1 ringU) cv hc))
           (MP (SPEC cv (el 1 pths)) hc))) in
  (* the reduction *)
  let t,rb = dest_forall mlc6_red' in
  let ht0 = ASSUME(lhand rb) in
  let red = GEN t (DISCH (lhand rb)
    (TRANS (AP_TERM (v "pl")
              (MP (SPEC (mk_comb(pjT,t)) fac) (car (el 6 ringU) t ht0)))
           (MP (SPEC t (el 2 pths)) ht0))) in
  (* the values at the T_l *)
  let valsU = vsubst [piB,v "piTi"; v "sT'",v "sT"] (mlc6_upt mlc6_vals) in
  let l1,vb = dest_forall valsU in
  let h3 = ASSUME(lhand vb) in
  let teq = MP (SPECL [nU; sp; l1] MLT1_TTL) h3 in
  let tcar = SUBS [teq] (MP (SPECL [nU; sp; l1] MLT1_TTL_CARRIER)
                            (get (el 1 mlc6_ant0'))) in
  let tl1 = rand(rator(concl tcar)) in
  let vals = GEN l1 (DISCH (lhand vb)
    (TRANS (MP (SPEC (mk_comb(pjT,tl1)) fac) (car (el 6 ringU) tl1 tcar))
           (MP (SPEC l1 (el 3 pths)) h3))) in
  (* the statement *)
  let body = list_mk_conj
    [el 0 mlc6_pti'; el 1 mlc6_pti'; mlc6_red'; valsU] in
  let all = mlrsqt_from_pool [el 0 qths; c47; red; vals] body in
  let th1 = CHOOSE (piB,fex) (EXISTS (mk_exists(piB,body),piB) all) in
  let th2 = CHOOSE (piU,pex) (mlc2_chooses mvs maps th1) in
  let stm0 = mk_imp(hyp_tm,concl th2) in
  let vars = filter (fun x -> vfree_in x stm0) (mlc2_outer @ mlc6_nvs) in
  let th3 = GENL vars (DISCH hyp_tm th2) in
  if hyp th3 = [] && frees(concl th3) = [] then th3
  else failwith "MLC6_POINT_P: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_ordp_saved_interface;;
type_invention_error := ml_rt_chain2_ordp_saved_tie;;
