(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE RUNGS OF A CHAIN OF LEVELS  *)
(* WITH TWO KINDS OF RUNGS.                                                  *)
(*                                                                           *)
(* The chain of FLT/ml_rt_chain2_data.ml: above the top level of a           *)
(* chain of primes inserted with their squares, primes tl j are inserted     *)
(* once, each with a scalar zl j of the residue field, the value of the      *)
(* system at U_(tl j). LT, the primes of line type of the level of index jx, *)
(* is the set of the tl j with jx <= j < nl.                                 *)
(*                                                                           *)
(* MAIN STATEMENTS.                                                          *)
(*  ML_T1_LEVEL_L3_LT: the clause on the primes that divide the level once   *)
(*    and are not of line type. For every point of the local Hecke algebra   *)
(*    over a discrete valuation ring and every prime t of that kind, the     *)
(*    newform of the point is new at t and its sign at t is the value of the *)
(*    system at U_t. The twin of ML_T1_LEVEL_L3 (FLT/                        *)
(*    ml_aut_cornersign.ml): the residual representation need only be        *)
(*    ramified at the primes t <> p that divide the level once and are not   *)
(*    of line type; the statement at t = p is a hypothesis, as there.        *)
(*                                                                           *)
(* How the proof goes: as the proof of ML_T1_LEVEL_L3, which uses the        *)
(* ramification of the residual representation at the prime t alone. A point *)
(* B of the local algebra occurs in the corner with a nonzero class (ML_T1_  *)
(* CORNER_POINT_OCCURS); the newforms of B and of the given point A have a   *)
(* Galois representation each, both reduce to the residual                   *)
(* representation, which is ramified at t, so both are new at t and have the *)
(* same sign there (MLRR_NEWFORM_SIGN_EQ, with the local shape at a prime    *)
(* dividing the level once); the sign of B is the value of the system        *)
(* (MLSG_CORNER_SIGN).                                                       *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_rungs_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The DATA of the chains with two kinds of rungs (mlc2_chain2_data, the     *)
(* terms and rules of the line chain); in its closure ML_T1_LEVEL_L3 with    *)
(* the terms of its statement (mlsg_l3_vars, mlsg_l3p, mlsg_rb),             *)
(* mlsg_system, MLSG_CORNER_SIGN (FLT/                                       *)
(* ml_aut_cornersign.ml), the blocks and tools of a corner realization       *)
(* (mlhk_l3, mlhk_ahead, mlhk_ant0, mlhk_corner, MLHK_LABELS, MLHK_CORNER_   *)
(* SETUP_TAC, ML_T1_CORNER_POINT_OCCURS: FLT/ml_aut_cornerhecke.ml),         *)
(* MLRK_USE, MLRK_CTX_TAC, MLRK_X_CHOOSE_THEN, MLRK_X_GEN_TAC (FLT/          *)
(* ml_aut_rungrank.ml), MLPT_POINT_NEWFORM (FLT/ml_aut_point.ml),            *)
(* MLRR_NEWFORM_SIGN_EQ (FLT/ml_p_refine_sign.ml).                           *)
needs "FLT/ml_rt_chain2_data.ml";;

let ml_rt_chain2_rungs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The clause on the primes that divide the level once and are    *)
(* not of line type.                                                         *)
(* ========================================================================= *)

(* The clause: the clause of ML_T1_LEVEL_L3 with "t is not in LT" among the  *)
(* hypotheses on the prime t (after "t divides N exactly once"); the clause  *)
(* at t = p; the ramification of the residual representation away from LT.   *)

let mlc2_notin_lt (t:term) =
  vsubst [t,`t:num`] `~((t:num) IN (LT:num->bool))`;;

let mlc2_l3t =
  let vs,b = strip_forall mlhk_l3 in
  let hs = conjuncts(lhand b) in
  list_mk_forall(vs,mk_imp(list_mk_conj
    (fst(chop_list 3 hs) @ [mlc2_notin_lt (hd vs)] @ snd(chop_list 3 hs)),
    rand b));;

let mlc2_l3tp =
  let vs,b = strip_forall mlc2_l3t in
  list_mk_forall(tl vs,vsubst [mlhk_var "p",hd vs] b);;

let mlc2_rbt =
  let t,b = dest_forall(el 3 mlsg_rb) in
  fst(chop_list 3 mlsg_rb) @
  [mk_forall(t,mk_imp(list_mk_conj
     (conjuncts(lhand b) @ [mlc2_notin_lt t]),rand b))];;

let mlc2_l3t_tm =
  list_mk_forall(mlsg_l3_vars @ [`LT:num->bool`],
    mk_imp(list_mk_conj
      (mlhk_ahead @ mlhk_ant0 @ [mlc2_l3tp] @ mlhk_corner @ mlc2_rbt),
      mlc2_l3t));;

(* The proof of ML_T1_LEVEL_L3 with the hypothesis "t is not in LT" (label   *)
(* "tlt") beside the hypotheses on t; the residual representation is         *)
(* ramified at t by the fourth clause on it ("rb4") at t with "tlt".         *)

let ML_T1_LEVEL_L3_LT = prove
 (mlc2_l3t_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
     (mlhk_lab_ahead @ mlhk_lab_ant0 @ ["l3p"] @ mlhk_lab_corner @
      ["rb1"; "rb2"; "rb3"; "rb4"])) THEN
  MLHK_CORNER_SETUP_TAC THEN
  MLRK_USE ["res"; "plp"] (fun ths ->
    let plhom = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (el 0 ths))) in
    LABEL_TAC "kp0" (TRANS
     (SYM(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM plhom)))
     (el 1 ths))) THEN
  USE_THEN "pp" (LABEL_TAC "pnz" o MATCH_MP PRIME_IMP_NZ) THEN
  (* A point B = (Bp, hBp, chb) of the local algebra with a nonzero class zc *)
  (* of its system in the span of the casts of the corner.                   *)
  MLRK_USE (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner) (fun ths ->
    MP_TAC(MATCH_MP ML_T1_CORNER_POINT_OCCURS (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "Bp" (MLRK_X_CHOOSE_THEN "hBp"
   (MLRK_X_CHOOSE_THEN "chb" (MLRK_X_CHOOSE_THEN "zc"
     (MLHK_LABELS
       ["dvrB"; "maxB"; "chB"; "hB"; "finB"; "unitB"; "chbh"; "chbO";
        "chbunit"; "zin"; "zne"; "zeig"]))))) THEN
  USE_THEN "dvrB" (fun th -> LABEL_TAC "domB"
   (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
     (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  (* hBp is injective. *)
  MLRK_CTX_TAC ["ring_monomorphism (O,Bp) hBp"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "monoB")) THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
    CONJ_TAC THENL [USE_THEN "hB" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:R` THEN STRIP_TAC THEN
    MLRK_CTX_TAC ["O"; "Bp"; "ring_kernel (O,k) pl"; "p"; "hBp"; "x"]
     (fun tms -> MATCH_MP_TAC
       (ISPECL tms DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE)) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* The newform data (M1, f1, eb) of B. *)
  MLRK_USE ["homPJ"; "chbh"] (fun ths -> LABEL_TAC "homc"
   (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  MLRK_USE ["n0"; "primes"; "domB"; "chB"; "homc"] (fun ths ->
    MP_TAC(REWRITE_RULE[o_THM]
     (MATCH_MP MLPT_POINT_NEWFORM (end_itlist CONJ ths)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:num` (X_CHOOSE_THEN `f1:complex->complex`
   (MLRK_X_CHOOSE_THEN "eb"
     (MLHK_LABELS
       ["mdivB"; "newfB"; "a1B"; "eigB"; "ebm"; "ebval"])))) THEN
  (* The prime t and the point A = (Ap, hAp, chp) with (M0, f0, e0); the     *)
  (* case t = p is the hypothesis.                                           *)
  MAP_EVERY MLRK_X_GEN_TAC ["t"; "Ap"; "hAp"; "chp"; "M0"; "f0"; "e0"] THEN
  ASM_CASES_TAC `t:num = p` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "l3p" MATCH_ACCEPT_TAC;
    FIRST_X_ASSUM(LABEL_TAC "tnp")] THEN
  DISCH_THEN(MLHK_LABELS
   (["pt"; "tdiv"; "tsq"; "tlt"] @ mlhk_lab_point @
    ["mdiv"; "newf"; "a1"; "eig"; "e0"; "e0val"])) THEN
  MLRK_USE ["rb4"; "pt"; "tdiv"; "tsq"; "tnp"; "tlt"] (fun ths ->
    LABEL_TAC "ram" (MATCH_MP (hd ths) (end_itlist CONJ (tl ths)))) THEN
  (* The systems of A and of B; t divides M0 and M1. *)
  MLRK_USE
   ["qbar"; "finsp"; "n0"; "primes"; "dvro"; "res"; "adic"; "theta";
    "pp"; "pnu"; "rb1"; "rb2"; "rb3"; "pt"; "tnp"; "tdiv"; "tsq"; "ram";
    "dvrA"; "maxA"; "chA"; "hA"; "unitA"; "chp"; "chpunit"; "mdiv"; "newf";
    "a1"; "eig"; "e0"; "e0val"]
   (fun ths -> MP_TAC(mlsg_system ths)) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "jA" (MLRK_X_CHOOSE_THEN "emA"
   (LABEL_TAC "sysA"))) THEN
  MLRK_USE
   ["qbar"; "finsp"; "n0"; "primes"; "dvro"; "res"; "adic"; "theta";
    "pp"; "pnu"; "rb1"; "rb2"; "rb3"; "pt"; "tnp"; "tdiv"; "tsq"; "ram";
    "dvrB"; "maxB"; "chB"; "hB"; "unitB"; "chbh"; "chbunit"; "mdivB";
    "newfB"; "a1B"; "eigB"; "ebm"; "ebval"]
   (fun ths -> MP_TAC(mlsg_system ths)) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "jB" (MLRK_X_CHOOSE_THEN "emB"
   (LABEL_TAC "sysB"))) THEN
  USE_THEN "sysA" (fun th -> LABEL_TAC "tm0" (el 14 (CONJUNCTS th))) THEN
  USE_THEN "sysB" (fun th -> LABEL_TAC "tm1" (el 14 (CONJUNCTS th))) THEN
  (* The sign of the corner at B. *)
  MLRK_USE
   ["finsp"; "n0"; "primes"; "dvro"; "res"; "split"; "i0n"; "pikh"; "pikc";
    "pikg"; "cpar"; "pt"; "tdiv"; "tsq"; "domB"; "chB"; "monoB"; "mdivB";
    "newfB"; "a1B"; "eigB"; "ebm"; "ebval"; "tm1"; "zin"; "zne"; "zeig"]
   (fun ths ->
     MLRK_CTX_TAC
      ["\\l:num. chb (hecke_local_projection O (gamma0_hecke_algebra N sp) \
        k pl theta (heckerest N (hecke l 2)))"]
      (fun tms -> LABEL_TAC "sgnB"
        (MATCH_MP (CONV_RULE(DEPTH_CONV BETA_CONV)
                    (ISPEC (hd tms) MLSG_CORNER_SIGN))
                  (end_itlist CONJ ths)))) THEN
  (* The newforms of A and of B have the same sign at t. *)
  MLRK_USE
   ["qbar"; "pp"; "p2"; "kp0"; "rb1"; "rb2"; "pt"; "tnp"; "ram"; "sysA";
    "sysB"]
   (fun ths -> LABEL_TAC "seq"
     (MATCH_MP MLRR_NEWFORM_SIGN_EQ (end_itlist CONJ ths))) THEN
  CONJ_TAC THENL [USE_THEN "tm0" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "seq" MP_TAC THEN USE_THEN "sgnB" MP_TAC THEN
  MP_TAC(prove(`~(Cx(&1) = --Cx(&1))`,
    REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC)) THEN
  MESON_TAC[]);;

(* ========================================================================= *)
(* Section 2. The clauses on a level of the line chain, from the arithmetic  *)
(* of the levels (MLC2_LINE_LEVELS: the level NL jx above n0) and from the   *)
(* systems. The first two are general lemmas.                                *)
(* ========================================================================= *)

(* A prime p that does not divide n0 and is no tl j does not divide NL jx.   *)

let MLC2_LINE_NOT_P = prove
 (`!(NL:num->num) (tl:num->num) nl n0 p jx.
        (!q. prime q /\ q divides NL jx
             ==> q divides n0 \/ (?j. jx <= j /\ j < nl /\ q = tl j)) /\
        prime p /\ ~(p divides n0) /\ (!j. j < nl ==> ~(tl j = p))
        ==> ~(p divides NL jx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["pr"; "pp"; "pn"; "tp"] (CONJUNCTS th))) THEN
  DISCH_TAC THEN USE_THEN "pr" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC MP_TAC) THENL
   [USE_THEN "pn" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  USE_THEN "tp" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(fun th' -> ACCEPT_TAC(MP (NOT_ELIM th) th'))));;

(* A prime that divides NL jx exactly once and is no tl j, jx <= j < nl,     *)
(* divides n0 exactly once.                                                  *)

let MLC2_LINE_ONCE = prove
 (`!(NL:num->num) (tl:num->num) nl n0 jx t.
        n0 divides NL jx /\
        (!q. prime q /\ q divides NL jx
             ==> q divides n0 \/ (?j. jx <= j /\ j < nl /\ q = tl j)) /\
        prime t /\ t divides NL jx /\ ~(t EXP 2 divides NL jx) /\
        ~(t IN {tl j | j | jx <= j /\ j < nl})
        ==> t divides n0 /\ ~(t EXP 2 divides n0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["dv"; "pr"; "pt"; "td"; "ts"; "tn"] (CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [USE_THEN "pr" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC MP_TAC) THEN
    USE_THEN "tn" (fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN USE_THEN "ts" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `n0:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The clause on the squares at the level NL jx, from the clause at n0: the  *)
(* squares and cubes that divide NL jx divide n0, and the system of NL jx    *)
(* has the values of the system of n0 at the primes of n0.                   *)

let MLC2_LINE_L1 = prove
 (`!(NL:num->num) n0 p (k:K ring) (tbL:num->num+int->K)
    (thetabar:num+int->K) jx.
        (!t. t * t divides NL jx ==> t * t divides n0) /\
        (!q. prime q /\ q EXP 3 divides NL jx ==> q EXP 3 divides n0) /\
        (!t. prime t /\ t EXP 2 divides n0
             ==> ~(t EXP 3 divides n0) /\ ~(t = p) /\
                 thetabar (INL t) = ring_0 k) /\
        (!l1. l1 divides n0 ==> tbL jx (INL l1) = thetabar (INL l1))
        ==> !t. prime t /\ t EXP 2 divides NL jx
                ==> ~(t EXP 3 divides NL jx) /\ ~(t = p) /\
                    tbL jx (INL t) = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["sq"; "cu"; "l1"; "tb"] (CONJUNCTS th))) THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `t EXP 2 divides n0` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2] THEN USE_THEN "sq" MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM EXP_2] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "l1" (MP_TAC o SPEC `t:num`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(t EXP 3 divides n0)` THEN REWRITE_TAC[] THEN
    USE_THEN "cu" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tb" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `t EXP 2` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
        REWRITE_TAC[DIVIDES_REFL];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* The clause on the diamonds at every level: at the index nl it is the      *)
(* clause of n0, below nl a clause of the link.                              *)

let MLC2_LINE_L2 = prove
 (`!(NL:num->num) (tl:num->num) nl n0 (k:K ring) (tbL:num->num+int->K)
    (thetabar:num+int->K).
        NL nl = n0 /\ tbL nl = thetabar /\
        (!d. d IN group_carrier (unit_group (integer_mod_ring n0))
             ==> thetabar (INR d) = ring_1 k) /\
        (!jx. jx < nl ==> NL jx = NL (SUC jx) * tl jx) /\
        (!jx. jx < nl
              ==> !d. d IN group_carrier
                            (unit_group
                              (integer_mod_ring (NL (SUC jx) * tl jx)))
                      ==> tbL jx (INR d) = ring_1 k)
        ==> !jx. jx <= nl
                 ==> !d. d IN group_carrier
                               (unit_group (integer_mod_ring (NL jx)))
                         ==> tbL jx (INR d) = ring_1 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["n1"; "t5"; "l2"; "n2"; "lk"] (CONJUNCTS th))) THEN
  X_GEN_TAC `jx:num` THEN DISCH_TAC THEN ASM_CASES_TAC `jx:num = nl` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "n1" SUBST1_TAC THEN
    USE_THEN "t5" SUBST1_TAC THEN USE_THEN "l2" ACCEPT_TAC;
    SUBGOAL_THEN `jx < nl` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(jx:num = nl)`; `jx <= nl`] THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "n2" (MP_TAC o SPEC `jx:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "lk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The scalar of a line of the residual representation at a prime t <> p is  *)
(* not zero: it is a root of the characteristic polynomial at a Frobenius    *)
(* element, whose determinant is t, a unit of k. Hypotheses as in            *)
(* MLC2_LINE_NOT_SQUARE.                                                     *)

let MLC2_LINE_SCALAR_NONZERO = prove
 (`!(qb:A ring) (k:K ring) (a:T ring) (pa:T->K) (rT:(A->A)->T^2^2)
    (r:(A->A)->K^2^2) p t v m z0.
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        (!n. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP n) /\
        prime p /\ prime t /\ ~(t = p) /\
        valuation_lies_over qb (v,m) t /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group a) rT /\
        (!g. g IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rT g) = r g) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rT p
        ==> ring_char k = p /\ z0 IN ring_carrier k /\
            ml_galois_rep_line_at (subfield_generated qb {},qb) I k r t z0
            ==> ~(z0 = ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC o
    MATCH_MP MLC2_RESIDUAL_DET_FROBENIUS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch")
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v:A->bool`; `m:A->bool`; `t:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
      (galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:A->A) IN group_carrier
        (decomposition_group (subfield_generated qb {},qb) I
          (m INTER ring_carrier (ring_of_integers qb)))` THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix k ((r:(A->A)->K^2^2) f)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      SUBST1_TAC(SYM(MATCH_MP th (ASSUME
       `(f:A->A) IN group_carrier
          (galois_group (subfield_generated qb {},qb) I)`)))) THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:T ring` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `residue_map (a,k) (pa:T->K)` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      MATCH_MP_TAC MLRLNT_REP_MATRIX THEN
      EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `t:num`;
                 `ring_0 (k:K ring)`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    MLRLNT_LINE_FROBENIUS_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0;
               RING_MATRIX_TRACE_IN_CARRIER; RING_SUB_REFL; RING_ADD_LZERO;
               RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_PRIME_PRIME]);;

(* The clause on the primes of line type of the level NL jx: tl j, jx <= j,  *)
(* divides NL jx exactly once, and the system has the scalar zl j there.     *)

let MLC2_LINE_LT = prove
 (`!(NL:num->num) (tl:num->num) nl n0 (k:K ring) (tbL:num->num+int->K)
    (zl:num->K) p jx.
        (!j. jx <= j /\ j < nl ==> tl j divides NL jx) /\
        (!t. t * t divides NL jx ==> t * t divides n0) /\
        (!j. j < nl ==> prime (tl j) /\ ~(tl j divides n0)) /\
        (!j. jx <= j /\ j < nl ==> tbL jx (INL (tl j)) = zl j) /\
        (!j. j < nl
             ==> ~(zl j = ring_0 k) /\
                 ~(ring_pow k (zl j) 2 = ring_of_num k (tl j)))
        ==> !r. r IN {tl j | j | jx <= j /\ j < nl}
                ==> prime r /\ r divides NL jx /\
                    ~(r EXP 2 divides NL jx) /\
                    ~(tbL jx (INL r) = ring_0 k) /\
                    (~(r = p)
                     ==> ~(ring_pow k (tbL jx (INL r)) 2 =
                           ring_of_num k r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["dv"; "sq"; "tls"; "tb"; "zs"] (CONJUNCTS th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `r:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  USE_THEN "tls" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "zs" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "tb" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "dv" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN UNDISCH_TAC `~((tl:num->num) j divides n0)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `(tl:num->num) j * tl j` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
      USE_THEN "sq" MATCH_MP_TAC THEN REWRITE_TAC[GSYM EXP_2] THEN
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 3. THE CLAUSES ON THE LEVELS OF THE LINE CHAIN under the frame of *)
(* the lift: at every index jx <= nl the clause on the squares, the clause   *)
(* on the diamonds, the clause on the primes that divide the level once and  *)
(* are not of line type (ML_T1_LEVEL_L3_LT) and the clause on the primes of  *)
(* line type. Derived by rules from the theorem on the DATA of the two       *)
(* chains: its letters are chosen, the facts of the level of index nl of the *)
(* combined chain come from the theorems on the chain of inserted primes     *)
(* (MLJR_LEVEL_L1, MLJR_LEVEL_L2, MLJR_LEVELS_ONCE at the combined chain),   *)
(* the facts of the levels above it from the lemmas of Section 2.            *)
(* ========================================================================= *)

(* th = |- c1 ==> .. ==> !vs. o1 ==> .. ==> frame ==> body: the closed       *)
(* antecedents c and the open ones o assumed, the frame assumed. Result:     *)
(* |- body at the variables vs themselves, the list c, the list o.           *)

let mlc2_enter (th:thm) (frame:term) =
  let rec front th acc =
    if is_forall(concl th) then th,acc else
    let a = lhand(concl th) in
    front (MP th (ASSUME a)) (acc @ [a]) in
  let th1,cl = front th [] in
  let rec back th acc =
    let a = lhand(concl th) in
    if aconv a frame then th,acc else back (MP th (ASSUME a)) (acc @ [a]) in
  let th2,op = back (SPEC_ALL th1) [] in
  MP th2 (ASSUME frame),cl,op;;

(* The clauses of a block |- !x. c x ==> b1 x /\ .. /\ bn x, each as         *)
(* |- !x. c x ==> bi x; no clause for a theorem of another shape.            *)

let mlc2_proj (th:thm) = try mljr_projections th with Failure _ -> [];;

(* The conjuncts of the DATA of the two chains: the context of the line      *)
(* chain by its labels (after the 29 clauses of the chain of inserted primes *)
(* and the 11 of the DATA of the line chain).                                *)

let mlc2_ctx_of (dths:thm list) (lab:string) =
  el (40 + index lab mlc2_ctx_labels) dths;;

(* The facts of the level of index nl of the combined chain and of the line  *)
(* primes that every level of the line chain uses: the theorems of the frame *)
(* of the chain of inserted primes at the combined chain, the squares and    *)
(* the diamonds at nl, "a prime that divides NI nl once is in Smin", the     *)
(* arithmetic of the levels NL jx, the diamonds at every jx, "zl j is not 0  *)
(* and zl j ^ 2 <> tl j", "tl j is prime and does not divide NI nl".         *)

let mlc2_level_base (landed:term) (f2:thm list) (evs:term list)
                    (dths:thm list) =
  let v = mlc2_ov and ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let nl = `nl:num` in
  let le0 = SPECL [nl; `ni:num`] LE_ADD in
  let at s = mk_comb(ev s,nl) in
  let nN = at "NI" and tbN = at "tbI" in
  let pool0 = dths @ f2 in
  let lf_cj = CONJUNCTS(mlc2_landed_frame landed f2) in
  let ml = mlrsqt_mp
    (mlc2_all_rule f2 `!q. q IN (Smin:num->bool) ==> prime q` :: f2)
    (mlc2_beta_at [mljr_unr] (mlrsqt_spec []
      ["N0",`N0:num`; "p",v "p"; "Smin",`Smin:num->bool`; "unr",mljr_unr]
      MLJR_MIN_LEVEL)) in
  let pool1 = CONJUNCTS ml @ mlc2_proj (el 3 dths) @
              flat(map mlc2_proj lf_cj) @ lf_cj @ pool0 in
  let csub =
    ["NI",ev "NI"; "qi",mlc2_qc; "ni",`nl + ni`; "n0",`N0:num`; "p",v "p";
     "k",v "k"; "tbI",ev "tbI"; "Smin",`Smin:num->bool`] in
  let atn th = MP (SPEC nl (mlrsqt_use [] pool1 csub th)) le0 in
  let l1n = atn MLJR_LEVEL_L1 and l2n = atn MLJR_LEVEL_L2
  and oncen = atn MLJR_LEVELS_ONCE in
  (pool0,pool1,nN,tbN,l1n,l2n,oncen);;

(* THE DERIVATION. data_th = the theorem on the DATA of the two chains of    *)
(* the family, landed = the frame of its chain of inserted primes, fvs and   *)
(* frame2 = the variables and the frame of the two chains. Result: the       *)
(* theorem of data_th with the four clauses of every level added to its      *)
(* conclusion.                                                               *)

let mlc2_levels_derive (data_th:thm) (landed:term) (fvs:term list)
                       (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter data_th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let ev = mlrsqt_var evs and ctx = mlc2_ctx_of dths in
  let (pool0,pool1,nN,tbN,l1n,l2n,oncen) =
    mlc2_level_base landed f2 evs dths in
  let nl = `nl:num` and jx = mlc2_jx in
  let at s = mk_comb(ev s,nl) in
  let lsub = ["NL",ev "NL"; "tl",v "tl"; "nl",nl; "n0",nN; "p",v "p";
              "k",v "k"; "tbL",ev "tbL"; "zl",v "zl"; "jx",jx] in
  (* the line primes and their scalars *)
  let j = `j:num` in
  let hj = ASSUME `j < nl` in
  let tj = mk_comb(v "tl",j) in
  let poolj = flat(map (mlc2_inst_at j [hj]) pool0) in
  let place = flat(map (mlc2_inst_at tj
                [mlrsqt_from_pool poolj (mk_comb(`prime`,tj))]) f2) in
  let lvN = vsubst [nN,v "N"; at "thI",v "theta"; tbN,v "thetabar";
                    mlc2_sp2,v "sp"] in
  let ring = CONJUNCTS(mlrsqt_use mlc2_outer pool0
    ["O",v "l"; "N",nN; "sp",mlc2_sp2; "theta",at "thI"; "thetabar",tbN]
    ML_T1_RING) in
  let nz = mlrsqt_mp (poolj @ pool0) (mlrsqt_use []
    (place @ [mlrsqt_use [] f2 ["qb",v "qb"; "p",v "p"]
                MLRLNT_ROOTS_OF_UNITY;
              MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (ctx "h0")] @
     ring @ poolj @ pool0)
    ["qb",v "qb"; "k",v "k"; "a",lvN mlrsqt_th_n; "pa",lvN mlrsqt_pt_n;
     "rT",at "rT"; "r",v "r"; "p",v "p"; "t",tj; "v",mk_comb(v "Vq",tj);
     "m",mk_comb(v "M",tj); "z0",mk_comb(v "zl",j)]
    MLC2_LINE_SCALAR_NONZERO) in
  let all_j (tm:term) =
    GEN j (DISCH (concl hj) (mlrsqt_from_pool (nz :: poolj) tm)) in
  let zs = all_j
   `~((zl:num->K) j = ring_0 k) /\
    ~(ring_pow k (zl j) 2 = ring_of_num k ((tl:num->num) j))`
  and tls = all_j (vsubst [nN,`n0:num`]
   `prime ((tl:num->num) j) /\ ~(tl j divides n0)`)
  and tnp = all_j `~((tl:num->num) j = p)` in
  (* the arithmetic of the levels; the diamonds at every level *)
  let lev_all = mlrsqt_use [] (tls :: pool0) lsub MLC2_LINE_LEVELS in
  let l2_all = mlrsqt_use [] (l2n :: mlc2_proj (el 39 dths) @ pool0)
    (lsub @ ["thetabar",tbN]) MLC2_LINE_L2 in
  let a25 = mlc2_all_rule f2
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
              I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q` in
  let l3g = INST_TYPE [`:A`,`:Q`; `:L`,`:R`] ML_T1_LEVEL_L3_LT in
  (* THE LEVEL of the index jx <= nl: squares, diamonds, line primes *)
  let le = ASSUME `jx <= nl` in
  let lev = CONJUNCTS(MP (SPEC jx lev_all) le) in
  let lvl = CONJUNCTS(MP (SPEC jx (el 38 dths)) le) in
  let lvJ (tm:term) = vsubst [mlc2_sp2,v "sp"] (mlc2_at jx tm) in
  let l1 = mlrsqt_use [] (l1n :: SPEC jx (el 32 dths) :: lev)
             (lsub @ ["thetabar",tbN]) MLC2_LINE_L1 in
  let l2 = MP (SPEC jx l2_all) le in
  let lt = mlrsqt_use [] (zs :: tls :: SPEC jx (el 31 dths) :: lev) lsub
             MLC2_LINE_LT in
  (* the clause on the primes that divide the level once: the hypotheses of  *)
  (* ML_T1_LEVEL_L3_LT at the letters of the level                           *)
  let names = map (fun (t,x) -> fst(dest_var x),t) (mlc2_lv_pairs jx) @
              ["sp",mlc2_sp2; "O",v "l"; "rbar",v "r"] in
  let l3i = mlrsqt_spec mlc2_outer names l3g in
  let hy = conjuncts(lhand(concl l3i)) in
  if length hy <> 45 then failwith "mlc2_levels_derive: the clause L3" else
  let pnJ = mlrsqt_use [] (tnp :: ctx "pn" :: lev @ f2) lsub
              MLC2_LINE_NOT_P in
  let l3p = mljr_l3p_flat [pnJ] (el 21 hy) in
  let rb3 =
    let avs,b = strip_forall(el 43 hy) in
    let cj = CONJUNCTS(ASSUME(lhand b)) in
    let q = hd avs in
    let trq = mlrsqt_mp cj (SPECL avs (ctx "tr")) in
    let e1 = MP (SPEC q (mlrsqt_from_pool lvl (lvJ (el 8 mlc2_ant0))))
                (CONJ (el 0 cj) (el 2 cj))
    and e2 = MP (SPECL [jx; q] (el 33 dths)) (el 2 cj) in
    GENL avs (DISCH (lhand b)
      (CONJ (TRANS (CONJUNCT1 trq) (SYM(TRANS e1 e2))) (CONJUNCT2 trq))) in
  let rb4 =
    let t,b = dest_forall(el 44 hy) in
    let cj = CONJUNCTS(ASSUME(lhand b)) in
    let once = mlrsqt_use [] (cj @ lev) (lsub @ ["t",t]) MLC2_LINE_ONCE in
    let tin = mlrsqt_mp (CONJUNCTS once @ cj) (SPEC t oncen) in
    GEN t (DISCH (lhand b) (mlrsqt_mp (tin :: cj) (SPEC t a25))) in
  let l3 = mlrsqt_mp (l3p :: rb3 :: rb4 :: lvl @ pool0) l3i in
  let lev4 = GEN jx (DISCH (concl le)
    (mlrsqt_from_pool [l1; l2; l3; lt]
                      (list_mk_conj(map lvJ mlc2_levcl)))) in
  (* the letters again *)
  let res = mlc2_chooses evs exD
    (itlist SIMPLE_EXISTS evs (CONJ (ASSUME eb) lev4)) in
  let th = itlist DISCH (mljf_setify cl)
    (GENL fvs (itlist DISCH (mljf_setify op) (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc2_levels_derive: hypotheses or free variables";;

(* ========================================================================= *)
(* Section 4. THE JUNCTION. At the index nl the level of the line chain is   *)
(* the top level NI nl of the chain of inserted primes, with its system, its *)
(* character and its action. There the local Hecke algebra acts faithfully   *)
(* on the localized module (ML_T1_CORNER_FAITHFUL: no prime is of line type, *)
(* so the clause on the primes that divide the level once is the clause of   *)
(* that theorem), and the coset map sTL nl onto the image ring is an         *)
(* isomorphism.                                                              *)
(* ========================================================================= *)

(* An epimorphism whose kernel is the annihilator of a group on which the    *)
(* ring acts faithfully is an isomorphism.                                   *)

let MLC2_IMAGE_RING_FAITHFUL = prove
 (`!(a:T ring) (b:Z ring) (f:T->Z) (G:X group) (s:T->X->X).
        ring_epimorphism (a,b) f /\
        (!x. x IN ring_carrier a
             ==> (f x = ring_0 b <=>
                  !y. y IN group_carrier G ==> s x y = group_id G)) /\
        (!x. x IN ring_carrier a /\
             (!y. y IN group_carrier G ==> s x y = group_id G)
             ==> x = ring_0 a)
        ==> ring_isomorphism (a,b) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "fa"))) THEN
  REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  X_GEN_TAC `x:T` THEN STRIP_TAC THEN USE_THEN "fa" MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ker" (fun th -> MP_TAC(MP (SPEC `x:T` th)
    (ASSUME `(x:T) IN ring_carrier a`))) THEN
  ASM_REWRITE_TAC[]);;

(* No prime is of line type at the index nl.                                 *)

let MLC2_LINE_LT_EMPTY = prove
 (`!(tl:num->num) nl t. ~(t IN {tl j | j | nl <= j /\ j < nl})`,
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[NOT_LE]);;

(* THE DERIVATION. lev_th = the theorem on the levels of the two chains of   *)
(* the family. Result: that theorem with one conjunct more: the coset map of *)
(* the index nl is an isomorphism from the local Hecke algebra of the level  *)
(* NI nl (at the character thI nl) onto the image ring ThL nl.               *)

let mlc2_junction_derive (lev_th:thm) (fvs:term list) (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter lev_th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let ev = mlrsqt_var evs and nl = `nl:num` in
  let at s = mk_comb(ev s,nl) in
  let le = SPEC nl LE_REFL in
  (* the level of index nl in the letters of the chain of inserted primes *)
  let eqs = map (fun i -> el i dths) [29; 34; 35; 36] in
  let atn i = map (SUBS eqs) (CONJUNCTS(MP (SPEC nl (el i dths)) le)) in
  let lvl = atn 38 and lev4 = atn 102 in
  (* the clause on the primes that divide the level once, without LT *)
  let l3 =
    let l3' = el 2 lev4 in
    let avs,b = strip_forall(concl l3') in
    let hs = conjuncts(lhand b) in
    let a' = list_mk_conj(fst(chop_list 3 hs) @ snd(chop_list 4 hs)) in
    let emp = SPECL [v "tl"; nl; hd avs] MLC2_LINE_LT_EMPTY in
    GENL avs (DISCH a' (MP (SPECL avs l3')
      (mlrsqt_from_pool (emp :: CONJUNCTS(ASSUME a')) (lhand b)))) in
  (* the faithful action; the isomorphism *)
  let fa = mlrsqt_use mlc2_outer (l3 :: lev4 @ lvl @ dths @ f2)
    ["O",v "l"; "N",at "NI"; "sp",mlc2_sp2; "theta",at "thI";
     "thetabar",at "tbI"; "eT",at "eTI"; "bT",at "BL"; "n",at "cnL";
     "es",at "esL"; "ms",at "msL"; "i0",at "i0L"; "pik",at "pikL";
     "e",at "eeL"] ML_T1_CORNER_FAITHFUL in
  let lvN = vsubst [at "NI",v "N"; at "thI",v "theta";
                    at "tbI",v "thetabar"; mlc2_sp2,v "sp"] in
  let iso = mlrsqt_use [] (fa :: lvl)
    ["a",lvN mlrsqt_th_n; "b",at "ThL"; "f",at "sTL"; "G",lvN mlrsqt_mo_n;
     "s",at "eTI"] MLC2_IMAGE_RING_FAITHFUL in
  (* the letters again *)
  let res = mlc2_chooses evs exD
    (itlist SIMPLE_EXISTS evs (CONJ (ASSUME eb) iso)) in
  let th = itlist DISCH cl
    (GENL fvs (itlist DISCH op (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc2_junction_derive: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_rungs_saved_interface;;
type_invention_error := ml_rt_chain2_rungs_saved_tie;;
