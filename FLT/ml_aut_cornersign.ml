(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE CLAUSE ON THE LEVEL AT THE  *)
(* PRIMES THAT DIVIDE N EXACTLY ONCE (the sign of the corner).               *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cornerhecke.ml: a corner                *)
(* realization (eT, bT, n, es, ms, i0, pik, e) of the localized H^1 of       *)
(* Gamma_0(N) over a complete discrete valuation ring O with residue field   *)
(* k, the local anemic Hecke algebra Th = hecke_local_algebra O              *)
(* (gamma0_hecke_algebra N sp) k pl theta, and the characters theta of the   *)
(* Hecke algebra and thetabar of the generators (T_l for l outside sp, U_t   *)
(* for t | N, the diamonds) with values in k. A point of Th is a             *)
(* homomorphism chp : Th -> Ap into a complete discrete valuation ring Ap    *)
(* over O; newform data of the point are (M0, f0, e0) with f0 a normalized   *)
(* newform of a level M0 | N and e0 an embedding of the ring of the a_l(f0)  *)
(* into Ap with e0 (a_l (f0)) = chp (T_l) for the primes l outside sp.       *)
(*                                                                           *)
(* THE MAIN STATEMENT. ML_T1_LEVEL_L3: let rbar be a residual representation *)
(* of the absolute Galois group over k, absolutely irreducible, with the     *)
(* traces theta (T_q) and the determinants q at the Frobenius elements       *)
(* outside sp, and ramified at every prime t <> p that divides N exactly     *)
(* once. Then for every prime t that divides N exactly once, every point of  *)
(* Th and all newform data (M0, f0, e0) of it: t divides M0; if a_t (f0) = 1 *)
(* then thetabar (INL t) = 1; if a_t (f0) = -1 then thetabar (INL t) = -1.   *)
(* The clause at t = p is a hypothesis (it holds for trivial reasons when p  *)
(* does not divide N).                                                       *)
(*                                                                           *)
(* HOW THE PROOF GOES. (1) MLSG_POINT_SYSTEM: a point with newform data is a *)
(* system of the class of rbar in the sense of FLT/ml_p_refine_sign.ml:      *)
(* the coset map of Ap composed with chp factors through the residue map of  *)
(* Th, which gives an embedding emA of k into the residue field of Ap with   *)
(* emA (theta (T_l)) = coset (e0 (a_l (f0))); so MLRR_NEWFORM_LEVEL_RAMIFIED *)
(* applies: t divides M0, because rbar is ramified at t. (2) MLSG_CORNER_    *)
(* SIGN: some point B has a nonzero class of its system in the span of the   *)
(* casts of the corner (ML_T1_CORNER_POINT_OCCURS); over a field of          *)
(* fractions of its ring, U_t acts on the cast of this class as the sign u = *)
(* a_t (f1) of the newform of B (MLHK_UQ_SIGN_AT_POINT; t divides its level  *)
(* by (1)); a nonzero eigenclass in the span of the corner with eigenvalue   *)
(* the image of s in O puts U_t - s into the maximal ideal ms i0 of the      *)
(* splitting (MLRR_CORNER_TRANSFER), which is the kernel of the character b  *)
(* |-> pik (es i0 b) (MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL): so thetabar (INL *)
(* t) = pl s, the residue of the sign of B. (3) The newforms of the given    *)
(* point and of B have the same sign at t (MLRR_NEWFORM_SIGN_EQ: the sign is *)
(* read off rbar, which is ramified at t).                                   *)
(*                                                                           *)
(* Section 1 holds one general lemma (RING_HOMOMORPHISM_NEG_1).              *)
(* Section 2 builds the terms of the statements from the blocks of           *)
(* hypotheses of FLT/ml_aut_cornerhecke.ml.                                  *)
(* No new constant. It pins the numeral                                      *)
(* priorities after its needs lines and restores the interface at its end.   *)
(*                                                                           *)
(* THE NEEDS LINES. The first two are used; the comment at each line names   *)
(* what the text cites from it; the third names the file of the theorem on   *)
(* which MLRR_NEWFORM_LEVEL_RAMIFIED rests:                                  *)
(*   ml_aut_cornerhecke.ml  the point that occurs in the corner, the sign of *)
(*                          U_t at a point, spans of casts of classes, the   *)
(*                          blocks of hypotheses and the proof tools; its    *)
(*                          closure holds the files of the corner            *)
(*                          realization and of the points of the algebra     *)
(*   ml_p_refine_sign.ml    the Galois side of a system (the level and the   *)
(*                          sign of its newform at a prime where rbar is     *)
(*                          ramified) and the transfer of an eigenvalue to   *)
(*                          the maximal ideal of a corner                    *)
(* In this order a fresh load reads every file of the closure under the      *)
(* numeral priorities of a fresh load of the line that brings it.            *)
(* ========================================================================= *)

let ml_aut_cornersign_saved_tie = !type_invention_error;;

(* ML_T1_CORNER_POINT_OCCURS, MLHK_SPAN_PARABOLIC, MLHK_SPAN_COEFF_MAP,      *)
(* MLHK_PARABOLIC_IN_H1, MLHK_UQ_SIGN_AT_POINT, MLHK_TT_STRUCTURE, the tools *)
(* MLHK_LABELS and MLHK_CORNER_SETUP_TAC, the terms and label lists of the   *)
(* blocks of a corner realization (mlhk_ahead, mlhk_ant0, mlhk_corner,       *)
(* mlhk_l3 and the others). In its closure: the tools MLRK_USE, MLRK_CTX_    *)
(* TAC, MLRK_X_CHOOSE_THEN, MLRK_X_GEN_TAC, mlrk_parse_ctx and the lemmas    *)
(* MLRK_COEFF_MAP_PARABOLIC, MLRK_COEFF_EIGEN_ASCENT, MLRK_FRACTION_FIELD    *)
(* (FLT/ml_aut_rungrank.ml, ml_aut_rungrank_q.ml); MLT1C_HML_OP_             *)
(* SUBALGEBRA_SCALAR_HOM, MLT1C_HML_CORNER_LOCALIZED (FLT/                   *)
(* ml_aut_t1c.ml); MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL, MLRCOMB_CORNER_      *)
(* CHARACTER (FLT/ml_aut_raisecomb.ml); MLLIFT_COEFF_MAP_NONZERO,            *)
(* MLLIFT_GENS (FLT/ml_aut_lift.ml); MLPT_POINT_NEWFORM (FLT/                *)
(* ml_aut_point.ml); MLPT_RESIDUE_MAP_EMBEDDING (FLT/ml_p_points.ml);        *)
(* LOCAL_HOMOMORPHISM_OF_NUM_IN_MAXIMAL_IDEAL, DVR_HOMOMORPHISM_CHAR_ZERO_   *)
(* INJECTIVE (FLT/ml_p_refine_trace.ml).                                     *)
type_invention_error := false;;
needs "FLT/ml_aut_cornerhecke.ml";;
(* MLRR_NEWFORM_LEVEL_RAMIFIED, MLRR_NEWFORM_SIGN_EQ, MLRR_CORNER_TRANSFER.  *)
type_invention_error := false;;
needs "FLT/ml_p_refine_sign.ml";;
(* MG_ES0_OF_G1_LEVEL: the Galois representations at the points of the Hecke *)
(* algebras.                                                                 *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;

let ml_aut_cornersign_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* A ring homomorphism maps - 1 to - 1.                                      *)

let RING_HOMOMORPHISM_NEG_1 = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> f(ring_neg r (ring_1 r)) = ring_neg r' (ring_1 r')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th; RING_1;
             MATCH_MP RING_HOMOMORPHISM_1 th]));;

(* ========================================================================= *)
(* Section 2. The terms of the statements. The blocks of hypotheses on the   *)
(* level, the coefficient ring and the corner realization, the variables,    *)
(* the types and the clause on the level at a prime t that divides N exactly *)
(* once are those of FLT/ml_aut_cornerhecke.ml (mlhk_ahead, mlhk_ant0,       *)
(* mlhk_corner, mlhk_v17, mlhk_qb, mlhk_rbar, mlhk_px_ty, mlhk_l3).          *)
(* ========================================================================= *)

(* The clause on the level at t = p.                                         *)

let mlsg_l3p =
  let vs,b = strip_forall mlhk_l3 in
  if not(fst(dest_var(hd vs)) = "t") then failwith "mlsg: the binder t" else
  list_mk_forall(tl vs,vsubst [mlhk_var "p",hd vs] b);;

(* The hypotheses on the residual representation rbar: it is a residual      *)
(* representation over k, absolutely irreducible, with the traces theta      *)
(* (T_q) and the determinants q at the Frobenius elements outside sp, and    *)
(* ramified at the primes t <> p that divide N exactly once.                 *)

let mlsg_rb =
  map (mlrk_parse_ctx
        (mlhk_qb :: map mlhk_var ["N"; "sp"; "k"; "theta"; "p"] @
         [mlhk_rbar]))
   ["residual_galois_rep (subfield_generated qb {},qb) I k rbar";
    "galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k " ^
    "rbar";
    "!q v m f. prime q /\\ ~(q divides N) /\\ ~(q IN sp) /\\ " ^
    "valuation_lies_over qb (v,m) q /\\ " ^
    "is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f " ^
    "==> ring_matrix_trace k (rbar f) = theta (heckerest N (hecke q 2)) /\\ " ^
    "ring_matrix_det k (rbar f) = ring_of_num k q";
    "!t. prime t /\\ t divides N /\\ ~(t EXP 2 divides N) /\\ ~(t = p) " ^
    "==> ~galois_rep_unramified_at (subfield_generated qb {},qb) I " ^
    "(general_linear_group k) rbar t"];;

(* The statement ML_T1_LEVEL_L3.                                             *)

let mlsg_l3_vars = [mlhk_qb] @ mlhk_v17 @ [mlhk_rbar];;
let mlsg_l3_hyps =
  mlhk_ahead @ mlhk_ant0 @ [mlsg_l3p] @ mlhk_corner @ mlsg_rb;;
let mlsg_l3_tm =
  list_mk_forall(mlsg_l3_vars,
    mk_imp(list_mk_conj mlsg_l3_hyps,mlhk_l3));;

(* The Galois side of a system (FLT/ml_p_refine_sign.ml), over a ring        *)
(* Ap of any type P.                                                         *)
(* mlsg_sys_tm: the block of hypotheses on one system in MLRR_NEWFORM_SIGN_  *)
(* EQ, in the letters Ap, jA, emA, M0, f0, sp, e0, at the prime t and with   *)
(* the empty set of excluded primes.                                         *)

let mlsg_sys_tm =
  let body = inst [`:Q`,`:A`; `:P`,`:B`] (concl MLRR_NEWFORM_SIGN_EQ) in
  let vs,imp = strip_forall body in
  let sys1 = lhand(funpow 9 rand (lhand imp)) in
  let v s = find (fun x -> fst(dest_var x) = s) vs in
  vsubst [`qb:Q ring`,v "k"; `p:num`,v "lam"; `k:K ring`,v "kf";
          `t:num`,v "q"; `Ap:P ring`,v "Ap1"; `jA:P->bool`,v "jA1";
          `emA:K->P->bool`,v "emA1"; `M0:num`,v "M1";
          `f0:complex->complex`,v "f1"; `sp:num->bool`,v "sp1";
          `e0:complex->P`,v "ea1"; `{}:num->bool`,v "sx1"] sys1;;
if not(length(conjuncts mlsg_sys_tm) = 16)
then failwith "mlsg: the block of a system" else ();;

(* ========================================================================= *)
(* Section 3. The system of a point. A point chp of the local algebra Th     *)
(* into a complete discrete valuation ring Ap (of any type) with newform     *)
(* data (M0, f0, e0), and a residual representation rbar with the traces     *)
(* theta (T_q) outside sp that is ramified at a prime t <> p dividing N      *)
(* exactly once: there are the maximal ideal jA of Ap and an embedding emA   *)
(* of k into Ap / jA such that (Ap, jA, emA, M0, f0, e0) is a system of the  *)
(* class of rbar (the block of hypotheses of MLRR_NEWFORM_SIGN_EQ), and t    *)
(* divides M0 exactly once. Proof: ring_coset o chp kills the non-units of   *)
(* Th, so it factors through the residue map of Th (MLPT_RESIDUE_MAP_        *)
(* EMBEDDING): emA (residue x) = coset (chp x); at x = the image of T_l this *)
(* is emA (theta (T_l)) = coset (e0 (a_l (f0))): the class condition. Then   *)
(* MLRR_NEWFORM_LEVEL_RAMIFIED. The conclusion is the block without the      *)
(* finiteness of its empty set of excluded primes.                           *)
(* ========================================================================= *)

let mlsg_ps_hyps =
 `qbar_setting (qb:Q ring) /\ FINITE (sp:num->bool) /\ ~(N = 0) /\
  (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
  DVR (O:R ring) /\ residue_map (O,k:K ring) (pl:R->K) /\
  adically_complete O (ring_kernel (O,k) pl) /\
  ring_homomorphism (gamma0_hecke_algebra N sp,k)
    (theta:((complex->complex)->complex->complex)->K) /\
  prime p /\ ~ring_unit O (ring_of_num O p) /\
  residual_galois_rep (subfield_generated qb {},qb) I k
    (rbar:(Q->Q)->K^2^2) /\
  galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
    rbar /\
  (!q v m f.
       prime q /\ ~(q divides N) /\ ~(q IN sp) /\
       valuation_lies_over qb (v,m) q /\
       is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
       ==> ring_matrix_trace k (rbar f) = theta (heckerest N (hecke q 2)) /\
           ring_matrix_det k (rbar f) = ring_of_num k q) /\
  prime t /\ ~(t = p) /\ t divides N /\ ~(t EXP 2 divides N) /\
  ~galois_rep_unramified_at (subfield_generated qb {},qb) I
     (general_linear_group k) rbar t /\
  DVR (Ap:P ring) /\
  (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
        FINITE(ring_carrier(quotient_ring Ap mp))) /\
  ring_char Ap = 0 /\
  ring_homomorphism (O,Ap) (hAp:R->P) /\
  (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
  ring_homomorphism
   (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta,Ap) chp /\
  (!x. x IN ring_carrier
             (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
               theta) /\
       ring_unit Ap (chp x)
       ==> ring_unit
            (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta)
            x) /\
  M0 divides N /\ newform M0 2 (f0:complex->complex) /\
  qcoefficient (&1) f0 1 = Cx(&1) /\ gamma0_normalized_eigenform M0 2 f0 /\
  ring_homomorphism
   (subring_generated complex_ring
     {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
      ~(l IN sp)},Ap)
   (e0:complex->P) /\
  (!l. prime l /\ ~(l IN sp)
       ==> e0 (qcoefficient (&1) f0 l) =
           chp (hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
                 theta (heckerest N (hecke l 2))))`;;

let mlsg_ps_tm =
  let fv s = find (fun x -> fst(dest_var x) = s) (frees mlsg_ps_hyps) in
  let vs = map fv
   ["qb"; "N"; "sp"; "O"; "k"; "pl"; "theta"; "p"; "rbar"; "t"; "Ap";
    "hAp"; "chp"; "M0"; "f0"; "e0"] in
  let sys = filter (fun c -> not(aconv c `FINITE ({}:num->bool)`))
                   (conjuncts mlsg_sys_tm) in
  list_mk_forall(vs,
    mk_imp(mlsg_ps_hyps,
      list_mk_exists([`jA:P->bool`; `emA:K->P->bool`],list_mk_conj sys)));;

let MLSG_POINT_SYSTEM = prove
 (mlsg_ps_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   ["qbar"; "finsp"; "n0"; "primes"; "dvro"; "res"; "adic"; "theta"; "pp";
    "pnu"; "rb1"; "rb2"; "rb3"; "pt"; "tnp"; "tdiv"; "tsq"; "ram"; "dvrA";
    "maxA"; "chA"; "hA"; "unitA"; "chp"; "chpunit"; "mdiv"; "newf"; "a1";
    "eig"; "e0"; "e0val"]) THEN
  (* The maximal ideal jA of Ap; p lies in it. *)
  USE_THEN "maxA" (X_CHOOSE_THEN `jA:P->bool`
   (MLHK_LABELS ["jmax"; "jadic"; "jfin"])) THEN
  USE_THEN "dvrA" (fun th -> LABEL_TAC "locA"
   (CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [DVR] th)))) THEN
  SUBGOAL_THEN `(pl:R->K) (ring_of_num O p) = ring_0 k`
  (LABEL_TAC "plp") THENL
   [MP_TAC(ISPECL
     [`O:R ring`; `k:K ring`; `pl:R->K`; `ring_of_num (O:R ring) p`]
     RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MLRK_USE ["res"; "plp"; "hA"; "unitA"; "locA"; "jmax"] (fun ths ->
    LABEL_TAC "pj" (MATCH_MP LOCAL_HOMOMORPHISM_OF_NUM_IN_MAXIMAL_IDEAL
      (end_itlist CONJ ths))) THEN
  (* The local algebra: its residue map and the projection of the Hecke      *)
  (* algebra; the embedding emA of k into Ap / jA.                           *)
  MP_TAC(ISPECL
   [`O:R ring`; `gamma0_hecke_algebra N sp`; `k:K ring`; `pl:R->K`;
    `theta:((complex->complex)->complex->complex)->K`]
   HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL
   [MLRK_USE ["res"; "adic"; "theta"] (fun ths -> REWRITE_TAC ths) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PID_IMP_NOETHERIAN_RING THEN
      USE_THEN "dvro" (fun th ->
        REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)]);
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS THEN
      USE_THEN "n0" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "resT" (el 0 cs) THEN LABEL_TAC "homPJ" (el 6 cs) THEN
    LABEL_TAC "resPJ" (el 7 cs)) THEN
  MLRK_USE ["resT"; "locA"; "jmax"; "chp"; "chpunit"] (fun ths ->
    MP_TAC(MATCH_MP MLPT_RESIDUE_MAP_EMBEDDING (end_itlist CONJ ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `emA:K->P->bool` (CONJUNCTS_THEN2
   (LABEL_TAC "emh") (CONJUNCTS_THEN2 (LABEL_TAC "emv") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `!l. prime l /\ ~(l IN sp) ==> ~(l divides N)`
  (LABEL_TAC "ndiv") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
    USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`jA:P->bool`; `emA:K->P->bool`] THEN
  SUBGOAL_THEN `~(M0 = 0)` (LABEL_TAC "m0") THENL
   [USE_THEN "mdiv" MP_TAC THEN USE_THEN "n0" MP_TAC THEN
    MESON_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t EXP 2 divides M0)` (LABEL_TAC "tsq0") THENL
   [USE_THEN "mdiv" MP_TAC THEN USE_THEN "tsq" MP_TAC THEN
    MESON_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  (* The class condition: emA (trace of rbar at a Frobenius element at l) is *)
  (* the coset of e0 (a_l (f0)).                                             *)
  W(fun (asl,w) ->
    SUBGOAL_THEN (el 12 (conjuncts w)) (LABEL_TAC "cls")) THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
    STRIP_TAC THEN
    USE_THEN "ndiv" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "rb3" (MP_TAC o SPECL
     [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
       (fun th -> REWRITE_TAC[th]))] THEN
    SUBGOAL_THEN
     `heckerest N (hecke l 2) IN ring_carrier (gamma0_hecke_algebra N sp)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "e0val" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "resPJ" (fun th -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(SYM(MATCH_MP th a)))) THEN
    USE_THEN "emv" MATCH_MP_TAC THEN
    USE_THEN "homPJ" (fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* The prime t divides the level of the newform. *)
  MP_TAC(ISPECL
   [`qb:Q ring`; `p:num`; `k:K ring`; `rbar:(Q->Q)->K^2^2`; `Ap:P ring`;
    `jA:P->bool`; `emA:K->P->bool`; `M0:num`; `f0:complex->complex`;
    `sp:num->bool`; `e0:complex->P`; `{}:num->bool`; `t:num`]
   MLRR_NEWFORM_LEVEL_RAMIFIED) THEN
  ANTS_TAC THENL
   [MLRK_USE
     ["qbar"; "pp"; "rb1"; "rb2"; "dvrA"; "jmax"; "jadic"; "jfin"; "chA";
      "pj"; "emh"; "m0"; "finsp"; "eig"; "e0"; "cls"; "pt"; "tnp"; "ram"]
     (fun ths -> REWRITE_TAC (FINITE_EMPTY::ths)) THEN
    X_GEN_TAC `q':num` THEN STRIP_TAC THEN
    USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "tm0")] THEN
  MLRK_USE
   ["dvrA"; "jmax"; "jadic"; "jfin"; "chA"; "pj"; "emh"; "m0"; "finsp";
    "newf"; "a1"; "e0"; "cls"; "tm0"; "tsq0"]
   (fun ths -> REWRITE_TAC (FINITE_EMPTY::ths)));;

(* ========================================================================= *)
(* Section 4. The sign of the corner. Let t be a prime that divides N        *)
(* exactly once, Ap an integral domain of characteristic 0 with an embedding *)
(* hAp of O, and zc a nonzero class over Ap in the Ap-span of the casts of   *)
(* the corner (the image of es i0) that is an eigenclass of the T_l, l       *)
(* outside sp, with the eigenvalues c l of a newform f1 of a level M1        *)
(* divisible by t (eb (a_l (f1)) = c l). Then the sign a_t (f1) is 1 and     *)
(* thetabar (INL t) = 1, or it is -1 and thetabar (INL t) = -1.              *)
(* Proof: over a field of fractions Fr of Ap the cast z of zc is a parabolic *)
(* class of the system, so U_t z = u z with the sign u = a_t (f1) in Ap      *)
(* (MLHK_UQ_SIGN_AT_POINT); u = hAp s with s = 1 or -1 in O. The class z is  *)
(* not 0 and lies in the Fr-span of the casts of the corner, so the operator *)
(* U_t - s lies in the maximal ideal ms i0 of the splitting (MLRR_CORNER_    *)
(* TRANSFER); this ideal is the kernel of the character b |-> pik (es i0 b)  *)
(* (MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL), whose value at U_t is thetabar     *)
(* (INL t) and at the scalar s is pl s.                                      *)
(* ========================================================================= *)

let mlsg_sign_tm =
  let vs = map mlhk_var
    ["N"; "sp"; "O"; "k"; "pl"; "thetabar"; "n"; "es"; "ms"; "i0"; "pik"] in
  let nv = [`Ap:P ring`; mk_var("hAp",mk_fun_ty mlhk_r_ty `:P`); `M1:num`;
            `f1:complex->complex`; `eb:complex->P`; `zc:int^2^2->P`;
            `t:num`] in
  let cv = `c:num->P` in
  let hy = [el 1 mlhk_ahead] @ map (fun i -> el i mlhk_ant0) [0; 1; 2; 4] @
           map (fun i -> el i mlhk_corner) [4; 5; 6; 7; 8; 9] in
  let extra = mlrk_parse_ctx (vs @ nv @ [cv])
   ("prime t /\\ t divides N /\\ ~(t EXP 2 divides N) /\\ " ^
    "integral_domain Ap /\\ ring_char Ap = 0 /\\ " ^
    "ring_monomorphism (O,Ap) hAp /\\ " ^
    "M1 divides N /\\ newform M1 2 f1 /\\ " ^
    "qcoefficient (&1) f1 1 = Cx(&1) /\\ " ^
    "gamma0_normalized_eigenform M1 2 f1 /\\ " ^
    "ring_monomorphism (subring_generated complex_ring " ^
    "{qcoefficient (&1) f1 l | l | prime l /\\ ~(l divides M1) /\\ " ^
    "~(l IN sp)}," ^
    "Ap) eb /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) ==> eb (qcoefficient (&1) f1 l) = c l) /\\ " ^
    "t divides M1 /\\ " ^
    "zc IN module_span Ap " ^ mlhk_s_h1 "Ap" ^
    " (IMAGE (\\y. RESTRICTION " ^ mlhk_s_gam ^ " (\\x. hAp (y x))) " ^
    mlhk_s_cor ^ ") /\\ " ^
    "~(zc = group_id (FST " ^ mlhk_s_h1 "Ap" ^ ")) /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) ==> " ^ mlhk_s_tn ^
    " l (ring_module Ap) zc = SND " ^ mlhk_s_h1 "Ap" ^ " (c l) zc) " ^
    "==> qcoefficient (&1) f1 t = Cx(&1) /\\ " ^
    "thetabar (INL t) = ring_1 k \\/ " ^
    "qcoefficient (&1) f1 t = --Cx(&1) /\\ " ^
    "thetabar (INL t) = ring_neg k (ring_1 k)") in
  let ea,con = dest_imp extra in
  list_mk_forall([cv] @ vs @ nv,
    mk_imp(list_mk_conj(hy @ conjuncts ea),con));;

let MLSG_CORNER_SIGN = prove
 (mlsg_sign_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   ["finsp"; "n0"; "primes"; "dvro"; "res"; "split"; "i0n"; "pikh"; "pikc";
    "pikg"; "cpar"; "pt"; "tdiv"; "tsq"; "domA"; "chA"; "monoA"; "mdiv";
    "newf"; "a1"; "eig"; "eb"; "ebval"; "tm1"; "zin"; "zne"; "zeig"]) THEN
  LABEL_TAC "hsub"
   (ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF) THEN
  USE_THEN "pt" (LABEL_TAC "tnz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "dvro" (fun th ->
    LABEL_TAC "pidO" (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th))) THEN
  USE_THEN "res" (fun th ->
    LABEL_TAC "fldk" (MATCH_MP RESIDUE_MAP_FIELD th) THEN
    LABEL_TAC "plhom" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  USE_THEN "monoA" (LABEL_TAC "homA" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* A field of fractions (Fr, jf) of Ap; jf o hAp embeds O into Fr. *)
  USE_THEN "domA" (MP_TAC o MATCH_MP MLRK_FRACTION_FIELD) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "Fr" (MLRK_X_CHOOSE_THEN "jf"
   (LABEL_TAC "frac"))) THEN
  USE_THEN "frac" (fun th ->
    let cs = CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th) in
    LABEL_TAC "fldF" (el 1 cs) THEN LABEL_TAC "monoF" (el 2 cs) THEN
    LABEL_TAC "homF" (el 3 cs)) THEN
  MLRK_USE ["monoA"; "monoF"] (fun ths -> LABEL_TAC "monoH"
   (MATCH_MP RING_MONOMORPHISM_COMPOSE (end_itlist CONJ ths))) THEN
  (* zc is a parabolic class; its cast z over Fr is a parabolic class in the *)
  (* span of the casts of the corner, and it is not 0.                       *)
  MLRK_USE ["hsub"; "homA"; "cpar"; "zin"; "homF"] (fun ths ->
    let hsub = el 0 ths in
    let zpar = MATCH_MP MLHK_SPAN_PARABOLIC
      (end_itlist CONJ [hsub; el 1 ths; el 2 ths; el 3 ths]) in
    let zparF = MATCH_MP MLRK_COEFF_MAP_PARABOLIC
      (end_itlist CONJ [hsub; el 4 ths; zpar]) in
    LABEL_TAC "zh1" (MATCH_MP MLHK_PARABOLIC_IN_H1 (CONJ hsub zpar)) THEN
    LABEL_TAC "zparF" zparF THEN
    LABEL_TAC "zF1" (MATCH_MP MLHK_PARABOLIC_IN_H1 (CONJ hsub zparF)) THEN
    LABEL_TAC "zspanF" (MATCH_MP MLHK_SPAN_COEFF_MAP
      (end_itlist CONJ [hsub; el 1 ths; el 4 ths; el 2 ths; el 3 ths])))
  THEN
  MLRK_USE ["hsub"; "homF"; "monoF"; "zh1"; "zne"] (fun ths ->
    MLRK_CTX_TAC
     ["Ap"; "N"; "group_carrier(unit_group(integer_mod_ring N))";
      "ring_module Ap"; "ring_module Fr"; "jf"; "zc"]
     (fun tms ->
       let th = REWRITE_RULE
         [MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]
         (ISPECL tms MLLIFT_COEFF_MAP_NONZERO) in
       LABEL_TAC "zneF" (MATCH_MP th (end_itlist CONJ
        [el 0 ths;
         MATCH_MP GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP (el 1 ths);
         CONJUNCT2(GEN_REWRITE_RULE I [ring_monomorphism] (el 2 ths));
         el 3 ths; el 4 ths])))) THEN
  (* The cast has the system of the newform: T_l z = jf (c l) z. *)
  SUBGOAL_THEN `!l. prime l /\ ~(l IN sp) ==> ~(l divides M1)`
  (LABEL_TAC "ndiv1") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
    USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M1:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) ==> (c:num->P) l IN ring_carrier Ap`
  (LABEL_TAC "cin") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "ebval" (fun th -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(SYM(MATCH_MP th a)))) THEN
    USE_THEN "eb" (fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th))) THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN
    USE_THEN "ndiv1" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> cohcarrier_hecke_t N \
     (group_carrier(unit_group(integer_mod_ring N))) l (ring_module Fr) \
     (cohcarrier_coeff_map N (group_carrier(unit_group(integer_mod_ring N))) \
     jf zc) = SND (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module Fr)) \
     (jf (c l)) (cohcarrier_coeff_map N \
     (group_carrier(unit_group(integer_mod_ring N))) jf zc)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "zeigF")) THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MLRK_USE ["hsub"; "homF"; "zh1"; "cin"; "zeig"] (fun ths ->
      FIRST_ASSUM(fun lo ->
        ACCEPT_TAC(MATCH_MP MLRK_COEFF_EIGEN_ASCENT (end_itlist CONJ
         [MATCH_MP PRIME_IMP_NZ (CONJUNCT1 lo); el 0 ths; el 1 ths;
          el 2 ths; MATCH_MP (el 3 ths) lo; MATCH_MP (el 4 ths) lo]))));
    ALL_TAC] THEN
  (* The sign u of U_t on the parabolic classes of the system over Fr. *)
  MLRK_USE
   ["n0"; "finsp"; "primes"; "frac"; "chA"; "mdiv"; "newf"; "a1"; "eig";
    "eb"; "ebval"; "pt"; "tm1"; "tsq"]
   (fun ths -> MP_TAC(MATCH_MP MLHK_UQ_SIGN_AT_POINT
     (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "u" (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "usign" (el 2 cs) THEN LABEL_TAC "usc" (el 3 cs))) THEN
  MLRK_USE ["usc"; "zparF"; "zeigF"] (fun ths -> LABEL_TAC "utz"
   (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  (* The operator subalgebra of H^1(N; O): its elements, the scalars as a    *)
  (* homomorphism of O, H^1 as a module over it, the operator U_t, the       *)
  (* idempotent es i0.                                                       *)
  USE_THEN "n0" (fun th ->
    let cs = CONJUNCTS(MP (ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                MLHK_TT_STRUCTURE) th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
     ["modH",0; "ophom",1; "opcomm",2; "rmul",7; "elcar",9; "scal",10;
      "gen",11]) THEN
  USE_THEN "split" (fun th -> USE_THEN "i0n" (fun i0n ->
    let ei = MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
               [ihara_idempotent_splitting] th)) i0n in
    LABEL_TAC "esin" (CONJUNCT1 ei) THEN
    LABEL_TAC "esid" (CONJUNCT2 ei))) THEN
  MLRK_USE ["gen"; "pt"; "tdiv"] (fun ths ->
    LABEL_TAC "uop" (REWRITE_RULE[COHCARRIER_OP_FAMILY]
     (MATCH_MP (el 0 ths)
       (MATCH_MP (CONJUNCT1(CONJUNCT2(SPECL [`N:num`; `sp:num->bool`]
          MLLIFT_GENS))) (CONJ (el 1 ths) (el 2 ths)))))) THEN
  MLRK_USE ["modH"; "ophom"; "opcomm"; "split"; "i0n"] (fun ths ->
    let args =
     [`O:R ring`;
      `FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module (O:R ring)))`;
      `SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module (O:R ring)))`;
      `cohcarrier_gens N sp`;
      `cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring))`] in
    LABEL_TAC "schom" (MATCH_MP (REWRITE_RULE[PAIR]
      (ISPECL args MLT1C_HML_OP_SUBALGEBRA_SCALAR_HOM))
      (end_itlist CONJ [el 0 ths; el 1 ths; el 2 ths])) THEN
    MLRK_CTX_TAC ["n"; "es"; "ms"; "i0"] (fun tms ->
      LABEL_TAC "modTT" (el 1 (CONJUNCTS(MATCH_MP (REWRITE_RULE[PAIR]
        (ISPECL (args @ tms) MLT1C_HML_CORNER_LOCALIZED))
        (end_itlist CONJ ths)))))) THEN
  (* The corner lies in H^1 and es i0 fixes it. *)
  MLRK_CTX_TAC
   ["IMAGE (es i0) (group_carrier (FST (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) \
     SUBSET group_carrier (FST (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))";
    "!w. w IN IMAGE (es i0) (group_carrier (FST (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) \
     ==> es i0 w = w"]
   (fun tms -> SUBGOAL_THEN (mk_conj(el 0 tms,el 1 tms))
     (CONJUNCTS_THEN2 (LABEL_TAC "wsub") (LABEL_TAC "wfix"))) THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THEN
    X_GEN_TAC `v:int^2^2->R` THEN DISCH_TAC THENL
     [USE_THEN "elcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MLRK_USE ["esid"; "rmul"] (fun ths ->
        MP_TAC(AP_THM (REWRITE_RULE[el 1 ths] (el 0 ths))
                      `v:int^2^2->R`)) THEN
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  (* The cast along jf o hAp as a coefficient map; pl is onto k. *)
  MLRK_CTX_TAC
   ["cohcarrier_coeff_map N (group_carrier(unit_group(integer_mod_ring N))) \
     (jf o hAp) = (\\y. RESTRICTION (cohcarrier_gamma_h N \
     (group_carrier(unit_group(integer_mod_ring N)))) \
     (\\x. jf (hAp (y x))))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "ceq")) THENL
   [REWRITE_TAC[FUN_EQ_THM; cohcarrier_coeff_map; o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (k:K ring)
        ==> ?c0. c0 IN ring_carrier (O:R ring) /\ (pl:R->K) c0 = y`
  (LABEL_TAC "plsurj") THENL
   [USE_THEN "res" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_epimorphism] o CONJUNCT1 o
      GEN_REWRITE_RULE I [residue_map]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MLRK_USE ["esin"; "esid"; "pikh"] (fun ths -> LABEL_TAC "chh"
   (MATCH_MP MLRCOMB_CORNER_CHARACTER (end_itlist CONJ ths))) THEN
  (* The claim: if u = hAp s with s in O, then thetabar (INL t) = pl s. *)
  MLRK_CTX_TAC
   ["!s. s IN ring_carrier O /\\ u = hAp s ==> thetabar (INL t) = pl s"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "cl")) THENL
   [X_GEN_TAC `s:R` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sin") (LABEL_TAC "ueq")) THEN
    MLRK_USE ["utz"; "ueq"] (fun ths ->
      LABEL_TAC "utz2" (SUBS [el 1 ths] (el 0 ths))) THEN
    (* U_t - s lies in the maximal ideal ms i0. *)
    MLRK_USE ["split"; "schom"; "uop"] (fun ths ->
      let tt = hd(snd(strip_comb(concl(el 0 ths)))) in
      let hb = rand(concl(el 1 ths)) in
      let ut = rand(rator(concl(el 2 ths))) in
      MLRK_CTX_TAC
       ["O"; "Fr"; "jf o hAp"; "N";
        "group_carrier(unit_group(integer_mod_ring N))"; "n"; "es"; "ms";
        "i0";
        "IMAGE (es i0) (group_carrier (FST (cohcarrier_h1 N \
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))";
        "cohcarrier_coeff_map N \
          (group_carrier(unit_group(integer_mod_ring N))) jf zc";
        "t"; "s"]
       (fun tms -> MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
         [el 0 tms; el 1 tms; el 2 tms; el 3 tms; el 4 tms; tt; hb;
          el 5 tms; el 6 tms; el 7 tms; el 8 tms; el 9 tms; el 10 tms;
          el 11 tms; el 12 tms; ut] MLRR_CORNER_TRANSFER)))) THEN
    ANTS_TAC THENL
     [MLRK_USE
       ["n0"; "hsub"; "pidO"; "fldF"; "monoH"; "schom"; "modTT"; "split";
        "i0n"; "wsub"; "wfix"; "zF1"; "ceq"; "zspanF"; "zneF"; "tnz"; "sin";
        "uop"; "utz2"]
       (fun ths -> REWRITE_TAC (o_THM::ths)) THEN
      SIMP_TAC[RESTRICTION];
      DISCH_THEN(LABEL_TAC "inms")] THEN
    (* The ideal ms i0 is the kernel of b |-> pik (es i0 b). *)
    USE_THEN "split" (fun sp ->
      let tt = hd(snd(strip_comb(concl sp))) in
      MLRK_CTX_TAC ["n"; "es"; "ms"; "i0"; "k"; "pik"]
       (fun tms -> MP_TAC(ISPECL (tt::tms)
          MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL))) THEN
    MLRK_USE ["split"; "i0n"; "fldk"; "pikh"] (fun ths ->
      REWRITE_TAC ths) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      USE_THEN "plsurj" (fun th -> FIRST_ASSUM(fun a ->
        X_CHOOSE_THEN `c0:R` STRIP_ASSUME_TAC (MATCH_MP th a))) THEN
      MLRK_USE ["scal"; "pikc"] (fun ths -> FIRST_ASSUM(fun a ->
        let sc = MATCH_MP (el 0 ths) a in
        EXISTS_TAC (rand(rator(concl sc))) THEN
        REWRITE_TAC[sc; MATCH_MP (el 1 ths) a])) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "mseq")] THEN
    USE_THEN "inms" MP_TAC THEN USE_THEN "mseq" SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "ker" o CONJUNCT2) THEN
    (* The character at U_t - s: thetabar (INL t) - pl s = 0. *)
    MLRK_USE
     ["chh"; "uop"; "scal"; "sin"; "pikg"; "pikc"; "ker"; "plhom"; "pt";
      "tdiv"]
     (fun ths ->
       let chh = el 0 ths and uop = el 1 ths and sin = el 3 ths in
       let bt = CONV_RULE(DEPTH_CONV BETA_CONV) in
       let scin = MATCH_MP (el 2 ths) sin in
       let sub = bt (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB chh)
                      (CONJ uop scin)) in
       let tg = MATCH_MP (CONJUNCT1(CONJUNCT2(SPECL
                  [`N:num`; `sp:num->bool`] MLLIFT_GENS)))
                  (CONJ (el 8 ths) (el 9 ths)) in
       let tbt = REWRITE_RULE[COHCARRIER_OP_FAMILY]
                  (MATCH_MP (el 4 ths) tg) in
       let pls = MATCH_MP (el 5 ths) sin in
       let eq0 = SUBS [tbt; pls] (TRANS (SYM sub) (el 6 ths)) in
       let tin = SUBS [tbt] (bt (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                   (CONJ chh uop))) in
       let pin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                   (CONJ (el 7 ths) sin) in
       ACCEPT_TAC(EQ_MP (MATCH_MP RING_SUB_EQ_0 (CONJ tin pin)) eq0));
    ALL_TAC] THEN
  (* The two signs: u = hAp 1 or u = hAp (- 1). *)
  USE_THEN "usign" (DISJ_CASES_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uv"))) THENL
   [DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "cl" (MP_TAC o SPEC `ring_1 (O:R ring)`) THEN
    MLRK_USE ["homA"; "uv"; "plhom"] (fun ths ->
      REWRITE_TAC[RING_1; el 1 ths; MATCH_MP RING_HOMOMORPHISM_1 (el 0 ths);
                  MATCH_MP RING_HOMOMORPHISM_1 (el 2 ths)]);
    DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "cl" (MP_TAC o SPEC `ring_neg (O:R ring) (ring_1 O)`) THEN
    MLRK_USE ["homA"; "uv"; "plhom"] (fun ths ->
      REWRITE_TAC[el 1 ths; MATCH_MP RING_HOMOMORPHISM_NEG_1 (el 0 ths);
                  MATCH_MP RING_HOMOMORPHISM_NEG_1 (el 2 ths)]) THEN
    SIMP_TAC[RING_NEG; RING_1]]);;

(* ========================================================================= *)
(* Section 5. ML_T1_LEVEL_L3: the clause on the level at the primes that     *)
(* divide N exactly once.                                                    *)
(* ========================================================================= *)

(* The system of a point from labelled facts (MLSG_POINT_SYSTEM): the 31     *)
(* hypotheses in their order; a monomorphism among them is weakened to a     *)
(* homomorphism. The result is the block of a system of MLRR_NEWFORM_SIGN_EQ *)
(* (mlsg_sys_tm) at the two witnesses: FINITE {} is put in its place.        *)

let mlsg_system (ths:thm list) : thm =
  let weak th =
    try MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th
    with Failure _ -> th in
  let th = MATCH_MP MLSG_POINT_SYSTEM (end_itlist CONJ (map weak ths)) in
  let jv,b1 = dest_exists(concl th) in
  let ev,b2 = dest_exists b1 in
  let a,b = chop_list 12 (CONJUNCTS(ASSUME b2)) in
  let full = end_itlist CONJ
    (a @ [INST_TYPE [`:num`,`:A`] FINITE_EMPTY] @ b) in
  let e2 = SIMPLE_EXISTS jv (SIMPLE_EXISTS ev full) in
  CHOOSE (jv,th) (CHOOSE (ev,ASSUME b1) e2);;

let ML_T1_LEVEL_L3 = prove
 (mlsg_l3_tm,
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
   (["pt"; "tdiv"; "tsq"] @ mlhk_lab_point @
    ["mdiv"; "newf"; "a1"; "eig"; "e0"; "e0val"])) THEN
  MLRK_USE ["rb4"; "pt"; "tdiv"; "tsq"; "tnp"] (fun ths ->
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
  (MLRK_USE
     ["qbar"; "pp"; "p2"; "kp0"; "rb1"; "rb2"; "pt"; "tnp"; "ram"; "sysA";
      "sysB"]
     (fun ths -> LABEL_TAC "seq"
       (MATCH_MP MLRR_NEWFORM_SIGN_EQ
                 (end_itlist CONJ ths)))) THEN
  CONJ_TAC THENL [USE_THEN "tm0" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "seq" MP_TAC THEN USE_THEN "sgnB" MP_TAC THEN
  MP_TAC(prove(`~(Cx(&1) = --Cx(&1))`,
    REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC)) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the parser's switch as they were.                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cornersign_saved_interface;;
type_invention_error := ml_aut_cornersign_saved_tie;;
