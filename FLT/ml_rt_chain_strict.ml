(* ========================================================================= *)
(* Modularity lifting: THE STRICT CHAIN of inserted primes on the side of    *)
(* the Hecke rings, for a curve that is multiplicative at p and not          *)
(* residually modular of a level prime to p: the lemmas, terms and tactics   *)
(* that the chains with two kinds of rungs read (FLT/                        *)
(* ml_rt_chain2_strict_data.ml and the files above it).                      *)
(*                                                                           *)
(* THE CHAIN (FLT/ml_rt_chain_rungs.ml). Inserted primes qi 0, ..,           *)
(* qi (ni - 1); levels NI ix for ix <= ni with NI ni = N0 * p the minimal    *)
(* level and NI ix = NI (SUC ix) * qi ix EXP 2, so that p divides every      *)
(* level exactly once; ONE set of primes Smin UNION {qi j | j < ni}; the     *)
(* DATA: for every index the systems thI ix, tbI ix, a corner realization,   *)
(* a representation rT ix with the nine clauses of ML_T1_RHO_STRICT          *)
(* (strictly ordinary at p), a point piTI ix; the links of consecutive       *)
(* levels; the system of the minimal level at the set Smin.                  *)
(*                                                                           *)
(* THE FRAME: a semistable curve bad at p with irreducible p-torsion, its    *)
(* level N0 * p (N0 squarefree and prime to p), not residually modular of    *)
(* any level prime to p without cubes and residually modular of level        *)
(* N0 * p, the residual representation r of the p-torsion, the set Smin, the *)
(* chain of the other bad primes, and the coefficient ring l.                *)
(*                                                                           *)
(* WHAT THE FILE HOLDS. The chain is that of the levels prime to p           *)
(* (FLT/ml_rt_chain_data.ml, ml_rt_chain_rungs.ml, ml_rt_chain_min.ml,       *)
(* ml_rt_chain_flat.ml). Three things are different, and all come from "not  *)
(* residually modular of a level prime to p". (1) The representation of a    *)
(* level is that of ML_T1_RHO_STRICT_NEWP (FLT/ml_aut_rhostrict.ml),         *)
(* which asks that every newform of a point is new at p: MLSGP_POINT_LEVEL   *)
(* of FLT/ml_aut_cornersignp.ml, from ML_T1_NOLOW_OF_RM at the level         *)
(* (MLJS_RHO_STRICT_LEVEL, Section 2). (2) The clause on the level at t = p  *)
(* of every level: ML_T1_LEVEL_L3_AT_P, from the same. (3) The clause on the *)
(* newforms of the Taylor-Wiles levels: ML_IA_PN of                          *)
(* FLT/ml_aut_newat.ml, whose hypothesis "the module of the level N0 at      *)
(* the system of the minimal level is zero" is MLJS_NOLOW_MODULE (Section    *)
(* 1). The base (Section 5, MLJS_BASE_NEWFORM): the newform of the eigenform *)
(* of the frame has level exactly N0 * p. Sections 3, 4, 6, 8 and 9 hold     *)
(* terms, tactics and tools around these statements. The theorems on the     *)
(* strict chain itself are those of the chain with two kinds of rungs        *)
(* (FLT/ml_rt_chain2_strict_rungs.ml, ml_rt_chain3_strict.ml). No            *)
(* constant is defined. The file pins the numeral priorities after its needs *)
(* lines and restores the interface of the parser and the flag               *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

(* Loading. The files do not pin their numeral priorities. The needs lines   *)
(* below stand in an order, and with calls of prioritize_<type> between      *)
(* them, such that a fresh load of this file reads every file of its closure *)
(* under the priorities of a fresh load of the needs line that brings it.    *)
(* Each line is for theorems and terms cited in the text (named at the       *)
(* line).                                                                    *)

let ml_rt_chain_strict_saved_tie = !type_invention_error;;
(* ml_aut_rhostrict.ml:
   ML_T1_RHO_STRICT_NEWP, ML_T1_NOLOW_OF_RM; in its closure
   ML_AUT_EIGEN (FLT/ml_aut_lift.ml), ML_AUT_DICT_DOWN, ML_AUT_NE,
   MLDICT_THETA_INT_INL (ml_aut_dict.ml), ML_RM_EXC (ml_frame_resrep.ml),
   ML_T1_BASE_MODULAR (ml_rt_chain_base.ml), ML_T1_RING, MLT1_TTL
   (ml_aut_t1.ml), MLPT_POINT_OF_NEWFORM, ML_PT_NEWFORM (ml_aut_point.ml),
   MLPT_VALUATION_LIES_OVER_EXISTS, MLPT_GALOIS_SUBSETS (ml_p_points.ml),
   IS_FROBENIUS_AT_EXISTS (galrep.ml), the constants ml_theta_int,
   ml_h1_eigen, ml_non_eisenstein (ml_aut_defs.ml), ml_res_modular
   (ml_aut_modular_defs.ml). *)
type_invention_error := false;;
needs "FLT/ml_aut_rhostrict.ml";;
(* ml_aut_cornersignp.ml:
   ML_T1_LEVEL_L3_AT_P, MLSGP_POINT_LEVEL. *)
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_cornersignp.ml";;
(* ml_aut_newat.ml:
   ML_IA_PN. *)
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/ml_aut_newat.ml";;
(* ml_rt_chain_data.ml:
   the lemmas and terms of a chain of levels over one system
   (MLJD_LEVELS_EXIST, MLJD_LEVEL_NZ, MLJD_LEVEL_DIVIDES, MLJD_LEVEL_IN_SP,
   MLJD_FINITE_INSERTED, MLJD_RESIDUE_CHAR_NONUNIT, MLJD_INERTIA_AT_P,
   MLJD_EC_FROBENIUS, MLJD_COEFF_IN_CARRIER, MLJD_POINT_RESIDUAL,
   MLJD_SYSTEM_EXISTS, MLJD_CHAIN_ANT, MLJD_LEVEL_POINT,
   MLJD_SQUAREFREE_DIVISOR_EQ, the text mljd_es0b with
   MLJD_INPUT_AT_TAC, the terms mljd_nf_hyp, mljd_b_corner and the others). *)
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_rt_chain_data.ml";;
(* ml_rt_chain_flat.ml:
   mljf_tie_tpl, mljf_tie_at, mljf_chain_tie_tm, mljf_tie_derive,
   mljf_chooses; in its closure the builder and the derivation of the
   rungs, the frame texts, MLJR_LEVELS_FRAME, MLJR_MIN_LEVEL_P,
   MLJR_RESIDUE_TTL, MLJR_RESIDUAL_TRACES (ml_rt_chain_rungs.ml),
   ML_RUNG_SQ_TSIDE_STRICT (ml_aut_rungsq_tside_step.ml), the tools
   mlrsqt_var, mlrsqt_spec, mlrsqt_use, mlrsqt_mp, mlrsqt_from_pool
   (ml_aut_rungsq_tside.ml), ML_T1_LEVEL_L3 (ml_aut_cornersign.ml). *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_chain_flat.ml";;
(* ml_rt_chain_min.ml:
   the tools of the minimal level of a chain (mljm_min_strict,
   mljm_strict_facts, mljm_find_first, mljm_weaken, mljm_ideals_tm), for
   the files that load this one; in its closure MLJP_CORNER_SP
   (ml_aut_cornersp.ml). *)
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/ml_rt_chain_min.ml";;

let ml_rt_chain_strict_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The primes where a curve is bad lie in Smin or are inserted: Smin holds p *)
(* and the primes where the residual representation is ramified (unr = "it   *)
(* is unramified at q"), and the bad primes where it is unramified are the   *)
(* inserted primes qi j (good = "the curve is good at q").                   *)
(* ------------------------------------------------------------------------- *)

let MLJS_BAD_IN_SP = prove
 (`!(Smin:num->bool) (qi:num->num) ni p (unr:num->bool) (good:num->bool).
        p IN Smin /\
        (!q. prime q /\ ~(q = p) ==> (q IN Smin <=> ~unr q)) /\
        (!q. prime q /\ ~(q = p) /\ ~good q /\ unr q
             ==> ?j. j < ni /\ q = qi j)
        ==> !q. prime q /\ ~good q
                ==> q IN Smin UNION {qi j | j | j < ni}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "ch"))) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `q:num = p` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(unr:num->bool) q` THENL
   [DISJ2_TAC THEN USE_THEN "ch" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ1_TAC THEN USE_THEN "sm" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ideals of the primes of N p lie in a set Sp of ideals that holds the  *)
(* ideals of the primes of sp, when sp holds p and the primes of N.          *)
(* ------------------------------------------------------------------------- *)

let MLJS_LEVEL_IDEALS = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (sp:num->bool) N p.
        prime p /\ p IN sp /\
        (!q. prime q /\ q divides N ==> q IN sp) /\
        (!q. prime q /\ q IN sp
             ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb q} IN Sp)
        ==> !q. prime q /\ q divides N * p
                ==> ideal_generated
                      (ring_of_integers (subfield_generated qb {}))
                      {ring_of_num qb q} IN Sp`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ns") (LABEL_TAC "id")))) THEN
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN STRIP_TAC THEN
  USE_THEN "id" MATCH_MP_TAC THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THENL
   [USE_THEN "ns" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`q:num`; `p:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The representation r on the p-torsion of a curve (the hypotheses of       *)
(* MLJD_EC_FROBENIUS of FLT/ml_rt_chain_data.ml): at every prime q           *)
(* there is a Frobenius element f at a place over q such that the trace of   *)
(* r f is the residue of an integer, and of the trace of Frobenius a_q of    *)
(* the curve when q is a good prime other than p.                            *)
(* ------------------------------------------------------------------------- *)

let MLJS_EC_TRACES =
  let vs,b = strip_forall(concl MLJD_EC_FROBENIUS) in
  let tm = list_mk_forall(vs,mk_imp(lhand b,
   `!q. prime q
        ==> ?(v:A->bool) (m:A->bool) (f:A->A).
               valuation_lies_over (qb:A ring) (v,m) q /\
               is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f /\
               (?z. ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) f) =
                    ring_of_int k z) /\
               (ec_good_prime_for (A1,A2,A3,A4,A6) q /\ ~(q = p)
                ==> ring_matrix_trace k (r f) =
                    ring_of_int k (ec_ap (A1,A2,A3,A4,A6) q))`)) in
  prove
   (tm,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL MLJD_EC_FROBENIUS) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ecf")] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [qbar_setting] THEN
    STRIP_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`] MLPT_VALUATION_LIES_OVER_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
     (X_CHOOSE_THEN `m:A->bool` ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
      IS_FROBENIUS_AT_EXISTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_TAC `f:A->A`)] THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(f:A->A) IN
        group_carrier(galois_group(subfield_generated qb {},qb) I)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`]
          MLPT_GALOIS_SUBSETS) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
        EXISTS_TAC `q:num` THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      MP_TAC(ISPECL [`integer_ring`; `k:K ring`; `ring_of_int (k:K ring)`]
        (INST_TYPE [`:2`,`:N`] RING_MATRIX_TRACE_MAP)) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; ring_matrix;
                  INTEGER_RING; IN_UNIV] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
      STRIP_TAC THEN
      USE_THEN "ecf" (MP_TAC o SPECL
       [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;

(* ------------------------------------------------------------------------- *)
(* A system thetabar of one level (N, sp) whose values at the primes outside *)
(* sp are the values of a character theta at the T_l, where theta has the    *)
(* traces of r at the Frobenius elements outside sp and N: when sp holds p,  *)
(* the primes of N and the bad primes of the curve, thetabar is the system   *)
(* of the a_l of the curve outside sp.                                       *)
(* ------------------------------------------------------------------------- *)

let MLJS_LEVEL_SYSTEM_EC =
  let vs,b = strip_forall(concl MLJD_EC_FROBENIUS) in
  let more =
   [`(p:num) IN sp`;
    `!q. prime q /\ q divides N ==> q IN (sp:num->bool)`;
    `!q. prime q /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q
         ==> q IN (sp:num->bool)`;
    `!q v m f.
        prime q /\ ~(q divides N) /\ ~(q IN sp) /\
        valuation_lies_over (qb:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
        ==> ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) f) =
            (theta:((complex->complex)->complex->complex)->K)
              (heckerest N (hecke q 2)) /\
            ring_matrix_det k (r f) = ring_of_num k q`;
    `!l1. prime l1 /\ ~(l1 IN sp)
          ==> (theta:((complex->complex)->complex->complex)->K)
                (heckerest N (hecke l1 2)) =
              (thetabar:num+int->K) (INL l1)`]
  and con =
   `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
         ==> (thetabar:num+int->K) (INL l1) =
             ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) l1)` in
  let ant = list_mk_conj(conjuncts(lhand b) @ more) in
  let xs = subtract (frees(mk_imp(ant,con))) vs in
  prove
   (list_mk_forall(vs @ xs,mk_imp(ant,con)),
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let cj = CONJUNCTS th in
      let c1,c2 = chop_list 5 cj in
      MP_TAC(MATCH_MP MLJS_EC_TRACES (end_itlist CONJ c1)) THEN
      EVERY (map2 LABEL_TAC ["ps"; "ns"; "bad"; "rb3"; "tt"] c2)) THEN
    DISCH_THEN(LABEL_TAC "frob") THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "frob" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
     (X_CHOOSE_THEN `f:A->A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o CONJUNCT2)))))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
        UNDISCH_TAC `~((l1:num) IN sp)` THEN REWRITE_TAC[] THEN
        USE_THEN "bad" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((p:num) IN sp)` THEN REWRITE_TAC[] THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "tt" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "rb3" (MP_TAC o SPECL
     [`l1:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      DISCH_TAC THEN UNDISCH_TAC `~((l1:num) IN sp)` THEN
      REWRITE_TAC[] THEN USE_THEN "ns" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* THE MODULE FORM OF "NO LOWER LEVEL". Let the curve (A1,A2,A3,A4,A6), with *)
(* irreducible p-torsion, not be residually modular of any level prime to p  *)
(* without cubes, let Lv be such a level, th a system with values in k that  *)
(* has the traces of r (the p-torsion of the curve) at the Frobenius         *)
(* elements outside sp, and spx a finite set that holds sp, p and the bad    *)
(* primes of the curve. Then the module of the level Lv at the set sp        *)
(* localized at th is zero. Otherwise it has an eigenvector for th           *)
(* (ML_AUT_EIGEN of FLT/ml_aut_lift.ml); th has integer values at the        *)
(* primes outside sp (MLJS_EC_TRACES), the a_l of the curve outside spx; so  *)
(* an eigenform of level Lv is congruent to an integer system that is the    *)
(* system of the curve outside spx (ML_AUT_DICT_DOWN of FLT/                 *)
(* ml_aut_dict.ml), and the curve is residually modular of level Lv          *)
(* (ML_RM_EXC of FLT/ml_frame_resrep.ml, with the exceptional set spx).      *)
(* ------------------------------------------------------------------------- *)

let mljt_nolow_module_tm =
  let link = last(conjuncts(lhand(snd(strip_forall
               (concl MLJD_EC_FROBENIUS))))) in
  let hyp =
   `qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
    ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
    ec_semistable_model (A1,A2,A3,A4,A6) /\
    ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
    ~(?N'. ~(N' = 0) /\ ~(p divides N') /\
           (!q. prime q ==> ~(q EXP 3 divides N')) /\
           ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N') /\
    ~(Lv = 0) /\ ~(p divides Lv) /\
    (!q. prime q ==> ~(q EXP 3 divides Lv)) /\
    FINITE (spx:num->bool) /\ p IN spx /\
    (!q. q IN (sp:num->bool) ==> q IN spx) /\
    (!q. prime q /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q ==> q IN spx) /\
    DVR (l:L ring) /\ residue_map (l,(k:K ring)) pl /\ ring_char k = p /\
    (!t. (th:num+int->K) t IN ring_carrier k) /\
    ia_theta_frob qb (r:(A->A)->K^2^2) k sp th`
  and con =
   `~ia_modular_level (l:L ring) Lv (sp:num->bool) (k:K ring) pl
       (th:num+int->K)` in
  let body = mk_imp(list_mk_conj(conjuncts hyp @ [link]),con) in
  list_mk_forall
   (map (mljd_var (frees body))
        ["qb"; "p"; "A1"; "A2"; "A3"; "A4"; "A6"; "Lv"; "sp"; "spx"; "l";
         "k"; "pl"; "th"; "r"],body);;

let mljt_a_labels = map (fun i -> "a" ^ string_of_int i) (1--20);;

(* ========================================================================= *)
(* Section 2. The representation over the Hecke ring of a level that lam     *)
(* divides exactly once.                                                     *)
(*                                                                           *)
(* MLJS_RHO_STRICT_LEVEL: the conclusion of ML_T1_RHO_STRICT_NEWP (FLT/      *)
(* ml_aut_rhostrict.ml: the nine clauses, strictly ordinary at lam) from the *)
(* hypotheses in the form of MLJD_RHO_PRIME_TO_LAM of FLT/                   *)
(* ml_rt_chain_data.ml, with "lam divides N exactly once" for "lam does not  *)
(* divide N".                                                                *)
(* First among the hypotheses: "every newform of a point of the local Hecke  *)
(* algebra is new at lam". The complex conjugation, the roots of unity and   *)
(* the inertia element are found as there.                                   *)
(* ========================================================================= *)

let mljt_rho_strict_tm =
  let vs,body = strip_forall(concl ML_T1_RHO_STRICT_NEWP) in
  let ants = conjuncts(lhand body) in
  if length ants <> 27 then
    failwith "ml_rt_chain_strict: the shape of ML_T1_RHO_STRICT_NEWP" else
  let typed =
   `qbar_setting (k:Q ring) /\ prime lam /\ ~(lam = 2) /\
    residue_map (O:B ring,kf:K ring) pl /\ DVR O /\
    adically_complete O (ring_kernel (O,kf) pl) /\
    FINITE (ring_carrier kf) /\ ring_char O = 0 /\ ring_char kf = lam /\
    residual_galois_rep (subfield_generated k {},k) I kf
      (rbar:(Q->Q)->K^2^2) /\
    galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
      rbar /\
    galois_rep_odd (subfield_generated k {},k) I kf rbar /\
    ring_homomorphism (gamma0_hecke_algebra N sp,kf) theta /\
    FINITE sp /\ lam IN sp /\ (!q. prime q /\ q divides N ==> q IN sp) /\
    lam divides N /\ ~(lam EXP 2 divides N) /\
    (!q v m f.
        prime q /\ ~(q IN sp) /\ valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace kf (rbar f) =
            theta (heckerest N (hecke q 2)) /\
            ring_matrix_det kf (rbar f) = ring_of_num kf q)` in
  let hyps = [el 26 ants] @ conjuncts typed in
  let tm = mk_imp(list_mk_conj hyps,rand body) in
  list_mk_forall
   (map (mljd_var (frees tm))
        ["N"; "sp"; "k"; "O"; "kf"; "pl"; "theta"; "rbar"; "lam"],tm);;

let MLJS_RHO_STRICT_LEVEL = prove
 (mljt_rho_strict_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let pool = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC pool THEN
    LABEL_TAC "tr" (last pool)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  (* a complex conjugation and its determinant *)
  MP_TAC(ISPEC `k:Q ring` QBAR_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cj:Q->Q` (X_CHOOSE_THEN `ec:Q->complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_det (kf:K ring) ((rbar:(Q->Q)->K^2^2) cj) =
    ring_neg kf (ring_1 kf)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_odd (subfield_generated k {},k) I (kf:K ring)
        (rbar:(Q->Q)->K^2^2)` THEN
    REWRITE_TAC[galois_rep_odd] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the roots of unity, lam in the kernel, the inertia element *)
  MP_TAC(ISPECL [`k:Q ring`; `lam:num`] LTD_PRIME_POWER_ROOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `lam:num`]
    MLJD_RESIDUE_CHAR_NONUNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:Q ring`; `lam:num`] MLJD_INERTIA_AT_P) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the traces at the generators mlt1_ttl *)
  SUBGOAL_THEN
   `!p v m f.
        prime p /\ ~(p IN sp) /\ valuation_lies_over (k:Q ring) (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f
        ==> ring_matrix_trace (kf:K ring) ((rbar:(Q->Q)->K^2^2) f) =
            (theta:((complex->complex)->complex->complex)->K)
              (mlt1_ttl N sp p) /\
            ring_matrix_det kf (rbar f) = ring_of_num kf p`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `mlt1_ttl N sp q = heckerest N (hecke q 2)` SUBST1_TAC THENL
     [MATCH_MP_TAC MLT1_TTL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "tr" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:Q->bool`; `m:Q->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`;
    `theta:((complex->complex)->complex->complex)->K`;
    `rbar:(Q->Q)->K^2^2`; `lam:num`; `cj:Q->Q`]
   ML_T1_RHO_STRICT_NEWP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* The same in the letters of a chain (qb, l, k, r, p);                      *)
(* the nine clauses of the representation of a level; the theorem at the     *)
(* level of the index ix of a chain.                                         *)

let mljt_rho_level_th =
  mljd_in_letters MLJS_RHO_STRICT_LEVEL
   ["k",`qb:A ring`; "O",`l:L ring`; "kf",`k:K ring`;
    "rbar",`r:(A->A)->K^2^2`; "lam",`p:num`];;

let mljt_rT,mljt_b_rho =
  let rT,cb = dest_exists(rand(concl mljt_rho_level_th)) in rT,conjuncts cb;;

if length mljt_b_rho <> 9 || not(mljt_rT = mljd_rT) then
  failwith "ml_rt_chain_strict: the nine clauses of the representation"
else ();;

(* ========================================================================= *)
(* Section 3. Terms of the strict chain: the names of the variables and the  *)
(* hypotheses of the frame of the lift for a curve multiplicative at p that  *)
(* is not residually modular of a level prime to p, the variables of the     *)
(* DATA of a chain with the minimal level N0 * p.                            *)
(* ========================================================================= *)

(* The names of the variables of the frame among those of the R = T theorem  *)
(* of the strict family (chi after d); the minimal level; the hypotheses of  *)
(* the frame that are not antecedents of that theorem: the curve and the     *)
(* coefficient ring                                                          *)
(* as for the lift of a curve multiplicative at p (FLT/                      *)
(* ml_rt_chain_rungs.ml) with the level N0 * p in the place of N0, and: the  *)
(* curve is not residually modular of a level prime to p without cubes, and  *)
(* is residually modular of level N0 * p.                                    *)

let mljt_names =
  let rec ins l =
    match l with
      "d"::t -> "d"::"chi"::t
    | h::t -> h::ins t
    | [] -> [] in
  ins mljr_frame_names;;

let mljt_n0 = `(N0:num) * p`;;

let mljt_rm_new =
 `~(?N':num. ~(N' = 0) /\ ~((p:num) divides N') /\
             (!q:num. prime q ==> ~(q EXP 3 divides N')) /\
             ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N') /\
  ec_residually_modular_of_level (A1,A2,A3,A4,A6) p ((N0:num) * p)`;;

let mljt_pre = [mljr_curve_mult; mljt_rm_new]
and mljt_post =
  [mljr_link; mljr_smin] @ mljr_chain_clauses @
  [vsubst [mljt_n0,`N0:num`] mljr_ring];;

(* The antecedent of ML_T1_RHO on the representations at the points of the   *)
(* Hecke algebra of (N, sp), for all N and sp with FINITE sp, p IN sp and    *)
(* the primes of N in sp, is mljd_es0b of FLT/ml_rt_chain_data.ml: a         *)
(* theorem under the setting (mlrep_closed_from of FLT/                      *)
(* ml_aut_repchi.ml); every use of it at a pair is by MLJD_INPUT_AT_TAC of   *)
(* that file.                                                                *)

(* ========================================================================= *)
(* Section 4. Terms and tactics for the data of a strict chain over a        *)
(* newform of the minimal level N0 * p (the twin of                          *)
(* MLJD_CHAIN_DATA_OF_NEWFORM of FLT/ml_rt_chain_data.ml for the levels      *)
(* that p divides exactly once): the hypotheses, the objects of a level, the *)
(* first steps of a proof. What differs from that file: the representation   *)
(* of a level is that of MLJS_RHO_STRICT_LEVEL, where "every newform of a    *)
(* point is new at p" is MLSGP_POINT_LEVEL of FLT/ml_aut_cornersignp.ml      *)
(* and its hypothesis "no congruent newform of a level prime to p" is        *)
(* ML_T1_NOLOW_OF_RM at the level NI ix; and two more facts on the system of *)
(* the minimal level at the set Smin: its localized module of the level N0 * *)
(* p is not zero and that of the level N0 is zero (mljt_x1, mljt_x2).        *)
(* ========================================================================= *)

let mljt_x1 =
 `ia_modular_level (l:L ring) ((NI:num->num) ni) Smin (k:K ring) pl
    ((tbI:num->num+int->K) ni)`
and mljt_x2 =
 `~ia_modular_level (l:L ring) ((NI:num->num) ni DIV p) Smin (k:K ring) pl
     ((tbI:num->num+int->K) ni)`;;

(* The hypotheses: those of MLJD_CHAIN_DATA_OF_NEWFORM with the level N0 * p *)
(* of the newform f1 (the first 28, in its order, so that the labels k1 to   *)
(* k28 name the same clauses), and: N0 * p is squarefree; the curve is       *)
(* semistable and not residually modular of a level prime to p without       *)
(* cubes; its bad primes are in Smin or inserted; the primes of Smin other   *)
(* than p divide N0 * p; r is the representation on the p-torsion.           *)

let mljt_nf_hyp =
  let at = vsubst [mljt_n0,`N0:num`] in
  map (fun i -> let h = el i mljd_nf_hyp in
                if mem i [15; 16; 22; 24; 25] then at h else h) (0--27) @
  [`!q. prime q ==> ~(q EXP 2 divides (N0:num) * p)`;
   `ec_semistable_model (A1,A2,A3,A4,A6)`;
   hd(conjuncts mljt_rm_new);
   `!q. prime q /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q
        ==> q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni}`;
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> prime q /\ q divides (N0:num) * p`;
   mljr_link];;

(* The variable e1 of these hypotheses (the embedding of the coefficients of *)
(* the newform f1 in l), not quoted in the text below: its name is that of a *)
(* constant of a file outside the closure of this file.                      *)

let mljt_e1 = mljd_var (freesl mljt_nf_hyp) "e1";;

(* The four clauses of ML_T1_BASE_MODULAR on the system tb of the newform f1 *)
(* (labels of the proof below: tb3, tb4, tb5 the values of tb; k17 the       *)
(* primes of N0 * p are in Smin; k29 N0 * p is squarefree; nsm a prime       *)
(* outside sp is outside Smin).                                              *)

let MLJT_BASE_SYSTEM_TAC : tactic =
  FIRST
   [X_GEN_TAC `l1:num` THEN STRIP_TAC THEN USE_THEN "tb5" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "nsm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN USE_THEN "tb3" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "k17" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN USE_THEN "tb4" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "k17" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
      REAL_ARITH_TAC];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    USE_THEN "k29" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN FIRST_ASSUM ACCEPT_TAC];;

(* The system of the minimal level is not Eisenstein at the set Smin (ne:    *)
(* the system of the curve is not Eisenstein at sp; tbec: tb is the system   *)
(* of the curve outside sp; tn: tbI ni = tb).                                *)

let MLJT_XT4_TAC : tactic =
  USE_THEN "tn" SUBST1_TAC THEN REWRITE_TAC[ml_non_eisenstein] THEN
  X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
  USE_THEN "ne" (MP_TAC o SPEC `m0:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN
  USE_THEN "tbec" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "nsm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ========================================================================= *)
(* Section 5. The base: the newform of the minimal level N0 * p, the twin of *)
(* MLJD_BASE_NEWFORM of FLT/ml_rt_chain_data.ml. The frame gives an          *)
(* eigenform f0 of a level M0 dividing N0 * p with a monomorphism iota of    *)
(* its coefficients into l, congruent to the curve at the good primes. Its   *)
(* newform f1 has a level M1 dividing M0; as there, r is unramified at the   *)
(* primes other than p that do not divide M1 (MLJD_POINT_RESIDUAL), so the   *)
(* primes of N0 divide M1. And p divides M1: otherwise f1 is a newform of a  *)
(* level prime to p dividing N0 * p whose coefficients iota carries to the   *)
(* system of the curve outside the set of the chain, against                 *)
(* ML_T1_NOLOW_OF_RM at the point l of l itself. So M1 = N0 * p.             *)
(* ========================================================================= *)

let mljt_base_labels = map (fun i -> "b" ^ string_of_int i) (1--27);;

let mljt_base_concl =
  let cs = map (fun i -> el i mljt_nf_hyp) [22; 23; 24; 25; 26; 27; 16] in
  let fs = freesl cs in
  list_mk_exists([mljd_var fs "f1"; mljd_var fs "e1"],list_mk_conj cs);;

(* The four facts on the level N0 * p (MLJR_MIN_LEVEL_P of FLT/              *)
(* ml_rt_chain_rungs.ml at the two descriptions of the frame); the bad       *)
(* primes of the curve are in the set of the chain (MLJS_BAD_IN_SP).         *)

let mljt_min_level_p =
  BETA_RULE(ISPECL [`N0:num`; `p:num`; `Smin:num->bool`; mljr_unr]
    MLJR_MIN_LEVEL_P)
and mljt_bad_in_sp =
  BETA_RULE(ISPECL
   [`Smin:num->bool`; `qi:num->num`; `ni:num`; `p:num`; mljr_unr;
    `\q:num. ec_good_prime_for (A1,A2,A3,A4,A6) q`] MLJS_BAD_IN_SP);;

(* Three clauses of "l is a point of itself" (labels of the proof below: b7  *)
(* the residue map, b10 complete, b2 the residue field is finite, ih iota on *)
(* the coefficients outside Smin): l is complete with a finite residue       *)
(* field; the identity reflects units; iota is a homomorphism on the         *)
(* coefficients outside the set of the chain.                                *)

let MLJT_POINT_L_TAC : tactic =
  FIRST
   [EXISTS_TAC `ring_kernel (l:L ring,k:K ring) pl` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
        FIRST_RING_EPIMORPHISM_THEOREM) THEN
      ANTS_TAC THENL
       [USE_THEN "b7" MP_TAC THEN SIMP_TAC[residue_map];
        DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
        FIRST_ASSUM ACCEPT_TAC]];
    GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC
     `{qcoefficient (&1) (f1:complex->complex) l1 | l1 |
       prime l1 /\ ~(l1 divides M1) /\ ~(l1 IN (Smin:num->bool))}` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* ========================================================================= *)
(* Section 6. The clauses of a frame for the data of the strict chain.       *)
(* ========================================================================= *)

(* The first halves |- !q. P q ==> A q of the theorems |- !q. P q ==> A q /\ *)
(* B q of a list.                                                            *)

let mljt_first_halves (ths:thm list) =
  mapfilter (fun th ->
    let _,b = dest_forall(concl th) in
    if is_imp b && is_conj(rand b) then mljd_weaken th
    else failwith "mljt_first_halves") ths;;

(* ========================================================================= *)
(* Section 9. Tools of the assembly of a chain: witnesses for a list of      *)
(* existential quantifiers; a statement at given variables with its inputs   *)
(* assumed; the first occurrences in a list of terms.                        *)
(* ========================================================================= *)

(* |- ?vs. body from th = |- body at the witnesses ws. *)

let mljt_exists_list (vs:term list) (ws:term list) (body:term) (th:thm) =
  let rec go i th =
    if i < 0 then th else
    let pre = zip (fst(chop_list i ws)) (fst(chop_list i vs)) in
    let bi = vsubst pre (list_mk_exists(snd(chop_list (i + 1) vs),body)) in
    go (i - 1) (EXISTS (mk_exists(el i vs,bi),el i ws) th) in
  go (length vs - 1) th;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain_strict_saved_interface;;
type_invention_error := ml_rt_chain_strict_saved_tie;;
