(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE DATA OF A CHAIN OF LEVELS.  *)
(*                                                                           *)
(* A chain is given by a minimal level N0, prime to p and squarefree, and    *)
(* primes qi 0, .., qi (ni - 1) that are inserted with their squares: the    *)
(* levels NI ni = N0 and NI kk = NI (SUC kk) * qi kk EXP 2, over ONE set of  *)
(* primes sp' = Smin UNION {qi j | j < ni} for the Hecke algebras. The R = T *)
(* theorems on universal deformation rings (ML_RT_TOP_FLAT, ML_RT_TOP_ORD:   *)
(* their statements are terms of FLT/ml_rt_chain_texts.ml) take, at          *)
(* every index kk, a system                                                  *)
(* tbI kk of residual eigenvalues, a character thI kk of the Hecke algebra   *)
(* of the level NI kk, a corner realization of the localized cohomology, a   *)
(* representation rT kk over the local Hecke algebra and a point piTI kk of  *)
(* it, with the clauses of one level (the common antecedent, the corner, the *)
(* representation, the point) and the clauses that tie the indices kk and    *)
(* SUC kk, and at the set Smin of the minimal level the system with a        *)
(* character thm. The two theorems of this file give these objects for all   *)
(* indices at once, from the frame of a lift:                                *)
(*                                                                           *)
(*   CHAIN_DATA_FLAT   for a curve good at p (the antecedents 1 to 42 of     *)
(*                     ML_RT_TOP_FLAT with the hypotheses on the curve and   *)
(*                     on the coefficient ring);                             *)
(*   CHAIN_DATA_ORD    for a curve multiplicative at p whose p-torsion is    *)
(*                     flat at p (the antecedents of ML_RT_TOP_ORD that the  *)
(*                     frame supplies).                                      *)
(*                                                                           *)
(* The three antecedents of ML_T1_RHO of FLT/ml_aut_t1.ml on the Galois      *)
(* representations at the points of the Hecke algebras gamma0_hecke_algebra  *)
(* N sp (the representation of a point, "flat at p when p does not divide N" *)
(* and "unipotent on inertia at the primes that divide N once") are theorems *)
(* for all N and all sets sp under the side conditions of that theorem on    *)
(* the pair (MG_ES0_OF_G1_LEVEL, MG_PA_FLAT, MG_ES4_UNIPOTENT_ON_INERTIA_AT, *)
(* taken by mlt1_point_from and mlt1_closed_from of FLT/ml_aut_t1.ml):       *)
(*   !N sp. FINITE sp /\ p IN sp /\ (!q. prime q /\ q divides N ==> q IN sp) *)
(*          ==> (the antecedent at N, sp).                                   *)
(* Every use is at such a pair: (N, sp) of a level and (the level of the     *)
(* newform, Smin).                                                           *)
(*                                                                           *)
(* How the proofs go. Section 8: the frame gives an eigenform congruent to   *)
(* the curve; its newform f1 has level exactly N0, because the residual      *)
(* representation r is ramified at the primes of N0 and the representation   *)
(* of the point of f1 is unramified outside its level (Section 2); the same  *)
(* argument gives the trace of r at EVERY prime outside Smin as the residue  *)
(* of the eigenvalue of f1. The input on the representations at the points   *)
(* speaks of the rings on ONE type (the fractions of the quotients of the    *)
(* local Hecke algebra, as in the theorem behind ML_T1_RHO); a point with    *)
(* values in the coefficient ring itself is carried there by a copy of that  *)
(* ring on this type (MLJD_ES0_TRANSPORT, at the end of Section 1).          *)
(* Section 7: the system tb of f1 (signs at the primes of Smin, 1 at the     *)
(* diamonds), tbI kk = tb but 0 at the inserted primes qi j with kk <= j,    *)
(* the characters thI kk of f1 at the levels NI kk, an auxiliary prime l0 =  *)
(* 1 modulo the top level NI 0; the localized module of the minimal level is *)
(* not 0 (ML_T1_BASE_MODULAR of FLT/ml_rt_chain_base.ml), hence that of      *)
(* every level, by induction downwards (Section 5: the corner of the level   *)
(* above, then MLRSQ_MODULAR_LEVEL_SQ); at every level a corner realization  *)
(* (ML_T1_CORNER), the representation (Section 3: ML_T1_RHO at a level prime *)
(* to p) and the point of f1 (Section 6); the objects become functions of    *)
(* the index by choice. Section 9 finds the clauses used among the           *)
(* conjuncts of the two frames. Sections 1, 2, 3, 5 and 6 are stated for a   *)
(* general minimal level and a general set sp.                               *)
(*                                                                           *)
(* The statements are computed from the theorems they are made of (Section   *)
(* 4), so that they are these texts at the chain. No constant is defined.    *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface of the parser and the flag type_invention_error at its end. *)
(* ========================================================================= *)

(* Loading. Twelve needs lines, each for what the text cites of it (named    *)
(* at the line). The numeral priorities are set before a line so that, in a  *)
(* fresh load, every file of the closure is read under the priorities of a   *)
(* fresh load of the needs line that brings it (or under that order with the *)
(* complex numbers last, where that load has not met them).                  *)

let ml_rt_chain_data_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* For the order of loading only (the text cites no name of this file): the  *)
(* files of its closure are read here.                                       *)
needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/twpresentationflat.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/complexconj.ml";;
needs "FLT/contduality.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/sunit_h3.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/gstail.ml";;
needs "FLT/poitoutate.ml";;
needs "FLT/gsselmer.ml";;
needs "FLT/levelbounds.ml";;
needs "FLT/tamepowers.ml";;
needs "FLT/flatrep_padic.ml";;
needs "FLT/flattangent.ml";;
needs "FLT/ordline.ml";;
needs "FLT/flatordline.ml";;
needs "FLT/valuationtr23.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_type.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* MLRR_RESIDUAL_EQUIV, MLRR_UNRAMIFIED_RESIDUAL, MLRR_FIELD_HOMOMORPHISM_   *)
(* INJECTIVE; through it MLPT_RESIDUE_MAP_EMBEDDING, MLPT_GALOIS_SUBSETS     *)
(* (FLT/ml_p_points.ml), MLPT_POINT_OF_NEWFORM, ML_PT_NEWFORM                *)
(* (FLT/ml_aut_point.ml).                                                    *)
needs "FLT/ml_p_refine_sign.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* ML_AUT_NE, MLDICT_THETA_INT_INL; ml_non_eisenstein (FLT/                  *)
(* ml_aut_defs.ml).                                                          *)
needs "FLT/ml_aut_dict.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* MLRSQ_MODULAR_LEVEL_SQ.                                                   *)
needs "FLT/ml_aut_rungsq.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* MLT1B_POINT_OF_EIGENFORM; through it ML_T1_RHO, ML_T1_RING, MLT1_TTL      *)
(* (FLT/ml_aut_t1.ml).                                                       *)
needs "FLT/ml_aut_t1b.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* ML_T1_CORNER (FLT/ml_aut_t1c.ml).                                         *)
needs "FLT/ml_aut_t1c.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* EC_GALOIS_REP_FROBENIUS_BASE_CHANGE, RING_HOMOMORPHISM_SUBRING_GENERATED_ *)
(* RESTRICT.                                                                 *)
needs "FLT/ml_frame_resrep.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* ML_T1_BASE_MODULAR.                                                       *)
needs "FLT/ml_rt_chain_base.ml";;
type_invention_error := false;;
(* ml_rt_top_flat_text, ml_rt_top_ord_text: the statements of ML_RT_TOP_FLAT *)
(* and ML_RT_TOP_ORD as terms; their antecedents make the frames.            *)
needs "FLT/ml_rt_chain_texts.ml";;
type_invention_error := false;;
(* MG_ES0_OF_G1_LEVEL: a point of a Hecke algebra has a Galois               *)
(* representation.                                                           *)
needs "FLT/mg_es0_of_g1.ml";;
type_invention_error := false;;
(* MG_ES4_UNIPOTENT_ON_INERTIA_AT.                                           *)
needs "FLT/mg_es4_unipotent.ml";;
type_invention_error := false;;
(* MG_PA_FLAT.                                                               *)
needs "FLT/mg_pa_flat.ml";;

let ml_rt_chain_data_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Tools.                                                                    *)
(* ========================================================================= *)

let mljd_var (vs:term list) (s:string) =
  try find (fun x -> fst(dest_var x) = s) vs
  with Failure _ -> failwith ("mljd_var: " ^ s);;

(* A theorem for the (nested) conjunction tm from theorems for its parts.    *)

let mljd_conj_of (tm:term) (ths:thm list) =
  let rec go t =
    try find (fun th -> aconv (concl th) t) ths
    with Failure _ ->
      if is_conj t then let a,b = dest_conj t in CONJ (go a) (go b) else
      let s = string_of_term t in
      let n = String.length s in
      failwith ("mljd_conj_of: no theorem for " ^
                String.sub s 0 (if n < 240 then n else 240)) in
  go tm;;

(* th: |- ?v1 .. vn. c1 /\ .. /\ cm. The witnesses get the given variables   *)
(* and the conjuncts are assumed as they stand.                              *)

let MLJD_CHOOSE_CONJ_TAC (vs:term list) : thm_tactic =
  itlist (fun v ttac -> X_CHOOSE_THEN v ttac) vs
         (MAP_EVERY ASSUME_TAC o CONJUNCTS);;

(* The conjuncts of th are assumed under the given labels.                   *)

let MLJD_LABELS_TAC (labs:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (s,c) -> LABEL_TAC s c) (zip labs (CONJUNCTS th));;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Induction downwards from ni.                                              *)
(* ------------------------------------------------------------------------- *)

let MLJD_DOWN_INDUCT = prove
 (`!(P:num->bool) ni.
        P ni /\ (!kk. kk < ni /\ P (SUC kk) ==> P kk)
        ==> !kk. kk <= ni ==> P kk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d kk. kk + d = ni ==> (P:num->bool) kk` MP_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `kk:num` THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      UNDISCH_TAC `!kk. kk < ni /\ (P:num->bool) (SUC kk) ==> P kk` THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `kk + SUC d = ni` THEN ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `kk + SUC d = ni` THEN ARITH_TAC]];
    DISCH_TAC THEN X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`ni - kk:num`; `kk:num`]) THEN
    UNDISCH_TAC `kk <= ni` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A divisor of a squarefree number that is divisible by all its primes.     *)
(* ------------------------------------------------------------------------- *)

let MLJD_SQUAREFREE_DIVISOR_EQ = prove
 (`!m n. squarefree n /\ m divides n /\
         (!q. prime q /\ q divides n ==> q divides m)
         ==> m = n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC) THEN
  ASM_CASES_TAC `c = 1` THENL [ASM_REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPEC `c:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `squarefree(m * c)` THEN REWRITE_TAC[SQUAREFREE_PRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC DIVIDES_MUL2 THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A chain of levels: NI ni = n0 and NI kk = NI (SUC kk) * qi kk EXP 2 for   *)
(* kk < ni. Existence, divisibility along the chain, the primes.             *)
(* ------------------------------------------------------------------------- *)

let MLJD_LEVELS_EXIST = prove
 (`!n0 (qi:num->num) ni.
        ?NI. NI ni = n0 /\
             !kk. kk < ni ==> NI kk = NI (SUC kk) * qi kk EXP 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`n0:num`; `\(x:num) (i:num). x * (qi:num->num) (ni - SUC i) EXP 2`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\kk. (g:num->num) (ni - kk)` THEN BETA_TAC THEN
  ASM_REWRITE_TAC[SUB_REFL] THEN X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ni - kk = SUC(ni - SUC kk) /\ ni - SUC(ni - SUC kk) = kk`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `kk < ni` THEN ARITH_TAC; ASM_REWRITE_TAC[]]);;

let MLJD_LEVEL_DIVIDES = prove
 (`!(NI:num->num) (qi:num->num) ni.
        (!kk. kk < ni ==> NI kk = NI (SUC kk) * qi kk EXP 2)
        ==> (!kk. kk <= ni ==> NI ni divides NI kk) /\
            (!kk. kk <= ni ==> NI kk divides NI 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "H") THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\kk. (NI:num->num) ni divides NI kk`; `ni:num`]
      MLJD_DOWN_INDUCT) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `kk:num` THEN STRIP_TAC THEN
    USE_THEN "H" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC;
    INDUCT_TAC THEN REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `(NI:num->num) kk` THEN
    CONJ_TAC THENL
     [USE_THEN "H" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
       [UNDISCH_TAC `SUC kk <= ni` THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `SUC kk <= ni` THEN ARITH_TAC]]);;

let MLJD_LEVEL_NZ = prove
 (`!(NI:num->num) (qi:num->num) ni.
        (!kk. kk < ni ==> NI kk = NI (SUC kk) * qi kk EXP 2) /\
        ~(NI ni = 0) /\ (!j. j < ni ==> prime (qi j))
        ==> !kk. kk <= ni ==> ~(NI kk = 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "H") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\kk. ~((NI:num->num) kk = 0)`; `ni:num`]
    MLJD_DOWN_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `kk:num` THEN STRIP_TAC THEN
  USE_THEN "H" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  REWRITE_TAC[ARITH_EQ] THEN MATCH_MP_TAC PRIME_IMP_NZ THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MLJD_LEVEL_PRIMES = prove
 (`!(NI:num->num) (qi:num->num) ni.
        (!kk. kk < ni ==> NI kk = NI (SUC kk) * qi kk EXP 2) /\
        (!j. j < ni ==> prime (qi j))
        ==> !kk. kk <= ni
                 ==> !q. prime q /\ q divides NI kk
                         ==> q divides NI ni \/
                             ?j. kk <= j /\ j < ni /\ q = qi j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "H") (LABEL_TAC "Q")) THEN
  MP_TAC(ISPECL
   [`\kk. !q. prime q /\ q divides (NI:num->num) kk
              ==> q divides NI ni \/
                  ?j. kk <= j /\ j < ni /\ q = (qi:num->num) j`;
    `ni:num`] MLJD_DOWN_INDUCT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `kk:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IH")) THEN
  X_GEN_TAC `q:num` THEN
  USE_THEN "H" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `(NI:num->num) (SUC kk)`;
                `(qi:num->num) kk EXP 2`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [USE_THEN "IH" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC kk <= j` THEN ARITH_TAC;
    DISJ2_TAC THEN EXISTS_TAC `kk:num` THEN ASM_REWRITE_TAC[LE_REFL] THEN
    MP_TAC(SPECL [`2`; `q:num`; `(qi:num->num) kk`] PRIME_DIVEXP) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "Q" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* An inertia element at an odd prime p that does not act trivially on the   *)
(* p-th roots of unity (QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER at the       *)
(* exponent 1 and the unit 2).                                               *)
(* ------------------------------------------------------------------------- *)

let MLJD_INERTIA_AT_P = prove
 (`!(k:A ring) p.
        qbar_setting k /\ prime p /\ ~(p = 2)
        ==> !v m. valuation_lies_over k (v,m) p
                  ==> ?g a. g IN group_carrier
                                  (inertia_group(subfield_generated k {},k) I
                                     (subring_generated k v) m) /\
                            (!x. x IN ring_carrier k /\
                                 ring_pow k x p = ring_1 k
                                 ==> g x = ring_pow k x a) /\
                            ~((a == 1) (mod p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QBAR_SETTING_ALGEBRAIC] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 < p` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `1`;
                 `&2:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_REWRITE_TAC[EXP_1; NUM_OF_INT_OF_NUM] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; GSYM num_coprime] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    ASM_REWRITE_TAC[ARITH_LE] THEN
    MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`g:A->A`; `2`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONG] THEN
  SUBGOAL_THEN `2 MOD p = 2 /\ 1 MOD p = 1`
   (fun th -> REWRITE_TAC[th; ARITH_EQ]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The set of primes of a chain is finite. The residue characteristic is     *)
(* not a unit.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLJD_FINITE_INSERTED = prove
 (`!(Smin:num->bool) (qi:num->num) ni.
        FINITE Smin ==> FINITE (Smin UNION {qi j | j | j < ni})`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
  SUBGOAL_THEN `{(qi:num->num) j | j | j < ni} = IMAGE qi {j | j < ni}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT]]);;

let MLJD_RESIDUE_CHAR_NONUNIT = prove
 (`!(l:L ring) (k:K ring) pl p.
        residue_map (l,k) pl /\ ring_char k = p
        ==> ring_of_num l p IN ring_kernel (l,k) pl /\
            ~ring_unit l (ring_of_num l p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,k:K ring) pl` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l:L ring,k:K ring) pl` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pl:L->K) (ring_of_num l p) = ring_0 k` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM];
    ASM_MESON_TAC[RESIDUE_MAP_UNIT; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The representation r on the p-torsion of a curve over the rationals,      *)
(* with coefficients in a field k of characteristic p: trace and determinant *)
(* at a Frobenius element at a good prime other than p                       *)
(* (EC_GALOIS_REP_FROBENIUS_BASE_CHANGE of FLT/ml_frame_resrep.ml).          *)
(* ------------------------------------------------------------------------- *)

let MLJD_EC_FROBENIUS = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p A1 A2 A3 A4 A6.
        qbar_setting qb /\ prime p /\ ring_char k = p /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (?(P0:(A#A)option) (Q0:(A#A)option).
            ec_torsion_basis
             (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
              ring_of_int qb A4,ring_of_int qb A6) p (P0,Q0) /\
            !t. t IN group_carrier
                      (galois_group(subfield_generated qb {},qb) I)
                ==> r t =
                    ring_matrix_map (ring_of_int k)
                     (ec_galois_rep
                       (qb,ring_of_int qb A1,ring_of_int qb A2,
                        ring_of_int qb A3,ring_of_int qb A4,
                        ring_of_int qb A6) p (P0,Q0) t))
        ==> !q v m f.
               prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\ ~(q = p) /\
               valuation_lies_over qb (v,m) q /\
               is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
               ==> ring_matrix_trace k (r f) =
                   ring_of_int k (ec_ap (A1,A2,A3,A4,A6) q) /\
                   ring_matrix_det k (r f) = ring_of_num k q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting; ec_good_prime_for] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ec_ap] THEN
  MATCH_MP_TAC EC_GALOIS_REP_FROBENIUS_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  ASM_SIMP_TAC[DIVIDES_REFL; PRIME_IMP_NZ; DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* A copy of a complete discrete valuation ring on another type. The input   *)
(* on the representations at the points of a Hecke algebra (the antecedent   *)
(* of ML_T1_RHO, from HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_LOCAL_CONDITIONS) *)
(* speaks of the points with values in rings on ONE type, that of the        *)
(* fractions of the quotients of the local Hecke algebra over O. A point     *)
(* with values in O itself is carried there: O has an isomorphic copy on     *)
(* every type into which its type injects (ISOMORPHIC_SUBCOPY_OF_RING), and  *)
(* the type of O injects into that type (singletons and pairs).              *)
(* ------------------------------------------------------------------------- *)

let MLJD_INJ_SING = prove
 (`(?f:A->B. !x y. f x = f y ==> x = y)
   ==> (?f:A->B->bool. !x y. f x = f y ==> x = y)`,
  DISCH_THEN(X_CHOOSE_TAC `f:A->B`) THEN
  EXISTS_TAC `\x:A. {(f:A->B) x}` THEN BETA_TAC THEN
  REWRITE_TAC[SET_RULE `{a:B} = {b} <=> a = b`] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let MLJD_INJ_PAIR = prove
 (`(?f:A->B. !x y. f x = f y ==> x = y)
   ==> (?f:A->B#B. !x y. f x = f y ==> x = y)`,
  DISCH_THEN(X_CHOOSE_TAC `f:A->B`) THEN
  EXISTS_TAC `\x:A. (f:A->B) x,f x` THEN BETA_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN FIRST_ASSUM ACCEPT_TAC);;

let MLJD_INJ_BASE = prove
 (`?f:B->B#D->int. !x y. f x = f y ==> x = y`,
  EXISTS_TAC `\(b:B) (t:B#D). if FST t = b then (&1:int) else &0` THEN
  BETA_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(x:B),(@d:D. T)`) THEN
  REWRITE_TAC[FST] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The type of O injects into the type of the rings of the points.           *)

let MLJD_INJ_POINT_TYPE =
  (MATCH_MP MLJD_INJ_SING o MATCH_MP MLJD_INJ_PAIR o MATCH_MP MLJD_INJ_SING o
   MATCH_MP MLJD_INJ_SING o MATCH_MP MLJD_INJ_PAIR o MATCH_MP MLJD_INJ_SING)
  MLJD_INJ_BASE;;

(* The input at the points with values in rings on the type P gives its      *)
(* conclusion at a point with values in a complete discrete valuation ring O *)
(* on a type that injects into P (without the two clauses on hh that are not *)
(* used below).                                                              *)

let MLJD_ES0_TRANSPORT = prove
 (`!(k:Q ring) (ha:H ring) (tt:num->H) mm (sp:num->bool) lam
    (O:B ring) (kf:K ring) pl al chi.
     (!(a:P ring) j al chi.
         DVR a /\ maximal_ideal a j /\ adically_complete a j /\
         FINITE (ring_carrier (quotient_ring a j)) /\ ring_char a = 0 /\
         ring_of_num a lam IN j /\
         ring_homomorphism (ha,a) chi /\ (!p. al p = chi (tt p))
         ==> ?(b:C ring) hh jb (rb:(Q->Q)->C^2^2).
               ring_homomorphism (a,b) hh /\
               (!x. x IN ring_carrier a /\ hh x = ring_0 b
                    ==> x = ring_0 a) /\
               (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                    ==> ring_unit a x) /\
               finite_algebra (a,b) hh /\
               DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
               FINITE (ring_carrier (quotient_ring b jb)) /\
               ring_char b = 0 /\
               galois_rep_adic (subfield_generated k {},k) I b jb rb /\
               (!p v m f.
                    prime p /\ ~(p divides mm) /\ ~(p IN sp) /\
                    valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I (v,m) p f
                    ==> ring_matrix_trace b (rb f) = hh (al p) /\
                        ring_matrix_det b (rb f) = ring_of_num b p) /\
               (!p. prime p /\ ~(p divides mm) /\ ~(p = lam)
                    ==> galois_rep_unramified_at (subfield_generated k {},k)
                          I (general_linear_group b) rb p)) /\
     (?gg:B->P. !x y. gg x = gg y ==> x = y) /\
     DVR O /\ residue_map (O,kf) pl /\
     adically_complete O (ring_kernel (O,kf) pl) /\
     FINITE (ring_carrier kf) /\ ring_char O = 0 /\
     ring_of_num O lam IN ring_kernel (O,kf) pl /\
     ring_homomorphism (ha,O) chi /\ (!p. al p = chi (tt p))
     ==> ?(b:C ring) hh jb (rb:(Q->Q)->C^2^2).
           ring_homomorphism (O,b) hh /\
           (!x. x IN ring_carrier O /\ ring_unit b (hh x) ==> ring_unit O x) /\
           DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
           FINITE (ring_carrier (quotient_ring b jb)) /\
           ring_char b = 0 /\
           galois_rep_adic (subfield_generated k {},k) I b jb rb /\
           (!p v m f.
                prime p /\ ~(p divides mm) /\ ~(p IN sp) /\
                valuation_lies_over k (v,m) p /\
                is_frobenius_at (subfield_generated k {},k) I (v,m) p f
                ==> ring_matrix_trace b (rb f) = hh (al p) /\
                    ring_matrix_det b (rb f) = ring_of_num b p) /\
           (!p. prime p /\ ~(p divides mm) /\ ~(p = lam)
                ==> galois_rep_unramified_at (subfield_generated k {},k)
                      I (general_linear_group b) rb p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "es0") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `gg:B->P`) STRIP_ASSUME_TAC) THEN
  (* the copy a of O on the type P, with the isomorphisms fw, bw *)
  SUBGOAL_THEN `ring_carrier (O:B ring) <=_c (:P)` MP_TAC THENL
   [REWRITE_TAC[le_c; IN_UNIV] THEN EXISTS_TAC `gg:B->P` THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!x y. (gg:B->P) x = gg y ==> x = y` THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_SUBCOPY_OF_RING) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:P ring` (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  GEN_REWRITE_TAC LAND_CONV [isomorphic_ring] THEN
  DISCH_THEN(X_CHOOSE_THEN `fw:B->P` (fun th ->
    ASSUME_TAC th THEN MP_TAC th)) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_isomorphism] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:P->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier (O:B ring) ==> (fw:B->P) x IN ring_carrier a) /\
    (!y. y IN ring_carrier (a:P ring) ==> (bw:P->B) y IN ring_carrier O)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `O:B ring`; EXISTS_TAC `a:P ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `DVR (a:P ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_RING_DVR) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (a:P ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_RING_CHAR) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `residue_map (a:P ring,kf:K ring) (pl o (bw:P->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`O:B ring`; `a:P ring`; `kf:K ring`; `pl:B->K`; `(pl:B->K) o (bw:P->B)`;
      `fw:B->P`] RESIDUE_MAP_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (a:P ring) (ring_kernel (a,kf:K ring) (pl o (bw:P->B))) /\
    maximal_ideal (O:B ring) (ring_kernel (O,kf) pl)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adically_complete (a:P ring) (ring_kernel (a,kf:K ring) (pl o (bw:P->B)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_kernel (a:P ring,kf:K ring) (pl o (bw:P->B)) =
      IMAGE (fw:B->P) (ring_kernel (O,kf) pl)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; ring_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `y:P` THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `(bw:P->B) y` THEN ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `x:B`
         (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC ADICALLY_COMPLETE_ISOMORPHIC_IMAGE THEN
      EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier
      (quotient_ring (a:P ring) (ring_kernel (a,kf:K ring) (pl o (bw:P->B)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:P ring`; `kf:K ring`; `(pl:B->K) o (bw:P->B)`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `residue_map (a:P ring,kf:K ring) (pl o (bw:P->B))` THEN
      SIMP_TAC[residue_map];
      DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (a:P ring) lam IN ring_kernel (a,kf:K ring) (pl o (bw:P->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM; o_THM; RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (a:P ring,O:B ring) bw`)] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf:K ring) pl` THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (ha:H ring,a:P ring) (fw o (chi:H->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `O:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the input at the copy, and its conclusion read at O *)
  REMOVE_THEN "es0" (MP_TAC o SPECL
   [`a:P ring`; `ring_kernel (a:P ring,kf:K ring) (pl o (bw:P->B))`;
    `\q:num. (fw:B->P) (al q)`; `(fw:B->P) o (chi:H->B)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C ring` (X_CHOOSE_THEN `hh:P->C`
   (X_CHOOSE_THEN `jb:C->bool` (X_CHOOSE_THEN `rb:(Q->Q)->C^2^2`
     (MLJD_LABELS_TAC ["b1"; "b2"; "b3"; "b4"; "b5"; "b6"; "b7"; "b8"; "b9";
                       "b10"; "trb"; "unb"]))))) THEN
  MAP_EVERY EXISTS_TAC
   [`b:C ring`; `(hh:P->C) o (fw:B->P)`; `jb:C->bool`;
    `rb:(Q->Q)->C^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `a:P ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `a:P ring`; `fw:B->P`; `x:B`]
      RING_UNIT_ISOMORPHIC_IMAGE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "b3" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`q:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    DISCH_TAC THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`q:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[o_THM]];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 2. The residual representation at a point of a Hecke algebra.     *)
(*                                                                           *)
(* MLJD_POINT_RESIDUAL. Let rbar be an absolutely irreducible residual       *)
(* representation over the residue field kf of a complete discrete valuation *)
(* ring O, f0 a normalized eigenform of level N and e a homomorphism of the  *)
(* ring of its coefficients at the primes outside sp into O, such that at    *)
(* the Frobenius elements at the primes outside a finite set sx and outside  *)
(* sp the trace of rbar is pl (e (a_l)) and the determinant is l. Then rbar  *)
(* is unramified at the primes other than lam that do not divide N, and the  *)
(* same trace and determinant hold at EVERY prime outside sp. The input is   *)
(* the antecedent on the representations at the points of the Hecke algebra  *)
(* of ML_T1_RHO (FLT/ml_aut_t1.ml), at the level N and the set sp: the       *)
(* point of f0 has a representation rb with the traces e (a_l), unramified   *)
(* outside N lam; its reduction is equivalent to rbar (MLRR_RESIDUAL_EQUIV,  *)
(* MLRR_UNRAMIFIED_RESIDUAL of FLT/ml_p_refine_sign.ml).                     *)
(* ========================================================================= *)

let mljd_rho_raw_ants =
  conjuncts(lhand(snd(strip_forall(concl ML_T1_RHO))));;

let mljd_point_residual_tm =
  let body =
   `qbar_setting (k:Q ring) /\ prime lam /\
    residual_galois_rep (subfield_generated k {},k) I (kf:K ring)
      (rbar:(Q->Q)->K^2^2) /\
    galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
      rbar /\
    DVR (O:B ring) /\ residue_map (O,kf) pl /\
    adically_complete O (ring_kernel (O,kf) pl) /\
    FINITE (ring_carrier kf) /\ ring_char O = 0 /\ ring_char kf = lam /\
    ~(N = 0) /\ FINITE (sp:num->bool) /\
    (!q. prime q /\ q divides N ==> q IN sp) /\
    gamma0_normalized_eigenform N 2 f0 /\
    ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides N) /\ ~(l IN sp)},
      O) e /\
    FINITE (sx:num->bool) /\
    (!l v m sg.
        prime l /\ ~(l IN sx) /\ ~(l IN sp) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
        ==> ring_matrix_trace kf (rbar sg) = pl (e (qcoefficient (&1) f0 l)) /\
            ring_matrix_det kf (rbar sg) = ring_of_num kf l)
    ==> (!q. prime q /\ ~(q divides N) /\ ~(q = lam)
             ==> galois_rep_unramified_at (subfield_generated k {},k) I
                   (general_linear_group kf) rbar q) /\
        (!q v m sg.
            prime q /\ ~(q IN sp) /\
            valuation_lies_over k (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
            ==> ring_matrix_trace kf (rbar sg) =
                pl (e (qcoefficient (&1) f0 q)) /\
                ring_matrix_det kf (rbar sg) = ring_of_num kf q)` in
  let tm = mk_imp(el 26 mljd_rho_raw_ants,body) in
  list_mk_forall
   (map (mljd_var (frees tm))
        ["k"; "lam"; "kf"; "rbar"; "O"; "pl"; "N"; "sp"; "f0"; "e"; "sx"],
    tm);;

(* The membership of a coefficient in the domain of e.                       *)

let MLJD_COEFF_IN_CARRIER = prove
 (`!(O:B ring) (e:complex->B) (f0:complex->complex) N (sp:num->bool) q.
        ring_homomorphism
         (subring_generated complex_ring
           {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides N) /\
            ~(l IN sp)},
          O) e /\
        prime q /\ ~(q divides N) /\ ~(q IN sp)
        ==> e (qcoefficient (&1) f0 q) IN ring_carrier O`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC
   `subring_generated complex_ring
     {qcoefficient (&1) (f0:complex->complex) l | l |
      prime l /\ ~(l divides N) /\ ~(l IN sp)}` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* MLJD_ES0_TRANSPORT at the type of the rings of the points in that         *)
(* antecedent: the type of O injects into it (MLJD_INJ_POINT_TYPE).          *)

let mljd_pt_transport =
  let vs,_ = strip_forall(el 26 mljd_rho_raw_ants) in
  let ty = hd(snd(dest_type(type_of(hd vs)))) in
  let th = INST_TYPE [ty,`:P`] MLJD_ES0_TRANSPORT
  and inj = INST_TYPE [`:(complex->complex)->complex->complex`,`:D`]
              MLJD_INJ_POINT_TYPE in
  let ws,bod = strip_forall(concl th) in
  let es,rest = dest_conj(lhand bod) in
  let hy = ASSUME(mk_conj(es,rand rest)) in
  GENL ws (DISCH (concl hy)
    (MP (SPECL ws th)
        (CONJ (CONJUNCT1 hy) (CONJ inj (CONJUNCT2 hy)))));;

let MLJD_POINT_RESIDUAL = prove
 (mljd_point_residual_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "es0") THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "trk" (last(CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (O:B ring,kf:K ring) pl /\ ring_epimorphism (O,kf) pl`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (O:B ring,kf:K ring) pl` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal (O:B ring) (ring_kernel (O,kf:K ring) pl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier
      (quotient_ring (O:B ring) (ring_kernel (O,kf:K ring) pl)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `lam:num`]
    MLJD_RESIDUE_CHAR_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the point of f0 in the Hecke algebra of level N, its representation *)
  MP_TAC(ISPECL
   [`N:num`; `N:num`; `sp:num->bool`; `O:B ring`; `f0:complex->complex`;
    `e:complex->B`] MLPT_POINT_OF_NEWFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((complex->complex)->complex->complex)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))) THEN
  (* the input at this point: through a copy of O on the type of its rings *)
  MP_TAC(ISPECL
   [`k:Q ring`; `gamma0_hecke_algebra N sp`; `mlt1_ttl N sp`; `N:num`;
    `sp:num->bool`; `lam:num`; `O:B ring`; `kf:K ring`; `pl:B->K`;
    `\q:num. (x:((complex->complex)->complex->complex)->B)
             (mlt1_ttl N sp q)`;
    `x:((complex->complex)->complex->complex)->B`] mljd_pt_transport) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[] THEN NO_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "es0" (K ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C ring` (X_CHOOSE_THEN `hh:B->C`
   (X_CHOOSE_THEN `jb:C->bool` (X_CHOOSE_THEN `rb:(Q->Q)->C^2^2`
     (MLJD_LABELS_TAC ["b1"; "b3"; "b5"; "b6"; "b7"; "b8"; "b9";
                       "b10"; "trb"; "unb"]))))) THEN
  USE_THEN "b10" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `local_ring (b:C ring)` ASSUME_TAC THENL
   [USE_THEN "b5" MP_TAC THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (b:C ring) jb` ASSUME_TAC THENL
   [USE_THEN "b6" (ACCEPT_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:C ring,quotient_ring b jb) (ring_coset b jb) /\
    field (quotient_ring (b:C ring) jb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `kf:K ring`; `pl:B->K`; `b:C ring`; `jb:C->bool`;
    `hh:B->C`] MLPT_RESIDUE_MAP_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:K->C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "e2h") (K ALL_TAC)))) THEN
  (* the coefficient a_q in O, for a prime q outside sp *)
  SUBGOAL_THEN
   `!q. prime q /\ ~(q IN sp)
        ==> ~(q divides N) /\
            (e:complex->B) (qcoefficient (&1) f0 q) IN ring_carrier O /\
            (x:((complex->complex)->complex->complex)->B)
              (mlt1_ttl N sp q) = e (qcoefficient (&1) f0 q)`
  (LABEL_TAC "aq") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((q:num) divides N)` ASSUME_TAC THENL
     [UNDISCH_TAC `!q. prime q /\ q divides N ==> q IN (sp:num->bool)` THEN
      DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLJD_COEFF_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `sp:num->bool`] THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MLT1_TTL]];
    ALL_TAC] THEN
  (* rb and rbar after reduction, at the Frobenius elements outside sx, sp *)
  SUBGOAL_THEN
   `!l v m sg.
        prime l /\ ~(l IN sx UNION sp UNION {l | l divides N}) /\
        valuation_lies_over (k:Q ring) (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
        ==> ring_coset (b:C ring) jb
              (ring_matrix_trace b ((rb:(Q->Q)->C^2^2) sg)) =
            (em:K->C->bool)
              (ring_matrix_trace (kf:K ring) ((rbar:(Q->Q)->K^2^2) sg)) /\
            ring_coset b jb (ring_matrix_det b (rb sg)) =
            em (ring_matrix_det kf (rbar sg))`
  (LABEL_TAC "cmp") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `t:Q->Q`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`l:num`; `v:Q->bool`; `m:Q->bool`; `t:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "trk" (MP_TAC o SPECL
     [`l:num`; `v:Q->bool`; `m:Q->bool`; `t:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    BETA_TAC THEN USE_THEN "aq" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(kf:K ring,quotient_ring (b:C ring) jb)
          (em:K->C->bool)`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(b:C ring,quotient_ring b jb) (ring_coset b jb)`)]
    THEN CONV_TAC SYM_CONV THEN USE_THEN "e2h" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (sx UNION sp UNION {l:num | l divides N})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN MATCH_MP_TAC FINITE_DIVISORS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:Q ring`; `b:C ring`; `jb:C->bool`; `rb:(Q->Q)->C^2^2`;
      `kf:K ring`; `rbar:(Q->Q)->K^2^2`; `em:K->C->bool`;
      `sx UNION sp UNION {l:num | l divides N}`]
     MLRR_UNRAMIFIED_RESIDUAL) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "unb" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
  STRIP_TAC THEN USE_THEN "aq" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(sg:Q->Q) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `m:Q->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (kf:K ring) ((rbar:(Q->Q)->K^2^2) sg) /\
    ring_matrix (b:C ring) ((rb:(Q->Q)->C^2^2) sg)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:Q->Q)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `b:C ring`; `jb:C->bool`; `rb:(Q->Q)->C^2^2`; `kf:K ring`;
    `rbar:(Q->Q)->K^2^2`; `em:K->C->bool`;
    `sx UNION sp UNION {l:num | l divides N}`] MLRR_RESIDUAL_EQUIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`; `b:C ring`;
    `jb:C->bool`; `rb:(Q->Q)->C^2^2`] GALOIS_REP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[residual_galois_rep] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
    `quotient_ring (b:C ring) jb`;
    `\s:Q->Q. ring_matrix_map (ring_coset (b:C ring) jb)
                ((rb:(Q->Q)->C^2^2) s)`;
    `\s:Q->Q. ring_matrix_map (em:K->C->bool) ((rbar:(Q->Q)->K^2^2) s)`;
    `sg:Q->Q`] GALOIS_REP_EQUIV_CHARPOLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (b:C ring) jb`;
                 `em:K->C->bool`; `(rbar:(Q->Q)->K^2^2) sg`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (b:C ring) jb`;
                 `em:K->C->bool`; `(rbar:(Q->Q)->K^2^2) sg`]
    RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL [`b:C ring`; `quotient_ring (b:C ring) jb`;
                 `ring_coset (b:C ring) jb`; `(rb:(Q->Q)->C^2^2) sg`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`b:C ring`; `quotient_ring (b:C ring) jb`;
                 `ring_coset (b:C ring) jb`; `(rb:(Q->Q)->C^2^2) sg`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  USE_THEN "trb" (MP_TAC o SPECL
   [`q:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "e2h" (MP_TAC o SPEC `(e:complex->B) (qcoefficient (&1) f0 q)`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
    `ring_homomorphism(b:C ring,quotient_ring b jb) (ring_coset b jb)`)] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
    `ring_homomorphism(kf:K ring,quotient_ring (b:C ring) jb)
       (em:K->C->bool)`))] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`kf:K ring`; `quotient_ring (b:C ring) jb`; `em:K->C->bool`]
   MLRR_FIELD_HOMOMORPHISM_INJECTIVE) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_OF_NUM; RING_MATRIX_DET] THEN
  REWRITE_TAC[ring_matrix_trace; RING_SUM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 3. The representation over the Hecke ring of a level prime to     *)
(* lam.                                                                      *)
(*                                                                           *)
(* MLJD_RHO_PRIME_TO_LAM: the conclusion of ML_T1_RHO (FLT/ml_aut_t1.ml)     *)
(* at a level N that lam does not divide. Of the antecedents of ML_T1_RHO    *)
(* the three on the representations at the points of the Hecke algebra       *)
(* (the representation of a point; unipotent on inertia at the primes that   *)
(* divide N once; flat at lam) are theorems at the pair (N, sp), the rings   *)
(* of the representations on num->P; the two at a level divisible by         *)
(* lam are void; the complex conjugation comes from the oddness of rbar      *)
(* (QBAR_COMPLEX_CONJUGATION), the roots of unity from LTD_PRIME_POWER_ROOTS,*)
(* the inertia element from MLJD_INERTIA_AT_P; the algebra with U_lam of the *)
(* statement is taken to be the Hecke algebra itself.                        *)
(* ========================================================================= *)

let mljd_rho_prime_tm =
  let vs,body = strip_forall(concl ML_T1_RHO) in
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
    ~(lam divides N) /\
    (!q v m f.
        prime q /\ ~(q IN sp) /\ valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace kf (rbar f) =
            theta (heckerest N (hecke q 2)) /\
            ring_matrix_det kf (rbar f) = ring_of_num kf q)` in
  let hyps = conjuncts typed in
  let tm = mk_imp(list_mk_conj hyps,rand body) in
  list_mk_forall
   (map (mljd_var (frees tm))
        ["N"; "sp"; "k"; "O"; "kf"; "pl"; "theta"; "rbar"; "lam"],tm);;

let MLJD_RHO_PRIME_TO_LAM = prove
 (mljd_rho_prime_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let pool = CONJUNCTS th in
    MAP_EVERY (fun (pth,i) ->
        ASSUME_TAC (mlt1_point_from pth pool (el i mljd_rho_raw_ants)))
      [MG_ES0_OF_G1_LEVEL,26; MG_ES4_UNIPOTENT_ON_INERTIA_AT,28;
       MG_PA_FLAT,29] THEN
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
  DISCH_THEN(X_CHOOSE_THEN `cc:Q->Q` (X_CHOOSE_THEN `ec:Q->complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_det (kf:K ring) ((rbar:(Q->Q)->K^2^2) cc) =
    ring_neg kf (ring_1 kf)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_odd (subfield_generated k {},k) I (kf:K ring)
        (rbar:(Q->Q)->K^2^2)` THEN
    REWRITE_TAC[galois_rep_odd] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the roots of unity, lam in the kernel, the inertia element, lam^2 *)
  MP_TAC(ISPECL [`k:Q ring`; `lam:num`] LTD_PRIME_POWER_ROOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `lam:num`]
    MLJD_RESIDUE_CHAR_NONUNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:Q ring`; `lam:num`] MLJD_INERTIA_AT_P) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `~(lam EXP 2 divides N)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((lam:num) divides N)` THEN
    REWRITE_TAC[CONTRAPOS_THM; EXP_2] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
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
  MP_TAC(INST_TYPE (mlt1_text_tyin (el 26 mljd_rho_raw_ants)) (ISPECL
   [`N:num`; `sp:num->bool`; `k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`;
    `theta:((complex->complex)->complex->complex)->K`;
    `gamma0_hecke_algebra N sp`;
    `\t:(complex->complex)->complex->complex. t`;
    `ring_0 (gamma0_hecke_algebra N sp)`;
    `rbar:(Q->Q)->K^2^2`; `lam:num`; `cc:Q->Q`] ML_T1_RHO)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC RING_HOMOMORPHISM_ID;
      MATCH_ACCEPT_TAC RING_0;
      ASM_REWRITE_TAC[] THEN NO_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 4. The terms of a chain: the clauses of one level and of one      *)
(* rung in the letters of the R = T theorems, from the statements of         *)
(* MLRSQ_MODULAR_LEVEL_SQ (FLT/ml_aut_rungsq.ml) and ML_T1_RHO.              *)
(* The letters: qb the algebraic closure of the rationals, l the coefficient *)
(* ring with the residue map pl onto k, r the residual representation, p the *)
(* residue characteristic; N the level, sp the set of primes of the Hecke    *)
(* algebras, theta the residual character, thetabar the system of its values *)
(* at the generators, l0 an auxiliary prime, (eT, bT, n, es, ms, i0, pik, e) *)
(* a corner realization, rT the representation over the local Hecke algebra, *)
(* piT a point of it over l. For a chain: the levels NI kk (NI ni the        *)
(* minimal level, NI kk = NI (SUC kk) * qi kk EXP 2), and the letters of the *)
(* level of index kk as functions of kk.                                     *)
(* ========================================================================= *)

let mljd_sq_th =
  let th = INST_TYPE [`:L`,`:R`] MLRSQ_MODULAR_LEVEL_SQ in
  let vs,_ = strip_forall(concl th) in
  SPECL (map (fun x -> match fst(dest_var x) with
                         "O" -> `l:L ring`
                       | "q" -> `(qi:num->num) kk`
                       | _ -> x) vs) th;;

let mljd_fv = mljd_var (frees(concl mljd_sq_th));;

let mljd_sq_ants = conjuncts(lhand(concl mljd_sq_th));;

let mljd_b_ant0 = fst(chop_list 17 mljd_sq_ants)
and mljd_b_link10 = fst(chop_list 10 (snd(chop_list 17 mljd_sq_ants)))
and mljd_b_corner = snd(chop_list 27 mljd_sq_ants);;

if length mljd_b_corner <> 19 then failwith "mljd: the corner clauses"
else ();;

(* The clauses of the representation: the conclusion of ML_T1_RHO in the     *)
(* letters of the chain; its three antecedents on the points are theorems    *)
(* under the setting (the first, closed over the levels and sets: below).    *)

let mljd_rho_th =
  let vs0,_ = strip_forall(concl ML_T1_RHO) in
  let ty s = hd(snd(dest_type(type_of(mljd_var vs0 s)))) in
  let hat = `:(complex->complex)->complex->complex` in
  let th = INST_TYPE [`:A`,ty "k"; `:L`,ty "O"; hat,ty "HA'"] ML_T1_RHO in
  let vs,_ = strip_forall(concl th) in
  SPECL (map (fun x -> match fst(dest_var x) with
              "k" -> `qb:A ring`
            | "O" -> `l:L ring`
            | "kf" -> `k:K ring`
            | "rbar" -> `r:(A->A)->K^2^2`
            | "lam" -> `p:num`
            | "HA'" -> `gamma0_hecke_algebra N sp`
            | "inc" -> `\t:(complex->complex)->complex->complex. t`
            | "Ulam" -> `ring_0 (gamma0_hecke_algebra N sp)`
            | _ -> x) vs) th;;

let mljd_rho_ants = conjuncts(lhand(concl mljd_rho_th));;

let mljd_rT,mljd_b_rho =
  let rT,cb = dest_exists(rand(concl mljd_rho_th)) in rT,conjuncts cb;;

(* The text on the representations at the points of the Hecke algebras (the  *)
(* antecedent 27 of ML_T1_RHO), for all levels N and all sets sp UNDER THE   *)
(* SIDE CONDITIONS of ML_T1_RHO on the pair (its antecedents 13, 14, 15: sp  *)
(* is finite, holds p and the primes of N; without them the text asks too    *)
(* much): !N sp. cond ==>                                                    *)
(* text. (The two other texts of ML_T1_RHO on the points, "unipotent on      *)
(* inertia" and "flat at p", are read at a pair only: Section 3.)            *)

let mljd_es_cond =
  list_mk_conj (map (fun i -> el (i - 1) mljd_rho_ants) [13; 14; 15]);;

if not(aconv mljd_es_cond
     `FINITE (sp:num->bool) /\ p IN sp /\
      (!q. prime q /\ q divides N ==> q IN sp)`)
then failwith "mljd: the side conditions of the inputs" else ();;

let mljd_es0b =
  list_mk_forall([mljd_fv "N"; mljd_fv "sp"],
                 mk_imp(mljd_es_cond,el 26 mljd_rho_ants));;

(* A use of such an input at a pair: th |- !N sp. cond ==> text, the pair    *)
(* [N; sp], and theorems among which the three side conditions at the pair   *)
(* are found; the result is the text at the pair.                            *)

let mljd_input_at (th:thm) (pair:term list) (facts:thm list) =
  let th1 = SPECL pair th in
  MP th1 (mljd_conj_of (lhand(concl th1)) facts);;

(* The same for an input that is an assumption with a label, the three side  *)
(* conditions being among the assumptions.                                   *)

let MLJD_INPUT_AT_TAC (lab:string) (pair:term list) (ttac:thm_tactic)
    : tactic =
  fun (asl,w) ->
    USE_THEN lab (fun th ->
      ttac (mljd_input_at th pair (map snd asl))) (asl,w);;

(* The local Hecke algebra of the level N, its structure map and the map of  *)
(* the Hecke algebra into it; a point piT.                                   *)

let mljd_th_n =
 `hecke_local_algebra (l:L ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
    (theta:((complex->complex)->complex->complex)->K)`
and mljd_ht_n =
 `hecke_local_structure (l:L ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
    (theta:((complex->complex)->complex->complex)->K)`
and mljd_pj_n =
 `hecke_local_projection (l:L ring) (gamma0_hecke_algebra N sp) (k:K ring)
    pl (theta:((complex->complex)->complex->complex)->K)`
and mljd_ha_n = `gamma0_hecke_algebra N sp`;;

let mljd_ty_th = hd(snd(dest_type(type_of mljd_th_n)));;

let mljd_piT = mk_var("piT",mk_fun_ty mljd_ty_th `:L`);;
let mljd_piT' = mk_var("piT'",mk_fun_ty mljd_ty_th `:L`);;
let mljd_theta' = mk_var("theta'",type_of(mljd_fv "theta"));;

let mljd_b_pt =
  let tpl = inst [mljd_ty_th,`:T`]
   `ring_homomorphism ((a:T ring),(l:L ring)) (x:T->L) /\
    (!c. c IN ring_carrier l ==> x ((h:L->T) c) = c) /\
    (!t. t IN ring_carrier
                (ha:((complex->complex)->complex->complex)ring)
         ==> (pl:L->K)
             (x ((pj:((complex->complex)->complex->complex)->T) t)) =
             (th:((complex->complex)->complex->complex)->K) t)` in
  let tv = mljd_var (frees tpl) in
  conjuncts(vsubst
   [mljd_th_n,tv "a"; mljd_ht_n,tv "h"; mljd_pj_n,tv "pj";
    mljd_ha_n,tv "ha"; mljd_fv "theta",tv "th"; mljd_piT,tv "x"] tpl);;

(* The passage to the level N * qi kk EXP 2 with theta', thetabar'; the two  *)
(* clauses on theta' and the clause that ties the points of a rung.          *)

let mljd_up =
  vsubst [`N * (qi:num->num) kk EXP 2`,mljd_fv "N";
          mljd_theta',mljd_fv "theta";
          mljd_fv "thetabar'",mljd_fv "thetabar"];;

let mljd_b_theta' = map mljd_up [el 6 mljd_b_ant0; el 8 mljd_b_ant0];;

let mljd_b_compat =
  let tpl = inst [mljd_ty_th,`:T`]
   `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
         ==> (x':T->L)
             ((pj':((complex->complex)->complex->complex)->T)
              (heckerest (N * (qi:num->num) kk EXP 2) (hecke l1 2))) =
             (x:T->L)
             ((pj:((complex->complex)->complex->complex)->T)
              (heckerest N (hecke l1 2)))` in
  let tv = mljd_var (frees tpl) in
  vsubst [mljd_piT',tv "x'"; mljd_up mljd_pj_n,tv "pj'"; mljd_piT,tv "x";
          mljd_pj_n,tv "pj"] tpl;;

(* The letters of a chain: the index kk, the set of primes, the letters of   *)
(* a level as functions of the index.                                        *)

let mljd_kk = `kk:num`;;
let mljd_sp = `(Smin:num->bool) UNION {(qi:num->num) j | j | j < ni}`;;
let mljd_fn (s:string) (v:term) = mk_var(s,mk_fun_ty `:num` (type_of v));;
let mljd_NI = `NI:num->num`;;
let mljd_tbI = mljd_fn "tbI" (mljd_fv "thetabar")
and mljd_thI = mljd_fn "thI" (mljd_fv "theta")
and mljd_eTI = mljd_fn "eTI" (mljd_fv "eT")
and mljd_BI = mljd_fn "BI" (mljd_fv "bT")
and mljd_nI = mljd_fn "nI" (mljd_fv "n")
and mljd_esI = mljd_fn "esI" (mljd_fv "es")
and mljd_msI = mljd_fn "msI" (mljd_fv "ms")
and mljd_i0I = mljd_fn "i0I" (mljd_fv "i0")
and mljd_pikI = mljd_fn "pikI" (mljd_fv "pik")
and mljd_eI = mljd_fn "eI" (mljd_fv "e")
and mljd_rTI = mljd_fn "rT" mljd_rT
and mljd_piTI = mljd_fn "piTI" mljd_piT;;
let mljd_thm = mk_var("thm",type_of(mljd_fv "theta"));;

(* The letters of the level of index ix (the set of primes stays sp), and    *)
(* of the rung ix: the level N at the index SUC ix, the primed letters at    *)
(* the index ix.                                                             *)

let mljd_lv_pairs0 (ix:term) =
  let at f = mk_comb(f,ix) in
  [at mljd_NI,mljd_fv "N"; at mljd_thI,mljd_fv "theta";
   at mljd_tbI,mljd_fv "thetabar"; at mljd_eTI,mljd_fv "eT";
   at mljd_BI,mljd_fv "bT"; at mljd_nI,mljd_fv "n"; at mljd_esI,mljd_fv "es";
   at mljd_msI,mljd_fv "ms"; at mljd_i0I,mljd_fv "i0";
   at mljd_pikI,mljd_fv "pik"; at mljd_eI,mljd_fv "e"; at mljd_rTI,mljd_rT;
   at mljd_piTI,mljd_piT];;

let mljd_rung_pairs0 (ix:term) =
  let at f = mk_comb(f,ix) in
  mljd_lv_pairs0 (mk_comb(`SUC`,ix)) @
  [ix,mljd_kk; at mljd_thI,mljd_theta'; at mljd_tbI,mljd_fv "thetabar'";
   at mljd_piTI,mljd_piT'];;

(* The same with the set of primes of a chain, Smin and the inserted primes. *)

let mljd_at_sp = vsubst [mljd_sp,mljd_fv "sp"];;
let mljd_lv_sub (ix:term) (tm:term) =
  mljd_at_sp (vsubst (mljd_lv_pairs0 ix) tm);;
let mljd_rung_sub (ix:term) (tm:term) =
  mljd_at_sp (vsubst (mljd_rung_pairs0 ix) tm);;

(* The clauses of a level (47: the common antecedent, the corner, the        *)
(* representation, the point) and of a rung (13).                            *)

let mljd_lv_clauses = mljd_b_ant0 @ mljd_b_corner @ mljd_b_rho @ mljd_b_pt;;
let mljd_lk_clauses = mljd_b_link10 @ mljd_b_theta' @ [mljd_b_compat];;

(* The system at the set Smin of the minimal level.                          *)

let mljd_b_xt =
  let tb = mk_comb(mljd_tbI,`ni:num`) in
  map (vsubst [tb,mljd_fv "thetabar"; mljd_thm,mljd_fv "theta"])
   [`!t. (thetabar:num+int->K) t IN ring_carrier (k:K ring)`;
    `!d. (thetabar:num+int->K) (INR d) = ring_1 (k:K ring)`;
    `ia_theta_frob (qb:A ring) (r:(A->A)->K^2^2) (k:K ring) Smin
       (thetabar:num+int->K)`;
    `ml_non_eisenstein (k:K ring) Smin (thetabar:num+int->K)`;
    `ring_homomorphism
      (gamma0_hecke_algebra ((NI:num->num) ni) Smin,(k:K ring))
      (theta:((complex->complex)->complex->complex)->K)`;
    `!l1. prime l1 /\ ~(l1 IN Smin)
          ==> (theta:((complex->complex)->complex->complex)->K)
              (heckerest ((NI:num->num) ni) (hecke l1 2)) =
              (thetabar:num+int->K) (INL l1)`];;

(* The data of a chain with the minimal level n0, and the data variables.    *)

let mljd_data (n0:term) =
  [mk_eq(`(NI:num->num) ni`,n0);
   `!kk. kk < ni ==> (NI:num->num) kk = NI (SUC kk) * (qi:num->num) kk EXP 2`;
   mk_forall(mljd_kk,mk_imp(`(kk:num) <= ni`,
     list_mk_conj(map (mljd_lv_sub mljd_kk) mljd_lv_clauses)));
   mk_forall(mljd_kk,mk_imp(`(kk:num) < ni`,
     list_mk_conj(map (mljd_rung_sub mljd_kk) mljd_lk_clauses)))] @
  mljd_b_xt;;

let mljd_data_vars =
  [mljd_NI; mljd_tbI; mljd_thI; mljd_fv "l0"; mljd_eTI; mljd_BI; mljd_nI;
   mljd_esI; mljd_msI; mljd_i0I; mljd_pikI; mljd_eI; mljd_rTI; mljd_piTI;
   mljd_thm];;

(* The frames: the hypotheses on the curve and on the coefficient ring, and  *)
(* the antecedents with the given numbers (from 1) of an R = T theorem; top  *)
(* = its statement (a term of FLT/ml_rt_chain_texts.ml). gp = "the           *)
(* curve is good at p".                                                      *)

let mljd_frame_of (top:term) (idx:int list) (gp:term) =
  let vs,body = strip_forall top in
  let ants = conjuncts(lhand body) in
  let fvars = map (mljd_var vs)
    ["qb"; "k"; "r"; "Sp"; "Smin"; "p"; "Vq"; "M"; "G'"; "top'"; "res"; "l";
     "pl"; "delta'"; "d"; "ni"; "qi"] in
  let curve = vsubst [gp,`gp:bool`]
   `qbar_setting (qb:A ring) /\ prime p /\ ~(p = 2) /\
    ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
    ec_semistable_model (A1,A2,A3,A4,A6) /\
    ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
    gp /\ squarefree N0 /\
    (!q. prime q /\ ~(q = p)
         ==> (q divides N0 <=>
              ~ec_galois_unramified_at (subfield_generated qb {},qb) I
                 (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                  ring_of_int qb A4,ring_of_int qb A6) p q)) /\
    ~(p divides N0)`
  and rm = `ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N0`
  and link =
   `?(P0:(A#A)option) (Q0:(A#A)option).
        ec_torsion_basis
         (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
          ring_of_int qb A4,ring_of_int qb A6) p (P0,Q0) /\
        !t. t IN group_carrier(galois_group(subfield_generated qb {},qb) I)
            ==> (r:(A->A)->K^2^2) t =
                ring_matrix_map (ring_of_int (k:K ring))
                 (ec_galois_rep
                   (qb,ring_of_int qb A1,ring_of_int qb A2,
                    ring_of_int qb A3,ring_of_int qb A4,ring_of_int qb A6)
                   p (P0,Q0) t)`
  and smin =
   `!q. prime q /\ ~(q = p)
        ==> (q IN (Smin:num->bool) <=>
             ~ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb)
                I (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                   ring_of_int qb A4,ring_of_int qb A6) p q)`
  and chain =
   [`!j. j < ni
         ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) ((qi:num->num) j) /\
             ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb)
               I (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
                  ring_of_int qb A4,ring_of_int qb A6) p (qi j)`;
    `!q. prime q /\ ~(q = p) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q /\
         ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
           (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
            ring_of_int qb A4,ring_of_int qb A6) p q
         ==> ?j. j < ni /\ q = (qi:num->num) j`]
  and ring =
   `DVR (l:L ring) /\ ring_char l = 0 /\
    (?z. z IN ring_carrier l /\ ring_pow l z p = ring_1 l /\
         ~(z = ring_1 l)) /\
    (?M0 (f0:complex->complex) (iota:complex->L).
         M0 divides N0 /\ gamma0_normalized_eigenform M0 2 f0 /\
         ring_monomorphism
          (subring_generated complex_ring
            {qcoefficient (&1) f0 n | n | n IN (:num)},l) iota /\
         (!q. prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
              ~(q divides N0) /\ ~(q = p)
              ==> (pl:L->K) (iota (qcoefficient (&1) f0 q)) =
                  ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) q)))` in
  fvars,list_mk_conj([curve; rm] @ map (fun i -> el (i - 1) ants) idx @
                     [link; smin] @ chain @ [ring]);;

(* The two frames (the curve good at p; the curve multiplicative at p with   *)
(* the residual representation flat at p) and the two statements.            *)

let mljd_flat_vars,mljd_flat_frame =
  let fvars,frame =
    mljd_frame_of ml_rt_top_flat_text (1--42)
      `ec_good_prime_for (A1,A2,A3,A4,A6) p` in
  fvars @ [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `N0:num`],frame;;

let mljd_ord_vars,mljd_ord_frame =
  let fvars,frame =
    mljd_frame_of ml_rt_top_ord_text ((1--29) @ (31--36) @ (38--43))
      `~ec_good_prime_for (A1,A2,A3,A4,A6) p` in
  fvars @ subtract (frees frame) fvars,frame;;

let mljd_data_tm = list_mk_exists(mljd_data_vars,
                                  list_mk_conj(mljd_data `N0:num`));;

let mljd_statement ((vs:term list),(frame:term)) =
  let tm = list_mk_forall(vs,mk_imp(frame,mljd_data_tm)) in
  if frees tm = [] then tm else failwith "mljd_statement: not closed";;

let mljd_chain_data_flat_tm = mljd_statement (mljd_flat_vars,mljd_flat_frame)
and mljd_chain_data_ord_tm = mljd_statement (mljd_ord_vars,mljd_ord_frame);;

(* ========================================================================= *)
(* Section 5. A chain of levels over one system: the common antecedent at    *)
(* every index.                                                              *)
(*                                                                           *)
(* The context: a chain of levels NI over a set sp of primes that holds the  *)
(* primes of the minimal level and the inserted primes qi j; a system tb on  *)
(* all generators with values in k, 1 at the diamonds; the systems tbI kk =  *)
(* tb but 0 at the inserted primes qi j, kk <= j; a prime l0 outside sp, 1   *)
(* modulo the top level, at which tb is not l0 + 1; characters thI kk of the *)
(* Hecke algebras of the levels with the values of tb at the primes outside  *)
(* sp. MLJD_CHAIN_ELEM: every clause of the common antecedent of the corner  *)
(* theorem other than "the localized module is not 0" holds at every index,  *)
(* and the twelve clauses of a rung hold at every kk < ni. MLJD_CHAIN_ANT:   *)
(* if the localized module of the minimal level is not 0, then that of       *)
(* every level is not 0 (induction downwards: the corner of the level above  *)
(* by ML_T1_CORNER, then MLRSQ_MODULAR_LEVEL_SQ).                            *)
(* ========================================================================= *)

let mljd_ctx =
 [`!kk. kk < ni ==> (NI:num->num) kk = NI (SUC kk) * (qi:num->num) kk EXP 2`;
  `~((NI:num->num) ni = 0)`;
  `!q. prime q /\ q divides (NI:num->num) ni ==> q IN (sp:num->bool)`;
  `!j. j < ni
       ==> prime ((qi:num->num) j) /\ ~(qi j = p) /\
           qi j IN (sp:num->bool) /\ ~(qi j divides (NI:num->num) ni)`;
  `!i j. i < j /\ j < ni ==> ~((qi:num->num) i = qi j)`;
  `DVR (l:L ring)`;
  `ring_char (l:L ring) = 0`;
  `residue_map (l:L ring,k:K ring) pl`;
  `adically_complete (l:L ring) (ring_kernel (l,k:K ring) pl)`;
  `prime p`;
  `~(p:num = 2)`;
  `~ring_unit (l:L ring) (ring_of_num l p)`;
  `!t. (tb:num+int->K) t IN ring_carrier (k:K ring)`;
  `!d. (tb:num+int->K) (INR d) = ring_1 (k:K ring)`;
  `!kk t. (tbI:num->num+int->K) kk t =
          if ?j. kk <= j /\ j < ni /\ t = INL ((qi:num->num) j)
          then ring_0 (k:K ring) else tb t`;
  `prime l0`;
  `~(l0 IN (sp:num->bool))`;
  `(l0 == 1) (mod ((NI:num->num) 0))`;
  `~((tb:num+int->K) (INL l0) = ring_of_num (k:K ring) (l0 + 1))`;
  `!kk. kk <= ni
        ==> ring_homomorphism
             (gamma0_hecke_algebra ((NI:num->num) kk) sp,(k:K ring))
             ((thI:num->((complex->complex)->complex->complex)->K) kk)`;
  `!kk l1. kk <= ni /\ prime l1 /\ ~(l1 IN (sp:num->bool))
           ==> (thI:num->((complex->complex)->complex->complex)->K) kk
                 (heckerest ((NI:num->num) kk) (hecke l1 2)) =
               (tb:num+int->K) (INL l1)`];;

let mljd_ant17 = map (fun i -> el i mljd_b_ant0) ((0--12) @ (14--16));;

let mljd_chain_elem_tm =
  let lv = vsubst (mljd_lv_pairs0 mljd_kk)
  and rg = vsubst (mljd_rung_pairs0 mljd_kk) in
  let tm = mk_imp(list_mk_conj mljd_ctx,
    mk_conj
     (mk_forall(mljd_kk,mk_imp(`(kk:num) <= ni`,
        list_mk_conj(map lv mljd_ant17))),
      mk_forall(mljd_kk,mk_imp(`(kk:num) < ni`,
        list_mk_conj(map rg (mljd_b_link10 @ mljd_b_theta')))))) in
  list_mk_forall(frees tm,tm);;

let mljd_ctx_labels = map (fun i -> "c" ^ string_of_int i) (1--21);;

let MLJD_CHAIN_ELEM = prove
 (mljd_chain_elem_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(MLJD_LABELS_TAC mljd_ctx_labels) THEN
  SUBGOAL_THEN
   `(!j. j < ni ==> prime ((qi:num->num) j)) /\
    (!j. j < ni ==> ~(qi j = p)) /\
    (!j. j < ni ==> qi j IN (sp:num->bool)) /\
    (!j. j < ni ==> ~(qi j divides (NI:num->num) ni))`
   (MLJD_LABELS_TAC ["q1"; "q2"; "q3"; "q4"]) THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "c4" (MP_TAC o SPEC `j:num`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!kk. kk <= ni ==> ~((NI:num->num) kk = 0)`
   (LABEL_TAC "h1") THENL
   [MATCH_MP_TAC MLJD_LEVEL_NZ THEN EXISTS_TAC `qi:num->num` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk. kk <= ni
         ==> !q. prime q /\ q divides (NI:num->num) kk
                 ==> q divides NI ni \/
                     ?j. kk <= j /\ j < ni /\ q = (qi:num->num) j`
   (LABEL_TAC "h2") THENL
   [MATCH_MP_TAC MLJD_LEVEL_PRIMES THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!kk. kk <= ni ==> (NI:num->num) kk divides NI 0`
   (LABEL_TAC "h3") THENL
   [MP_TAC(ISPECL [`NI:num->num`; `qi:num->num`; `ni:num`]
      MLJD_LEVEL_DIVIDES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk q. kk <= ni /\ prime q /\ q divides (NI:num->num) kk
           ==> q IN (sp:num->bool)`
   (LABEL_TAC "h4") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "h2" (MP_TAC o SPEC `kk:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
     [USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN USE_THEN "q3" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk. kk < ni ==> ~((qi:num->num) kk divides (NI:num->num) (SUC kk))`
   (LABEL_TAC "h5") THENL
   [X_GEN_TAC `kk:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "h2" (MP_TAC o SPEC `SUC kk`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `kk < ni` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(qi:num->num) kk`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "q1" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    STRIP_TAC THENL
     [USE_THEN "q4" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
      USE_THEN "c5" (MP_TAC o SPECL [`kk:num`; `j:num`]) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `SUC kk <= j` THEN ARITH_TAC;
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk t. kk <= ni /\ t * t divides (NI:num->num) kk
           ==> (l0 == 1) (mod t)`
   (LABEL_TAC "h6") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `(NI:num->num) 0` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `(NI:num->num) kk` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `t * t` THEN
      CONJ_TAC THENL [CONV_TAC NUMBER_RULE; FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "h3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk t. (tbI:num->num+int->K) kk t IN ring_carrier (k:K ring)`
   (LABEL_TAC "h7") THENL
   [REPEAT GEN_TAC THEN USE_THEN "c15" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l1. ~(l1 IN (sp:num->bool))
         ==> !kk. (tbI:num->num+int->K) kk (INL l1) =
                  (tb:num+int->K) (INL l1)`
   (LABEL_TAC "t1") THENL
   [X_GEN_TAC `l1:num` THEN DISCH_TAC THEN X_GEN_TAC `kk:num` THEN
    USE_THEN "c15" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` MP_TAC) THEN
    REWRITE_TAC[injectivity "sum"] THEN STRIP_TAC THEN
    USE_THEN "q3" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk d. (tbI:num->num+int->K) kk (INR d) = ring_1 (k:K ring)`
   (LABEL_TAC "t2") THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "c15" (fun th ->
      REWRITE_TAC[th; GSYM(distinctness "sum")]) THEN
    USE_THEN "c14" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `kk:num` THEN DISCH_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "h1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "h4" MATCH_MP_TAC THEN
      EXISTS_TAC `kk:num` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c20" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "h7" MATCH_ACCEPT_TAC;
      X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
      USE_THEN "t1" (MP_TAC o SPEC `l1:num`) THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      USE_THEN "c21" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN USE_THEN "h6" MATCH_MP_TAC THEN
      EXISTS_TAC `kk:num` THEN ASM_REWRITE_TAC[];
      USE_THEN "t1" (MP_TAC o SPEC `l0:num`) THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `kk <= ni /\ SUC kk <= ni` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `kk < ni` THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "c1" (MP_TAC o SPEC `kk:num`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "lev" o SYM)] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "q1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "h5" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "q2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN USE_THEN "h7" MATCH_ACCEPT_TAC;
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "t1" (MP_TAC o SPEC `l1:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l1 = (qi:num->num) kk)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      USE_THEN "h5" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "c15" (fun th -> REWRITE_TAC[th; injectivity "sum"]) THEN
    SUBGOAL_THEN
     `(?j. kk <= j /\ j < ni /\ l1 = (qi:num->num) j) <=>
      (?j. SUC kk <= j /\ j < ni /\ l1 = qi j)`
     (fun th -> REWRITE_TAC[th]) THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC `j:num = kk` THENL
       [UNDISCH_TAC `~(l1 = (qi:num->num) kk)` THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `~(j:num = kk)` THEN UNDISCH_TAC `kk <= j` THEN
        ARITH_TAC];
      UNDISCH_TAC `SUC kk <= j` THEN ARITH_TAC];
    USE_THEN "c15" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `?j. kk <= j /\ j < ni /\
          (INL ((qi:num->num) kk):num+int) = INL (qi j)`
     (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `kk:num` THEN ASM_REWRITE_TAC[LE_REFL];
    REPEAT STRIP_TAC THEN USE_THEN "t2" MATCH_ACCEPT_TAC;
    USE_THEN "lev" SUBST1_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "h6" MATCH_MP_TAC THEN EXISTS_TAC `kk:num` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "lev" SUBST1_TAC THEN USE_THEN "c20" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "lev" SUBST1_TAC THEN X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "t1" (MP_TAC o SPEC `l1:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "c21" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The corner theorem ML_T1_CORNER (FLT/ml_aut_t1c.ml) in the letters        *)
(* of a level; the witnesses of a corner realization; a theorem on a         *)
(* level at the index ix of a chain.                                         *)

let mljd_corner_th =
  let th = INST_TYPE [`:L`,`:R`] ML_T1_CORNER in
  let vs,_ = strip_forall(concl th) in
  SPECL (map (fun x -> if fst(dest_var x) = "O" then `l:L ring` else x) vs)
        th;;

let mljd_corner_vars =
  map mljd_fv ["eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"];;

let mljd_at_level (ix:term) =
  let at f = mk_comb(f,ix) in
  INST [at mljd_NI,mljd_fv "N"; at mljd_thI,mljd_fv "theta";
        at mljd_tbI,mljd_fv "thetabar"];;

let mljd_ia_at (ix:term) = vsubst (mljd_lv_pairs0 ix) (el 13 mljd_b_ant0);;

let mljd_chain_ant_tm =
  let lv = vsubst (mljd_lv_pairs0 mljd_kk)
  and rg = vsubst (mljd_rung_pairs0 mljd_kk) in
  let tm = mk_imp(list_mk_conj(mljd_ctx @ [mljd_ia_at `ni:num`]),
    mk_conj
     (mk_forall(mljd_kk,mk_imp(`(kk:num) <= ni`,
        list_mk_conj(map lv mljd_b_ant0))),
      mk_forall(mljd_kk,mk_imp(`(kk:num) < ni`,
        list_mk_conj(map rg (mljd_b_link10 @ mljd_b_theta')))))) in
  list_mk_forall(frees tm,tm);;

let MLJD_CHAIN_ANT =
  let suc = mk_comb(`SUC`,mljd_kk) in
  let induct = CONV_RULE(DEPTH_CONV BETA_CONV)
    (ISPECL [mk_abs(mljd_kk,mljd_ia_at mljd_kk); `ni:num`]
            MLJD_DOWN_INDUCT) in
  let corner_suc = mljd_at_level suc mljd_corner_th
  and sq_suc =
    INST [mk_comb(mljd_tbI,mljd_kk),mljd_fv "thetabar'"]
         (mljd_at_level suc mljd_sq_th) in
  prove
   (mljd_chain_ant_tm,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      MLJD_LABELS_TAC (mljd_ctx_labels @ ["c22"]) th THEN
      MP_TAC(SPEC_ALL MLJD_CHAIN_ELEM) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E1") (LABEL_TAC "E2"))]) THEN
    SUBGOAL_THEN (rand(concl induct)) (LABEL_TAC "ia") THENL
     [MATCH_MP_TAC induct THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `kk:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      USE_THEN "E1" (MP_TAC o SPEC suc) THEN ANTS_TAC THENL
       [UNDISCH_TAC `kk < ni` THEN ARITH_TAC;
        DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
      USE_THEN "E2" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
      MP_TAC corner_suc THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(MLJD_CHOOSE_CONJ_TAC mljd_corner_vars)] THEN
      MP_TAC sq_suc THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "c1" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    USE_THEN "E1" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    USE_THEN "ia" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 6. The objects of one level: the corner realization (ML_T1_CORNER *)
(* above), the representation (MLJD_RHO_PRIME_TO_LAM), the point of an       *)
(* eigenform (MLT1B_POINT_OF_EIGENFORM of FLT/ml_aut_t1b.ml, with the        *)
(* clause "the point reduces to the character on the Hecke algebra" from     *)
(* ML_T1_RING), in the letters of a level.                                   *)
(* ========================================================================= *)

(* A theorem with its outer variables of the given names specialized (the    *)
(* type variables follow); the other outer variables keep their names.       *)

let mljd_in_letters (th:thm) (pairs:(string * term) list) =
  let vs,_ = strip_forall(concl th) in
  let tyin = itlist (fun (s,t) acc ->
    type_match (type_of(mljd_var vs s)) (type_of t) acc) pairs [] in
  let th' = INST_TYPE tyin th in
  let vs',_ = strip_forall(concl th') in
  SPECL (map (fun x -> try assoc (fst(dest_var x)) pairs
                       with Failure _ -> x) vs') th';;

let MLJD_HOM_CARRIER = prove
 (`!(r:A ring) (r':B ring) (f:A->B).
        ring_homomorphism (r,r') f
        ==> !x. x IN ring_carrier r ==> f x IN ring_carrier r'`,
  MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let mljd_ring_th =
  mljd_in_letters ML_T1_RING ["O",`l:L ring`; "k",`k:K ring`];;

let mljd_point_th =
  mljd_in_letters MLT1B_POINT_OF_EIGENFORM
   ["O",`l:L ring`; "k",`k:K ring`; "f0",`f1:complex->complex`;
    "e",`e1:complex->L`];;

let mljd_rho_level_th =
  mljd_in_letters MLJD_RHO_PRIME_TO_LAM
   ["k",`qb:A ring`; "O",`l:L ring`; "kf",`k:K ring`;
    "rbar",`r:(A->A)->K^2^2`; "lam",`p:num`];;

(* The clause on the values of a point at the T_l, l outside sp, and the     *)
(* hypotheses of the point theorem that are not clauses of the common        *)
(* antecedent.                                                               *)

let mljd_b_ext,mljd_pt_extra =
  let ants = conjuncts(lhand(concl mljd_point_th)) in
  let piT,body = dest_exists(rand(concl mljd_point_th)) in
  vsubst [mljd_piT,piT] (last(conjuncts body)),
  filter (fun c -> not(exists (aconv c) mljd_b_ant0)) ants;;

let mljd_level_point_tm =
  let tm = mk_imp(list_mk_conj(mljd_b_ant0 @ mljd_pt_extra),
    mk_exists(mljd_piT,list_mk_conj(mljd_b_pt @ [mljd_b_ext]))) in
  list_mk_forall(frees tm,tm);;

let MLJD_LEVEL_POINT = prove
 (mljd_level_point_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC mljd_ring_th THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    LABEL_TAC "pjc" (MATCH_MP MLJD_HOM_CARRIER (el 6 cj)) THEN
    LABEL_TAC "rT" (el 7 cj)) THEN
  MP_TAC mljd_point_th THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mljd_piT (fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cj THEN LABEL_TAC "res" (el 2 cj))) THEN
  EXISTS_TAC mljd_piT THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
  USE_THEN "pjc"
   (MP_TAC o SPEC `t:(complex->complex)->complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "res" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  USE_THEN "rT" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 7. The data of a chain over a newform of the minimal level.       *)
(* ========================================================================= *)

(* The system of a newform f1 with a homomorphism e1 of its coefficients:    *)
(* the signs at the primes of Smin, the residues of the eigenvalues at the   *)
(* other primes, 1 at the diamonds.                                          *)

let MLJD_SYSTEM_EXISTS = prove
 (`!(k:K ring) (pl:L->K) (e1:complex->L) (f1:complex->complex)
    (Smin:num->bool).
        (!q. prime q /\ ~(q IN Smin)
             ==> pl (e1 (qcoefficient (&1) f1 q)) IN ring_carrier k)
        ==> ?tb:num+int->K.
              (!t. tb t IN ring_carrier k) /\
              (!d. tb (INR d) = ring_1 k) /\
              (!q. q IN Smin /\ qcoefficient (&1) f1 q = Cx(&1)
                   ==> tb (INL q) = ring_1 k) /\
              (!q. q IN Smin /\ ~(qcoefficient (&1) f1 q = Cx(&1))
                   ==> tb (INL q) = ring_neg k (ring_1 k)) /\
              (!q. prime q /\ ~(q IN Smin)
                   ==> tb (INL q) = pl (e1 (qcoefficient (&1) f1 q)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\t:num+int.
      if ?q:num. t = INL q then
        if OUTL t IN (Smin:num->bool) then
          if qcoefficient (&1) f1 (OUTL t) = Cx(&1) then ring_1 (k:K ring)
          else ring_neg k (ring_1 k)
        else if prime (OUTL t)
             then (pl:L->K) (e1 (qcoefficient (&1) f1 (OUTL t)))
             else ring_0 k
      else ring_1 k` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:num+int` THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1; RING_NEG]);
    GEN_TAC THEN REWRITE_TAC[GSYM(distinctness "sum")];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?q':num. (INL q:num+int) = INL q'`
     (fun th -> REWRITE_TAC[th; OUTL]) THENL
     [MESON_TAC[]; ASM_REWRITE_TAC[]];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?q':num. (INL q:num+int) = INL q'`
     (fun th -> REWRITE_TAC[th; OUTL]) THENL
     [MESON_TAC[]; ASM_REWRITE_TAC[]];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?q':num. (INL q:num+int) = INL q'`
     (fun th -> REWRITE_TAC[th; OUTL]) THENL
     [MESON_TAC[]; ASM_REWRITE_TAC[]]]);;

(* The primes of every level of a chain lie in a set that holds the primes   *)
(* of the minimal level and the inserted primes.                             *)

let MLJD_LEVEL_IN_SP = prove
 (`!(NI:num->num) (qi:num->num) ni (sp:num->bool).
        (!kk. kk < ni ==> NI kk = NI (SUC kk) * qi kk EXP 2) /\
        (!j. j < ni ==> prime (qi j)) /\ (!j. j < ni ==> qi j IN sp) /\
        (!q. prime q /\ q divides NI ni ==> q IN sp)
        ==> !kk q. kk <= ni /\ prime q /\ q divides NI kk ==> q IN sp`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLJD_LABELS_TAC ["c1"; "q1"; "q3"; "c3"]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`NI:num->num`; `qi:num->num`; `ni:num`]
    MLJD_LEVEL_PRIMES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `kk:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
   [USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN USE_THEN "q3" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* th: |- !kk. P kk ==> ?v. Q kk v gives |- ?f. !kk. P kk ==> Q kk (f kk);   *)
(* only the outermost quantifiers are touched. The tactic repeats this for   *)
(* the given function variables.                                             *)

let mljd_skolem1 (th:thm) =
  CONV_RULE(REWR_CONV SKOLEM_THM)
   (CONV_RULE(BINDER_CONV(REWR_CONV RIGHT_IMP_EXISTS_THM)) th);;

let rec MLJD_SKOLEM_TAC (fs:term list) (ttac:thm_tactic) : thm_tactic =
  fun th ->
    match fs with
      [] -> ttac th
    | f::rest ->
        X_CHOOSE_THEN f (MLJD_SKOLEM_TAC rest ttac) (mljd_skolem1 th);;

(* The hypotheses: the residual representation r over k, the coefficient     *)
(* ring l, the set Smin (it holds p and the primes of the minimal level N0), *)
(* the inserted primes qi j (distinct primes outside Smin), a curve for the  *)
(* auxiliary prime l0, and a normalized newform f1 of level N0 with a        *)
(* homomorphism e1 of its coefficients such that pl (e1 (a_q)) is the trace  *)
(* of r at the Frobenius elements at every prime q outside Smin, and is the  *)
(* trace of Frobenius of the curve at the primes outside Smin that are not   *)
(* inserted.                                                                 *)

let mljd_nf_hyp =
 [`qbar_setting (qb:A ring)`;
  `field (k:K ring)`;
  `FINITE (ring_carrier (k:K ring))`;
  `ring_char (k:K ring) = p`;
  `prime p`;
  `~(p:num = 2)`;
  `residual_galois_rep (subfield_generated (qb:A ring) {},qb) I (k:K ring)
     (r:(A->A)->K^2^2)`;
  `galois_rep_absolutely_irreducible (subfield_generated (qb:A ring) {},qb)
     I (k:K ring) (r:(A->A)->K^2^2)`;
  `galois_rep_odd (subfield_generated (qb:A ring) {},qb) I (k:K ring)
     (r:(A->A)->K^2^2)`;
  `residue_map (l:L ring,k:K ring) pl`;
  `DVR (l:L ring)`;
  `ring_char (l:L ring) = 0`;
  `adically_complete (l:L ring) (ring_kernel (l,k:K ring) pl)`;
  `FINITE (Smin:num->bool)`;
  `p IN (Smin:num->bool)`;
  `~(N0:num = 0)`;
  `!q. prime q /\ q divides N0 ==> q IN (Smin:num->bool)`;
  `~((p:num) divides N0)`;
  `!j. j < ni
       ==> prime ((qi:num->num) j) /\ ~(qi j = p) /\
           ~(qi j IN (Smin:num->bool))`;
  `!i j. i < j /\ j < ni ==> ~((qi:num->num) i = qi j)`;
  `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)`;
  `ec_mod_rep_irreducible (qb:A ring) (A1,A2,A3,A4,A6) p`;
  `newform N0 2 f1`;
  `qcoefficient (&1) f1 1 = Cx(&1)`;
  `gamma0_normalized_eigenform N0 2 f1`;
  `ring_homomorphism
    (subring_generated complex_ring
      {qcoefficient (&1) f1 l1 | l1 |
       prime l1 /\ ~(l1 divides N0) /\ ~(l1 IN (Smin:num->bool))},
     (l:L ring)) e1`;
  `!q v m sg.
      prime q /\ ~(q IN (Smin:num->bool)) /\
      valuation_lies_over (qb:A ring) (v,m) q /\
      is_frobenius_at (subfield_generated qb {},qb) I (v,m) q sg
      ==> ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) sg) =
          (pl:L->K) (e1 (qcoefficient (&1) f1 q)) /\
          ring_matrix_det k (r sg) = ring_of_num k q`;
  `!q. prime q /\
       ~(q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni})
       ==> (pl:L->K) (e1 (qcoefficient (&1) f1 q)) =
           ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) q)`;
  `squarefree N0`];;

let mljd_nf_labels = map (fun i -> "k" ^ string_of_int i) (1--29);;

let mljd_chain_nf_tm =
  let tm = mk_imp(list_mk_conj mljd_nf_hyp,mljd_data_tm) in
  list_mk_forall(frees tm,tm);;

(* The objects of the level of index kk: a corner realization, the           *)
(* representation, a point with its values at the T_l.                       *)

let mljd_level_objects_tm =
  let at f = mk_comb(f,mljd_kk) in
  let sub = vsubst [at mljd_NI,mljd_fv "N"; at mljd_thI,mljd_fv "theta";
                    at mljd_tbI,mljd_fv "thetabar"] in
  mk_forall(mljd_kk,mk_imp(`(kk:num) <= ni`,
    list_mk_exists(mljd_corner_vars @ [mljd_rT; mljd_piT],
      list_mk_conj(map sub
        (mljd_b_corner @ mljd_b_rho @ mljd_b_pt @ [mljd_b_ext])))));;

(* The three theorems on a level, at the index kk of a chain (the newform    *)
(* of the point has the minimal level N0).                                   *)

let mljd_corner_kk = mljd_at_level mljd_kk mljd_corner_th
and mljd_rho_kk = mljd_at_level mljd_kk mljd_rho_level_th
and mljd_point_kk =
  let th = SPEC_ALL MLJD_LEVEL_POINT in
  INST [`N0:num`,mljd_var (frees(concl th)) "M0"]
       (mljd_at_level mljd_kk th);;

let MLJD_CHAIN_DATA_OF_NEWFORM = prove
 (mljd_chain_nf_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLJD_LABELS_TAC mljd_nf_labels) THEN
  X_CHOOSE_THEN `NI:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "c1"))
   (SPECL [`N0:num`; `qi:num->num`; `ni:num`] MLJD_LEVELS_EXIST) THEN
  ABBREV_TAC `sp = (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni}` THEN
  (* the set sp, the inserted primes, the levels *)
  SUBGOAL_THEN
   `(!q. q IN (Smin:num->bool) ==> q IN (sp:num->bool)) /\
    (!j. j < ni ==> (qi:num->num) j IN sp) /\ FINITE sp`
   (MLJD_LABELS_TAC ["ss"; "q3"; "fs"]) THENL
   [EXPAND_TAC "sp" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLJD_FINITE_INSERTED THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. ~(q IN (sp:num->bool)) ==> ~(q IN (Smin:num->bool))`
   (LABEL_TAC "nsm") THENL
   [GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    USE_THEN "ss" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:num) IN sp` (LABEL_TAC "ps") THENL
   [USE_THEN "ss" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < ni ==> prime ((qi:num->num) j)`
   (LABEL_TAC "q1") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "k19" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((NI:num->num) ni = 0)` (LABEL_TAC "c2") THENL
   [USE_THEN "n1" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides (NI:num->num) ni ==> q IN sp`
   (LABEL_TAC "c3") THENL
   [USE_THEN "n1" SUBST1_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "ss" MATCH_MP_TAC THEN USE_THEN "k17" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < ni
        ==> prime ((qi:num->num) j) /\ ~(qi j = p) /\ qi j IN sp /\
            ~(qi j divides (NI:num->num) ni)`
   (LABEL_TAC "c4") THENL
   [USE_THEN "n1" SUBST1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "k19" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~((qi:num->num) j IN Smin)` THEN
      REWRITE_TAC[] THEN USE_THEN "k17" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!kk. kk <= ni ==> ~((NI:num->num) kk = 0)`
   (LABEL_TAC "h1") THENL
   [MATCH_MP_TAC MLJD_LEVEL_NZ THEN EXISTS_TAC `qi:num->num` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk q. kk <= ni /\ prime q /\ q divides (NI:num->num) kk ==> q IN sp`
   (LABEL_TAC "h4") THENL
   [MATCH_MP_TAC MLJD_LEVEL_IN_SP THEN EXISTS_TAC `qi:num->num` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!kk. kk <= ni ==> N0 divides (NI:num->num) kk`
   (LABEL_TAC "dv") THENL
   [MP_TAC(ISPECL [`NI:num->num`; `qi:num->num`; `ni:num`]
      MLJD_LEVEL_DIVIDES) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    USE_THEN "n1" SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!kk. kk <= ni ==> ~(p divides (NI:num->num) kk)`
   (LABEL_TAC "np") THENL
   [X_GEN_TAC `kk:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`NI:num->num`; `qi:num->num`; `ni:num`]
      MLJD_LEVEL_PRIMES) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `kk:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "n1" SUBST1_TAC THEN STRIP_TAC THENL
     [UNDISCH_TAC `~((p:num) divides N0)` THEN ASM_REWRITE_TAC[];
      USE_THEN "k19" (MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,k:K ring) pl`
   (LABEL_TAC "plh") THENL
   [USE_THEN "k10" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `p:num`]
    MLJD_RESIDUE_CHAR_NONUNIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "c12" o CONJUNCT2)] THEN
  (* e1 on the coefficients at the primes outside sp; the system tb *)
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) f1 l1 | l1 |
        prime l1 /\ ~(l1 divides N0) /\ ~(l1 IN (sp:num->bool))},
      (l:L ring)) e1`
   (LABEL_TAC "e1sp") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC
     `{qcoefficient (&1) (f1:complex->complex) l1 | l1 |
       prime l1 /\ ~(l1 divides N0) /\ ~(l1 IN (Smin:num->bool))}` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "nsm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `pl:L->K`; `e1:complex->L`; `f1:complex->complex`;
    `Smin:num->bool`] MLJD_SYSTEM_EXISTS) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:L ring` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MLJD_COEFF_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`N0:num`; `Smin:num->bool`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((q:num) IN Smin)` THEN REWRITE_TAC[] THEN
    USE_THEN "k17" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `tb:num+int->K`
     (MLJD_LABELS_TAC ["c13"; "c14"; "tb3"; "tb4"; "tb5"]))] THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q IN (sp:num->bool))
        ==> (tb:num+int->K) (INL q) =
            ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) q)`
   (LABEL_TAC "tbec") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "tb5" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "nsm" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "k28" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the auxiliary prime l0 *)
  MP_TAC(REWRITE_RULE[ml_non_eisenstein; MLDICT_THETA_INT_INL] (ISPECL
   [`qb:A ring`; `(A1:int,A2:int,A3:int,A4:int,A6:int)`; `p:num`;
    `k:K ring`; `sp:num->bool`] ML_AUT_NE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ne")] THEN
  USE_THEN "ne" (MP_TAC o SPEC `(NI:num->num) 0`) THEN
  ANTS_TAC THENL
   [USE_THEN "h1" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:num`
   (MLJD_LABELS_TAC ["c16"; "c17"; "c18"; "ne0"])) THEN
  SUBGOAL_THEN
   `~((tb:num+int->K) (INL l0) = ring_of_num (k:K ring) (l0 + 1))`
   (LABEL_TAC "c19") THENL
   [USE_THEN "tbec" (MP_TAC o SPEC `l0:num`) THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the characters thI kk of the Hecke algebras of the levels *)
  SUBGOAL_THEN
   `!kk. kk <= ni
         ==> ?th. ring_homomorphism
                   (gamma0_hecke_algebra ((NI:num->num) kk) sp,(k:K ring))
                   th /\
                  !l1. prime l1 /\ ~(l1 IN sp)
                       ==> th (heckerest (NI kk) (hecke l1 2)) =
                           (pl:L->K) (e1 (qcoefficient (&1) f1 l1))`
   (X_CHOOSE_THEN `thI:num->((complex->complex)->complex->complex)->K`
      (LABEL_TAC "th") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(NI:num->num) kk`; `N0:num`; `sp:num->bool`; `l:L ring`;
      `f1:complex->complex`; `e1:complex->L`] MLPT_POINT_OF_NEWFORM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "h1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "dv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `q:num` THEN STRIP_TAC THEN
        USE_THEN "h4" MATCH_MP_TAC THEN EXISTS_TAC `kk:num` THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((complex->complex)->complex->complex)->L`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xv"))) THEN
    EXISTS_TAC `(pl:L->K) o (x:((complex->complex)->complex->complex)->L)`
    THEN REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:L ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `l1:num` THEN STRIP_TAC THEN AP_TERM_TAC THEN
      USE_THEN "xv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk. kk <= ni
         ==> ring_homomorphism
              (gamma0_hecke_algebra ((NI:num->num) kk) sp,(k:K ring))
              ((thI:num->((complex->complex)->complex->complex)->K) kk)`
   (LABEL_TAC "c20") THENL
   [X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    USE_THEN "th" (MP_TAC o SPEC `kk:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk l1. kk <= ni /\ prime l1 /\ ~(l1 IN (sp:num->bool))
            ==> (thI:num->((complex->complex)->complex->complex)->K) kk
                  (heckerest ((NI:num->num) kk) (hecke l1 2)) =
                (tb:num+int->K) (INL l1)`
   (LABEL_TAC "c21") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "tb5" (MP_TAC o SPEC `l1:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "nsm" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "th" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the systems tbI kk; the module of the minimal level is not 0 *)
  SUBGOAL_THEN
   `?tbI:num->num+int->K.
      !kk t. tbI kk t =
             if ?j. kk <= j /\ j < ni /\ t = INL ((qi:num->num) j)
             then ring_0 (k:K ring) else (tb:num+int->K) t`
   (X_CHOOSE_THEN `tbI:num->num+int->K` (LABEL_TAC "c15")) THENL
   [EXISTS_TAC
     `\kk t. if ?j. kk <= j /\ j < ni /\ t = INL ((qi:num->num) j)
             then ring_0 (k:K ring) else (tb:num+int->K) t` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tbI:num->num+int->K) ni = tb` (LABEL_TAC "tn") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:num+int` THEN
    USE_THEN "c15" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `!j. ~(ni <= j /\ j < ni /\ t = INL ((qi:num->num) j):num+int)`
     (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN MATCH_MP_TAC(TAUT `~(a /\ b) ==> ~(a /\ b /\ c)`) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mljd_ia_at `ni:num`) (LABEL_TAC "c22") THENL
   [USE_THEN "tn" SUBST1_TAC THEN USE_THEN "n1" SUBST1_TAC THEN
    MATCH_MP_TAC ML_T1_BASE_MODULAR THEN
    MAP_EVERY EXISTS_TAC [`f1:complex->complex`; `e1:complex->L`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN USE_THEN "ss" MATCH_MP_TAC THEN
      USE_THEN "k17" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `l1:num` THEN STRIP_TAC THEN USE_THEN "tb5" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "nsm" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:num` THEN STRIP_TAC THEN USE_THEN "tb3" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "k17" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `t:num` THEN STRIP_TAC THEN USE_THEN "tb4" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "k17" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC];
      X_GEN_TAC `t:num` THEN STRIP_TAC THEN
      UNDISCH_TAC `squarefree N0` THEN REWRITE_TAC[SQUAREFREE_PRIME] THEN
      DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MLJD_CHAIN_ANT) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A") (LABEL_TAC "B"))] THEN
  (* the objects of every level, as functions of the index *)
  SUBGOAL_THEN mljd_level_objects_tm
   (MLJD_SKOLEM_TAC
     [mljd_eTI; mljd_BI; mljd_nI; mljd_esI; mljd_msI; mljd_i0I; mljd_pikI;
      mljd_eI; mljd_rTI; mljd_piTI] (LABEL_TAC "S")) THENL
   [X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    USE_THEN "A" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    MP_TAC mljd_corner_kk THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MLJD_CHOOSE_CONJ_TAC mljd_corner_vars)] THEN
    MP_TAC mljd_rho_kk THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "np" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC
         [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
        STRIP_TAC THEN USE_THEN "th" (MP_TAC o SPEC `kk:num`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT2)] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "k27" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "nsm" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(X_CHOOSE_THEN mljd_rT
       (MAP_EVERY ASSUME_TAC o CONJUNCTS))] THEN
    MP_TAC mljd_point_kk THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "dv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `l1:num` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "th" (MP_TAC o SPEC `kk:num`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN mljd_piT
       (MAP_EVERY ASSUME_TAC o CONJUNCTS))] THEN
    MAP_EVERY EXISTS_TAC (mljd_corner_vars @ [mljd_rT; mljd_piT]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the character of the minimal level at the set Smin *)
  SUBGOAL_THEN
   `?thm. ring_homomorphism
           (gamma0_hecke_algebra ((NI:num->num) ni) Smin,(k:K ring)) thm /\
          !l1. prime l1 /\ ~(l1 IN Smin)
               ==> thm (heckerest (NI ni) (hecke l1 2)) =
                   (tbI:num->num+int->K) ni (INL l1)`
   (X_CHOOSE_THEN mljd_thm
     (CONJUNCTS_THEN2 (LABEL_TAC "x5") (LABEL_TAC "x6"))) THENL
   [USE_THEN "tn" SUBST1_TAC THEN USE_THEN "n1" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`N0:num`; `N0:num`; `Smin:num->bool`; `l:L ring`;
      `f1:complex->complex`; `e1:complex->L`] MLPT_POINT_OF_NEWFORM) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[DIVIDES_REFL] THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((complex->complex)->complex->complex)->L`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xv"))) THEN
    EXISTS_TAC `(pl:L->K) o (x:((complex->complex)->complex->complex)->L)`
    THEN REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:L ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
      USE_THEN "tb5" (MP_TAC o SPEC `l1:num`) THEN ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN USE_THEN "xv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC mljd_data_vars THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    USE_THEN "A" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    USE_THEN "S" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
    USE_THEN "B" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    SUBGOAL_THEN `kk <= ni /\ SUC kk <= ni` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `kk < ni` THEN ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC `SUC kk`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPEC `l1:num` o last o CONJUNCTS)] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "S" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPEC `l1:num` o last o CONJUNCTS)] THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "c1" (MP_TAC o SPEC `kk:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    USE_THEN "tn" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tn" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tn" SUBST1_TAC THEN REWRITE_TAC[ia_theta_frob] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN USE_THEN "c14" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tb5" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[RING_MUL_RID; RING_OF_NUM] THEN
    USE_THEN "k27" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
    USE_THEN "tn" SUBST1_TAC THEN REWRITE_TAC[ml_non_eisenstein] THEN
    X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
    USE_THEN "ne" (MP_TAC o SPEC `m0:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN
    USE_THEN "tbec" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "nsm" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 8. The base: the newform of the minimal level.                    *)
(*                                                                           *)
(* MLJD_BASE_NEWFORM. The frame gives a normalized eigenform f0 of a level   *)
(* M0 dividing N0 and a monomorphism iota of the ring of its coefficients    *)
(* into l with pl (iota (a_q)) = the trace of Frobenius of the curve at the  *)
(* good primes q. Its newform f1 (ML_PT_NEWFORM) has a level M1 dividing M0, *)
(* and iota is a homomorphism on its coefficients outside Smin. At the       *)
(* primes outside Smin that are not inserted the trace of r is               *)
(* pl (iota (a_q (f1))) (MLJD_EC_FROBENIUS); so by MLJD_POINT_RESIDUAL r is  *)
(* unramified at every prime other than p that does not divide M1, and the   *)
(* trace of r is pl (iota (a_q (f1))) at EVERY prime outside Smin. As r is   *)
(* ramified at the primes of N0 and N0 is squarefree, M1 = N0.               *)
(* ========================================================================= *)

let mljd_frame_cj = conjuncts mljd_flat_frame;;

let mljd_base_hyp =
  map (fun i -> el i mljd_nf_hyp)
      [0; 2; 3; 4; 6; 7; 9; 10; 11; 12; 13; 14; 18; 20; 28; 17] @
  [`!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
               I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q`] @
  map (fun i -> el i mljd_frame_cj) [8; 53; 54; 56; 60];;

let mljd_base_labels = map (fun i -> "b" ^ string_of_int i) (1--22);;

let mljd_base_concl =
  let cs = map (fun i -> el i mljd_nf_hyp) [22; 23; 24; 25; 26; 27; 16] in
  let fs = freesl cs in
  list_mk_exists([mljd_var fs "f1"; mljd_var fs "e1"],list_mk_conj cs);;

let mljd_base_tm =
  let tm = mk_imp(list_mk_conj mljd_base_hyp,mljd_base_concl) in
  list_mk_forall(frees tm,tm);;

let MLJD_BASE_NEWFORM = prove
 (mljd_base_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "es0"
     (mlt1_closed_from MG_ES0_OF_G1_LEVEL (CONJUNCTS th) mljd_es0b) THEN
    MLJD_LABELS_TAC mljd_base_labels th) THEN
  (* the primes of N0 are in Smin *)
  SUBGOAL_THEN `!q. prime q /\ q divides N0 ==> q IN (Smin:num->bool)`
   (LABEL_TAC "k17") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q:num = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((p:num) divides N0)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "b20" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "b18" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the eigenform of the frame and its newform *)
  USE_THEN "b22" (X_CHOOSE_THEN `M0:num`
   (X_CHOOSE_THEN `f0:complex->complex` (X_CHOOSE_THEN `iota:complex->L`
     (MLJD_LABELS_TAC ["r1"; "r2"; "r3"; "r4"])))) THEN
  SUBGOAL_THEN `~(N0:num = 0) /\ ~(M0:num = 0)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQUAREFREE_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      REMOVE_THEN "r1" MP_TAC THEN ASM_REWRITE_TAC[DIVIDES_ZERO]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M0:num`; `f0:complex->complex`] ML_PT_NEWFORM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:num` (X_CHOOSE_THEN `f1:complex->complex`
   (MLJD_LABELS_TAC ["n1"; "n2"; "n3"; "n4"; "n5"]))) THEN
  SUBGOAL_THEN `(M1:num) divides N0 /\ ~(M1 = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "n1" MP_TAC THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO]];
    ALL_TAC] THEN
  (* the primes outside Smin that are not inserted are good *)
  SUBGOAL_THEN
   `!q. prime q /\
        ~(q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni})
        ==> ec_good_prime_for (A1,A2,A3,A4,A6) q /\ ~(q = p) /\
            ~(q divides N0) /\ ~(q divides M0) /\ ~(q IN Smin)`
   (LABEL_TAC "good") THENL
   [X_GEN_TAC `q:num` THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q:num = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((p:num) IN Smin)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) divides N0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((q:num) IN Smin)` THEN
      REWRITE_TAC[] THEN USE_THEN "k17" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "b20" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
      USE_THEN "b21" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~(?j. j < ni /\ q = (qi:num->num) j)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~((q:num) divides N0)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `M0:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* iota on the coefficients of the newform at the primes outside Smin *)
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) f1 l1 | l1 |
        prime l1 /\ ~(l1 divides M1) /\ ~(l1 IN (Smin:num->bool))},
      (l:L ring)) iota`
   (LABEL_TAC "ih") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC `{qcoefficient (&1) (f0:complex->complex) n | n | n IN (:num)}`
    THEN
    CONJ_TAC THENL
     [USE_THEN "r3"
       (ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "n5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((q:num) IN Smin)` THEN REWRITE_TAC[] THEN
    USE_THEN "k17" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the traces of r at the primes outside Smin that are not inserted *)
  SUBGOAL_THEN
   `!l1 v m sg.
        prime l1 /\ ~(l1 IN {(qi:num->num) j | j | j < ni}) /\
        ~(l1 IN (Smin:num->bool)) /\
        valuation_lies_over (qb:A ring) (v,m) l1 /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) l1 sg
        ==> ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) sg) =
            (pl:L->K) (iota (qcoefficient (&1) f1 l1)) /\
            ring_matrix_det k (r sg) = ring_of_num k l1`
   (LABEL_TAC "tr0") THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
    STRIP_TAC THEN USE_THEN "good" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; STRIP_TAC] THEN
    USE_THEN "n5" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "r4" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `A1:int`;
      `A2:int`; `A3:int`; `A4:int`; `A6:int`] MLJD_EC_FROBENIUS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the input at the pair (M1, Smin): Smin is finite and holds p (two of *)
  (* the hypotheses) and the primes of M1, a divisor of N0                *)
  SUBGOAL_THEN `!q. prime q /\ q divides M1 ==> q IN (Smin:num->bool)`
   (LABEL_TAC "m1s") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "k17" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `M1:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* r is unramified outside M1 p; its traces at every prime outside Smin *)
  MP_TAC(INST_TYPE (mlt1_text_tyin mljd_es0b) (ISPECL
   [`qb:A ring`; `p:num`; `k:K ring`; `r:(A->A)->K^2^2`; `l:L ring`;
    `pl:L->K`; `M1:num`; `Smin:num->bool`; `f1:complex->complex`;
    `iota:complex->L`; `{(qi:num->num) j | j | j < ni}`]
   MLJD_POINT_RESIDUAL)) THEN
  ANTS_TAC THENL
   [MLJD_INPUT_AT_TAC "es0" [`M1:num`; `Smin:num->bool`] ACCEPT_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "k17" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `M1:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`Smin:num->bool`; `qi:num->num`; `ni:num`]
        MLJD_FINITE_INSERTED) THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN NO_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unr") (LABEL_TAC "k27"))] THEN
  REMOVE_THEN "m1s" (K ALL_TAC) THEN
  (* the level of the newform is N0 *)
  SUBGOAL_THEN `M1:num = N0` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC MLJD_SQUAREFREE_DIVISOR_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(q:num = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((p:num) divides N0)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "b17" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "k17" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN USE_THEN "unr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`f1:complex->complex`; `iota:complex->L`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "good" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "n5" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "r4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 9. The data of a chain from the clauses of a frame that are used, *)
(* and the two theorems.                                                     *)
(* ========================================================================= *)

let mljd_gen_hyp =
  mljd_base_hyp @ map (fun i -> el i mljd_nf_hyp) [1; 5; 8; 19; 21];;

let mljd_gen_tm =
  let tm = mk_imp(list_mk_conj mljd_gen_hyp,mljd_data_tm) in
  list_mk_forall(frees tm,tm);;

let MLJD_CHAIN_DATA_GEN = prove
 (mljd_gen_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPEC_ALL MLJD_BASE_NEWFORM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `e1:complex->L` (MAP_EVERY ASSUME_TAC o CONJUNCTS))) THEN
  SUBGOAL_THEN `~(N0:num = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQUAREFREE_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL MLJD_CHAIN_DATA_OF_NEWFORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* th: |- !q. P q ==> A q /\ B q gives |- !q. P q ==> A q.                   *)

let mljd_weaken (th:thm) =
  let q,b = dest_forall(concl th) in
  let h = lhand b in
  GEN q (DISCH h (CONJUNCT1 (MP (SPEC q th) (ASSUME h))));;

(* The statement for a frame: the clauses of the frame that the general      *)
(* theorem asks are among its conjuncts (the clause "r is ramified at the    *)
(* primes of Smin other than p" is the first half of a conjunct).            *)

let mljd_final ((vs:term list),(frame:term)) (tm:term) =
  let cj = CONJUNCTS(ASSUME frame) in
  let ram = find (fun th ->
    try let q,b = dest_forall(concl th) in
        is_imp b && aconv (lhand b) `(q:num) IN Smin /\ ~(q = p)`
    with Failure _ -> false) cj in
  let pool = mljd_weaken ram :: cj in
  let th1 = SPEC_ALL MLJD_CHAIN_DATA_GEN in
  let th2 = MP th1 (mljd_conj_of (lhand(concl th1)) pool) in
  let th3 = GENL vs (DISCH frame th2) in
  if aconv (concl th3) tm then th3
  else failwith "mljd_final: not the statement";;

let CHAIN_DATA_FLAT =
  mljd_final (mljd_flat_vars,mljd_flat_frame) mljd_chain_data_flat_tm;;

let CHAIN_DATA_ORD =
  mljd_final (mljd_ord_vars,mljd_ord_frame) mljd_chain_data_ord_tm;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain_data_saved_interface;;
type_invention_error := ml_rt_chain_data_saved_tie;;
