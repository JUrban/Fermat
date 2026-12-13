(* ========================================================================= *)
(* Modularity lifting, at q: THE HYPOTHESIS ml_ia_psi_rep_hyp OF THE         *)
(* CORRECTED HEAD OF THE LEVEL-LOWERING STATEMENT AT q = 1 MOD p HOLDS AT    *)
(* THE CALL SITE.                                                            *)
(*                                                                           *)
(* The frame is that of FLT/ml_aut_repchi_ring.ml without a level: a         *)
(* residual representation rb over a finite field k of characteristic p,     *)
(* absolutely irreducible also on the subgroups of index 2, modular of level *)
(* N for a system thetabar that is not Eisenstein; a set Tp of primes        *)
(* dividing N exactly once; a coefficient ring r with residue map alg. At    *)
(* the call site every v in Tp is 1 modulo p and rb is unramified at v with  *)
(* scalar Frobenius, the other primes of N away from p divide N exactly once *)
(* and rb is ramified at them, the square of p does not divide the order of  *)
(* the image of rb, and r has an element zeta <> 1 with zeta^p = 1.          *)
(*                                                                           *)
(*   ML_IAX_PSI_EXISTS     a character psi of order p of the units modulo    *)
(*                         the product of Tp with values the powers of zeta, *)
(*                         not trivial on the units that are 1 away from v,  *)
(*                         for every v in Tp                                 *)
(*   ML_IA_PSI_REP_FLAT    if p does not divide N: there are psi, a number   *)
(*                         rr >= 3 CARD Tp and elements xv v <> 1 of r of    *)
(*                         order p such that ml_ia_psi_rep_hyp holds at      *)
(*                         every v0 in Tp for the slices ring over Tp with   *)
(*                         the scalars xv and rr - 3 CARD Tp further         *)
(*                         variables, the class of the discriminant          *)
(*                         4 (f1^2 + f2 f3) of the slice at v0 and the       *)
(*                         classes of the constants                          *)
(*   ML_IA_PSI_REP_STRICT  the same if p divides N exactly once and rb is    *)
(*                         not modular of level N DIV p                      *)
(*   MLXF_PSI_REP_CORE     the same conclusion with the condition at p as a  *)
(*                         hypothesis: every representation over the trace   *)
(*                         ring of a Taylor-Wiles level that reduces to rb   *)
(*                         and has the twisted traces and the cyclotomic     *)
(*                         determinant is flat at p (p prime to N) or        *)
(*                         strictly ordinary at p (p dividing N once)        *)
(*   MLXF_LEVEL            the clauses of ml_ia_psi_rep_hyp at one           *)
(*                         Taylor-Wiles level                                *)
(*                                                                           *)
(* How the proofs go. psi d = zeta^(ex d), ex the sum over Tp of discrete    *)
(* logarithms to primitive roots (MLXF_DLOG_MOD_PRIME,                       *)
(* MLXF_PRIME_SET_EXPONENT). The tame data at Tp are those of ML_IAX_TAME;   *)
(* xv v is psi at the exponent of the tame generator at v on the roots of    *)
(* unity of order the product of Tp. rb is unramified outside N p because    *)
(* the representation over the trace ring of the level without Taylor-Wiles  *)
(* primes is (MLXF_UNRAMIFIED_OUTSIDE). ML_IAX_GEN_H gives rr and, for every *)
(* n >= 1, a Taylor-Wiles set Q; the set of level 1 serves the level 0. At   *)
(* a level (MLXF_LEVEL): the representations rho over the trace ring and rhu *)
(* over the Hecke ring (ML_REP_UNTWISTED), the Hecke ring TP of the          *)
(* psi-quotient (ML_IAX_TPRING), the trace algebra in TP with rhoA           *)
(* (ML_IAX_TRACE), the map kap from the slices ring without further          *)
(* variables (ML_IAX_SLICE), generators of the trace algebra over the image  *)
(* of kap (ML_IAX_GEN_H), hence a map h from the slices ring with further    *)
(* variables onto the trace algebra (the extension theorem of                *)
(* FLT/slicefree.ml); h takes the constants to the constants; the            *)
(* diamonds at Q lie in the trace algebra (ML_IAX_DIAM), so they have        *)
(* preimages; rhu has the traces and determinants of the head; and for a     *)
(* Frobenius element f at v0 that raises the roots of unity of order the     *)
(* level to the power w, and a class e with e e w in H, rho f is the diamond *)
(* of e times rhu f, so the class of the discriminant of the slice goes to   *)
(* psi(w) <e>^2 times the operator of a polynomial that acts as              *)
(* tr(rhu f)^2 - 4 det(rhu f) (MLXF_DISC_TRANSFER).                          *)
(*                                                                           *)
(* The first sections hold general lemmas. No constant is                    *)
(* defined. Needs lines, with a numeral priority pin before each after the   *)
(* first four, such that a fresh load reads every file of the closure under  *)
(* the priorities of a fresh load of the line that brings it (Library/agm.ml *)
(* is read a second time by the loadt of Elliptic/ecdensity.ml):             *)
(*   FLT/ml_aut_repchi_form.ml, ml_aut_eigenspan_transport.ml,               *)
(*   ml_aut_repchi_untwist.ml         for the order of loading               *)
(*   FLT/ml_aut_repchi_strict.ml ML_REP_UNTWISTED, MLREP_FLAT_ANY,           *)
(*                                    MLREP_STRICT_ANY; it brings MLREP_RING *)
(*                                    and the lemmas of ml_q_iacore.ml       *)
(*   FLT/ml_aut_newat.ml         ML_IA_PN                                    *)
(*   FLT/ml_q_psidiam.ml         ML_IAX_DIAM, MLXE_ADIC_REP_MATRIX           *)
(*   FLT/ml_q_psislice_top.ml    ML_IAX_SLICE; it brings ML_IAX_TAME,        *)
(*                                    ML_IAX_TPRING, ML_IAX_TRACE            *)
(*   FLT/slicefree.ml            the extension to further variables          *)
(*   Elliptic/ecoddtame.ml            order only: it adds no file            *)
(*   FLT/ml_q_psiselmer.ml       order only: it adds no file                 *)
(*   FLT/ml_q_psigen.ml          ML_IAX_GEN_H (no pin: the files that        *)
(*                                    it brings pin their priorities)        *)
(* type_invention_error is off around the needs lines and on for the text of *)
(* this file; the value on entry is put back at the end, and so is the       *)
(* overloading interface.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

let ml_q_psirep_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_REP_UNTWISTED, MLREP_FLAT_ANY, MLREP_STRICT_ANY; MLREP_RING,           *)
(* MLREP_SETTING_BASIC, MLREP_TWIST_CLASS_EXISTS (ml_aut_repchi_ring.ml);    *)
(* ML_IAC_RA107_TP, ML_IAC_RA83_ALPHA_EXISTS (ml_q_iacore.ml)                *)
needs "FLT/ml_aut_repchi_form.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_eigenspan_transport.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_untwist.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_strict.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
(* ML_IA_PN *)
needs "FLT/ml_aut_newat.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
(* ML_IAX_DIAM, MLXE_ADIC_REP_MATRIX; RING_MAT2_NORM_TAC                     *)
(* (Library/mat2_algebra.ml)                                                 *)
needs "FLT/ml_q_psidiam.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
(* ML_IAX_SLICE; ML_IAX_TAME, MLXC_CYCLO_EXPONENT, MLXC_PSI_CYCLO            *)
(* (ml_q_psislice.ml); ML_IAX_TPRING, ML_IAX_TRACE (ml_q_psitrace.ml)        *)
needs "FLT/ml_q_psislice_top.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
(* SCALAR_SLICES_RING_EXTEND_FREE_VARIABLES *)
needs "FLT/slicefree.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
(* order only: in the closure of the next line, it adds no file *)
needs "Elliptic/ecoddtame.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
(* order only: in the closure of the next line, it adds no file *)
needs "FLT/ml_q_psiselmer.ml";;
type_invention_error := false;;
(* ML_IAX_GEN_H *)
needs "FLT/ml_q_psigen.ml";;
type_invention_error := true;;

let ml_q_psirep_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;


(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The conjuncts of a theorem as labelled assumptions (the last label takes  *)
(* what is left); a goal that is a conjunction of assumptions.               *)
(* ------------------------------------------------------------------------- *)

let mlxf_label_conjuncts (ls:string list) : thm_tactic =
  let rec split n th =
    if n <= 1 then [th] else CONJUNCT1 th :: split (n - 1) (CONJUNCT2 th) in
  fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
                      (zip ls (split (length ls) th));;

let mlxf_conjs_tac (tacs:tactic list) : tactic =
  REPEAT CONJ_TAC THEN
  FIRST([FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC] @
        map (fun t -> t THEN NO_TAC) tacs);;

(* ------------------------------------------------------------------------- *)
(* A discrete logarithm modulo a prime v = 1 mod p, read modulo p: a         *)
(* function dl on the natural numbers that depends only on the class modulo  *)
(* v, is additive modulo p on the numbers prime to v, and takes a value      *)
(* = 1 mod p at some g prime to v (g a primitive root modulo v, dl x the     *)
(* exponent of x to the base g; p divides the order v - 1 of g).             *)
(* ------------------------------------------------------------------------- *)

let MLXF_DLOG_MOD_PRIME = prove
 (`!p v. prime v /\ (v == 1) (mod p)
         ==> ?(dl:num->num) g.
                coprime(g,v) /\ (dl g == 1) (mod p) /\
                (!x y. (x == y) (mod v) ==> dl x = dl y) /\
                (!x y. coprime(x,v) /\ coprime(y,v)
                       ==> (dl(x * y) == dl x + dl y) (mod p)) /\
                (dl 1 == 0) (mod p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `v:num` PRIMITIVE_ROOT_MODULO_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num` (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `~((v:num) - 1 = 0) /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(v:num,g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ORDER_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:num) divides (v - 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_1_DIVIDES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d e. ((g:num) EXP d == g EXP e) (mod v) ==> (d == e) (mod p)`
  (LABEL_TAC "ex") THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[ORDER_DIVIDES_EXPDIFF] THEN
    DISCH_TAC THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `(v:num) - 1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `dl = \x:num. @k. k < v - 1 /\ (x == (g:num) EXP k) (mod v)` THEN
  SUBGOAL_THEN
   `!x:num. coprime(x,v) ==> (x == (g:num) EXP (dl x)) (mod v)`
  (LABEL_TAC "dlc") THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(dl:num->num) x < v - 1 /\ (x == (g:num) EXP (dl x)) (mod v)`
     (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "dl" THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC PRIMITIVE_ROOT_SURJECTIVE_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`dl:num->num`; `g:num`] THEN
  SUBGOAL_THEN `coprime(g:num,v) /\ coprime(1,v)` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[COPRIME_1];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ex" MATCH_MP_TAC THEN REWRITE_TAC[EXP_1] THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN USE_THEN "dlc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
    EXPAND_TAC "dl" THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    POP_ASSUM MP_TAC THEN MESON_TAC[CONG_TRANS; CONG_SYM];
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    USE_THEN "ex" MATCH_MP_TAC THEN REWRITE_TAC[EXP_ADD] THEN
    SUBGOAL_THEN `coprime(x * y:num,v)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`coprime(x:num,v)`; `coprime(y:num,v)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!x y a b c v:num.
        (x == a) (mod v) /\ (y == b) (mod v) /\ (x * y == c) (mod v)
        ==> (c == a * b) (mod v)`) THEN
    MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN
    REPEAT CONJ_TAC THEN USE_THEN "dlc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ex" MATCH_MP_TAC THEN REWRITE_TAC[EXP] THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN USE_THEN "dlc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Three steps of the proof of MLXF_PRIME_SET_EXPONENT below, as tactics in  *)
(* the context of that proof (the labelled facts "pr", "dl", "nz", "wm",     *)
(* "R", "C", "H" and the abbreviations m, ex): the exponent is additive      *)
(* modulo p, it vanishes modulo p at 1, and it is 1 modulo p at an integer   *)
(* that is a primitive root modulo v and 1 modulo the other primes.          *)
(* ------------------------------------------------------------------------- *)

let MLXF_EXPONENT_MUL_TAC : tactic =
  MAP_EVERY X_GEN_TAC [`d:int`; `d':int`] THEN STRIP_TAC THEN
  EXPAND_TAC "ex" THEN
  SIMP_TAC[GSYM NSUM_ADD; ASSUME `FINITE(Tp:num->bool)`] THEN
  MATCH_MP_TAC CONG_NSUM THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `w:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(dl:num->num->num) w (num_of_int((d * d') rem &w)) =
    dl w (num_of_int(d rem &w) * num_of_int(d' rem &w))`
  SUBST1_TAC THENL
   [USE_THEN "H" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b d d' w:int. (a == d) (mod w) /\ (b == d') (mod w)
                       ==> (d * d' == a * b) (mod w)`) THEN
    CONJ_TAC THEN USE_THEN "R" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "dl" (MP_TAC o SPEC `w:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
  CONJ_TAC THEN USE_THEN "C" MATCH_MP_TAC THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let MLXF_EXPONENT_ONE_TAC : tactic =
  EXPAND_TAC "ex" THEN
  MP_TAC(ISPECL
   [`p:num`; `\w:num. (dl:num->num->num) w (num_of_int(&1 rem &w))`;
    `\w:num. 0`; `Tp:num->bool`] CONG_NSUM) THEN
  ASM_REWRITE_TAC[NSUM_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(dl:num->num->num) w (num_of_int(&1 rem &w)) = dl w 1`
  SUBST1_TAC THENL
   [USE_THEN "H" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  USE_THEN "dl" (MP_TAC o SPEC `w:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS);;

let MLXF_EXPONENT_NONTRIVIAL_TAC : tactic =
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `prime v /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "pr" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "nz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `mv = nproduct (Tp DELETE (v:num)) I` THEN
  SUBGOAL_THEN `v * mv = (m:num)` (LABEL_TAC "vmv") THENL
   [MP_TAC(ISPECL [`I:num->num`; `Tp:num->bool`; `v:num`]
      NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:num) DIV v = mv` SUBST1_TAC THENL
   [REMOVE_THEN "vmv" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(v:num,mv)` ASSUME_TAC THENL
   [EXPAND_TAC "mv" THEN MATCH_MP_TAC COPRIME_NPRODUCT THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; I_THM] THEN
    X_GEN_TAC `y:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pr" (MP_TAC o SPEC `y:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN Tp /\ ~(w = v) ==> (w:num) divides mv`
  (LABEL_TAC "wmv") THENL
   [X_GEN_TAC `w:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:num->num`; `Tp DELETE (v:num)`; `w:num`]
      NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; I_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&v:int`; `&mv:int`; `&((g:num->num) v):int`; `&1:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "vmv" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!d g a b:int. (d == g) (mod a) /\ coprime(g,a) /\ (d == &1) (mod b)
                    ==> coprime(d,a * b)`) THEN
    EXISTS_TAC `&((g:num->num) v):int` THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN
    USE_THEN "dl" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  EXPAND_TAC "ex" THEN
  MP_TAC(ISPECL
   [`p:num`; `\w:num. (dl:num->num->num) w (num_of_int(d rem &w))`;
    `\w:num. if w = v then 1 else 0`; `Tp:num->bool`] CONG_NSUM) THEN
  ASM_REWRITE_TAC[NSUM_DELTA] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `w:num = v` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `(dl:num->num->num) v (num_of_int(d rem &v)) = dl v (g v)`
    SUBST1_TAC THENL
     [USE_THEN "H" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "dl" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o el 1 o CONJUNCTS);
    SUBGOAL_THEN
     `(dl:num->num->num) w (num_of_int(d rem &w)) = dl w 1`
    SUBST1_TAC THENL
     [USE_THEN "H" MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!d w m:int. (d == &1) (mod m) /\ w divides m
                    ==> (d == &1) (mod w)`) THEN
      EXISTS_TAC `&mv:int` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM num_divides] THEN
      USE_THEN "wmv" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "dl" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS)];;

(* ------------------------------------------------------------------------- *)
(* The exponent of a character of order p of the units modulo the product m  *)
(* of a finite set Tp of primes v = 1 mod p: a function ex from the integers *)
(* to the natural numbers that depends only on the class modulo m, is        *)
(* additive modulo p on the integers prime to m, vanishes modulo p at 1, and *)
(* is = 1 mod p at some integer prime to m that is 1 modulo m / v, for every *)
(* v in Tp (the sum over Tp of the discrete logarithms of                    *)
(* MLXF_DLOG_MOD_PRIME; the last clause by the Chinese remainder theorem).   *)
(* ------------------------------------------------------------------------- *)

let MLXF_PRIME_SET_EXPONENT = prove
 (`!p (Tp:num->bool).
        FINITE Tp /\ (!v. v IN Tp ==> prime v /\ (v == 1) (mod p))
        ==> ?ex:int->num.
              (!d d'. (d == d') (mod &(nproduct Tp I)) ==> ex d = ex d') /\
              (!d d'. coprime(d,&(nproduct Tp I)) /\
                      coprime(d',&(nproduct Tp I))
                      ==> (ex(d * d') == ex d + ex d') (mod p)) /\
              (ex(&1) == 0) (mod p) /\
              (!v. v IN Tp
                   ==> ?d. coprime(d,&(nproduct Tp I)) /\
                           (d == &1) (mod &(nproduct Tp I DIV v)) /\
                           (ex d == 1) (mod p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pr")) THEN
  ABBREV_TAC `m = nproduct (Tp:num->bool) I` THEN
  SUBGOAL_THEN
   `?(dl:num->num->num) (g:num->num).
        !v. v IN Tp
            ==> coprime(g v,v) /\ (dl v (g v) == 1) (mod p) /\
                (!x y. (x == y) (mod v) ==> dl v x = dl v y) /\
                (!x y. coprime(x,v) /\ coprime(y,v)
                       ==> (dl v (x * y) == dl v x + dl v y) (mod p)) /\
                (dl v 1 == 0) (mod p)`
  (X_CHOOSE_THEN `dl:num->num->num`
    (X_CHOOSE_THEN `g:num->num` (LABEL_TAC "dl"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `v:num` THEN
    ASM_CASES_TAC `(v:num) IN Tp` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLXF_DLOG_MOD_PRIME THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:num. w IN Tp ==> ~(w = 0)` (LABEL_TAC "nz") THENL
   [X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN Tp ==> (&w:int) divides &m` (LABEL_TAC "wm") THENL
   [X_GEN_TAC `w:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM num_divides] THEN
    MP_TAC(ISPECL [`I:num->num`; `Tp:num->bool`; `w:num`]
      NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (d:int). w IN Tp ==> (&(num_of_int(d rem &w)) == d) (mod &w)`
  (LABEL_TAC "R") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((w:num) = 0)` ASSUME_TAC THENL
     [USE_THEN "nz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT_REM; INT_CONG_LREM; INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (d:int). w IN Tp /\ coprime(d,&m)
                ==> coprime(num_of_int(d rem &w),w)`
  (LABEL_TAC "C") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[num_coprime] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a d w m:int. (a == d) (mod w) /\ w divides m /\ coprime(d,m)
                    ==> coprime(a,w)`) THEN
    MAP_EVERY EXISTS_TAC [`d:int`; `&m:int`] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "R" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "wm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (d:int) a. w IN Tp /\ (d == &a) (mod &w)
                  ==> (dl:num->num->num) w (num_of_int(d rem &w)) = dl w a`
  (LABEL_TAC "H") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "dl" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    REWRITE_TAC[num_congruent] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!x d a w:int. (x == d) (mod w) /\ (d == a) (mod w)
                    ==> (x == a) (mod w)`) THEN
    EXISTS_TAC `d:int` THEN CONJ_TAC THENL
     [USE_THEN "R" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `ex = \d:int. nsum (Tp:num->bool)
                   (\w. (dl:num->num->num) w (num_of_int(d rem &w)))` THEN
  EXISTS_TAC `ex:int->num` THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:int`; `d':int`] THEN DISCH_TAC THEN
    EXPAND_TAC "ex" THEN MATCH_MP_TAC NSUM_EQ THEN
    X_GEN_TAC `w:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!d d' w m:int. (d == d') (mod m) /\ w divides m
                     ==> (d == d') (mod w)`) THEN
    EXISTS_TAC `&m:int` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "wm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MLXF_EXPONENT_MUL_TAC;
    MLXF_EXPONENT_ONE_TAC;
    MLXF_EXPONENT_NONTRIVIAL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A term is parsed under the numeral priority of the natural numbers, with  *)
(* type invention an error; the interface is restored. The long statements   *)
(* of this file are built from pieces of text and parsed by mlxf_parse.      *)
(* ------------------------------------------------------------------------- *)

let mlxf_parse (s:string) : term =
  let itf = !the_interface in
  let tie = !type_invention_error in
  (prioritize_num(); type_invention_error := true;
   let tm = try parse_term s
            with e -> (the_interface := itf; type_invention_error := tie;
                       raise e) in
   the_interface := itf; type_invention_error := tie; tm);;

(* zeta: a p-th root of unity of r other than 1 *)
let mlxf_zeta = "(zeta:R) IN ring_carrier r /\\ " ^
  "ring_pow r zeta p = ring_1 r /\\ ~(zeta = ring_1 r)";;

(* the conditions on a character psi of the units modulo the product of Tp:  *)
(* values in r, periodic, multiplicative, psi 1 = 1, of order dividing p;    *)
(* its values are powers of zeta; it is not trivial on the units that are 1  *)
(* away from v, for every v in Tp                                            *)
let mlxf_npt = "&(nproduct Tp I)";;
let mlxf_psiconds =
  "(!d. (psi:int->R) d IN ring_carrier r) /\\ " ^
  "(!d d'. (d == d') (mod " ^ mlxf_npt ^ ") ==> psi d = psi d') /\\ " ^
  "(!d d'. coprime(d," ^ mlxf_npt ^ ") /\\ coprime(d'," ^ mlxf_npt ^ ") " ^
  "==> psi (d * d') = ring_mul r (psi d) (psi d')) /\\ " ^
  "psi (&1) = ring_1 r /\\ " ^
  "(!d. coprime(d," ^ mlxf_npt ^ ") ==> ring_pow r (psi d) p = ring_1 r)";;
let mlxf_psint =
  "(!v. v IN Tp ==> ?d. coprime(d," ^ mlxf_npt ^ ") /\\ " ^
  "(d == &1) (mod &(nproduct Tp I DIV v)) /\\ ~((psi:int->R) d = ring_1 r))";;
let mlxf_psizeta =
  "(!d. coprime(d," ^ mlxf_npt ^ ") ==> ?j. (psi:int->R) d = " ^
  "ring_pow r (zeta:R) j)";;

(* ------------------------------------------------------------------------- *)
(* ML_IAX_PSI_EXISTS: for a prime p, a finite set Tp of primes v = 1 mod p   *)
(* and an element zeta <> 1 of a ring r with zeta^p = 1 there is a character *)
(* psi of order p of the units modulo the product of Tp, with values the     *)
(* powers of zeta, that is not trivial on the units that are 1 away from v,  *)
(* for every v in Tp: psi d = zeta^(ex d), ex the exponent of                *)
(* MLXF_PRIME_SET_EXPONENT, and psi d = 1 for d not prime to the product.    *)
(* ------------------------------------------------------------------------- *)

let ML_IAX_PSI_EXISTS = prove
 (mlxf_parse
   ("!(r:R ring) p (Tp:num->bool) (zeta:R). prime p /\\ FINITE Tp /\\ " ^
    "(!v. v IN Tp ==> prime v /\\ (v == 1) (mod p)) /\\ " ^ mlxf_zeta ^
    " ==> ?psi:int->R. " ^ mlxf_psiconds ^ " /\\ " ^ mlxf_psizeta ^
    " /\\ " ^ mlxf_psint),
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxf_label_conjuncts ["pp"; "fin"; "pr"; "zc"; "zp"; "z1"]) THEN
  MP_TAC(SPECL [`p:num`; `Tp:num->bool`] MLXF_PRIME_SET_EXPONENT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `m = nproduct (Tp:num->bool) I` THEN
  DISCH_THEN(X_CHOOSE_THEN `ex:int->num`
   (mlxf_label_conjuncts ["e1"; "e2"; "e3"; "e4"])) THEN
  SUBGOAL_THEN
   `!a b. (a == b) (mod p)
          ==> ring_pow r (zeta:R) a = ring_pow r zeta b`
  (LABEL_TAC "cg") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CONG] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `zeta:R`; `p:num`]
      RING_POW_MOD_ORDER_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\d:int. if coprime(d,&m) then ring_pow r (zeta:R) (ex d)
            else ring_1 r` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`d:int`; `d':int`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ex:int->num) d = ex d' /\ (coprime(d,&m) <=> coprime(d':int,&m))`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [USE_THEN "e1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC(INTEGER_RULE
       `!d d' n:int. (d == d') (mod n)
                     ==> (coprime(d,n) <=> coprime(d',n))`) THEN
      FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`d:int`; `d':int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(d * d':int,&m)` ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!d d' n:int. coprime(d,n) /\ coprime(d',n)
                     ==> coprime(d * d',n)`) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`; `zeta:R`; `(ex:int->num) d`;
                   `(ex:int->num) d'`] RING_POW_ADD) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "cg" MATCH_MP_TAC THEN USE_THEN "e2" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[INT_COPRIME_1] THEN
    TRANS_TAC EQ_TRANS `ring_pow r (zeta:R) 0` THEN CONJ_TAC THENL
     [USE_THEN "cg" MATCH_MP_TAC THEN USE_THEN "e3" ACCEPT_TAC;
      REWRITE_TAC[RING_POW_0]];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`; `zeta:R`; `(ex:int->num) d`; `p:num`]
      RING_POW_POW) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_pow r (zeta:R) 0` THEN CONJ_TAC THENL
     [USE_THEN "cg" MATCH_MP_TAC THEN
      MATCH_ACCEPT_TAC(NUMBER_RULE `!a p:num. (a * p == 0) (mod p)`);
      REWRITE_TAC[RING_POW_0]];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(ex:int->num) d` THEN REFL_TAC;
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "e4" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_pow r (zeta:R) (ex(d:int)) = zeta`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS `ring_pow r (zeta:R) 1` THEN CONJ_TAC THENL
     [USE_THEN "cg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_POW_1 THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant tr^2 - 4 det of a 2 x 2 matrix over a commutative ring:  *)
(* that of x m is x^2 times that of m. A ring homomorphism pr carries an     *)
(* identity t1^2 - 4 d1 = c^2 x to its images; so if a matrix mA over the    *)
(* target has the trace and the determinant of the image of c m, its         *)
(* discriminant is pr(c)^2 times the image of that of m.                     *)
(* ------------------------------------------------------------------------- *)

let MLXF_MAT2_DISC_SCALAR = prove
 (`!(r:A ring) x (m:A^2^2).
        x IN ring_carrier r /\ ring_matrix r m
        ==> ring_sub r
              (ring_pow r (ring_matrix_trace r
                 (ring_matrix_mul r (ring_matrix_scalar r x) m)) 2)
              (ring_mul r (ring_of_num r 4)
                 (ring_matrix_det r
                    (ring_matrix_mul r (ring_matrix_scalar r x) m))) =
            ring_mul r (ring_pow r x 2)
              (ring_sub r (ring_pow r (ring_matrix_trace r m) 2)
                 (ring_mul r (ring_of_num r 4) (ring_matrix_det r m)))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_NORM_TAC THEN RING_TAC);;

let MLXF_DISC_HOMOMORPHISM = prove
 (`!(tt:E ring) (tp:F ring) (pr:E->F) t1 d1 c x.
        ring_homomorphism (tt,tp) pr /\
        t1 IN ring_carrier tt /\ d1 IN ring_carrier tt /\
        c IN ring_carrier tt /\ x IN ring_carrier tt /\
        ring_sub tt (ring_pow tt t1 2) (ring_mul tt (ring_of_num tt 4) d1) =
        ring_mul tt (ring_pow tt c 2) x
        ==> ring_sub tp (ring_pow tp (pr t1) 2)
                        (ring_mul tp (ring_of_num tp 4) (pr d1)) =
            ring_mul tp (ring_pow tp (pr c) 2) (pr x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxf_label_conjuncts ["hom"; "t1"; "d1"; "cc"; "xx"; "eq"]) THEN
  REMOVE_THEN "eq" (MP_TAC o AP_TERM `pr:E->F`) THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                 RING_POW; RING_MUL; RING_OF_NUM]));;

let MLXF_DISC_TRANSFER = prove
 (`!(tt:E ring) (tp:F ring) (pr:E->F) c (m:E^2^2) (mA:F^2^2).
        ring_homomorphism (tt,tp) pr /\ c IN ring_carrier tt /\
        ring_matrix tt m /\
        ring_matrix_trace tp mA =
        pr (ring_matrix_trace tt
             (ring_matrix_mul tt (ring_matrix_scalar tt c) m)) /\
        ring_matrix_det tp mA =
        pr (ring_matrix_det tt
             (ring_matrix_mul tt (ring_matrix_scalar tt c) m))
        ==> ring_sub tp (ring_pow tp (ring_matrix_trace tp mA) 2)
              (ring_mul tp (ring_of_num tp 4) (ring_matrix_det tp mA)) =
            ring_mul tp (ring_pow tp (pr c) 2)
              (pr (ring_sub tt (ring_pow tt (ring_matrix_trace tt m) 2)
                    (ring_mul tt (ring_of_num tt 4)
                                 (ring_matrix_det tt m))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxf_label_conjuncts ["hom"; "cc"; "mm"; "tr"; "dt"]) THEN
  USE_THEN "tr" SUBST1_TAC THEN USE_THEN "dt" SUBST1_TAC THEN
  MATCH_MP_TAC MLXF_DISC_HOMOMORPHISM THEN EXISTS_TAC `tt:E ring` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hom" ACCEPT_TAC;
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER];
    REWRITE_TAC[RING_MATRIX_DET];
    USE_THEN "cc" ACCEPT_TAC;
    SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
             RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    MATCH_MP_TAC MLXF_MAT2_DISC_SCALAR THEN CONJ_TAC THENL
     [USE_THEN "cc" ACCEPT_TAC; USE_THEN "mm" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Scalar slices rings (FLT/slicedomain.ml): the class of a power            *)
(* series in the variables s is an element of the ring on s; the polynomial  *)
(* 4 (a^2 + b c) in three variables of s is such a power series.             *)
(* ------------------------------------------------------------------------- *)

let MLXF_SLICES_COSET = prove
 (`!(r:R ring) (s:V->bool) (ks:X->bool) (xv:X->R) (y:X->num->V) P.
        P IN ring_carrier(powser_ring r s)
        ==> ring_coset (powser_ring r s)
              (ideal_generated (powser_ring r s)
                (UNIONS {slice_relations r (xv a) (y a) | a | a IN ks})) P IN
            ring_carrier(scalar_slices_ring r s ks xv y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[scalar_slices_ring] THEN
  SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `P:(V->num)->R` THEN
  ASM_REWRITE_TAC[]);;

let MLXF_POWSER_DISC = prove
 (`!(r:R ring) (s:V->bool) a b c.
        a IN s /\ b IN s /\ c IN s
        ==> poly_mul r (poly_const r (ring_of_num r 4))
              (poly_add r (poly_mul r (poly_var r a) (poly_var r a))
                          (poly_mul r (poly_var r b) (poly_var r c))) IN
            ring_carrier(powser_ring r s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(powser_ring (r:R ring) (s:V->bool)) /\
          y IN ring_carrier(powser_ring r s)
          ==> poly_mul r x y IN ring_carrier(powser_ring r s) /\
              poly_add r x y IN ring_carrier(powser_ring r s)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`powser_ring (r:R ring) (s:V->bool)`;
                   `x:(V->num)->R`; `y:(V->num)->R`] RING_MUL) THEN
    MP_TAC(ISPECL [`powser_ring (r:R ring) (s:V->bool)`;
                   `x:(V->num)->R`; `y:(V->num)->R`] RING_ADD) THEN
    ASM_REWRITE_TAC[CONJUNCT2 POWSER_RING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* A unit class c modulo L is the class of the number num_of_int c.          *)
(* ------------------------------------------------------------------------- *)

let MLXF_UNIT_CLASS_REM = prove
 (`!L c. ~(L = 0) /\ c IN group_carrier(unit_group(integer_mod_ring L))
         ==> &(num_of_int c) rem &L = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `L:num` ML_IAC_RA90_UNIT_VIEW) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:int` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* A Taylor-Wiles set of level n is one of level 0 (the congruence modulo    *)
(* p^0 = 1 is empty).                                                        *)
(* ------------------------------------------------------------------------- *)

let MLXF_TW_SET_ZERO = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) Sg p n Q.
        tw_set qb k rb Sg p n Q ==> tw_set qb k rb Sg p 0 Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tw_set; EXP; CONG_MOD_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "q" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke ring of a Taylor-Wiles module (FLT/heckeinst.ml) is the         *)
(* image of the localized polynomial ring: the classes of the generators and *)
(* of the constants lie in that ring, and every element of the Hecke ring is *)
(* the operator of an element of it (ML_IAC_RA83_OP_SUB_PHI of               *)
(* FLT/ml_q_iacore.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let MLXF_HECKE_RING_IMAGE = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K).
        ~(cohcarrier_tw_level N Q = 0) /\
        cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
          subgroup_of unit_group(integer_mod_ring(cohcarrier_tw_level N Q)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!t. t IN cohcarrier_gens (cohcarrier_tw_level N Q) sp
             ==> th t IN ring_carrier k)
        ==> (!t. t IN cohcarrier_gens (cohcarrier_tw_level N Q) sp
                 ==> cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                       alg th (poly_var r t) IN
                     ring_carrier(cohcarrier_ml_at_ring r
                       (cohcarrier_tw_level N Q) sp k alg th)) /\
            (!c. c IN ring_carrier r
                 ==> cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                       alg th (poly_const r c) IN
                     ring_carrier(cohcarrier_ml_at_ring r
                       (cohcarrier_tw_level N Q) sp k alg th)) /\
            (!x. x IN ring_carrier
                       (cohcarrier_tw_hecke_ring r p N Tp Q sp k alg th)
                 ==> ?P. P IN ring_carrier(cohcarrier_ml_at_ring r
                               (cohcarrier_tw_level N Q) sp k alg th) /\
                         RESTRICTION
                          (group_carrier
                            (FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
                          (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th) P) =
                         x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxf_label_conjuncts ["l0"; "hsub"; "fk"; "ha"; "thk"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `cohcarrier_tw_level N Q`; `sp:num->bool`; `k:K ring`;
    `alg:R->K`; `th:num+int->K`] ML_IA_FR_CARRIER) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frg") (LABEL_TAC "frc")) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `cohcarrier_tw_level N Q`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`]
   MLREP_ML_AT_SETUP) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  REWRITE_TAC[GSYM cohcarrier_tw_ml] THEN
  DISCH_THEN(LABEL_TAC "mod" o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "frg" ACCEPT_TAC; USE_THEN "frc" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) sp
       (k:K ring) alg (th:num+int->K)`;
    `FST(cohcarrier_tw_ml (r:R ring) p N Tp Q sp (k:K ring) alg
           (th:num+int->K))`;
    `SND(cohcarrier_tw_ml (r:R ring) p N Tp Q sp (k:K ring) alg
           (th:num+int->K))`;
    `cohcarrier_gens (cohcarrier_tw_level N Q) sp`;
    `\gx:num+int.
        SND(cohcarrier_tw_ml (r:R ring) p N Tp Q sp (k:K ring) alg
              (th:num+int->K))
           (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k alg th
              (poly_var r gx))`;
    `\gx:num+int.
        cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) sp
          (k:K ring) alg (th:num+int->K) (poly_var r gx)`]
   ML_IAC_RA83_OP_SUB_PHI) THEN
  REWRITE_TAC[PAIR] THEN
  SUBGOAL_THEN
   `cohcarrier_heckedata_op_subalgebra
     (cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) sp
        (k:K ring) alg (th:num+int->K))
     (cohcarrier_tw_ml r p N Tp Q sp k alg th)
     (cohcarrier_gens (cohcarrier_tw_level N Q) sp)
     (\gx. SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
            (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k alg th
               (poly_var r gx))) =
    cohcarrier_tw_hecke_ring r p N Tp Q sp k alg th`
  SUBST1_TAC THENL [REWRITE_TAC[cohcarrier_tw_hecke_ring]; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "mod" ACCEPT_TAC; USE_THEN "frg" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* THE PIECES OF TEXT OF THE STATEMENTS. The frame is that of                *)
(* FLT/ml_aut_repchi_ring.ml: X = the type of the elements of the            *)
(* Taylor-Wiles module, E = X -> X that of the elements of its Hecke ring,   *)
(* XQ and EQ the same for the quotient by a character of the diamonds. The   *)
(* texts are those of the statements of FLT/ml_aut_repchi.ml,                *)
(* FLT/ml_q_psitrace.ml, FLT/ml_q_psislice.ml,                               *)
(* FLT/ml_q_psiselmer.ml and FLT/ml_q_psidiam.ml, so that the                *)
(* hypotheses of those theorems are met letter for letter.                   *)
(* ========================================================================= *)

let mlxfr_x = "((int^2^2->R)#((num+int->num)->R)->bool)";;
let mlxfr_e = "(" ^ mlxfr_x ^ "->" ^ mlxfr_x ^ ")";;
let mlxfr_q0 = "(subfield_generated (qb:A ring) {},qb)";;
let mlxfr_gq = "(galois_group (subfield_generated (qb:A ring) {},qb) I)";;
let mlxfr_lv = "(cohcarrier_tw_level N Q)";;
let mlxfr_un = "(group_carrier(unit_group(integer_mod_ring " ^ mlxfr_lv ^
               ")))";;
let mlxfr_tp gn = if gn then "(Tp:num->bool)" else "{}";;
let mlxfr_vq gn = if gn then "(Tp UNION Q)" else "Q";;
let mlxfr_hq gn = "(cohcarrier_tw_units p " ^ mlxfr_lv ^ " " ^ mlxfr_vq gn ^
                  ")";;
let mlxfr_th = "(ia_tw_theta (thetabar:num+int->K) Q (al:num->K))";;
let mlxfr_ml gn = "(cohcarrier_tw_ml (r:R ring) p N " ^ mlxfr_tp gn ^
  " Q sp (k:K ring) (alg:R->K) " ^ mlxfr_th ^ ")";;
let mlxfr_tt gn = "(cohcarrier_tw_hecke_ring (r:R ring) p N " ^ mlxfr_tp gn ^
  " Q sp (k:K ring) (alg:R->K) " ^ mlxfr_th ^ ")";;
let mlxfr_fr = "(cohcarrier_ml_at_frac (r:R ring) " ^ mlxfr_lv ^
               " sp (k:K ring) (alg:R->K) " ^ mlxfr_th ^ ")";;
let mlxfr_hop gn t =
  "(RESTRICTION (group_carrier(FST " ^ mlxfr_ml gn ^ ")) (SND " ^
  mlxfr_ml gn ^ " (" ^ mlxfr_fr ^ " (poly_var r (" ^ t ^ ")))))";;
let mlxfr_hco gn c =
  "(RESTRICTION (group_carrier(FST " ^ mlxfr_ml gn ^ ")) (SND " ^
  mlxfr_ml gn ^ " (" ^ mlxfr_fr ^ " (poly_const r (" ^ c ^ ")))))";;
let mlxfr_gs =
  "({(INL lg:num+int) | lg | prime lg /\\ ~(lg IN sp) /\\ ~(lg divides " ^
  mlxfr_lv ^ ")} UNION {(INR dg:num+int) | dg | dg IN " ^ mlxfr_un ^
  "} UNION {(INL qg:num+int) | qg | qg IN Q})";;
let mlxfr_tr gn =
  "(subring_generated " ^ mlxfr_tt gn ^ " (IMAGE (\\t. " ^ mlxfr_hop gn "t" ^
  ") " ^ mlxfr_gs ^ " UNION IMAGE (\\c. " ^ mlxfr_hco gn "c" ^
  ") (ring_carrier r)))";;
let mlxfr_m3 x y z =
  "(ring_mul (integer_mod_ring " ^ mlxfr_lv ^ ") (ring_mul (integer_mod_ring "
  ^ mlxfr_lv ^ ") (" ^ x ^ ") (" ^ y ^ ")) (" ^ z ^ "))";;
let mlxfr_cl u = "(&" ^ u ^ " rem &" ^ mlxfr_lv ^ ")";;
let mlxfr_setting gn =
  "prime p /\\ ~(p = 2) /\\ field (k:K ring) /\\ FINITE(ring_carrier k) /\\ " ^
  "ring_char k = p /\\ ring_homomorphism ((r:R ring),k) (alg:R->K) /\\ " ^
  "IMAGE alg (ring_carrier r) = ring_carrier k /\\ " ^
  "ia2_ca_hyp r /\\ DVR r /\\ ring_char r = 0 /\\ " ^
  "~ring_unit r (ring_of_num r p) /\\ " ^
  "(!t. (thetabar:num+int->K) t IN ring_carrier k) /\\ " ^
  "(!d. thetabar (INR d) = ring_1 k) /\\ " ^
  "qbar_setting (qb:A ring) /\\ FINITE (Sg:(A->bool)->bool) /\\ " ^
  "FINITE (sp:num->bool) /\\ " ^
  "residual_galois_rep " ^ mlxfr_q0 ^ " I k (rb:(A->A)->K^2^2) /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlxfr_q0 ^ " I k rb /\\ " ^
  "(!s. s IN group_carrier " ^ mlxfr_gq ^ " " ^
  "==> ?x y. x IN ring_carrier k /\\ y IN ring_carrier k /\\ " ^
  "ring_matrix_trace k (rb s) = ring_add k x y /\\ " ^
  "ring_matrix_det k (rb s) = ring_mul k x y) /\\ " ^
  "(!u. u subgroup_of " ^ mlxfr_gq ^ " /\\ " ^
  "{left_coset " ^ mlxfr_gq ^ " s u | s | s IN group_carrier " ^ mlxfr_gq ^
  "} HAS_SIZE 2 " ^
  "==> absolutely_irreducible_group_module k (subgroup_generated " ^
  mlxfr_gq ^ " u) (free_module k {i | i < dimindex(:2)}) " ^
  "(matrix_action k rb)) /\\ " ^
  "~(N = 0) /\\ " ^
  (if gn then "(!v. v IN (Tp:num->bool) ==> prime v /\\ v divides N /\\ " ^
              "~((v * v) divides N)) /\\ " else "") ^
  "(!l. prime l /\\ l divides N * p " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "ia_theta_frob qb rb k sp thetabar /\\ " ^
  "(!l. prime l /\\ l IN sp " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "1 <= n /\\ tw_set qb k rb Sg p n Q /\\ " ^
  "ia_tw_alpha k thetabar Q (al:num->K) /\\ " ^
  "ia_modular_level r N sp k alg thetabar /\\ " ^
  "ml_non_eisenstein k sp thetabar /\\ " ^
  "p IN sp /\\ (!q. prime q /\\ q divides N ==> q IN sp)" ^
  (if gn then " /\\ ~(p IN Tp)" else "");;
let mlxfr_tw_side gn d l = d ^ " IN " ^ mlxfr_un ^ " /\\ " ^
  mlxfr_m3 d d (mlxfr_cl l) ^ " IN " ^ mlxfr_hq gn;;
let mlxfr_traces gn rg w rho =
  "(!l v m f d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlxfr_lv ^
  ") /\\ valuation_lies_over qb (v,m) l /\\ is_frobenius_at " ^ mlxfr_q0 ^
  " I (v,m) l f /\\ " ^ mlxfr_tw_side gn "d" "l" ^
  " ==> ring_matrix_trace " ^ rg ^ " (" ^ rho ^ " f) = ring_mul " ^ rg ^
  " " ^ w (mlxfr_hop gn "INR d") ^ " " ^ w (mlxfr_hop gn "INL l") ^
  " /\\ ring_matrix_det " ^ rg ^ " (" ^ rho ^ " f) = ring_of_num " ^ rg ^
  " l)";;
let mlxfr_wi (s:string) = s;;
let mlxfr_res_hyps gn rg pt gens =
  "residue_map (" ^ rg ^ ",k) (" ^ pt ^ ":" ^ mlxfr_e ^ "->K) /\\ " ^
  "(!c. c IN ring_carrier r ==> " ^ pt ^ " " ^ mlxfr_hco gn "c" ^
  " = alg c) /\\ " ^
  "(!t. t IN " ^ gens ^ " ==> " ^ pt ^ " " ^ mlxfr_hop gn "t" ^ " = " ^
  mlxfr_th ^ " t)";;
let mlxfr_pt_hyps gn = mlxfr_res_hyps gn (mlxfr_tr gn) "pT" mlxfr_gs;;
let mlxfr_pt = "((" ^ mlxfr_e ^ "->bool)#(" ^ mlxfr_e ^ "->bool)->bool)";;
let mlxfr_adic gn = "galois_rep_adic " ^ mlxfr_q0 ^ " I " ^ mlxfr_tr gn ^
  " (ring_kernel (" ^ mlxfr_tr gn ^ ",k) pT) rho";;
let mlxfr_resid = "(!s. s IN group_carrier " ^ mlxfr_gq ^
  " ==> ring_matrix_map pT (rho s) = rb s)";;
let mlxfr_detcyc gn = "galois_rep_det_cyclotomic " ^ mlxfr_q0 ^ " I " ^
  mlxfr_tr gn ^ " (ring_kernel (" ^ mlxfr_tr gn ^ ",k) pT) rho p";;
let mlxfr_atp gn at_p = at_p ^ " " ^ mlxfr_q0 ^ " I " ^ mlxfr_tr gn ^
  " (ring_kernel (" ^ mlxfr_tr gn ^ ",k) pT) rho p";;
let mlxfr_cj_hyps =
  "(cj:A->A) IN group_carrier " ^ mlxfr_gq ^ " /\\ " ^
  "group_mul " ^ mlxfr_gq ^ " cj cj = group_id " ^ mlxfr_gq ^ " /\\ " ^
  "ring_matrix_det k ((rb:(A->A)->K^2^2) cj) = ring_neg k (ring_1 k)";;

let mlxf_remove (sub:string) (s:string) =
  let n = String.length sub and m = String.length s in
  let rec find i = if i + n > m then failwith "mlxf_remove"
                   else if String.sub s i n = sub then i else find (i + 1) in
  let i = find 0 in String.sub s 0 i ^ String.sub s (i + n) (m - i - n);;
let mlxf_frame = mlxf_remove
  ("1 <= n /\\ tw_set qb k rb Sg p n Q /\\ " ^
   "ia_tw_alpha k thetabar Q (al:num->K) /\\ ") (mlxfr_setting true);;
let mlxf_fb =
  "(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N " ^
  "(Tp:num->bool) (sp:num->bool) (k:K ring) (alg:R->K) " ^
  "(thetabar:num+int->K)";;
let mlxf_q0 = mlxfr_q0 and mlxf_gq = mlxfr_gq and mlxf_lv = mlxfr_lv;;
let mlxf_h = "~(p EXP 2 divides CARD(IMAGE (matrix_action k rb) " ^
  "(group_carrier " ^ mlxf_gq ^ ")))";;
let mlxf_a2u = "(!l. prime l /\\ ~(l divides N * p) ==> " ^
  "galois_rep_unramified_at " ^ mlxf_q0 ^ " I (general_linear_group k) rb l)";;
let mlxf_a3 =
  "(!v. v IN Tp ==> (v == 1) (mod p) /\\ galois_rep_unramified_at " ^
  mlxf_q0 ^ " I (general_linear_group k) rb v /\\ " ^
  "(!(vw:A->bool) (m:A->bool) (f:A->A). valuation_lies_over qb (vw,m) v /\\ " ^
  "is_frobenius_at " ^ mlxf_q0 ^ " I (vw,m) v f " ^
  "==> ?c. c IN ring_carrier k /\\ rb f = ring_matrix_scalar k c)) /\\ " ^
  "(!w. prime w /\\ w divides N /\\ ~(w = p) /\\ ~(w IN Tp) " ^
  "==> ~(w EXP 2 divides N) /\\ ~galois_rep_unramified_at " ^ mlxf_q0 ^
  " I (general_linear_group k) rb w)";;
let mlxf_xq = "(" ^ mlxfr_x ^ "->bool)";;
let mlxf_eq = "(" ^ mlxf_xq ^ "->" ^ mlxf_xq ^ ")";;
let mlxf_dt = "(cohcarrier_tw_diamonds_at " ^ mlxf_lv ^ " Tp)";;
let mlxf_mp = "(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlxfr_th ^ " " ^ mlxf_dt ^ " (psi:int->R))";;
let mlxf_tp = "(cohcarrier_tw_char_hecke_ring (r:R ring) p N Tp Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlxfr_th ^ " " ^ mlxf_dt ^ " (psi:int->R))";;
let mlxf_pop pp = "(RESTRICTION (group_carrier(FST " ^ mlxf_mp ^ ")) (SND " ^
  mlxf_mp ^ " (" ^ pp ^ ")))";;
let mlxf_pho t = mlxf_pop (mlxfr_fr ^ " (poly_var r (" ^ t ^ "))");;
let mlxf_pco c = mlxf_pop (mlxfr_fr ^ " (poly_const r (" ^ c ^ "))");;
let mlxf_iv = "(group_carrier(inertia_group " ^ mlxf_q0 ^
  " I (subring_generated qb ((Vq:num->A->bool) v)) ((Mq:num->A->bool) v)))";;
let mlxf_dv = "(decomposition_group " ^ mlxf_q0 ^
  " I ((Mq:num->A->bool) v INTER ring_carrier(ring_of_integers qb)))";;
let mlxf_tame =
  "(!v. v IN Tp ==> valuation_lies_over qb ((Vq:num->A->bool) v,Mq v) v /\\ " ^
  "(sgv:num->A->A) v IN " ^ mlxf_iv ^ " /\\ " ^
  "is_frobenius_at " ^ mlxf_q0 ^ " I (Vq v,Mq v) v ((frv:num->A->A) v) /\\ " ^
  "(!t. t IN " ^ mlxf_iv ^ " ==> ?(j:num) x w. x IN " ^ mlxf_iv ^
  " /\\ w IN " ^
  mlxf_iv ^ " /\\ t = group_mul " ^ mlxf_gq ^ " (group_mul " ^ mlxf_gq ^
  " (group_pow " ^ mlxf_gq ^ " (sgv v) j) (group_pow " ^ mlxf_gq ^
  " x p)) (group_pow " ^ mlxf_gq ^ " w p)) /\\ " ^
  "group_carrier " ^ mlxf_dv ^ " SUBSET " ^
  "(subtopology (krull_topology " ^ mlxf_q0 ^ " I) (group_carrier " ^ mlxf_dv ^
  ")) closure_of group_carrier(subgroup_generated " ^ mlxf_dv ^
  " (frv v INSERT " ^ mlxf_iv ^ ")))";;
let mlxf_acts s m w = "(!z. z IN ring_carrier qb /\\ ring_pow qb z (" ^ m ^
  ") = ring_1 qb ==> " ^ s ^ " z = ring_pow qb z " ^ w ^ ")";;
let mlxf_atp (flat:bool) =
  if flat then "~(p divides N)"
  else "p divides N /\\ ~(p EXP 2 divides N) /\\ " ^
       "~ia_modular_level r (N DIV p) sp k alg thetabar";;
let mlxf_top_hyps (flat:bool) =
  mlxf_frame ^ " /\\ " ^ mlxfr_cj_hyps ^ " /\\ " ^ mlxf_zeta ^ " /\\ " ^
  mlxf_h ^ " /\\ " ^ mlxf_a3 ^ " /\\ " ^ mlxf_atp flat;;
let mlxf_s0 = "{(v:num,i:num) | v,i | v IN (Tp:num->bool) /\\ i IN 1..6}";;
let mlxf_sv = "(" ^ mlxf_s0 ^
  " UNION {(0,i:num) | i | i < rr - 3 * CARD (Tp:num->bool)})";;
let mlxf_xvc = "(!v. v IN Tp ==> (xv:num->R) v IN ring_carrier r /\\ " ^
  "~(xv v = ring_1 r) /\\ ring_pow r (xv v) p = ring_1 r)";;
let mlxf_ar =
  "(subring_generated " ^ mlxf_tp ^ " (asub:" ^ mlxf_eq ^ "->bool))";;
let mlxf_ker rg pm = "(ring_kernel (" ^ rg ^ ",k) " ^ pm ^ ")";;
let mlxf_disc rg m = "(ring_sub " ^ rg ^ " (ring_pow " ^ rg ^
  " (ring_matrix_trace " ^ rg ^ " (" ^ m ^ ")) 2) (ring_mul " ^ rg ^
  " (ring_of_num " ^ rg ^ " 4) (ring_matrix_det " ^ rg ^ " (" ^ m ^ "))))";;
let mlxf_c0 = "(((num#num->num)->R)->bool)";;

(* ------------------------------------------------------------------------- *)
(* The slices. S0 = mlxf_s0 are the variables of the slices over Tp, SV =    *)
(* mlxf_sv those with the rr - 3 CARD Tp further variables (0,i); for a set  *)
(* s of variables: the ideal of the slice relations, the class of a power    *)
(* series, the slices ring; the polynomial 4 (f1^2 + f2 f3) of the slice at  *)
(* v; the hypothesis ml_ia_psi_rep_hyp of the head at the slices ring on SV, *)
(* the class of that polynomial at v0 and the classes of the constants.      *)
(* ------------------------------------------------------------------------- *)

let mlxf_rel s =
  "(ideal_generated (powser_ring (r:R ring) " ^ s ^ ") (UNIONS " ^
  "{slice_relations r ((xv:num->R) a) (\\i:num. (a,i)) | a | " ^
  "a IN (Tp:num->bool)}))";;
let mlxf_cos s pp =
  "(ring_coset (powser_ring (r:R ring) " ^ s ^ ") " ^ mlxf_rel s ^
  " (" ^ pp ^ "))";;
let mlxf_slr s =
  "(scalar_slices_ring (r:R ring) " ^ s ^ " (Tp:num->bool) (xv:num->R) " ^
  "(\\(v:num) (i:num). (v,i)))";;
let mlxf_dpoly v =
  "poly_mul (r:R ring) (poly_const r (ring_of_num r 4)) (poly_add r " ^
  "(poly_mul r (poly_var r (" ^ v ^ ",4)) (poly_var r (" ^ v ^ ",4))) " ^
  "(poly_mul r (poly_var r (" ^ v ^ ",5)) (poly_var r (" ^ v ^ ",6))))";;
let mlxf_atom =
  "ml_ia_psi_rep_hyp (qb:A ring) rb Sg (r:R ring) p N Tp sp (k:K ring) " ^
  "alg thetabar psi " ^ mlxf_slr mlxf_sv ^ " " ^
  mlxf_cos mlxf_sv (mlxf_dpoly "(v0:num)") ^
  " (\\c. " ^ mlxf_cos mlxf_sv "poly_const r c" ^ ") rr v0";;

(* the conclusion of the main theorems: psi, rr, xv *)
let mlxf_top_concl =
  "?(psi:int->R) rr (xv:num->R). " ^ mlxf_psiconds ^ " /\\ " ^
  mlxf_psizeta ^ " /\\ " ^ mlxf_xvc ^ " /\\ 3 * CARD Tp <= rr /\\ " ^
  "(!v0. v0 IN Tp ==> " ^ mlxf_atom ^ ")";;

(* xv v is psi at the exponent of sgv v on the roots of unity of order the   *)
(* product of Tp                                                             *)
let mlxf_xvdef =
  "(!v u. v IN Tp /\\ " ^
  mlxf_acts "(sgv:num->A->A) v" "nproduct Tp I" "u" ^
  " ==> (xv:num->R) v = (psi:int->R) (&u))";;

(* the condition at p for the representations over the trace ring of a       *)
(* Taylor-Wiles level that reduce to rb and have the twisted traces and the  *)
(* cyclotomic determinant: flat at p and p prime to N, or strictly ordinary  *)
(* at p and p dividing N exactly once; at one level, and at all levels       *)
let mlxf_atpq =
  "(!pT (rho:(A->A)->" ^ mlxfr_e ^ "^2^2). " ^ mlxfr_pt_hyps true ^
  " /\\ " ^ mlxfr_adic true ^ " /\\ " ^ mlxfr_resid ^ " /\\ " ^
  mlxfr_traces true (mlxfr_tr true) mlxfr_wi "rho" ^ " /\\ " ^
  mlxfr_detcyc true ^ " ==> ~(p divides N) /\\ " ^
  mlxfr_atp true "galois_rep_flat_at" ^
  " \\/ p divides N /\\ ~(p EXP 2 divides N) /\\ " ^
  mlxfr_atp true "galois_rep_strict_ordinary_at" ^ ")";;
let mlxf_atph =
  "(!n Q (al:num->K). 1 <= n /\\ tw_set qb k rb Sg p n Q /\\ " ^
  "ia_tw_alpha k thetabar Q al ==> " ^ mlxf_atpq ^ ")";;

(* a variable of a type given as text; the variables of the proofs *)
let mlxf_var (name:string) (ty:string) =
  mlxf_parse ("(" ^ name ^ ":" ^ ty ^ ")");;
let mlxf_v_pT = mlxf_var "pT" (mlxfr_e ^ "->K")
and mlxf_v_pF = mlxf_var "pF" (mlxfr_e ^ "->K")
and mlxf_v_pP = mlxf_var "pP" (mlxf_eq ^ "->K")
and mlxf_v_pr = mlxf_var "pr" (mlxfr_e ^ "->" ^ mlxf_eq)
and mlxf_v_rho = mlxf_var "rho" ("(A->A)->" ^ mlxfr_e ^ "^2^2")
and mlxf_v_rhu = mlxf_var "rhu" ("(A->A)->" ^ mlxfr_e ^ "^2^2")
and mlxf_v_asub = mlxf_var "asub" (mlxf_eq ^ "->bool")
and mlxf_v_rhoA = mlxf_var "rhoA" ("(A->A)->" ^ mlxf_eq ^ "^2^2")
and mlxf_v_kap = mlxf_var "kap" (mlxf_c0 ^ "->" ^ mlxf_eq)
and mlxf_v_pb = mlxf_var "pb" (mlxf_c0 ^ "->K")
and mlxf_v_h = mlxf_var "h" (mlxf_c0 ^ "->" ^ mlxf_eq)
and mlxf_v_x = mlxf_var "x" ("num->" ^ mlxf_eq);;

(* a theorem specialized at the variables of its own binders, with asub for  *)
(* the binder of the type of the trace algebra                               *)
let mlxf_spec_all (th:thm) : thm =
  let vs = fst(strip_forall(concl th)) in
  SPECL (map (fun v -> if type_of v = type_of mlxf_v_asub
                       then mlxf_v_asub else v) vs) th;;

(* ------------------------------------------------------------------------- *)
(* Terms made by code, so that they are the terms of the cited theorems:     *)
(* the hypothesis of the head with its definition and its lets written out   *)
(* (mlxf_atom_unfold) and the clauses on (h, j, rho) inside it; the          *)
(* statement on the generators of ML_IAX_GEN_H at one Taylor-Wiles set Q, at *)
(* the types of the Hecke ring of the psi-quotient and of the slices ring.   *)
(* ------------------------------------------------------------------------- *)

let mlxf_atom_tm = mlxf_parse mlxf_atom;;

let mlxf_atom_unfold =
  CONV_RULE(RAND_CONV(TOP_DEPTH_CONV let_CONV THENC
                      TOP_DEPTH_CONV BETA_CONV))
   (PURE_ONCE_REWRITE_CONV[ml_ia_psi_rep_hyp] mlxf_atom_tm);;

(* ?h j rho. the seven clauses; Q, al, v0 free *)
let mlxf_clauses_tm =
  let unf = rand(concl mlxf_atom_unfold) in
  let b1 = snd(dest_exists(snd(dest_forall unf))) in
  rand(snd(dest_forall(last(conjuncts b1))));;

let mlxf_gen_inst =
  INST_TYPE [type_of(mlxf_var "x" mlxf_eq),`:B`;
             type_of(mlxf_var "x" mlxf_c0),`:C`] ML_IAX_GEN_H;;

(* !a pa rhoA lb pb kap. .. ==> 3 * CARD Tp <= rr /\ ?x. ..; Q, rr free *)
let mlxf_genq_tm =
  let bod = snd(strip_forall(concl mlxf_gen_inst)) in
  let b1 = snd(dest_exists(rand bod)) in
  let b2 = snd(dest_exists(rand(snd(dest_forall b1)))) in
  last(conjuncts b2);;

(* close an open body over the named variables that occur free in it *)
let mlxf_close (names:string list) (body:term) =
  let fs = frees body in
  list_mk_forall
   (map (fun n -> find (fun v -> fst(dest_var v) = n) fs) names,body);;

(* the hypotheses of a level, and the statement of the level theorem *)
let mlxf_level_hyps = mlxf_parse
 (mlxfr_setting true ^ " /\\ " ^ mlxfr_cj_hyps ^ " /\\ " ^ mlxf_psiconds ^
  " /\\ " ^ mlxf_psint ^ " /\\ " ^ mlxf_a3 ^ " /\\ " ^ mlxf_tame ^ " /\\ " ^
  mlxf_xvdef ^ " /\\ " ^ mlxf_atpq);;

let mlxf_nset = length(conjuncts(mlxf_parse(mlxfr_setting true)));;

let mlxf_level_tm =
  let con = mlxf_parse (mlxf_xvc ^ " /\\ 3 * CARD (Tp:num->bool) <= rr")
  and v0 = mlxf_parse "v0:num" in
  let cl = mk_forall(v0,
    mk_imp(mlxf_parse "(v0:num) IN (Tp:num->bool)",mlxf_clauses_tm)) in
  mlxf_close
   ["qb";"rb";"Sg";"r";"p";"N";"Tp";"Q";"sp";"k";"alg";"thetabar";"n";"al";
    "cj";"psi";"Vq";"Mq";"sgv";"frv";"xv";"rr"]
   (mk_imp(list_mk_conj(conjuncts mlxf_level_hyps @ [mlxf_genq_tm]),
           list_mk_conj(conjuncts con @ [cl])));;

(* a theorem that is a conjunction, cut after its first n conjuncts *)
let mlxf_split_at (n:int) (th:thm) : thm * thm =
  let rec go n th =
    if n <= 0 then ([],th) else
    let (l,rest) = go (n - 1) (CONJUNCT2 th) in
    (CONJUNCT1 th :: l,rest) in
  let (l,rest) = go n th in (end_itlist CONJ l,rest);;

(* ------------------------------------------------------------------------- *)
(* The terms of the proofs: the Hecke ring TT of the Taylor-Wiles module,    *)
(* the Hecke ring TP of the psi-quotient, the level, the trace algebra and   *)
(* its maximal ideal, the slices ring on S0, the sets of variables, the      *)
(* number of the further variables, the kernel of the residue map of TT.     *)
(* ------------------------------------------------------------------------- *)

let mlxf_t_tt = mlxf_parse (mlxfr_tt true)
and mlxf_t_tp = mlxf_parse mlxf_tp
and mlxf_t_lv = mlxf_parse mlxf_lv
and mlxf_t_ar = mlxf_parse mlxf_ar
and mlxf_t_kar =
  mlxf_parse (mlxf_ker mlxf_ar ("(pP:" ^ mlxf_eq ^ "->K)"))
and mlxf_t_bloc = mlxf_parse (mlxf_slr mlxf_s0)
and mlxf_t_s0 = mlxf_parse mlxf_s0
and mlxf_t_sv = mlxf_parse mlxf_sv
and mlxf_t_g = mlxf_parse "rr - 3 * CARD (Tp:num->bool)"
and mlxf_t_kerf =
  mlxf_parse ("ring_kernel (" ^ mlxfr_tt true ^ ",k) (pF:" ^ mlxfr_e ^
              "->K)");;

(* the map of FLT/slicefree.ml from the slices ring on SV, at the            *)
(* trace algebra, the slices on S0 = the pairs (v,i), the further variables  *)
(* (0,i), the map kap and the elements x i                                   *)
let mlxf_extend_inst =
  CONV_RULE(TOP_DEPTH_CONV BETA_CONV)
   (ISPECL
     [`r:R ring`; mlxf_t_ar; mlxf_t_kar; `Tp:num->bool`; `xv:num->R`;
      `\(v:num) (i:num). (v,i)`; mlxf_t_s0; mlxf_t_sv; `\i:num. (0,i)`;
      mlxf_t_g; mlxf_v_kap; mlxf_v_x]
     SCALAR_SLICES_RING_EXTEND_FREE_VARIABLES);;

(* ------------------------------------------------------------------------- *)
(* The variables of the slices: the four hypotheses on the sets S0 and SV in *)
(* the theorem of FLT/slicefree.ml hold when 0 is not in Tp.                 *)
(* ------------------------------------------------------------------------- *)

let MLXF_SLICE_VARS = prove
 (mlxf_close ["Tp";"rr"]
   (let hs = conjuncts(lhand(concl mlxf_extend_inst)) in
    mk_imp(`!v. v IN (Tp:num->bool) ==> prime v`,
           list_mk_conj [el 2 hs; el 3 hs; el 4 hs; el 5 hs])),
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET_UNION];
    SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_DIFF; IN_UNION; IN_IMAGE;
                IN_ELIM_THM; PAIR_EQ] THEN
    ASM_MESON_TAC[PRIME_0]]);;

(* ========================================================================= *)
(* THE RESIDUAL REPRESENTATION IS UNRAMIFIED OUTSIDE N p. The representation *)
(* over the trace ring of the level without Taylor-Wiles primes (Q = {},     *)
(* ML_REP_UNTWISTED of FLT/ml_aut_repchi.ml) is unramified at the            *)
(* primes that do not divide N p, and it reduces to rb.                      *)
(* ========================================================================= *)

let mlxf_al0 = `\q:num. ring_0 (k:K ring)`;;
let mlxf_inst0 =
  INST [`{}:num->bool`,`Q:num->bool`; `1`,`n:num`; mlxf_al0,`al:num->K`];;
let mlxf_setting0 =
  vsubst [`{}:num->bool`,`Q:num->bool`; `1`,`n:num`; mlxf_al0,`al:num->K`]
         (mlxf_parse (mlxfr_setting true));;

let MLXF_UNRAMIFIED_OUTSIDE = prove
 (mlxf_parse
   ("!" ^ mlxf_fb ^ " (cj:A->A). " ^ mlxf_frame ^
    " /\\ " ^ mlxfr_cj_hyps ^ " ==> " ^ mlxf_a2u),
  REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN mlxf_setting0
   (fun th -> LABEL_TAC "set" th THEN STRIP_ASSUME_TAC th) THENL
   [mlxf_conjs_tac
     [REWRITE_TAC[LE_REFL; tw_set; ia_tw_alpha; FINITE_EMPTY;
                  NOT_IN_EMPTY]];
    ALL_TAC] THEN
  USE_THEN "set" (MP_TAC o MATCH_MP MLREP_RING) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    X_CHOOSE_THEN mlxf_v_pT STRIP_ASSUME_TAC (el 12 cs) THEN
    X_CHOOSE_THEN mlxf_v_pF STRIP_ASSUME_TAC (el 13 cs)) THEN
  MP_TAC(mlxf_inst0 (SPEC_ALL ML_REP_UNTWISTED)) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [mlxf_v_pT; mlxf_v_pF]) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlxf_v_rho (X_CHOOSE_THEN mlxf_v_rhu
   (fun th -> let cs = CONJUNCTS th in
              LABEL_TAC "res" (el 1 cs) THEN LABEL_TAC "unr" (el 3 cs)))) THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) divides N) /\ ~(l = p)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l:num) divides N * p)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((p:num) divides N * p)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  USE_THEN "unr" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_level; NPRODUCT_CLAUSES; MULT_CLAUSES] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_unramified_at] THEN DISCH_THEN(LABEL_TAC "ur") THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `g:A->A`] THEN
  STRIP_TAC THEN
  USE_THEN "ur" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `g:A->A`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "rg") THEN
  USE_THEN "res" (MP_TAC o SPEC `g:A->A`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MLXB_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated (qb:A ring) v`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "rg" SUBST1_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
  MATCH_MP_TAC RESIDUE_MAP_IMP_RING_HOMOMORPHISM THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* THE LEVEL THEOREM. At one Taylor-Wiles level (n >= 1, Q, al) with the     *)
(* statement of ML_IAX_GEN_H on the generators for this Q: xv has the        *)
(* properties of the head, 3 CARD Tp <= rr, and for every v0 in Tp the       *)
(* clauses of ml_ia_psi_rep_hyp hold for a map h from the slices ring with   *)
(* rr - 3 CARD Tp further variables onto the trace algebra, the kernel of    *)
(* the residue map of the Hecke ring and the untwisted representation.       *)
(* The proof is cut into tactics that share the labels of the context.       *)
(* ========================================================================= *)

(* the terms of the proof at v0: the Frobenius element, its exponent on the  *)
(* roots of unity of order the level (a unit class) and the number of that   *)
(* class, the diamond of e, the matrices at the Frobenius element, the       *)
(* polynomial of the slice at v0, the discriminant over TT, P and u          *)
let mlxf_t_th = mlxf_parse mlxfr_th
and mlxf_t_fv0 = `(frv:num->A->A) v0`
and mlxf_s_cw =
  "cyclotomic_character (qb:A ring) " ^ mlxf_lv ^ " ((frv:num->A->A) v0)";;
let mlxf_t_cw = mlxf_parse mlxf_s_cw;;
let mlxf_t_w = mk_comb(`num_of_int`,mlxf_t_cw)
and mlxf_t_hope = mlxf_parse (mlxfr_hop true "INR (e:int)")
and mlxf_t_fre = mlxf_parse (mlxfr_fr ^ " (poly_var r (INR (e:int)))")
and mlxf_t_rhuf = mk_comb(mlxf_v_rhu,`(frv:num->A->A) v0`)
and mlxf_t_rhoaf = mk_comb(mlxf_v_rhoA,`(frv:num->A->A) v0`)
and mlxf_t_dpv0 = mlxf_parse (mlxf_dpoly "(v0:num)")
and mlxf_t_disc = mlxf_parse
  (mlxf_disc (mlxfr_tt true)
    ("(rhu:(A->A)->" ^ mlxfr_e ^ "^2^2) ((frv:num->A->A) v0)"))
and mlxf_v_pp = mlxf_var "P"
  "(((num+int->num)->R)#((num+int->num)->R)->bool)"
and mlxf_t_u = mlxf_parse
  ("ring_mul " ^ mlxf_tp ^ " " ^
   mlxf_pco ("psi (&(num_of_int(" ^ mlxf_s_cw ^ ")))") ^
   " (ring_pow " ^ mlxf_tp ^ " " ^ mlxf_pho "INR (e:int)" ^ " 2)")
and mlxf_t_tpl = mlxf_parse
  ("nproduct (Tp:num->bool) I divides " ^ mlxf_lv)
and mlxf_t_rm = mlxf_parse
  ("ring_matrix " ^ mlxfr_tr true ^ " ((rho:(A->A)->" ^ mlxfr_e ^
   "^2^2) ((frv:num->A->A) v0))")
and mlxf_t_din = mlxf_parse
  (mlxf_pho "INR (d:int)" ^ " IN IMAGE (h:" ^ mlxf_c0 ^ "->" ^ mlxf_eq ^
   ") (ring_carrier " ^ mlxf_slr mlxf_sv ^ ")");;

(* The hypotheses; the basic facts of the setting; the localized polynomial  *)
(* ring and the Hecke ring; the residue maps; the representations rho, rhu;  *)
(* the condition at p for rho; the Hecke ring of the psi-quotient.           *)
let MLXF_LEVEL_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let (sth,rest) = mlxf_split_at mlxf_nset th in
    LABEL_TAC "set" sth THEN STRIP_ASSUME_TAC sth THEN
    mlxf_label_conjuncts
     ["cj1";"cj2";"cj3";"ps1";"ps2";"ps3";"ps4";"ps5";"pnt";"a3a";"a3b";
      "tame";"xvd";"atp";"gen"] rest) THEN
  USE_THEN "set" (MP_TAC o MATCH_MP MLREP_SETTING_BASIC) THEN
  DISCH_THEN(mlxf_label_conjuncts
   ["dj";"l0";"ldiv";"hsub";"thk";"resr";"noer";"cplr";"pker";"ntL"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `sp:num->bool`; `k:K ring`; `alg:R->K`; mlxf_t_th]
   MLXF_HECKE_RING_IMAGE) THEN
  ANTS_TAC THENL
   [mlxf_conjs_tac
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "thk" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(mlxf_label_conjuncts ["frg"; "frc"; "timg"]) THEN
  USE_THEN "set" (MP_TAC o MATCH_MP MLREP_RING) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "hopT" (el 0 cs) THEN
    X_CHOOSE_THEN mlxf_v_pT STRIP_ASSUME_TAC (el 12 cs) THEN
    X_CHOOSE_THEN mlxf_v_pF STRIP_ASSUME_TAC (el 13 cs)) THEN
  MP_TAC(SPEC_ALL ML_REP_UNTWISTED) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [mlxf_v_pT; mlxf_v_pF]) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlxf_v_rho (X_CHOOSE_THEN mlxf_v_rhu
   (fun th -> LABEL_TAC "tie" (last(CONJUNCTS th)) THEN
              STRIP_ASSUME_TAC th))) THEN
  USE_THEN "atp" (MP_TAC o SPECL [mlxf_v_pT; mlxf_v_rho]) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "atp1") THEN
  MP_TAC(SPEC_ALL ML_IAX_TPRING) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "popT" (el 0 cs) THEN
    X_CHOOSE_THEN mlxf_v_pP STRIP_ASSUME_TAC (el 5 cs) THEN
    X_CHOOSE_THEN mlxf_v_pr
     (CONJUNCTS_THEN2 (LABEL_TAC "prh") (LABEL_TAC "prc")) (el 6 cs));;

(* The trace algebra asub with rhoA; the map kap from the slices ring on S0; *)
(* the diamonds at Q lie in asub; the sets of variables.                     *)
let MLXF_LEVEL_TRACE_TAC : tactic =
  MP_TAC(SPEC_ALL ML_IAX_TRACE) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlxf_v_asub (X_CHOOSE_THEN mlxf_v_rhoA
   (fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "asub" (el 0 cs) THEN LABEL_TAC "trd" (el 10 cs) THEN
      LABEL_TAC "fl" (el 13 cs) THEN LABEL_TAC "st" (el 14 cs) THEN
      LABEL_TAC "htr" (el 15 cs) THEN
      MAP_EVERY (fun i -> ASSUME_TAC (el i cs))
                [1;2;3;4;5;6;7;8;9;11;12]))) THEN
  MP_TAC(mlxf_spec_all ML_IAX_SLICE) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xvc")
   (X_CHOOSE_THEN mlxf_v_kap (X_CHOOSE_THEN mlxf_v_pb
     (fun th ->
        let cs = CONJUNCTS th in
        LABEL_TAC "kiot" (el 3 cs) THEN LABEL_TAC "kdisc" (el 6 cs) THEN
        MAP_EVERY (fun i -> ASSUME_TAC (el i cs)) [0;1;2;4;5])))) THEN
  MP_TAC(mlxf_spec_all ML_IAX_DIAM) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "diam") THEN
  MP_TAC(SPEC_ALL MLXF_SLICE_VARS) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPEC `v:num` th) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[] THEN NO_TAC]);
    ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "sv1" (CONJUNCT1 th) THEN
                       STRIP_ASSUME_TAC th);;

(* Two hypotheses of ML_IAX_GEN_H that are not conclusions of the theorems   *)
(* above letter for letter: the condition at p for rhoA, from that for rho;  *)
(* and "a homomorphism to the dual numbers is determined by its values on    *)
(* the image of kap and on the traces", from the same with the constants     *)
(* (the constants are kap of the classes of the constants).                  *)
let MLXF_LEVEL_ATP_TAC : tactic =
  USE_THEN "atp1" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "st" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];;

let MLXF_LEVEL_HTR_TAC : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxf_label_conjuncts ["g1";"g2";"g3";"g4";"gk";"gt"]) THEN
  USE_THEN "htr" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "g1" ACCEPT_TAC; USE_THEN "g2" ACCEPT_TAC;
    USE_THEN "g3" ACCEPT_TAC; USE_THEN "g4" ACCEPT_TAC;
    X_GEN_TAC `c:R` THEN DISCH_TAC THEN
    USE_THEN "kiot" (MP_TAC o SPEC `c:R`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "gk" MATCH_MP_TAC THEN MATCH_MP_TAC MLXF_SLICES_COSET THEN
    REWRITE_TAC[POWSER_CONST] THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "gt" ACCEPT_TAC];;

(* The generators x of the trace algebra over the image of kap, and the map  *)
(* h from the slices ring on SV onto the trace algebra.                      *)
let MLXF_LEVEL_GEN_TAC : tactic =
  USE_THEN "gen" (MP_TAC o SPECL
   [mlxf_t_ar; mlxf_v_pP; mlxf_v_rhoA; mlxf_t_bloc; mlxf_v_pb;
    mlxf_v_kap]) THEN
  ANTS_TAC THENL
   [mlxf_conjs_tac [MLXF_LEVEL_ATP_TAC; MLXF_LEVEL_HTR_TAC]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rr3")
   (X_CHOOSE_THEN mlxf_v_x
     (CONJUNCTS_THEN2 (LABEL_TAC "xj") (LABEL_TAC "ximg")))) THEN
  MP_TAC mlxf_extend_inst THEN
  ANTS_TAC THENL
   [mlxf_conjs_tac
     [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
      MATCH_MP_TAC RESIDUE_MAP_IMP_RING_HOMOMORPHISM THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlxf_v_h
   (mlxf_label_conjuncts ["hh"; "hk"; "hx"; "himg"])) THEN
  USE_THEN "ximg" (fun th1 ->
    USE_THEN "himg" (fun th2 -> LABEL_TAC "honto" (TRANS th2 th1)));;

(* Clause 7 of ml_ia_psi_rep_hyp at v0: the place and the Frobenius element  *)
(* of the tame data; the exponent of the Frobenius element on the roots of   *)
(* unity of order the level and a class e with e e [w] in H; rho f is the    *)
(* diamond of e times rhu f; the discriminant of the slice goes to psi(w)    *)
(* times that of rhoA f; an element P of the localized polynomial ring that  *)
(* acts on the Taylor-Wiles module as the discriminant of rhu f.             *)
let MLXF_LEVEL_DISC_DATA_TAC : tactic =
  USE_THEN "tame" (MP_TAC o SPEC `v0:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "vlo" (el 0 cs) THEN LABEL_TAC "frob" (el 2 cs)) THEN
  USE_THEN "frob" (LABEL_TAC "fG" o MATCH_MP MLXB_FROBENIUS_IN_GALOIS) THEN
  MP_TAC(ISPECL [`qb:A ring`; mlxf_t_lv] MLXC_CYCLO_EXPONENT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC mlxf_t_fv0 o CONJUNCT1) THEN
  ANTS_TAC THENL [USE_THEN "fG" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cU") (LABEL_TAC "cact")) THEN
  MP_TAC(ISPECL [`p:num`; mlxf_t_lv; `Tp UNION Q:num->bool`; mlxf_t_cw]
    MLREP_TWIST_CLASS_EXISTS) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "eU") (LABEL_TAC "eH"))) THEN
  USE_THEN "tie" (MP_TAC o SPECL [mlxf_t_fv0; mlxf_t_w; `e:int`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fG" ACCEPT_TAC; USE_THEN "cact" ACCEPT_TAC;
      USE_THEN "eU" ACCEPT_TAC;
      MP_TAC(SPECL [mlxf_t_lv; mlxf_t_cw] MLXF_UNIT_CLASS_REM) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "l0" ACCEPT_TAC; USE_THEN "cU" ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "eH" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "rhof")] THEN
  MP_TAC(SPECL [`N:num`; `Tp:num->bool`] ML_IAC_RA107_TP) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tpN" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN mlxf_t_tpl (LABEL_TAC "tpL") THENL
   [REWRITE_TAC[cohcarrier_tw_level] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    USE_THEN "tpN" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "kdisc" (MP_TAC o SPECL [`v0:num`; mlxf_t_w]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "zm")) THEN
      USE_THEN "cact" MATCH_MP_TAC THEN
      CONJ_TAC THENL [USE_THEN "zc" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "tpL" (X_CHOOSE_THEN `q:num` SUBST1_TAC o
                      GEN_REWRITE_RULE I [divides]) THEN
      USE_THEN "zc" (fun th -> REWRITE_TAC[MATCH_MP RING_POW_MUL th]) THEN
      USE_THEN "zm" (fun th -> REWRITE_TAC[th; RING_POW_ONE])];
    DISCH_THEN(LABEL_TAC "kd")] THEN
  USE_THEN "timg" (MP_TAC o SPEC mlxf_t_disc) THEN
  ANTS_TAC THENL
   [SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
             RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlxf_v_pp
   (CONJUNCTS_THEN2 (LABEL_TAC "Pc") (LABEL_TAC "Pe")));;

(* psi(w) and the square of the diamond of e are elements of TP *)
let MLXF_LEVEL_PSIW_TAC : tactic =
  USE_THEN "popT" MATCH_MP_TAC THEN USE_THEN "frc" MATCH_MP_TAC THEN
  USE_THEN "ps1" MATCH_ACCEPT_TAC;;

let MLXF_LEVEL_DIAE_TAC : tactic =
  USE_THEN "popT" MATCH_MP_TAC THEN USE_THEN "frg" MATCH_MP_TAC THEN
  REWRITE_TAC[MLREP_IN_GENS] THEN USE_THEN "eU" ACCEPT_TAC;;

(* The equation of clause 7: h of the class of the discriminant of the slice *)
(* at v0 is u times the operator of P, u = psi(w) <e>^2.                     *)
let MLXF_LEVEL_DISC_EQ_TAC : tactic =
  USE_THEN "hk" (MP_TAC o SPEC mlxf_t_dpv0) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MLXF_POWSER_DISC THEN REPEAT CONJ_TAC THEN
    USE_THEN "sv1" MATCH_MP_TAC THEN
    (CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC]);
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "kd" SUBST1_TAC THEN
  SUBGOAL_THEN mlxf_t_rm (LABEL_TAC "rm") THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MLXE_ADIC_REP_MATRIX) THEN
    USE_THEN "fG" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "rm" (MP_TAC o MATCH_MP
    (CONJUNCT1 (SPEC_ALL MLXB_RING_MATRIX_SUBRING))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rmT")
   (CONJUNCTS_THEN2 (LABEL_TAC "trT") (LABEL_TAC "dtT"))) THEN
  USE_THEN "trd" (MP_TAC o SPEC mlxf_t_fv0) THEN
  ANTS_TAC THENL [USE_THEN "fG" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tA") (LABEL_TAC "dA")) THEN
  MP_TAC(ISPECL
   [mlxf_t_tt; mlxf_t_tp; mlxf_v_pr; mlxf_t_hope; mlxf_t_rhuf;
    mlxf_t_rhoaf] MLXF_DISC_TRANSFER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "prh" ACCEPT_TAC;
      USE_THEN "hopT" MATCH_MP_TAC THEN REWRITE_TAC[MLREP_IN_GENS] THEN
      USE_THEN "eU" ACCEPT_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MLXE_ADIC_REP_MATRIX) THEN
      USE_THEN "fG" ACCEPT_TAC;
      USE_THEN "tA" SUBST1_TAC THEN USE_THEN "trT" SUBST1_TAC THEN
      USE_THEN "rhof" SUBST1_TAC THEN REFL_TAC;
      USE_THEN "dA" SUBST1_TAC THEN USE_THEN "dtT" SUBST1_TAC THEN
      USE_THEN "rhof" SUBST1_TAC THEN REFL_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "prc" (MP_TAC o SPEC mlxf_t_fre) THEN
  ANTS_TAC THENL
   [USE_THEN "frg" MATCH_MP_TAC THEN REWRITE_TAC[MLREP_IN_GENS] THEN
    USE_THEN "eU" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "Pe" (SUBST1_TAC o SYM) THEN
  USE_THEN "prc" (MP_TAC o SPEC mlxf_v_pp) THEN
  ANTS_TAC THENL [USE_THEN "Pc" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN REPEAT CONJ_TAC THENL
   [MLXF_LEVEL_PSIW_TAC;
    MATCH_MP_TAC RING_POW THEN MLXF_LEVEL_DIAE_TAC;
    USE_THEN "popT" MATCH_MP_TAC THEN USE_THEN "Pc" ACCEPT_TAC];;

(* Clause 7. *)
let MLXF_LEVEL_DISC_TAC : tactic =
  MLXF_LEVEL_DISC_DATA_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(Vq:num->A->bool) v0`; `(Mq:num->A->bool) v0`; mlxf_t_fv0; mlxf_v_pp;
    mlxf_t_u] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "vlo" ACCEPT_TAC; USE_THEN "frob" ACCEPT_TAC;
    USE_THEN "Pc" ACCEPT_TAC; USE_THEN "Pe" ACCEPT_TAC;
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MLXF_LEVEL_PSIW_TAC; MATCH_MP_TAC RING_POW THEN MLXF_LEVEL_DIAE_TAC];
    MLXF_LEVEL_DISC_EQ_TAC];;

(* The clauses of ml_ia_psi_rep_hyp at v0 for h, the kernel of the residue   *)
(* map of the Hecke ring and the untwisted representation rhu.               *)
let MLXF_LEVEL_CLAUSES_TAC : tactic =
  X_GEN_TAC `v0:num` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [mlxf_v_h; mlxf_t_kerf; mlxf_v_rhu] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hh" (MP_TAC o GEN_REWRITE_RULE I
      [RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]) THEN
    SIMP_TAC[];
    X_GEN_TAC `c:R` THEN DISCH_TAC THEN
    USE_THEN "hk" (MP_TAC o SPEC
      `poly_const (r:R ring) c:(num#num->num)->R`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[POWSER_CONST] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "kiot" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN mlxf_t_din MP_TAC THENL
     [USE_THEN "honto" SUBST1_TAC THEN
      USE_THEN "asub" (fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
      USE_THEN "diam" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MLXF_LEVEL_DISC_TAC];;

let MLXF_LEVEL = prove
 (mlxf_level_tm,
  MLXF_LEVEL_SETUP_TAC THEN MLXF_LEVEL_TRACE_TAC THEN
  MLXF_LEVEL_GEN_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "xvc" ACCEPT_TAC; USE_THEN "rr3" ACCEPT_TAC;
    MLXF_LEVEL_CLAUSES_TAC]);;

(* ========================================================================= *)
(* THE CORE: the conclusion of the main theorems from the frame, with the    *)
(* condition at p for the representations over the trace rings of the        *)
(* Taylor-Wiles levels as a hypothesis (mlxf_atph). psi is the character of  *)
(* ML_IAX_PSI_EXISTS, the tame data are those of ML_IAX_TAME, xv v is psi at *)
(* the exponent of sgv v on the roots of unity of order the product of Tp,   *)
(* rr and the sets Q are those of ML_IAX_GEN_H; the set of level 1 serves    *)
(* the level 0 and gives the two facts that do not depend on the level.      *)
(* ========================================================================= *)

(* the statement of the level theorem for the choices made in the core *)
let mlxf_lev_tm =
  let bod = snd(strip_forall mlxf_level_tm) in
  let con = rand bod in
  list_mk_forall([`n:num`; `Q:num->bool`; `al:num->K`],
    mk_imp(list_mk_conj
            [`1 <= n`;
             `tw_set (qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) Sg p n Q`;
             `ia_tw_alpha (k:K ring) (thetabar:num+int->K) Q al`;
             mlxf_genq_tm],con));;

(* the choices: Tp is finite, its primes are 1 modulo p, the character psi,  *)
(* the tame data, rb is unramified outside N p, the elements xv              *)
let MLXF_CORE_CHOICE_TAC : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "atph" (last(CONJUNCTS th)) THEN
                       STRIP_ASSUME_TAC th) THEN
  MP_TAC(SPECL [`N:num`; `Tp:num->bool`] ML_IAC_RA107_TP) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `!v. v IN Tp ==> prime v /\ (v == 1) (mod p)`
  (LABEL_TAC "tpp") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPEC `v:num` th) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[] THEN NO_TAC]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `Tp:num->bool`; `zeta:R`]
    ML_IAX_PSI_EXISTS) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:int->R` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `Tp:num->bool`] ML_IAX_TAME) THEN
  ANTS_TAC THENL
   [mlxf_conjs_tac
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "tpp" (MP_TAC o SPEC `v:num`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((p:num) IN Tp)` THEN
        REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Vq:num->A->bool`
   (X_CHOOSE_THEN `Mq:num->A->bool` (X_CHOOSE_THEN `sgv:num->A->A`
     (X_CHOOSE_THEN `frv:num->A->A` (LABEL_TAC "tame"))))) THEN
  MP_TAC(SPEC_ALL MLXF_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "a2u") THEN
  MP_TAC(SPEC `Tp:num->bool` MLXC_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "tpp" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ABBREV_TAC
   `xv = \v:num. (psi:int->R)
           (cyclotomic_character (qb:A ring) (nproduct (Tp:num->bool) I)
              ((sgv:num->A->A) v))` THEN
  SUBGOAL_THEN (mlxf_parse mlxf_xvdef) (LABEL_TAC "xvd") THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `u:num`] THEN STRIP_TAC THEN
    EXPAND_TAC "xv" THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`qb:A ring`; `r:R ring`; `psi:int->R`; `p:num`;
                   `nproduct (Tp:num->bool) I`] MLXC_PSI_CYCLO) THEN
    ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    USE_THEN "tame" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN
    MATCH_ACCEPT_TAC MLXB_INERTIA_IN_GALOIS;
    ALL_TAC];;

(* rr and the Taylor-Wiles sets; the level theorem for these choices; the    *)
(* set of level 1 with a choice of roots: xv has the properties of the head  *)
(* and 3 CARD Tp <= rr                                                       *)
let MLXF_CORE_LEVEL_TAC : tactic =
  MP_TAC(SPEC_ALL mlxf_gen_inst) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:num` (LABEL_TAC "gen")) THEN
  SUBGOAL_THEN mlxf_lev_tm (LABEL_TAC "lev") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "atph" (MP_TAC o SPECL
      [`n:num`; `Q:num->bool`; `al:num->K`]) THEN
    ANTS_TAC THENL [mlxf_conjs_tac []; DISCH_TAC] THEN
    MP_TAC(SPEC_ALL MLXF_LEVEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN mlxf_conjs_tac [];
    ALL_TAC] THEN
  USE_THEN "gen" (MP_TAC o SPEC `1`) THEN
  ANTS_TAC THENL [REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `k:K ring`;
    `p:num`; `1`; `Q1:num->bool`; `sp:num->bool`; `thetabar:num+int->K`]
   ML_IAC_RA83_ALPHA_EXISTS) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `al1:num->K`) THEN
  USE_THEN "lev" (MP_TAC o SPECL [`1`; `Q1:num->bool`; `al1:num->K`]) THEN
  ANTS_TAC THENL [mlxf_conjs_tac [REWRITE_TAC[LE_REFL]]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "xvc" (CONJUNCT1 th) THEN
                       LABEL_TAC "rr3" (CONJUNCT1(CONJUNCT2 th)));;

(* the hypothesis of the head at v0: the set of level 1 for n = 0, the set   *)
(* of level n otherwise                                                      *)
let MLXF_CORE_HEAD_TAC : tactic =
  X_GEN_TAC `v0:num` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [mlxf_atom_unfold] THEN X_GEN_TAC `n:num` THEN
  ASM_CASES_TAC `n = 0` THENL
   [POP_ASSUM SUBST1_TAC THEN EXISTS_TAC `Q1:num->bool` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLXF_TW_SET_ZERO THEN EXISTS_TAC `1` THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `al:num->K` THEN DISCH_TAC THEN
      USE_THEN "lev" (MP_TAC o SPECL
        [`1`; `Q1:num->bool`; `al:num->K`]) THEN
      ANTS_TAC THENL [mlxf_conjs_tac [REWRITE_TAC[LE_REFL]]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `v0:num` o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    USE_THEN "gen" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:num->bool` THEN
    STRIP_TAC THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ALL_TAC) THEN
    X_GEN_TAC `al:num->K` THEN DISCH_TAC THEN
    USE_THEN "lev" (MP_TAC o SPECL
      [`n:num`; `Q:num->bool`; `al:num->K`]) THEN
    ANTS_TAC THENL
     [mlxf_conjs_tac [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `v0:num` o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];;

let MLXF_PSI_REP_CORE = prove
 (mlxf_parse
   ("!" ^ mlxf_fb ^ " (cj:A->A) (zeta:R). " ^
    mlxf_frame ^ " /\\ " ^ mlxfr_cj_hyps ^ " /\\ " ^ mlxf_zeta ^ " /\\ " ^
    mlxf_h ^ " /\\ " ^ mlxf_a3 ^ " /\\ " ^ mlxf_atph ^ " ==> " ^
    mlxf_top_concl),
  MLXF_CORE_CHOICE_TAC THEN MLXF_CORE_LEVEL_TAC THEN
  MAP_EVERY EXISTS_TAC [`psi:int->R`; `rr:num`; `xv:num->R`] THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ALL_TAC) THEN
  MLXF_CORE_HEAD_TAC);;

(* ========================================================================= *)
(* THE MAIN THEOREMS: ml_ia_psi_rep_hyp at the call site of the head.        *)
(* ML_IA_PSI_REP_FLAT: p does not divide N; the condition at p is            *)
(* MLREP_FLAT_ANY. ML_IA_PSI_REP_STRICT: p divides                           *)
(* N exactly once and rb is not modular of level N DIV p; the points of the  *)
(* trace rings are new at p (ML_IA_PN of FLT/ml_aut_newat.ml) and the        *)
(* condition at p is MLREP_STRICT_ANY.                                       *)
(* ========================================================================= *)

let mlxf_top_text (flat:bool) =
  "!" ^ mlxf_fb ^ " (cj:A->A) (zeta:R). " ^
  mlxf_top_hyps flat ^ " ==> " ^ mlxf_top_concl;;

(* the condition at p at a level (n, Q, al), from the theorem th on every    *)
(* representation with the twisted traces                                    *)
let MLXF_TOP_ATP_TAC (dtac:tactic) (th:thm) : tactic =
  dtac THEN MP_TAC th THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC mlxf_v_pT) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC mlxf_v_rho) THEN
  ANTS_TAC THENL [mlxf_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC;;

let MLXF_TOP_LEVEL_TAC : tactic =
  MAP_EVERY X_GEN_TAC [`n:num`; `Q:num->bool`; `al:num->K`] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [mlxf_v_pT; mlxf_v_rho] THEN
  STRIP_TAC;;

let ML_IA_PSI_REP_FLAT = prove
 (mlxf_parse (mlxf_top_text true),
  REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPEC_ALL MLXF_PSI_REP_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  mlxf_conjs_tac
   [MLXF_TOP_LEVEL_TAC THEN
    MLXF_TOP_ATP_TAC
     (DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC])
     (SPEC_ALL MLREP_FLAT_ANY)]);;

let mlxf_pn_inst =
  SPEC_ALL(INST_TYPE [type_of(mlxf_var "x" mlxfr_pt),`:P`] ML_IA_PN);;

let ML_IA_PSI_REP_STRICT = prove
 (mlxf_parse (mlxf_top_text false),
  REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPEC_ALL MLXF_PSI_REP_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  mlxf_conjs_tac
   [MLXF_TOP_LEVEL_TAC THEN
    MP_TAC mlxf_pn_inst THEN
    ANTS_TAC THENL [mlxf_conjs_tac []; DISCH_TAC] THEN
    MLXF_TOP_ATP_TAC
     (DISJ2_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC])
     (SPEC_ALL MLREP_STRICT_ANY)]);;


(* ------------------------------------------------------------------------- *)
(* Restore the interface and the setting of type_invention_error.            *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_q_psirep_saved_interface;;
type_invention_error := ml_q_psirep_saved_tie;;

