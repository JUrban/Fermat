(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE RELATIONS OF INERTIA AND    *)
(* FROBENIUS AT A POINT OF THE HECKE RING OF A TAYLOR-WILES LEVEL, THE       *)
(* STATEMENT MLREP_PW_RELATIONS.                                             *)
(*                                                                           *)
(* The data, the notation and the lemmas are those of                        *)
(* FLT/ml_aut_repchi_rel.ml. This file holds                                 *)
(*  - the case of a ramified character: the representation of an eigenform   *)
(*    with character at a prime q that divides the level once and at which   *)
(*    the character is ramified (ML_G6 of FLT/mg_g6.ml), with the            *)
(*    coefficients sent into the ring of a point (MLRPC_G6_AT); the core     *)
(*    MLRPC_CORE_RAMIFIED and the statement on the values                    *)
(*    MLRPC_VALUES_RAMIFIED;                                                 *)
(*  - the relations REL1 (inertia at the primes of Tp UNION Q) and REL2      *)
(*    (Frobenius and inertia at the primes of Q) at a point of the ring Trp  *)
(*    with, among its antecedents, the conclusions at the point of the two   *)
(*    statements MLREP_POINT_EIGENFORM (the eigenform of a point) and        *)
(*    MLREP_POINT_TWIST (the twisted point) of                               *)
(*    FLT/ml_aut_repchi_form.ml: MLRPC_PW_RELATIONS_OF_POINT;                *)
(*  - MLREP_PW_RELATIONS: the two statements put in: for every adic          *)
(*    representation rho over the ring of the point that is residually       *)
(*    absolutely irreducible and has the twisted traces, the relations hold. *)
(* The schema at the twisted points (the last antecedent of                  *)
(* POINTS_ES4_UNIPOTENT_ON_INERTIA_AT) is a theorem under the setting:       *)
(* MLRPC_SCHEMA_UNIPOTENT, from MG_ES4_UNIPOTENT_ON_INERTIA_AT at the        *)
(* twisted levels, whose primes lie in sp UNION Q (MLREP_LEVEL_PRIMES,       *)
(* MLREP_LEVEL_SUPPORT). The point of MLREP_POINT_TWIST is a point of the    *)
(* trace ring: a homomorphism of Trp restricts to it (MLREP_RING_TP).        *)
(* ========================================================================= *)

(* Loading. The needs lines with what the text cites from them. The order
   of the first two and the prioritize calls between them are such that in
   a fresh load every file of their closures is read under the priorities
   of a fresh load of the line that brings it. *)

let ml_aut_repchi_pw_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLREP_POINT_EIGENFORM, MLREP_POINT_TWIST *)
needs "FLT/ml_aut_repchi_form.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* the lemmas and the pieces of text of that file, the statements on the
   values MLRPC_VALUES_CORE, MLRPC_VALUES_TRIVIAL, MLRPC_VALUES_UNIPOTENT;
   with it MLREP_RING_TP and mlrep_parse (ml_aut_repchi_ring.ml) *)
needs "FLT/ml_aut_repchi_rel.ml";;
type_invention_error := false;;
(* ML_G6 *)
needs "FLT/mg_g6.ml";;
type_invention_error := false;;
(* MG_ES4_UNIPOTENT_ON_INERTIA_AT *)
needs "FLT/mg_es4_unipotent.ml";;
needs "100/dirichlet_lemmas.ml";;
type_invention_error := true;;

let ml_aut_repchi_pw_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* The representation of an eigenform with character at a prime where the    *)
(* character is ramified, with the coefficients sent into the ring of a      *)
(* point: ML_G6 over the prime subfield.                                     *)
(* ========================================================================= *)

let MLRPC_G6_AT = prove
 (mlrpc_tm
   ("!(qb:A ring) (a:P ring) j M (chi:num->complex) " ^
    "(f:complex->complex) p (ps:num->bool) gset (ph:complex->P) q. " ^
    "qbar_setting qb /\\ " ^ mlrpc_point_ring ^ " /\\ " ^ mlrpc_form_hyps ^
    " /\\ qcoefficient (&1) f q IN " ^
    "ring_carrier(subring_generated complex_ring gset) /\\ " ^
    "prime q /\\ q divides M /\\ ~(q EXP 2 divides M) /\\ " ^
    "5 <= M DIV q /\\ ~(p = q) /\\ " ^
    "(?d. coprime(d,M) /\\ (d == 1) (mod (M DIV q)) /\\ " ^
    "~(chi d = Cx(&1))) " ^
    "==> ?(o2:(num->P) ring) i (r:(A->A)->(num->P)^2^2). " ^
    mlrpc_rep_concl ^ " /\\ " ^
    "(!v m sg u. " ^ mlrpc_inertia_hyps "M" ^ " /\\ prime u /\\ " ^
    "~(u divides M) /\\ ~(u IN ps) ==> " ^
    mlrpc_rel "o2" "r sg" "ring_1 o2" "r sg" "i (ph (chi u))" ^ ") /\\ " ^
    "(!v m fq sg u. " ^ mlrpc_inertia_hyps "M" ^ " /\\ prime u /\\ " ^
    "~(u divides M) /\\ ~(u IN ps) /\\ " ^
    "is_frobenius_at " ^ mlrpc_q0 ^ " I (v,m) q fq ==> " ^
    mlrpc_rel "o2" "r fq" "i (ph (qcoefficient (&1) f q))" "r sg"
      "i (ph (chi u))" ^ ")"),
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC o
    MATCH_MP MLRPC_RATIONAL_BASE) THEN
  MP_TAC(ISPECL [`a:P ring`; `j:P->bool`; `p:num`]
    MLRPC_POINT_RING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `s0 = subring_generated complex_ring (gset:complex->bool)` THEN
  SUBGOAL_THEN `Cx(&0) IN ring_carrier (s0:complex ring)` ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN
    MESON_TAC[RING_0; SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (s0:complex ring,complex_ring) (\x. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:complex. x IN ring_carrier s0 /\ y IN ring_carrier s0 /\ x = y
                  ==> x = y`
  ASSUME_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mlrpc_tm
     ("!n. " ^ mlrpc_bfun ^ " n IN ring_carrier (s0:complex ring) /\\ " ^
      mlrpc_efun ^ " n IN ring_carrier s0"))
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN CONJ_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   (mlrpc_tm
     ("!l. prime l /\\ ~(l divides M) /\\ ~(l IN ps) ==> " ^
      mlrpc_bfun ^ " l = qcoefficient (&1) f l /\\ " ^
      mlrpc_efun ^ " l = chi l"))
  MP_TAC THENL [SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `h:real->A`; `a:P ring`; `s0:complex ring`; `M:num`;
    `chi:num->complex`; `f:complex->complex`; `p:num`; `ps:num->bool`;
    `\x:complex. x`; `ph:complex->P`; mlrpc_tm mlrpc_bfun;
    mlrpc_tm mlrpc_efun; `q:num`] ML_G6) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MLRPC_GALOIS_BASE_EQ th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `o2:(num->P) ring`
   (X_CHOOSE_THEN `i:P->num->P` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`o2:(num->P) ring`; `i:P->num->P`; `r:(A->A)->(num->P)^2^2`] THEN
  SUBGOAL_THEN `ring_homomorphism (a:P ring,o2:(num->P) ring) i`
  ASSUME_TAC THENL
   [UNDISCH_TAC `finite_algebra (a:P ring,o2:(num->P) ring) i` THEN
    SIMP_TAC[finite_algebra];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN REPEAT CONJ_TAC THENL
   [MLRPC_TRACE_CLAUSE_TAC;
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE CORE AT A PRIME WHERE THE CHARACTER IS RAMIFIED. q divides L exactly  *)
(* once and chi is not trivial on the classes that are 1 modulo L DIV q:     *)
(* the theorem ML_G6 at the level L ra (ra an auxiliary prime, for the       *)
(* clause 5 <= M DIV q of its statement), compared with rho.                 *)
(* ------------------------------------------------------------------------- *)

let MLRPC_CORE_RAMIFIED = prove
 (mlrpc_tm
   (mlrpc_core_binders ^ mlrpc_core_hyps ^ " /\\ " ^
    "(?d. coprime(d,L) /\\ (d == 1) (mod (L DIV q)) /\\ " ^
    "~(chi d = Cx(&1))) " ^
    "==> " ^ mlrpc_core_rel1 ^ " /\\ " ^ mlrpc_core_rel2),
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`1`; `1`; `{n:num | n <= L + 5}`] MLRPC_PRIME_IN_CLASS) THEN
  REWRITE_TAC[ARITH_EQ; COPRIME_1; FINITE_NUMSEG_LE; IN_ELIM_THM;
              NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `5 <= ra /\ ~(ra divides L)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `L + 5 < ra` THEN ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `L + 5 < ra` THEN UNDISCH_TAC `~(L = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `ra:num`] MLRPC_LEVEL_AUX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(L:num,ra) /\ q * (L DIV q) = L`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      UNDISCH_TAC `(q:num) divides L` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
      MESON_TAC[MULT_SYM]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `L * ra`; `2`; `chi:num->complex`; `f:complex->complex`]
   GAMMA1_EIGENFORM_WITH_CHANGE_LEVEL) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?chi1:num->complex.
        gamma1_eigenform_with (L * ra) 2 chi1 f1 /\
        dirichlet_character (L * ra) chi1 /\
        (!n. coprime(n,L * ra) ==> chi1 n = chi n)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\n:num. chi_0 (L * ra) n * (chi:num->complex) n` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\n:num. chi_0 (L * ra) n * (chi:num->complex) n) =
        (\jx. if coprime(jx,L * ra) then chi jx else Cx(&0))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; chi_0] THEN GEN_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
        MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
        EXISTS_TAC `L:num` THEN ASM_REWRITE_TAC[]];
      SIMP_TAC[chi_0; COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides L * ra) /\ ~(l IN ps)
        ==> ~(l divides L) /\ ~(l IN ps) /\
            qcoefficient (&1) (f1:complex->complex) l =
                qcoefficient (&1) f l /\
            (chi1:num->complex) l = chi l`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(l divides L)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l divides L * ra)` THEN
      ASM_SIMP_TAC[DIVIDES_RMUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mlrpc_tm
     ("!l. prime l /\\ ~(l divides L * ra) /\\ ~(l IN ps) " ^
      "==> qcoefficient (&1) (f1:complex->complex) l IN " ^ mlrpc_s0 ^
      " /\\ (chi1:num->complex) l IN " ^ mlrpc_s0))
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    FIRST_ASSUM(MLRPC_INSTANCE_THEN STRIP_ASSUME_TAC o SPEC `l:num` o
      check (fun th ->
        is_forall(concl th) && free_in `f1:complex->complex` (concl th) &&
        free_in `chi1:num->complex` (concl th))) THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) (f1:complex->complex) q =
      qcoefficient (&1) f q`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. coprime(d,L * ra) /\ (d == 1) (mod ((L * ra) DIV q)) /\
        ~((chi1:num->complex) d = Cx(&1))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d0:num` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    MP_TAC(SPECL [`L:num`; `ra:num`; `d0:num`; `1`]
      CHINESE_REMAINDER_USUAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d1:num` THEN
    SUBGOAL_THEN `coprime(d1:num,L * ra)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(d1:num == d0) (mod L)`; `(d1:num == 1) (mod ra)`;
        `coprime(d0:num,L)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `(L * ra) DIV q`)) THEN
      MAP_EVERY UNDISCH_TAC
       [`(d1:num == d0) (mod L)`; `(d1:num == 1) (mod ra)`;
        `(d0 == 1) (mod (L DIV q))`; `q * (L DIV q) = L`;
        `coprime(L:num,ra)`] THEN
      SPEC_TAC(`L DIV q`,`k:num`) THEN CONV_TAC NUMBER_RULE;
      SUBGOAL_THEN `(chi:num->complex) d1 = chi d0`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `a:P ring`; `L:num`; `chi:num->complex`;
    `gset:complex->bool`; `ph:complex->P`; `ex:num`] MLRPC_CORE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:(A->A)->P` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `a:P ring`; `j:P->bool`; `L * ra`; `chi1:num->complex`;
    `f1:complex->complex`; `p:num`; `ps:num->bool`; `gset:complex->bool`;
    `ph:complex->P`; `q:num`] MLRPC_G6_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `o2:(num->P) ring`
   (X_CHOOSE_THEN `i:P->num->P`
     (X_CHOOSE_THEN `r:(A->A)->(num->P)^2^2` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `a:P ring`; `j:P->bool`; `rho:(A->A)->P^2^2`; `L:num`;
    `chi:num->complex`; `f:complex->complex`; `p:num`; `ps:num->bool`;
    `gset:complex->bool`; `ph:complex->P`; `ex:num`; `L * ra`;
    `chi1:num->complex`; `f1:complex->complex`; `ps:num->bool`;
    `o2:(num->P) ring`; `i:P->num->P`; `r:(A->A)->(num->P)^2^2`;
    `tw:(A->A)->P`] MLRPC_CORE_COMPARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->P)^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(i:P->num->P) (ring_1 a) = ring_1 o2` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `L:num`; `q:num`; `ra:num`; `ps:num->bool`; `v:A->bool`;
      `m:A->bool`; `sg:A->A`; `u:num`] MLRPC_INERTIA_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u1:num` STRIP_ASSUME_TAC))) THEN
    FIRST_ASSUM(MLRPC_INSTANCE_THEN STRIP_ASSUME_TAC o
      SPECL [`sg:A->A`; `u:num`] o check (fun th ->
        is_forall(concl th) && free_in `tw:(A->A)->P` (concl th))) THEN
    FIRST_ASSUM(MLRPC_INSTANCE_THEN STRIP_ASSUME_TAC o SPEC `u:num` o
      check mlrpc_odd_clause) THEN
    SUBGOAL_THEN `(chi1:num->complex) u1 = chi (u:num)` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(chi:num->complex) u1` THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MLRPC_REWRITTEN_INSTANCE_THEN ASSUME_TAC o
      SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`; `u1:num`] o
      check mlrpc_text_clause) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `(tw:(A->A)->P) sg`)) THEN
    MATCH_MP_TAC(ISPECL
     [`qb:A ring`; `a:P ring`; `j:P->bool`; `rho:(A->A)->P^2^2`;
      `o2:(num->P) ring`; `i:P->num->P`; `r:(A->A)->(num->P)^2^2`;
      `tw:(A->A)->P`; `c:(num->P)^2^2`; `sg:A->A`; `sg:A->A`;
      `ring_1 (a:P ring)`; `(ph:complex->P) ((chi:num->complex) u)`]
     MLRPC_CORE_TRANSFER) THEN
    ASM_SIMP_TAC[RING_POW; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`; `w:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `L:num`; `q:num`; `ra:num`; `ps:num->bool`; `v:A->bool`;
    `m:A->bool`; `sg:A->A`; `u:num`] MLRPC_INERTIA_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u1:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `L:num`; `q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`;
    `w:num`] MLRPC_FROBENIUS_POW_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MLRPC_FROBENIUS_IN_GALOIS) THEN
  FIRST_ASSUM(MLRPC_INSTANCE_THEN STRIP_ASSUME_TAC o
    SPECL [`sg:A->A`; `u:num`] o check (fun th ->
      is_forall(concl th) && free_in `tw:(A->A)->P` (concl th))) THEN
  FIRST_ASSUM(MLRPC_INSTANCE_THEN STRIP_ASSUME_TAC o
    SPECL [`fq:A->A`; `w:num`] o check (fun th ->
      is_forall(concl th) && free_in `tw:(A->A)->P` (concl th))) THEN
  FIRST_ASSUM(MLRPC_INSTANCE_THEN STRIP_ASSUME_TAC o SPEC `u:num` o
    check mlrpc_odd_clause) THEN
  FIRST_ASSUM(MLRPC_INSTANCE_THEN STRIP_ASSUME_TAC o SPEC `w:num` o
    check mlrpc_odd_clause) THEN
  SUBGOAL_THEN `(chi1:num->complex) u1 = chi (u:num)` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(chi:num->complex) u1` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:complex->P) (qcoefficient (&1) f q) IN ring_carrier a`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated complex_ring (gset:complex->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MLRPC_REWRITTEN_INSTANCE_THEN ASSUME_TAC o
    SPECL [`v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u1:num`] o
    check mlrpc_text_clause) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `(tw:(A->A)->P) sg`)) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `(tw:(A->A)->P) fq`)) THEN
  MATCH_MP_TAC(ISPECL
   [`qb:A ring`; `a:P ring`; `j:P->bool`; `rho:(A->A)->P^2^2`;
    `o2:(num->P) ring`; `i:P->num->P`; `r:(A->A)->(num->P)^2^2`;
    `tw:(A->A)->P`; `c:(num->P)^2^2`; `fq:A->A`; `sg:A->A`;
    `(ph:complex->P) (qcoefficient (&1) (f:complex->complex) q)`;
    `(ph:complex->P) ((chi:num->complex) u)`]
   MLRPC_CORE_TRANSFER) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* The character ramified at q: from MLRPC_CORE_RAMIFIED.                    *)

let MLRPC_VALUES_RAMIFIED = prove
 (mlrpc_tm
   (mlrpc_val_binders ^ "q. " ^
    "(" ^ mlrpc_val_ctx ^ ") /\\ " ^
    mlrpc_val_q ^ " /\\ " ^
    "(?d. coprime(d,L) /\\ (d == 1) (mod (L DIV q)) /\\ " ^
    "~(chi d = Cx(&1))) " ^
    "==> " ^ mlrpc_val_rel1 ^ " /\\ " ^ mlrpc_val_rel2),
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> STRIP_ASSUME_TAC th THEN
               STRIP_ASSUME_TAC(MATCH_MP MLRPC_VALUES_CORE th))
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `a:P ring`; `j:P->bool`; `rho:(A->A)->P^2^2`; `L:num`;
    `chi:num->complex`; `f:complex->complex`; `p:num`; `ps:num->bool`;
    `gset:complex->bool`; `ph:complex->P`; `ex:num`; `q:num`]
   MLRPC_CORE_RAMIFIED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2")) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`; `d:int`] THEN
    STRIP_TAC THEN MLRPC_VALUES_INERTIA_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul a (ring_pow a ((ph:complex->P) ((chi:num->complex) u)) ex)
                 (ring_1 a) = ring_pow a (ph (chi u)) ex`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL_RID THEN MATCH_MP_TAC RING_POW THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "r1" (MLRPC_REWRITTEN_INSTANCE_THEN ACCEPT_TAC o
      SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`; `d:int`;
    `w:num`; `e:int`] THEN
  STRIP_TAC THEN MLRPC_VALUES_INERTIA_TAC THEN
  MLRPC_VALUES_FROBENIUS_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "r2" (MLRPC_REWRITTEN_INSTANCE_THEN MP_TAC o
    SPECL [`v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`;
           `w:num`]) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE PRIMES OF THE TWISTED LEVELS L * nproduct vp (\v. v).                 *)
(* ========================================================================= *)

let MLREP_COPRIME_NPRODUCT_PRIMES = prove
 (`!vp (f:num->num) l.
        FINITE vp /\ prime l /\
        (!v. v IN vp ==> prime(f v) /\ ~(f v = l))
        ==> coprime(l,nproduct vp f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
  ASM_MESON_TAC[]);;

let MLREP_LEVEL_PRIMES = prove
 (`!L vp.
        FINITE vp /\ (!v. v IN vp ==> prime v /\ v divides L)
        ==> (!l. prime l /\ l divides L * nproduct vp (\v. v)
                 ==> l divides L) /\
            (!q. prime q /\ q divides L /\ ~(q EXP 2 divides L) /\
                 ~(q IN vp)
                 ==> q divides L * nproduct vp (\v. v) /\
                     ~(q EXP 2 divides L * nproduct vp (\v. v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(l:num) IN vp` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`vp:num->bool`; `\v:num. v`; `l:num`]
      MLREP_COPRIME_NPRODUCT_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!l a m:num. l divides a * m /\ coprime(l,m) ==> l divides a`) THEN
    EXISTS_TAC `nproduct vp (\v:num. v)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`vp:num->bool`; `\v:num. v`; `q:num`]
      MLREP_COPRIME_NPRODUCT_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides L)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!d a m:num. d divides a * m /\ coprime(d,m) ==> d divides a`) THEN
    EXISTS_TAC `nproduct vp (\v:num. v)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[]]);;

(* The primes of the level of a Taylor-Wiles set lie in sp UNION Q. *)

let MLREP_LEVEL_SUPPORT = prove
 (`!N (Q:num->bool) (sp:num->bool).
        (!q. prime q /\ q divides N ==> q IN sp) /\
        FINITE Q /\ (!q. q IN Q ==> prime q)
        ==> !l. prime l /\ l divides cohcarrier_tw_level N Q
                ==> l IN sp UNION Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN
  REWRITE_TAC[cohcarrier_tw_level; IN_UNION] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(l:num) IN Q` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!l a m:num. l divides a * m /\ coprime(l,m) ==> l divides a`) THEN
  EXISTS_TAC `nproduct Q (I:num->num)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLREP_COPRIME_NPRODUCT_PRIMES THEN
  ASM_REWRITE_TAC[I_THM] THEN ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* THE SCHEMA AT THE TWISTED POINTS IS A THEOREM UNDER THE SETTING. Q is a   *)
(* finite set of primes and the elements of Tp UNION Q are primes that       *)
(* divide the level, so the primes of a twisted level divide the level       *)
(* (MLREP_LEVEL_PRIMES) and lie in sp UNION Q (MLREP_LEVEL_SUPPORT);         *)
(* sp UNION Q is finite and holds p: the conditions of                       *)
(* MG_ES4_UNIPOTENT_ON_INERTIA_AT at the twisted level and that set          *)
(* (mlt1_point_of gives its text in the letters of the schema).              *)
(* ========================================================================= *)

let MLRPC_SCHEMA_UNIPOTENT = prove
 (mlrep_parse
   ("!" ^ mlrep_binders true ^ ". " ^ mlrep_setting true ^ " ==> " ^
    "!vp. vp SUBSET Tp UNION Q ==> " ^
    mlrpc_es4 (mlrep_lv ^ " * nproduct vp (\\v. v)") "sp UNION Q"),
  let lv = mlrep_parse mlrep_lv
  and fvq = mlrep_parse
   ("FINITE ((Tp:num->bool) UNION Q) /\\ " ^
    "(!v. v IN Tp UNION Q ==> prime v /\\ v divides " ^ mlrep_lv ^ ")")
  and side = mlrep_parse
   ("FINITE ((sp:num->bool) UNION Q) /\\ p IN sp UNION Q /\\ " ^
    "(!q. prime q /\\ q divides " ^ mlrep_lv ^
    " * nproduct vp (\\v. v) ==> q IN sp UNION Q)") in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP MLREP_SETTING_BASIC th) THEN
                       STRIP_ASSUME_TAC th) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (Q:num->bool) /\ (!q. q IN Q ==> prime q)`
  (LABEL_TAC "twq") THENL
   [UNDISCH_TAC `tw_set (qb:A ring) (k:K ring) rb Sg p n Q` THEN
    REWRITE_TAC[tw_set] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN fvq (LABEL_TAC "fvq") THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{d:num | d divides N}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
      X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_UNION]];
    ALL_TAC] THEN
  X_GEN_TAC `vp:num->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN side STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION];
      ASM_REWRITE_TAC[IN_UNION];
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`N:num`; `Q:num->bool`; `sp:num->bool`]
        MLREP_LEVEL_SUPPORT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [lv; `vp:num->bool`] MLREP_LEVEL_PRIMES) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `(Tp:num->bool) UNION Q` THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          USE_THEN "fvq" (MATCH_MP_TAC o CONJUNCT2) THEN
          UNDISCH_TAC `(vp:num->bool) SUBSET Tp UNION Q` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  W(fun (_,w) ->
    MATCH_MP_TAC(mlt1_point_of MG_ES4_UNIPOTENT_ON_INERTIA_AT w)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE RELATIONS AT A POINT OF THE RING Trp OF A TAYLOR-WILES LEVEL.         *)
(*                                                                           *)
(* The statement is put together from the pieces of text of                  *)
(* FLT/ml_aut_repchi_ring.ml (the setting, the operators hop t, the          *)
(* ring Trp) and from the statements on the values: the level L, the         *)
(* group H, the values dv d = x (hop (INR d)) and tv l = x (hop (INL l)),    *)
(* the set ps = sp and the set gset of the values of the eigenform are       *)
(* substituted in them (mlrpc_inst_values).                                  *)
(* ========================================================================= *)

let mlrpc_x = "(x:" ^ mlrep_e ^ "->P)";;

let mlrpc_gset_text =
  "({qcoefficient (&1) (f:complex->complex) lg | lg | " ^
  "prime lg /\\ ~(lg IN sp) /\\ ~(lg divides " ^ mlrep_lv ^ ")} UNION " ^
  "{(chi:num->complex) dg | dg | coprime(dg," ^ mlrep_lv ^ ")} UNION " ^
  "{qcoefficient (&1) f qg | qg | qg IN Q} UNION " ^
  "{qcoefficient (&1) f vg | vg | vg IN Tp})";;

let mlrpc_lv_tm = mlrep_parse mlrep_lv;;
let mlrpc_hq_tm = mlrep_parse (mlrep_hq true);;
let mlrpc_trp_tm = mlrep_parse (mlrep_trp ());;
let mlrpc_hop_tm = mlrep_parse ("\\t:num+int. " ^ mlrep_hop true "t");;
let mlrpc_dv_tm =
  mlrep_parse ("\\d:int. " ^ mlrpc_x ^ " " ^ mlrep_hop true "INR d");;
let mlrpc_tv_tm =
  mlrep_parse ("\\l:num. " ^ mlrpc_x ^ " " ^ mlrep_hop true "INL l");;
let mlrpc_gset_tm = mlrep_parse mlrpc_gset_text;;

let mlrpc_inst_values tm =
  let tm' = vsubst
   [mlrpc_lv_tm,`L:num`; mlrpc_hq_tm,`H:int->bool`;
    mlrpc_dv_tm,`dv:int->P`; mlrpc_tv_tm,`tv:num->P`;
    `sp:num->bool`,`ps:num->bool`;
    mlrpc_gset_tm,`gset:complex->bool`] tm in
  rand(concl(DEPTH_CONV BETA_CONV tm'));;

(* The arguments of the statements on the values, and an instance of one of *)
(* them at a prime q.                                                        *)

let mlrpc_val_args =
  [`qb:A ring`; `a:P ring`; `j:P->bool`; `rho:(A->A)->P^2^2`; mlrpc_lv_tm;
   `chi:num->complex`; `f:complex->complex`; `p:num`; `sp:num->bool`;
   mlrpc_gset_tm; `ph:complex->P`; `ex:num`; mlrpc_hq_tm; mlrpc_dv_tm;
   mlrpc_tv_tm];;

let mlrpc_values_inst th =
  CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL (mlrpc_val_args @ [`q:num`]) th);;

(* The parts of the value context at the point (25 conjuncts), and the two  *)
(* relations at a prime q.                                                   *)

let mlrpc_ctx_parts =
  conjuncts(mlrpc_inst_values
    (lhand(snd(strip_forall(concl MLRPC_VALUES_CORE)))));;

let mlrpc_rel1_q,mlrpc_rel2_q =
  dest_conj(mlrpc_inst_values
    (rand(snd(strip_forall(concl MLRPC_VALUES_RAMIFIED)))));;

(* The conclusions of the two statements on the point that are proved in     *)
(* FLT/ml_aut_repchi_form.ml (the eigenform of the point; the twisted        *)
(* point), in the letters of FLT/ml_aut_repchi.ml.                           *)

let mlrpc_tw_side d l = d ^ " IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 d d (mlrep_cl l) ^ " IN " ^ mlrep_hq true;;

let mlrpc_eigen_concl =
  "?chi (f:complex->complex) (ph:complex->P). " ^
  "dirichlet_character " ^ mlrep_lv ^ " chi /\\ " ^
  "(!d. coprime(d," ^ mlrep_lv ^ ") /\\ " ^ mlrep_cl "d" ^ " IN " ^
  mlrep_hq true ^ " ==> chi d = Cx(&1)) /\\ " ^
  "gamma1_eigenform_with " ^ mlrep_lv ^ " 2 chi f /\\ " ^
  "ring_homomorphism (subring_generated complex_ring " ^ mlrpc_gset_text ^
  ",a) ph /\\ " ^
  "(!l. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^ ") " ^
  "==> ph (qcoefficient (&1) f l) " ^
  "= " ^ mlrpc_x ^ " " ^ mlrep_hop true "INL l" ^
  ") /\\ " ^
  "(!d. coprime(d," ^ mlrep_lv ^ ") ==> ph (chi d) = x " ^
  mlrep_hop true ("INR " ^ mlrep_cl "d") ^ ") /\\ " ^
  "(!q. q IN Q ==> ph (qcoefficient (&1) f q) = x " ^ mlrep_hop true "INL q" ^
  ") /\\ " ^
  "(!v. v IN Tp ==> ph (qcoefficient (&1) f v) = x " ^ mlrep_hop true "INL v" ^
  ")";;

let mlrpc_twist_concl =
  "?vp (y:((complex->complex)->complex->complex)->P). " ^
  "vp SUBSET Tp UNION Q /\\ " ^
  "(!v. v IN vp ==> ?c. c IN " ^ mlrep_un ^ " /\\ " ^
  "(c == &1) (mod &(" ^ mlrep_lv ^ " DIV v)) /\\ " ^
  "~(" ^ mlrpc_x ^ " " ^ mlrep_hop true "INR c" ^ " = ring_1 a)) /\\ " ^
  "ring_homomorphism (gamma0_hecke_algebra (" ^ mlrep_lv ^
  " * nproduct vp (\\v. v)) (sp UNION Q),a) y /\\ " ^
  "(!l d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^ ") /\\ " ^
  mlrpc_tw_side "d" "l" ^
  " ==> y (heckerest (" ^ mlrep_lv ^ " * nproduct vp (\\v. v)) " ^
  "(hecke l 2)) = ring_mul a (x " ^ mlrep_hop true "INR d" ^ ") (x " ^
  mlrep_hop true "INL l" ^ "))";;

(* The binders and the setting, from the statement of MLREP_RING_TP.         *)

let mlrpc_bvars,mlrpc_setting_tm =
  let vs,b = strip_forall(concl MLREP_RING_TP) in vs,lhand b;;

let mlrpc_point_vars =
  [`a:P ring`; `j:P->bool`; mlrep_parse mlrpc_x; `rho:(A->A)->P^2^2`];;

let mlrpc_point_tm =
  mlrep_parse
   (mlrpc_point_ring ^ " /\\ ring_homomorphism (" ^ mlrep_trp () ^ ",a) " ^
    mlrpc_x);;

let mlrpc_eigen_tm = mlrep_parse mlrpc_eigen_concl;;
let mlrpc_twist_tm = mlrep_parse mlrpc_twist_concl;;

(* The relations: the binder q and the membership of q in front.            *)

let mlrpc_close s tm =
  let vs,b = strip_forall tm in
  let an,c = dest_imp b in
  list_mk_forall(`q:num`::vs,mk_imp(mk_conj(s,an),c));;

let mlrpc_rel1_tm =
  mlrpc_close (mlrep_parse "(q:num) IN (Tp:num->bool) UNION Q") mlrpc_rel1_q;;
let mlrpc_rel2_tm =
  mlrpc_close `(q:num) IN (Q:num->bool)` mlrpc_rel2_q;;

(* The statement at a point with the conclusions of the two statements on    *)
(* the point as antecedents; and the statement MLREP_PW_RELATIONS itself     *)
(* (the antecedents in one conjunction).                                     *)

let mlrpc_point_stmt =
  list_mk_forall(mlrpc_bvars @ mlrpc_point_vars,
    mk_imp(list_mk_conj
            [mlrpc_setting_tm; mlrpc_point_tm; el 7 mlrpc_ctx_parts;
             el 8 mlrpc_ctx_parts; el 24 mlrpc_ctx_parts; mlrpc_eigen_tm;
             mlrpc_twist_tm],
           mk_conj(mlrpc_rel1_tm,mlrpc_rel2_tm)));;

let mlrpc_pw_stmt =
  list_mk_forall(mlrpc_bvars @ mlrpc_point_vars,
    mk_imp(list_mk_conj
            (conjuncts mlrpc_setting_tm @ conjuncts mlrpc_point_tm @
             [el 7 mlrpc_ctx_parts; el 8 mlrpc_ctx_parts;
              el 24 mlrpc_ctx_parts]),
           mk_conj(mlrpc_rel1_tm,mlrpc_rel2_tm)));;

(* The three statements on the values at the point and a prime q, and the   *)
(* conjuncts of their antecedents (the first two: 0..24: the value context; *)
(* then the facts on q; the third: 0: prime q; 1..25: the value context;    *)
(* then the facts on q).                                                    *)

let mlrpc_ram_th = mlrpc_values_inst MLRPC_VALUES_RAMIFIED;;
let mlrpc_tri_th = mlrpc_values_inst MLRPC_VALUES_TRIVIAL;;
let mlrpc_uni_th = mlrpc_values_inst MLRPC_VALUES_UNIPOTENT;;
let mlrpc_ram_parts = conjuncts(lhand(concl mlrpc_ram_th));;
let mlrpc_tri_parts = conjuncts(lhand(concl mlrpc_tri_th));;
let mlrpc_pp_tm = mlrep_parse ("(pP:" ^ mlrep_e ^ "->K)");;

(* ------------------------------------------------------------------------- *)
(* The relations at a point, from the conclusions of the two statements on   *)
(* the point. Labels: es4 (the schema); set (the setting); tr (traces);      *)
(* eig, twi (the two conclusions); lev, lq (the level); rmul, rone, tgen,    *)
(* res, pval (the rings); gd, gq (generators); e0..e7 (the eigenform).       *)
(* ------------------------------------------------------------------------- *)

let MLRPC_PW_RELATIONS_OF_POINT = prove
 (mlrpc_point_stmt,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "es4"
    (MATCH_MP MLRPC_SCHEMA_UNIPOTENT (CONJUNCT1 th)) THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (CONJUNCTS_THEN2
   STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 (LABEL_TAC "eig")
       (LABEL_TAC "twi"))))))) THEN
  USE_THEN "set" (STRIP_ASSUME_TAC o MATCH_MP MLREP_SETTING_BASIC) THEN
  USE_THEN "set" STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`; `Tp:num->bool`;
    `sp:num->bool`] MLRPC_TW_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lev") (LABEL_TAC "lq"))) THEN
  USE_THEN "set" (fun th ->
    let cs = CONJUNCTS(MATCH_MP MLREP_RING th)
    and ct = CONJUNCTS(MATCH_MP MLREP_RING_TP th) in
    LABEL_TAC "rmul" (el 14 cs) THEN LABEL_TAC "rone" (el 15 cs) THEN
    LABEL_TAC "tgen" (el 0 ct) THEN
    X_CHOOSE_THEN (fst(dest_exists(concl(el 7 ct))))
     (CONJUNCTS_THEN2 (LABEL_TAC "res") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "pval") (K ALL_TAC))))
     (el 7 ct)) THEN
  SUBGOAL_THEN
   (mlrep_parse
     ("(!d. d IN " ^ mlrep_un ^ " ==> (INR d:num+int) IN " ^ mlrep_gsp ^
      ") /\\ (!q. q IN Q ==> (INL q:num+int) IN " ^ mlrep_gsp ^ ")"))
  (CONJUNCTS_THEN2 (LABEL_TAC "gd") (LABEL_TAC "gq")) THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM; injectivity "sum";
                distinctness "sum"; GSYM(distinctness "sum")] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL [mlrpc_trp_tm; `a:P ring`; mlrep_parse mlrpc_x; mlrpc_hop_tm;
            mlrpc_lv_tm; mlrpc_hq_tm] MLRPC_POINT_DIAMONDS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    USE_THEN "tgen" MATCH_MP_TAC THEN
    USE_THEN "gd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  USE_THEN "eig" (X_CHOOSE_THEN `chi:num->complex`
   (X_CHOOSE_THEN `f:complex->complex` (X_CHOOSE_THEN `ph:complex->P`
     (fun th ->
        MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
         (zip ["e0";"e1";"e2";"e3";"e4";"e5";"e6";"e7"]
              (CONJUNCTS th)))))) THEN
  SUBGOAL_THEN (mlrep_parse ("?ex. p EXP " ^ mlrep_lv ^ " = 2 * ex + 1"))
  (X_CHOOSE_THEN `ex:num` (LABEL_TAC "odd")) THENL
   [REWRITE_TAC[GSYM ADD1; GSYM ODD_EXISTS; ODD_EXP] THEN DISJ1_TAC THEN
    MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 16 mlrpc_ctx_parts) ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 17 mlrpc_ctx_parts) ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 18 mlrpc_ctx_parts) ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "odd" (SUBST1_TAC o SYM) THEN
    USE_THEN "e0" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_POW th)]) THEN
    USE_THEN "e1" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LEXP]; ALL_TAC] THEN
    MATCH_MP_TAC MLRPC_TW_UNITS_POW THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "lev" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "odd" (K ALL_TAC) THEN
  SUBGOAL_THEN (el 19 mlrpc_ctx_parts) ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "e4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 23 mlrpc_ctx_parts) ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLREP_TWIST_CLASS_EXISTS THEN
    ASM_SIMP_TAC[MLRPC_CLASS_IN_UNITS];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj mlrpc_ctx_parts) (LABEL_TAC "ctx") THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`q:num`,mk_imp(`(q:num) IN (Q:num->bool)`,
      mk_conj(mlrpc_rel1_q,mlrpc_rel2_q))))
  (LABEL_TAC "qf") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "lev" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; STRIP_TAC] THEN
    USE_THEN "lq" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "e6" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN (el 25 mlrpc_ram_parts) ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
      UNDISCH_TAC `(q:num) IN Q` THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC (el 31 mlrpc_ram_parts) THENL
     [MATCH_MP_TAC mlrpc_ram_th THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (el 31 mlrpc_tri_parts) ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 32 mlrpc_tri_parts) ASSUME_TAC THENL
     [X_GEN_TAC `w:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [mlrpc_trp_tm; `k:K ring`; mlrpc_pp_tm; `a:P ring`;
        mlrep_parse mlrpc_x] MLRPC_POINT_NONSPECIAL) THEN
      SUBGOAL_THEN
       (mlrep_parse (mlrep_cl "w" ^ " IN " ^ mlrep_un))
      ASSUME_TAC THENL
       [MATCH_MP_TAC MLRPC_CLASS_IN_UNITS THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       (mlrep_parse
         ("(INL q:num+int) IN " ^ mlrep_gsp ^ " /\\ (INR " ^
          mlrep_cl "w" ^ ":num+int) IN " ^ mlrep_gsp))
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "gq" MATCH_MP_TAC; USE_THEN "gd" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MLREP_TW_THETA] THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
        `p:num`; `n:num`; `Q:num->bool`; `sp:num->bool`;
        `thetabar:num+int->K`; `al:num->K`; `q:num`]
       MLRPC_TW_NONSPECIAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC mlrpc_tri_th THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "twi" (X_CHOOSE_THEN `vp:num->bool`
   (X_CHOOSE_THEN `y:((complex->complex)->complex->complex)->P`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vpn")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yv")))))) THEN
  SUBGOAL_THEN `FINITE(vp:num->bool) /\ (!w. w IN vp ==> prime w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(Tp:num->bool) UNION Q` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:num` THEN DISCH_TAC THEN
      USE_THEN "lev" (MP_TAC o SPEC `w:num`) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `(vp:num->bool) SUBSET Tp UNION Q` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`q:num`,mk_imp(`(q:num) IN (Tp:num->bool)`,mlrpc_rel1_q)))
  (LABEL_TAC "tf") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "lev" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; STRIP_TAC] THEN
    USE_THEN "e7" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN (el 25 mlrpc_ram_parts) ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
      UNDISCH_TAC `(q:num) IN Tp` THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC (el 31 mlrpc_ram_parts) THENL
     [MP_TAC mlrpc_ram_th THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 31 mlrpc_tri_parts) ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) IN vp)` ASSUME_TAC THENL
     [DISCH_TAC THEN USE_THEN "vpn" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
      MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
       [`a:P ring`; mlrpc_lv_tm; mlrpc_dv_tm; `chi:num->complex`;
        `ph:complex->P`; mlrpc_gset_tm;
        mlrep_parse (mlrep_lv ^ " DIV q"); `c:int`]
       MLRPC_TRIVIAL_NOT_RAMIFIED)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [mlrpc_lv_tm; `vp:num->bool`; `q:num`]
      MLRPC_TWIST_LEVEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "es4" (MP_TAC o SPEC `vp:num->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
     [`qb:A ring`; `a:P ring`; `j:P->bool`; `rho:(A->A)->P^2^2`;
      mlrpc_lv_tm; `p:num`; `sp:num->bool`; `Q:num->bool`; mlrpc_hq_tm;
      mlrpc_dv_tm; mlrpc_tv_tm; `vp:num->bool`;
      `y:((complex->complex)->complex->complex)->P`; `q:num`]
     MLRPC_ES4_UNIPOTENT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MATCH_MP_TAC mlrpc_uni_th THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`; `d:int`] THEN
    REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [USE_THEN "tf" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];
      USE_THEN "qf" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`; `d:int`]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`;
      `d:int`; `w:num`; `e:int`] THEN
    STRIP_TAC THEN USE_THEN "qf" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`; `d:int`;
      `w:num`; `e:int`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE STATEMENT MLREP_PW_RELATIONS.                                         *)
(* ========================================================================= *)

let MLREP_PW_RELATIONS = prove
 (mlrpc_pw_stmt,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let ns = length(conjuncts mlrpc_setting_tm) in
    LABEL_TAC "set" (end_itlist CONJ (fst(chop_list ns cs))) THEN
    MAP_EVERY ASSUME_TAC cs) THEN
  MP_TAC(ISPECL
   (mlrpc_bvars @ [`a:P ring`; `j:P->bool`; mlrep_parse mlrpc_x])
   MLREP_POINT_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "set" (fun th ->
    MP_TAC(ISPECL [`a:P ring`; mlrep_parse mlrpc_x]
     (el 9 (CONJUNCTS(MATCH_MP MLREP_RING_TP th))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   (mlrpc_bvars @ [`a:P ring`; `j:P->bool`; mlrep_parse mlrpc_x])
   MLREP_POINT_TWIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL (mlrpc_bvars @ mlrpc_point_vars)
    MLRPC_PW_RELATIONS_OF_POINT) THEN
  ASM_REWRITE_TAC[]);;

the_interface := ml_aut_repchi_pw_saved_interface;;
type_invention_error := ml_aut_repchi_pw_saved_tie;;
