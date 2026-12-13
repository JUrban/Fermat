(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: A CHAIN OF PRIMES *)
(* INSERTED WITH THEIR SQUARES ABOVE A NEWFORM OF A LEVEL N0 * p, on the     *)
(* side of the Hecke rings: the levels, the systems of eigenvalues, the      *)
(* common antecedent of the theorems on one level and a corner realization   *)
(* at every level, for a set of primes that may hold more than Smin and the  *)
(* inserted primes.                                                          *)
(*                                                                           *)
(* STATEMENT.                                                                *)
(*  MLSD_INSERT_CORE   Let f1 be a normalized newform of the squarefree      *)
(*    level N0 * p whose eigenvalues reduce to the traces of r at the        *)
(*    Frobenius elements outside Smin and to the a_q of the curve outside a  *)
(*    finite set sp that holds Smin and the inserted primes qi j. Then there *)
(*    are levels NI kk (NI ni = N0 * p, NI kk = NI (SUC kk) * qi kk EXP 2),  *)
(*    a system tb with values in k (1 at the diamonds, 1 or -1 at the primes *)
(*    of Smin, the residues of the eigenvalues of f1 at the other primes),   *)
(*    the systems tbI kk (tb, but 0 at the qi j with kk <= j), characters    *)
(*    thI kk of the Hecke algebras of the levels at the set sp, an auxiliary *)
(*    prime l0, and at every index the common antecedent (the localized      *)
(*    module is not zero) with a corner realization; the clauses that tie    *)
(*    consecutive levels; and the system of the minimal level at the set     *)
(*    Smin with its character and its nonzero module.                        *)
(*                                                                           *)
(* HOW THE PROOF GOES. It is the part of the proof of MLJS_CHAIN_DATA_OF_    *)
(* NEWFORM of FLT/ml_rt_chain_strict.ml that does not read the               *)
(* hypothesis "not residually modular of a level prime to p": the levels     *)
(* (MLJD_LEVELS_EXIST), the system of the newform (MLJD_SYSTEM_EXISTS), the  *)
(* auxiliary prime (ML_AUT_NE), the characters (MLPT_POINT_OF_NEWFORM), the  *)
(* module of the minimal level (ML_T1_BASE_MODULAR), the chain (MLJD_CHAIN_  *)
(* ANT) and the corners (ML_T1_CORNER). The set sp is a variable with three  *)
(* hypotheses in the place of the set Smin and the inserted primes.          *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

(* The strict chain of the first ladder: the texts of a chain over a newform *)
(* (mljt_nf_hyp, mljd_ctx, mljd_b_ant0, mljd_b_corner, mljd_b_link10,        *)
(* mljd_b_theta', mljd_b_xt, mljt_x1, mljt_n0, mljt_e1), the lemmas of its   *)
(* proof and the tactics MLJT_BASE_SYSTEM_TAC, MLJT_XT4_TAC, MLJD_LABELS_    *)
(* TAC, MLJD_SKOLEM_TAC, MLJD_CHOOSE_CONJ_TAC.                               *)

let ml_rt_chain2_strict_core_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_strict.ml";;

let ml_rt_chain2_strict_core_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* The hypotheses: those of MLJS_CHAIN_DATA_OF_NEWFORM on the residual       *)
(* representation, the coefficient ring, Smin, the inserted primes and the   *)
(* newform f1 of level N0 * p (its first 27, in its order, so that the       *)
(* labels k1 to k27 name the same clauses); the residues of the eigenvalues  *)
(* of f1 are the a_q of the curve at the primes outside sp; N0 * p is        *)
(* squarefree; the primes of Smin other than p divide it; sp is finite and   *)
(* holds Smin and the inserted primes.                                       *)

let mlsd_core_hyp =
  map (fun i -> el i mljt_nf_hyp) (0--26) @
  [subst [mljd_fv "sp",mljd_sp] (el 27 mljt_nf_hyp);
   el 28 mljt_nf_hyp; el 32 mljt_nf_hyp;
   `FINITE (sp:num->bool)`;
   `!q. q IN (Smin:num->bool) ==> q IN (sp:num->bool)`;
   `!j. j < ni ==> (qi:num->num) j IN (sp:num->bool)`];;

let mlsd_core_labels =
  map (fun i -> "k" ^ string_of_int i) (1--30) @ ["fs"; "ss"; "q3"];;

(* The conclusion: the levels; the system tb of f1 (in k, 1 at the diamonds, *)
(* 1 or -1 at the primes of Smin, the residue of the eigenvalue elsewhere);  *)
(* the systems of the levels; at every index the common antecedent and a     *)
(* corner realization; at every rung the clauses that tie the two levels;    *)
(* the characters of the levels at the T_l1; the system of the minimal level *)
(* at the set Smin with its character thm, and its module is not zero.       *)

let mlsd_tb = `tb:num+int->K`;;

let mlsd_core_fns =
  [mljd_eTI; mljd_BI; mljd_nI; mljd_esI; mljd_msI; mljd_i0I; mljd_pikI;
   mljd_eI];;

let mlsd_core_objects_tm =
  let at f = mk_comb(f,mljd_kk) in
  let sub = vsubst [at mljd_NI,mljd_fv "N"; at mljd_thI,mljd_fv "theta";
                    at mljd_tbI,mljd_fv "thetabar"] in
  mk_forall(mljd_kk,mk_imp(mlrsqt_at_kk `(ix:num) <= ni`,
    list_mk_exists(mljd_corner_vars,list_mk_conj(map sub mljd_b_corner))));;

let mlsd_core_concl =
  let lv = vsubst (mljd_lv_pairs0 mljd_kk)
  and rg = vsubst (mljd_rung_pairs0 mljd_kk) in
  let sys = conjuncts(snd(dest_exists(rand(concl(ISPECL
    [`k:K ring`; `pl:L->K`; mljt_e1; `f1:complex->complex`;
     `Smin:num->bool`] MLJD_SYSTEM_EXISTS))))) in
  let vals = vsubst [mljt_e1,`io:complex->L`] (mlrsqt_at_kk
   `!l1. ix <= ni /\ prime l1 /\ ~(l1 IN (sp:num->bool))
         ==> (thI:num->((complex->complex)->complex->complex)->K) ix
               (heckerest ((NI:num->num) ix) (hecke l1 2)) =
             (pl:L->K) ((io:complex->L) (qcoefficient (&1) f1 l1))`) in
  list_mk_exists
   ([mljd_NI; mlsd_tb; mljd_tbI; mljd_thI; mljd_fv "l0"] @ mlsd_core_fns @
    [mljd_thm],
    list_mk_conj
     ([mk_eq(`(NI:num->num) ni`,mljt_n0); el 0 mljd_ctx;
       el 0 sys; el 1 sys;
       `!q. q IN (Smin:num->bool)
            ==> (tb:num+int->K) (INL q) = ring_1 (k:K ring) \/
                tb (INL q) = ring_neg k (ring_1 k)`;
       el 4 sys; el 14 mljd_ctx;
       mk_forall(mljd_kk,mk_imp(mlrsqt_at_kk `(ix:num) <= ni`,
         list_mk_conj(map lv (mljd_b_ant0 @ mljd_b_corner))));
       mk_forall(mljd_kk,mk_imp(mlrsqt_at_kk `(ix:num) < ni`,
         list_mk_conj(map rg (mljd_b_link10 @ mljd_b_theta'))));
       mk_forall(mljd_kk,vals)] @
      mljd_b_xt @ [mljt_x1]));;

let mlsd_core_tm =
  let tm = mk_imp(list_mk_conj mlsd_core_hyp,mlsd_core_concl) in
  list_mk_forall(frees tm,tm);;

let MLSD_INSERT_CORE = prove
 (mlsd_core_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLJD_LABELS_TAC mlsd_core_labels) THEN
  (* the levels *)
  X_CHOOSE_THEN `NI:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "c1"))
   (SPECL [mljt_n0; `qi:num->num`; `ni:num`] MLJD_LEVELS_EXIST) THEN
  (* the primes outside sp, the inserted primes, the levels *)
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
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~((qi:num->num) j IN Smin)` THEN
      REWRITE_TAC[] THEN USE_THEN "k17" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!ix. ix <= ni ==> ~((NI:num->num) ix = 0)`
   (LABEL_TAC "h1") THENL
   [MATCH_MP_TAC MLJD_LEVEL_NZ THEN EXISTS_TAC `qi:num->num` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ix q. ix <= ni /\ prime q /\ q divides (NI:num->num) ix ==> q IN sp`
   (LABEL_TAC "h4") THENL
   [MATCH_MP_TAC MLJD_LEVEL_IN_SP THEN EXISTS_TAC `qi:num->num` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(mljd_kk,mk_imp(mlrsqt_at_kk `(ix:num) <= ni`,
      mk_comb(mk_comb(`(divides):num->num->bool`,mljt_n0),
              mk_comb(mljd_NI,mljd_kk)))))
   (LABEL_TAC "dv") THENL
   [MP_TAC(ISPECL [`NI:num->num`; `qi:num->num`; `ni:num`]
      MLJD_LEVEL_DIVIDES) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    USE_THEN "n1" SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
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
   (mk_comb(
     `ring_homomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f1 l1 | l1 |
          prime l1 /\ ~(l1 divides N0 * p) /\ ~(l1 IN (sp:num->bool))},
        (l:L ring))`,mljt_e1))
   (LABEL_TAC "e1sp") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC
     `{qcoefficient (&1) (f1:complex->complex) l1 | l1 |
       prime l1 /\ ~(l1 divides N0 * p) /\ ~(l1 IN (Smin:num->bool))}` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "nsm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `pl:L->K`; mljt_e1; `f1:complex->complex`;
    `Smin:num->bool`] MLJD_SYSTEM_EXISTS) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:L ring` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MLJD_COEFF_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [mljt_n0; `Smin:num->bool`] THEN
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
   (vsubst [mljt_e1,`io:complex->L`]
    `!ix. ix <= ni
          ==> ?th. ring_homomorphism
                    (gamma0_hecke_algebra ((NI:num->num) ix) sp,(k:K ring))
                    th /\
                   !l1. prime l1 /\ ~(l1 IN sp)
                        ==> th (heckerest (NI ix) (hecke l1 2)) =
                            (pl:L->K)
                                ((io:complex->L) (qcoefficient (&1) f1 l1))`)
   (X_CHOOSE_THEN `thI:num->((complex->complex)->complex->complex)->K`
      (LABEL_TAC "th") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC mljd_kk THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [mk_comb(mljd_NI,mljd_kk); mljt_n0; `sp:num->bool`; `l:L ring`;
      `f1:complex->complex`; mljt_e1] MLPT_POINT_OF_NEWFORM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "h1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "dv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `q:num` THEN STRIP_TAC THEN
        USE_THEN "h4" MATCH_MP_TAC THEN EXISTS_TAC mljd_kk THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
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
      USE_THEN "xv" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ix. ix <= ni
         ==> ring_homomorphism
              (gamma0_hecke_algebra ((NI:num->num) ix) sp,(k:K ring))
              ((thI:num->((complex->complex)->complex->complex)->K) ix)`
   (LABEL_TAC "c20") THENL
   [X_GEN_TAC mljd_kk THEN DISCH_TAC THEN
    USE_THEN "th" (MP_TAC o SPEC mljd_kk) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ix l1. ix <= ni /\ prime l1 /\ ~(l1 IN (sp:num->bool))
            ==> (thI:num->((complex->complex)->complex->complex)->K) ix
                  (heckerest ((NI:num->num) ix) (hecke l1 2)) =
                (tb:num+int->K) (INL l1)`
   (LABEL_TAC "c21") THENL
   [MAP_EVERY X_GEN_TAC [mljd_kk; `l1:num`] THEN STRIP_TAC THEN
    USE_THEN "tb5" (MP_TAC o SPEC `l1:num`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "nsm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "th" (MP_TAC o SPEC mljd_kk) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the systems tbI kk *)
  SUBGOAL_THEN
   `?tbI:num->num+int->K.
      !ix t. tbI ix t =
             if ?j. ix <= j /\ j < ni /\ t = INL ((qi:num->num) j)
             then ring_0 (k:K ring) else (tb:num+int->K) t`
   (X_CHOOSE_THEN `tbI:num->num+int->K` (LABEL_TAC "c15")) THENL
   [EXISTS_TAC
     `\ix t. if ?j. ix <= j /\ j < ni /\ t = INL ((qi:num->num) j)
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
  (* the module of the minimal level is not 0, at the sets sp and Smin *)
  SUBGOAL_THEN (mljd_ia_at `ni:num`) (LABEL_TAC "c22") THENL
   [USE_THEN "tn" SUBST1_TAC THEN USE_THEN "n1" SUBST1_TAC THEN
    MATCH_MP_TAC ML_T1_BASE_MODULAR THEN
    MAP_EVERY EXISTS_TAC [`f1:complex->complex`; mljt_e1] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN USE_THEN "ss" MATCH_MP_TAC THEN
      USE_THEN "k17" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MLJT_BASE_SYSTEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN mljt_x1 (LABEL_TAC "x1") THENL
   [USE_THEN "tn" SUBST1_TAC THEN USE_THEN "n1" SUBST1_TAC THEN
    MATCH_MP_TAC ML_T1_BASE_MODULAR THEN
    MAP_EVERY EXISTS_TAC [`f1:complex->complex`; mljt_e1] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; MLJT_BASE_SYSTEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ia_theta_frob (qb:A ring) (r:(A->A)->K^2^2) (k:K ring) Smin
      (tb:num+int->K)`
   (LABEL_TAC "itf") THENL
   [REWRITE_TAC[ia_theta_frob] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN USE_THEN "c14" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tb5" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[RING_MUL_RID; RING_OF_NUM] THEN
    USE_THEN "k27" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MLJD_CHAIN_ANT) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A") (LABEL_TAC "B"))] THEN
  (* a corner realization of every level, as functions of the index *)
  SUBGOAL_THEN mlsd_core_objects_tm
   (MLJD_SKOLEM_TAC mlsd_core_fns (LABEL_TAC "S")) THENL
   [X_GEN_TAC mljd_kk THEN DISCH_TAC THEN
    USE_THEN "A" (MP_TAC o SPEC mljd_kk) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    MP_TAC mljd_corner_kk THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MLJD_CHOOSE_CONJ_TAC mljd_corner_vars)] THEN
    MAP_EVERY EXISTS_TAC mljd_corner_vars THEN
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
     [mljt_n0; mljt_n0; `Smin:num->bool`; `l:L ring`;
      `f1:complex->complex`; mljt_e1] MLPT_POINT_OF_NEWFORM) THEN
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
      AP_TERM_TAC THEN USE_THEN "xv" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   ([mljd_NI; mlsd_tb; mljd_tbI; mljd_thI; mljd_fv "l0"] @ mlsd_core_fns @
    [mljd_thm]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `qcoefficient (&1) f1 q = Cx(&1)` THENL
     [DISJ1_TAC THEN USE_THEN "tb3" MATCH_MP_TAC;
      DISJ2_TAC THEN USE_THEN "tb4" MATCH_MP_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC mljd_kk THEN DISCH_TAC THEN
    USE_THEN "A" (MP_TAC o SPEC mljd_kk) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    USE_THEN "S" (MP_TAC o SPEC mljd_kk) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC mljd_kk THEN DISCH_TAC THEN
    USE_THEN "B" (MP_TAC o SPEC mljd_kk) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [mljd_kk; `l1:num`] THEN STRIP_TAC THEN
    USE_THEN "th" (MP_TAC o SPEC mljd_kk) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tn" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tn" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tn" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MLJT_XT4_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_core_saved_interface;;
type_invention_error := ml_rt_chain2_strict_core_saved_tie;;
