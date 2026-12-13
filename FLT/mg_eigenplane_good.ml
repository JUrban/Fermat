(* ========================================================================= *)
(* An eigensystem that kills a divisible subgroup of J_0(N0) occurs at level *)
(* N0.                                                                       *)
(*                                                                           *)
(* Setting: k algebraically closed and algebraic over Q through h, fm a      *)
(* normalized eigenform of level N0 * p and weight 2, dv a divisible         *)
(* subgroup of jzero k h N0, not trivial, killed by every Hecke operator t   *)
(* in the variables l not dividing N0 * p that lies in the eigen-ideal of    *)
(* the a_l(fm). Then some normalized eigenform of level N0 has the a_l(fm)   *)
(* at the primes l not dividing N0 * p.                                      *)
(*                                                                           *)
(* Proof. Let PG be the polynomial ring on the primes l not dividing N0 *    *)
(* p, al its evaluation at the a_l(fm) and gam its evaluation at the T_l in  *)
(* the Hecke algebra R' = gamma0_hecke_algebra N0 {n | n divides N0 * p} of  *)
(* the cusp forms, onto R'. The polynomials that kill dv form an ideal KD    *)
(* of PG that contains the kernel of al. The values of al are integral over  *)
(* Z, so if KD had an element outside that kernel it would contain a         *)
(* nonzero integer (RING_IDEAL_INTEGER_OF_INTEGRAL_RELATION), which kills    *)
(* no divisible group but the trivial one                                    *)
(* (GROUP_DIVISIBLE_SUBGROUP_ZPOW_TRIVIAL). The Hecke algebra of the cusp    *)
(* forms acts on jzero k h N0                                                *)
(* (EXISTS_RINGHOM_HECKE_ALGEBRA_HECKE_OPERATOR_BAR of                       *)
(* FLT/mg_jzero_heckehom.ml) and the action of PG factors through gam        *)
(* (MG_HECKE_MODULE_BAR_FACTOR), so the kernel of gam lies in KD and so in   *)
(* the kernel of al: al factors through R'                                   *)
(* (RING_HOMOMORPHISM_FACTOR_THROUGH_IMAGE), and a character of R' is the    *)
(* eigencharacter of a normalized eigenform                                  *)
(* (GAMMA0_HECKE_ALGEBRA_CHARACTER_NORMALIZED_EIGENFORM).                    *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_e_jzero3.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ribbon.ml";;
prioritize_real();; prioritize_complex();;
prioritize_int();; prioritize_num();;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_newformnotions.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/cohperiodlattice.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_tatehecke.ml";;
type_invention_error := false;;
needs "FLT/mg_newform_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_heckehom.ml";;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_heckecoh.ml";;
needs "FLT/mf_heckealgkring.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/reduceddisc.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_heckechartwo.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mf_intstructtwo.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_heckeperiodint.ml";;
type_invention_error := false;;
needs "FLT/mf_genuslb.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/dsreseigen.ml";;

let mg_eigenplane_good_saved_interface = !the_interface;;
let mg_eigenplane_good_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An ideal j of r that contains the kernel of a homomorphism f into an      *)
(* integral domain, and an element t whose image is not zero and satisfies a *)
(* monic integer relation, contains a nonzero integer. By induction on the   *)
(* degree n of the relation: with w the relation divided by t, t * w + c 0   *)
(* lies in the kernel, so c 0 lies in j; if c 0 = 0 then w is a relation of  *)
(* degree n - 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let RING_IDEAL_INTEGER_OF_INTEGRAL_RELATION = prove
 (`!(r:A ring) (r':B ring) (f:A->B) j t.
        ring_homomorphism(r,r') f /\ integral_domain r' /\ ring_ideal r j /\
        (!x. x IN ring_carrier r /\ f x = ring_0 r' ==> x IN j) /\
        t IN j /\ ~(f t = ring_0 r')
        ==> !n c. f(ring_add r (ring_pow r t n)
                     (ring_sum r {i | i < n}
                        (\i. ring_mul r (ring_of_int r (c i))
                                        (ring_pow r t i)))) = ring_0 r'
                  ==> ?m. ~(m = &0) /\ ring_of_int r m IN j`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom dom idl ker tj nz" THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_ideal; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (f:A->B) x IN ring_carrier r'`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN SET_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `c:num->int` THENL
   [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT; ring_pow] THEN
    SIMP_TAC[RING_ADD_RZERO; RING_1] THEN
    USE_THEN "hom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SMT_TAC[integral_domain];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = ring_add r (ring_pow r (t:A) n)
         (ring_sum r {i | i < n}
            (\i. ring_mul r (ring_of_int r (c(SUC i)))
                            (ring_pow r t i)))` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r (ring_pow r (t:A) (SUC n))
     (ring_sum r {i | i < SUC n}
        (\i. ring_mul r (ring_of_int r (c i)) (ring_pow r t i))) =
    ring_add r (ring_mul r t w) (ring_of_int r (c 0))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_sum r {i | i < SUC n}
        (\i. ring_mul r (ring_of_int r (c i)) (ring_pow r (t:A) i)) =
      ring_add r (ring_of_int r (c 0))
       (ring_mul r t
         (ring_sum r {i | i < n}
            (\i. ring_mul r (ring_of_int r (c(SUC i)))
                            (ring_pow r t i))))`
    SUBST1_TAC THENL
     [SUBST1_TAC(ARITH_RULE `SUC n = 1 + n`) THEN
      REWRITE_TAC[RING_SUM_NUMSEG_LT_ADD] THEN
      REWRITE_TAC[num_CONV `1`; RING_SUM_CLAUSES_NUMSEG_LT; ADD_CLAUSES] THEN
      ASM_SIMP_TAC[ring_pow; RING_MUL_RID; RING_OF_INT; RING_ADD_LZERO] THEN
      AP_TERM_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_OF_INT; RING_POW] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r a (ring_mul r t p) = ring_mul r t (ring_mul r a p):A`) THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_POW];
      EXPAND_TAC "w" THEN REWRITE_TAC[ring_pow] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_mul r t p) (ring_add r c0 (ring_mul r t s)) =
        ring_add r (ring_mul r t (ring_add r p s)) c0:A`) THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_POW; RING_SUM]];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `(c:num->int) 0 = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `\i. (c:num->int)(SUC i)`) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(f:A->B)(ring_add r (ring_mul r t w) (ring_of_int r (c 0))) =
      ring_0 r'` THEN
    ASM_REWRITE_TAC[RING_OF_INT_0] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL] THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SMT_TAC[integral_domain];
    EXISTS_TAC `(c:num->int) 0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_of_int r ((c:num->int) 0):A =
      ring_sub r (ring_add r (ring_mul r t w) (ring_of_int r (c 0)))
                 (ring_mul r t w)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r x y) x = y:A`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "ker" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* A divisible subgroup that a nonzero integer kills is trivial.             *)
(* ------------------------------------------------------------------------- *)

let GROUP_DIVISIBLE_SUBGROUP_ZPOW_TRIVIAL = prove
 (`!(G:A group) dv m.
        dv subgroup_of G /\
        (!y n. y IN dv /\ 0 < n
               ==> ?z. z IN dv /\ group_pow G z n = y) /\
        ~(m = &0) /\
        (!y. y IN dv ==> group_zpow G y m = group_id G)
        ==> dv = {group_id G}`,
  REPEAT GEN_TAC THEN INTRO_TAC "sub div nz kill" THEN
  SUBGOAL_THEN `!y:A. y IN dv ==> y = group_id G` ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`G:A group`; `dv:A->bool`] IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `0 < num_of_int(abs m)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "div" (MP_TAC o SPECL [`y:A`; `num_of_int(abs m)`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "kill" (MP_TAC o SPEC `z:A`) THEN
  ASM_REWRITE_TAC[group_zpow] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[INT_ARITH `&0 <= m ==> abs m = (m:int)`];
    ASM_SIMP_TAC[INT_ARITH `~(&0 <= m) ==> abs m = --(m:int)`;
                 GROUP_INV_EQ_ID; GROUP_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebras of the cusp forms: gamma0_hecke_algebra N sp lies in   *)
(* gamma0_hecke_algebra N {} with the same operations.                       *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_SUBSET_EMPTY = prove
 (`!N sp. ring_carrier(gamma0_hecke_algebra N sp) SUBSET
          ring_carrier(gamma0_hecke_algebra N {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_GENERATED] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN SET_TAC[]);;

let RING_HOMOMORPHISM_GAMMA0_HECKE_ALGEBRA_EMPTY = prove
 (`!N sp. ring_homomorphism
           (gamma0_hecke_algebra N sp,gamma0_hecke_algebra N {}) (\x. x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_homomorphism; IMAGE_ID] THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_SUBSET_EMPTY] THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The action of the polynomials in the Hecke variables l in gs (primes not  *)
(* dividing N and outside sp) on jzero k h N factors through their           *)
(* evaluation at the T_l in gamma0_hecke_algebra N sp, for every module      *)
(* structure ph of the Hecke algebra of the cusp forms on jzero k h N in     *)
(* which T_l is the Hecke operator along l. By induction over the            *)
(* polynomial ring, as in HECKE_ALG_SMUL_COMM_OF_FORALL_GEN.                 *)
(* ------------------------------------------------------------------------- *)

let MG_HECKE_MODULE_BAR_FACTOR =
  let pc = REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{l:num | prime l}`]
             RING_HOMOMORPHISM_POLY_CONST)) in
  prove
 (`!(k:B ring) (h:real->B) N sp gs ph.
      field k /\ hecke_operators_commute_bar k h N /\
      gs SUBSET {l | prime l /\ ~(l divides N) /\ ~(l IN sp)} /\
      module (gamma0_hecke_algebra N {}) (jzero k h N,ph) /\
      (!l x. prime l /\ ~(l divides N) /\ x IN group_carrier(jzero k h N)
             ==> ph (heckerest N (hecke l 2)) x =
                 hecke_operator_along k h N l x)
      ==> !t x. t IN ring_carrier(poly_ring integer_ring gs) /\
                x IN group_carrier(jzero k h N)
                ==> hecke_module_bar k h N t x =
                    ph (poly_extend (integer_ring,gamma0_hecke_algebra N sp)
                          (ring_of_int (gamma0_hecke_algebra N sp))
                          (\l. heckerest N (hecke l 2)) t) x`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk comm gsub mph gen" THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "mee" THEN
  ABBREV_TAC
   `gam = poly_extend (integer_ring,gamma0_hecke_algebra N sp)
           (ring_of_int (gamma0_hecke_algebra N sp))
           (\l. heckerest N (hecke l 2))` THEN
  SUBGOAL_THEN `!l. l IN gs ==> prime l /\ ~(l divides N) /\ ~(l IN sp)`
  (LABEL_TAC "gs") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring integer_ring (gs:num->bool),gamma0_hecke_algebra N sp) gam`
  (LABEL_TAC "hgam") THENL
   [EXPAND_TAC "gam" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(gamma0_hecke_algebra N sp)
        ==> y IN ring_carrier(gamma0_hecke_algebra N {})`
  (LABEL_TAC "inc") THENL
   [MP_TAC(SPECL [`N:num`; `sp:num->bool`]
      GAMMA0_HECKE_ALGEBRA_SUBSET_EMPTY) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (gamma0_hecke_algebra N sp) =
    ring_add (gamma0_hecke_algebra N {}) /\
    ring_mul (gamma0_hecke_algebra N sp) =
    ring_mul (gamma0_hecke_algebra N {}) /\
    (!c. ring_of_int (gamma0_hecke_algebra N sp) c =
         ring_of_int (gamma0_hecke_algebra N {}) c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (SPECL [`N:num`; `sp:num->bool`]
        RING_HOMOMORPHISM_GAMMA0_HECKE_ALGEBRA_EMPTY)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring gs)
        ==> t IN ring_carrier hecke_alg`
  (LABEL_TAC "hin") THENL
   [REWRITE_TAC[hecke_alg] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `gs:num->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring gs)
        ==> (gam:((num->num)->int)->(complex->complex)->complex->complex) t
            IN ring_carrier(gamma0_hecke_algebra N {})`
  (LABEL_TAC "gin") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inc" MATCH_MP_TAC THEN
    USE_THEN "hgam" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring gs)
        ==> t IN ring_carrier(poly_ring integer_ring gs) /\
            !x. x IN group_carrier(jzero k h N)
                ==> hecke_module_bar (k:B ring) h N t x =
                    ph ((gam:((num->num)->int)->
                             (complex->complex)->complex->complex) t) x`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(gam:((num->num)->int)->(complex->complex)->complex->complex)
        (poly_const integer_ring c) =
      ring_of_int (gamma0_hecke_algebra N {}) c`
    SUBST1_TAC THENL
     [EXPAND_TAC "gam" THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      ALL_TAC] THEN
    REWRITE_TAC[pc] THEN
    USE_THEN "mee" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_INT_SMUL th]) THEN
    USE_THEN "mph" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_INT_SMUL th]);
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[POLY_VAR]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(gam:((num->num)->int)->(complex->complex)->complex->complex)
        (poly_var integer_ring l) = heckerest N (hecke l 2)`
    SUBST1_TAC THENL
     [EXPAND_TAC "gam" THEN
      MP_TAC(ISPECL
       [`integer_ring`; `gamma0_hecke_algebra N sp`;
        `ring_of_int (gamma0_hecke_algebra N sp)`;
        `\l:num. heckerest N (hecke l 2)`; `l:num`] POLY_EXTEND_VAR) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM hecke_gen] THEN
    ASM_SIMP_TAC[HECKE_MODULE_BAR_HECKE_GEN];
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iu"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iv"))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hgam" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    SUBGOAL_THEN
     `ring_add (poly_ring integer_ring (gs:num->bool)) u v =
      ring_add hecke_alg u v`
    SUBST1_TAC THENL [REWRITE_TAC[hecke_alg; POLY_RING]; ALL_TAC] THEN
    USE_THEN "mee" (fun th1 -> USE_THEN "mph" (fun th2 ->
      ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th1;
                   MATCH_MP MODULE_ADD_SMUL th2]));
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iu"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iv"))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hgam" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring integer_ring (gs:num->bool)) u v =
      ring_mul hecke_alg u v`
    SUBST1_TAC THENL [REWRITE_TAC[hecke_alg; POLY_RING]; ALL_TAC] THEN
    USE_THEN "mee" (fun th1 -> USE_THEN "mph" (fun th2 ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th1; MATCH_MP MODULE_SMUL th1;
                   MATCH_MP MODULE_MUL_SMUL th2;
                   MATCH_MP MODULE_SMUL th2]))]);;

(* ------------------------------------------------------------------------- *)
(* The values of an evaluation map at integral elements are integral; a      *)
(* polynomial ring on fewer variables includes into one on more; the         *)
(* annihilator of a set of elements of a module is an ideal.                 *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_POLY_EXTEND = prove
 (`!(r:A ring) (r':B ring) h (x:V->B) s.
        ring_homomorphism(r,r') h /\
        (!i. i IN s ==> integral_element (r,r') h (x i))
        ==> !p. p IN ring_carrier(poly_ring r s)
                ==> integral_element (r,r') h (poly_extend (r,r') h x p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom int" THEN
  SUBGOAL_THEN `!i. i IN s ==> (x:V->B) i IN ring_carrier r'`
  (LABEL_TAC "xin") THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring r s,r')
      (poly_extend (r,r') (h:A->B) (x:V->B))`
  (LABEL_TAC "pe") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r s)
        ==> p IN ring_carrier(poly_ring r s) /\
            integral_element (r,r') h (poly_extend (r,r') (h:A->B)
                                         (x:V->B) p)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[POLY_CONST] THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[POLY_VAR] THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR];
    MAP_EVERY X_GEN_TAC [`u:(V->num)->A`; `v:(V->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    USE_THEN "pe" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_ADD THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:(V->num)->A`; `v:(V->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "pe" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[]]);;

let RING_HOMOMORPHISM_POLY_RING_MONO = prove
 (`!(r:A ring) (s:V->bool) t.
        s SUBSET t
        ==> ring_homomorphism (poly_ring r s,poly_ring r t) (\x. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_homomorphism; IMAGE_ID] THEN
  REWRITE_TAC[POLY_RING] THEN ASM SET_TAC[]);;

let RING_IDEAL_SUBSET_ANNIHILATOR = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ s SUBSET group_carrier G
        ==> ring_ideal r {a | a IN ring_carrier r /\
                              !x. x IN s ==> e a x = group_id G}`,
  REPEAT GEN_TAC THEN INTRO_TAC "md sub" THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[RING_0];
    USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th]);
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_NEG_SMUL th]) THEN
    REWRITE_TAC[GROUP_INV_ID];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th]) THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "md" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th;
                   MATCH_MP MODULE_SMUL_ID th])]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let MG_GOOD_EIGENSYSTEM_OCCURS_AT_OF_DIVISIBLE = prove
 (`!(k:B ring) (h:real->B) (N0:num) (p:num) (fm:complex->complex) dv.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(N0 = 0) /\ ~(p = 0) /\
    (!l. prime l ==> hecke_inputs_along k h N0 l) /\
    hecke_operators_commute_bar k h N0 /\
    gamma0_normalized_eigenform (N0 * p) 2 fm /\
    dv subgroup_of jzero k h N0 /\
    ~(dv = {group_id(jzero k h N0)}) /\
    (!y n. y IN dv /\ 0 < n
           ==> ?z. z IN dv /\ group_pow (jzero k h N0) z n = y) /\
    (!t y. t IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
           t IN ring_carrier(poly_ring integer_ring
                  {l | prime l /\ ~(l divides N0 * p)}) /\
           y IN dv
           ==> hecke_module_bar k h N0 t y = group_id(jzero k h N0))
    ==> gamma0_good_eigensystem_at (N0 * p) fm N0`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acf alg n0 p0 hin comm eig sub ntriv div kill" THEN
  SUBGOAL_THEN `field (k:B ring)` (LABEL_TAC "fk") THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "mee" THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`]
    EXISTS_RINGHOM_HECKE_ALGEBRA_HECKE_OPERATOR_BAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "mph")
    (CONJUNCTS_THEN2 (LABEL_TAC "gen") (K ALL_TAC)))) THEN
  ABBREV_TAC `gs = {l | prime l /\ ~(l divides N0 * p)}` THEN
  ABBREV_TAC `sp = {n:num | n divides N0 * p}` THEN
  SUBGOAL_THEN
   `!l. l IN gs <=> prime l /\ ~(l divides N0) /\ ~(l IN sp)`
  (LABEL_TAC "gseq") THENL
   [EXPAND_TAC "gs" THEN EXPAND_TAC "sp" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[DIVIDES_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `gs SUBSET {l | prime l /\ ~(l divides N0) /\ ~(l IN sp)}`
  (LABEL_TAC "gsub") THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  USE_THEN "fk" (fun fk -> USE_THEN "comm" (fun comm ->
   USE_THEN "gsub" (fun gsub -> USE_THEN "mph" (fun mph ->
    USE_THEN "gen" (fun gen ->
     MP_TAC(MATCH_MP MG_HECKE_MODULE_BAR_FACTOR
      (CONJ fk (CONJ comm (CONJ gsub (CONJ mph gen)))))))))) THEN
  ABBREV_TAC
   `gam = poly_extend (integer_ring,gamma0_hecke_algebra N0 sp)
           (ring_of_int (gamma0_hecke_algebra N0 sp))
           (\l. heckerest N0 (hecke l 2))` THEN
  INTRO_TAC "fac" THEN
  ABBREV_TAC
   `al = poly_extend (integer_ring,complex_ring)
           (ring_of_int complex_ring) (\l. qcoefficient (&1) fm l)` THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring integer_ring (gs:num->bool),gamma0_hecke_algebra N0 sp) gam`
  (LABEL_TAC "hgam") THENL
   [EXPAND_TAC "gam" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    X_GEN_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring integer_ring (gs:num->bool),complex_ring) al`
  (LABEL_TAC "hal") THENL
   [EXPAND_TAC "al" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; COMPLEX_RING_CLAUSES;
                IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring (gs:num->bool))
        ==> t IN ring_carrier hecke_alg`
  (LABEL_TAC "hin") THENL
   [REWRITE_TAC[hecke_alg] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `gs:num->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (poly_ring integer_ring (gs:num->bool))
           (jzero (k:B ring) h N0,hecke_module_bar k h N0)`
  (LABEL_TAC "mpg") THENL
   [MP_TAC(ISPECL
     [`poly_ring integer_ring (gs:num->bool)`; `hecke_alg`;
      `\x:(num->num)->int. x`; `jzero (k:B ring) h N0`;
      `hecke_module_bar (k:B ring) h N0`] MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[hecke_alg] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RING_MONO THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN dv ==> y IN group_carrier(jzero (k:B ring) h N0)`
  (LABEL_TAC "dvin") THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `kd = {t | t IN ring_carrier(poly_ring integer_ring (gs:num->bool)) /\
              !y. y IN dv
                  ==> hecke_module_bar (k:B ring) h N0 t y =
                      group_id(jzero k h N0)}` THEN
  SUBGOAL_THEN `ring_ideal (poly_ring integer_ring (gs:num->bool)) kd`
  (LABEL_TAC "idl") THENL
   [EXPAND_TAC "kd" THEN MATCH_MP_TAC RING_IDEAL_SUBSET_ANNIHILATOR THEN
    ASM_REWRITE_TAC[ETA_AX; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring (gs:num->bool)) /\
        al t = ring_0 complex_ring
        ==> t IN kd`
  (LABEL_TAC "ker") THENL
   [X_GEN_TAC `t:(num->num)->int` THEN STRIP_TAC THEN EXPAND_TAC "kd" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "kill" MATCH_MP_TAC THEN ASM_SIMP_TAC[MEM_EIGEN_IDEAL_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring (gs:num->bool))
        ==> integral_element (integer_ring,complex_ring)
              (ring_of_int complex_ring) (al t)`
  (LABEL_TAC "int") THENL
   [EXPAND_TAC "al" THEN MATCH_MP_TAC INTEGRAL_ELEMENT_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    X_GEN_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N0 * p`; `fm:complex->complex`]
      PRIME_COEFFS_INTEGRAL_NORMALIZED_EIGENFORM) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; prime_coeffs_integral] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring (gs:num->bool)) /\
        gam t = ring_0 (gamma0_hecke_algebra N0 sp)
        ==> al t = ring_0 complex_ring`
  (LABEL_TAC "core") THENL
   [X_GEN_TAC `t:(num->num)->int` THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `(al:((num->num)->int)->complex) t = ring_0 complex_ring` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ntriv" MP_TAC THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
    SUBGOAL_THEN `(t:(num->num)->int) IN kd` ASSUME_TAC THENL
     [EXPAND_TAC "kd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "fac" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN
       `ring_0 (gamma0_hecke_algebra N0 sp) =
        ring_0 (gamma0_hecke_algebra N0 {})`
      SUBST1_TAC THENL
       [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]; ALL_TAC] THEN
      USE_THEN "mph" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
      `(al:((num->num)->int)->complex) t`] INTEGRAL_ELEMENT_RELATION) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->int`
      (LABEL_TAC "rel"))) THEN
    MP_TAC(ISPECL
     [`poly_ring integer_ring (gs:num->bool)`; `complex_ring`;
      `al:((num->num)->int)->complex`; `kd:((num->num)->int)->bool`;
      `t:(num->num)->int`] RING_IDEAL_INTEGER_OF_INTEGRAL_RELATION) THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `c:num->int`]) THEN
    ANTS_TAC THENL
     [USE_THEN "hal" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                     MATCH_MP RING_HOMOMORPHISM_POW th;
                     MATCH_MP RING_HOMOMORPHISM_SUM th;
                     RING_POW; RING_SUM; FINITE_NUMSEG_LT; RING_MUL;
                     RING_OF_INT]) THEN
      USE_THEN "rel" (SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "hal" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_POW th;
                     MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
                     RING_POW; RING_OF_INT]);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC GROUP_DIVISIBLE_SUBGROUP_ZPOW_TRIVIAL THEN
    EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_of_int (poly_ring integer_ring (gs:num->bool)) m IN kd` THEN
    EXPAND_TAC "kd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT2 th))) THEN
    USE_THEN "mpg" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_INT_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE gam (ring_carrier(poly_ring integer_ring (gs:num->bool))) =
    ring_carrier(gamma0_hecke_algebra N0 sp)`
  (LABEL_TAC "surj") THENL
   [EXPAND_TAC "gam" THEN
    MP_TAC(ISPECL
     [`ring_of_int (gamma0_hecke_algebra N0 sp)`; `integer_ring`;
      `gamma0_hecke_algebra N0 sp`; `gs:num->bool`;
      `\l:num. heckerest N0 (hecke l 2)`] IMAGE_POLY_EXTEND) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
    TRANS_TAC SUBSET_TRANS
     `ring_carrier(subring_generated (gamma0_hecke_algebra N0 sp)
        (IMAGE (\l. heckerest N0 (hecke l 2)) gs))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `subring_generated (gamma0_hecke_algebra N0 sp)
          (IMAGE (\l. heckerest N0 (hecke l 2)) gs) =
        gamma0_hecke_algebra N0 sp`
       (fun th -> REWRITE_TAC[th; SUBSET_REFL]) THEN
      SUBGOAL_THEN
       `gamma0_hecke_algebra N0 sp =
        subring_generated (gamma0_hecke_ring N0)
          (IMAGE (\l. heckerest N0 (hecke l 2)) gs)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] THEN
                  GEN_REWRITE_TAC RAND_CONV [th])
      THENL
       [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_GENERATED] THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `y:(complex->complex)->complex->complex` THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "sp" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[DIVIDES_RMUL];
        MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET_REFL]];
      MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring integer_ring (gs:num->bool)`; `gamma0_hecke_algebra N0 sp`;
    `complex_ring`;
    `gam:((num->num)->int)->(complex->complex)->complex->complex`;
    `al:((num->num)->int)->complex`]
   RING_HOMOMORPHISM_FACTOR_THROUGH_IMAGE) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi:((complex->complex)->complex->complex)->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "hch") (LABEL_TAC "chv"))) THEN
  MP_TAC(ISPECL
   [`N0:num`; `sp:num->bool`;
    `chi:((complex->complex)->complex->complex)->complex`]
   GAMMA0_HECKE_ALGEBRA_CHARACTER_NORMALIZED_EIGENFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GAMMA0_INTEGRAL_STRUCTURE_TWO THEN
    ASM_SIMP_TAC[GAMMA0_GENUS_FORMULA_LE_DIM_S2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "gfv") (K ALL_TAC)))) THEN
  REWRITE_TAC[gamma0_good_eigensystem_at] THEN
  EXISTS_TAC `gf:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(l:num) IN gs` ASSUME_TAC THENL
   [EXPAND_TAC "gs" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "gseq" (fun th ->
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [th] (ASSUME `(l:num) IN gs`))) THEN
  REMOVE_THEN "gfv" (MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `heckerest N0 (hecke l 2) =
    (gam:((num->num)->int)->(complex->complex)->complex->complex)
      (poly_var integer_ring l) /\
    qcoefficient (&1) fm l =
    (al:((num->num)->int)->complex) (poly_var integer_ring l)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THENL
     [EXPAND_TAC "gam" THEN
      MP_TAC(ISPECL
       [`integer_ring`; `gamma0_hecke_algebra N0 sp`;
        `ring_of_int (gamma0_hecke_algebra N0 sp)`;
        `\l:num. heckerest N0 (hecke l 2)`; `l:num`] POLY_EXTEND_VAR) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "al" THEN
      MP_TAC(ISPECL
       [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
        `\l:num. qcoefficient (&1) fm l`; `l:num`] POLY_EXTEND_VAR) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  COMPLEX_RING_CLAUSES; IN_UNIV]];
    USE_THEN "chv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[POLY_VAR]]);;

the_interface := mg_eigenplane_good_saved_interface;;
type_invention_error := mg_eigenplane_good_saved_tie;;
