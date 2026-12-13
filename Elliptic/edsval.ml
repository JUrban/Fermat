(* ========================================================================= *)
(* p-adic valuations in elliptic divisibility sequences. On an integral      *)
(* y^2 = x^3 + ax^2 + bx + c with Delta <> 0, let B_n = ec_denom(nP), so     *)
(* x(nP) = A_n / B_n^2. For every prime p (including 2):                     *)
(* * if p divides B_m <> 0, then v_p(B_mn) = v_p(B_m) + v_p(n) for n <> 0    *)
(*   (EC_DENOM_INDEX_MUL);                                                   *)
(* * if r is the least positive index with p | B_r, then p | B_n exactly     *)
(*   when r | n (EC_DENOM_APPARITION), which gives v_p(B_n) for every n      *)
(*   (EC_DENOM_INDEX).                                                       *)
(* The proofs work in the p-adic filtration: at exact level nu, the          *)
(* multiple nP has exact level nu + v_p(n) (EC_PFILT_EXACT_MUL), since       *)
(* t(nP) = n t(P) mod p^(3 nu) for t = x/y. This is the elementary           *)
(* formal-logarithm input of Poonen-style H10 constructions. Example: for    *)
(* P = (-4,6) on y^2 = x^3 - 25x, v_2(B_n) = 2 + v_2(n/2) and                *)
(* v_3(B_n) = 1 + v_3(n/2) for even n, and both are 0 for odd n.             *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectorsion.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_edsval_iface = !the_interface;;
let ellport_edsval_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Valuation arithmetic: multiplying by p raises the valuation by one, and   *)
(* multiplying by an integer prime to p does not change it. A point at level *)
(* nu has t-valuation at least nu; conversely, a point at level 1 with       *)
(* t-valuation at least k is at level k.                                     *)
(* ------------------------------------------------------------------------- *)

let RAT_PMULT_P_MUL_EQ = prove
 (`!p k x. prime p ==> (rat_pmult p (k + 1) (&p * x) <=> rat_pmult p k x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[RAT_PMULT_P_MUL]; ALL_TAC] THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_1] THEN
  SUBGOAL_THEN `&p / &p = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_DIV_REFL THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    MATCH_MP_TAC RAT_PINT_NUM THEN ASM_MESON_TAC[PRIME_1]]);;

let RAT_PMULT_COPRIME_MUL = prove
 (`!p k m x. prime p /\ ~(p divides m)
             ==> (rat_pmult p k (&m * x) <=> rat_pmult p k x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `x = inv(&m) * (&m * x)` SUBST1_TAC THENL
     [SUBGOAL_THEN `~(&m:real = &0)` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ] THEN DISCH_THEN SUBST_ALL_TAC THEN
        ASM_MESON_TAC[DIVIDES_0];
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = 0 + k`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    ASM_SIMP_TAC[RAT_PINT_INV_NUM];
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = 0 + k`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_SIMP_TAC[RAT_PMULT_NUM]]);;

let EC_PFILT_TCOORD = prove
 (`!p nu P. prime p /\ ec_pfilt p nu P ==> rat_pmult p nu (ec_tcoord P)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_tcoord;
              EC_PFILT_PMULT] THEN
  MESON_TAC[RAT_PMULT_ZERO; PRIME_1]);;

let EC_PFILT_LEVEL_GEN = prove
 (`!p k a b c P.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        ec_pfilt p 1 P /\ rat_pmult p k (ec_tcoord P)
        ==> ec_pfilt p k P`,
  REPLICATE_TAC 5 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_tcoord;
              CONJUNCT1 ec_pfilt] THEN
  MESON_TAC[EC_PFILT_LEVEL]);;

(* ------------------------------------------------------------------------- *)
(* Exact levels: if P is at level nu but not nu + 1, then mP (p does not     *)
(* divide m) is at exact level nu and pP at exact level nu + 1, hence        *)
(* nP at exact level nu + v_p(n).                                            *)
(* ------------------------------------------------------------------------- *)

let EC_PFILT_EXACT_COPRIME = prove
 (`!p nu a b c P m.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p nu P /\
        ~rat_pmult p (nu + 1) (ec_tcoord P) /\ ~(p divides m)
        ==> ec_curve(rational_field,&0,a,&0,b,c)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m) /\
            ec_pfilt p nu
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m) /\
            ~rat_pmult p (nu + 1)
              (ec_tcoord
                (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `P:(real#real)option`; `m:num`] EC_PFILT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~rat_pmult p (nu + 1) (ec_tcoord P)` THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `nu + 1`; `m:num`; `ec_tcoord P`]
    RAT_PMULT_COPRIME_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `&m * ec_tcoord P =
                ec_tcoord Q - (ec_tcoord Q - &m * ec_tcoord P)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RAT_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `3 * nu` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EC_PFILT_EXACT_PRIME = prove
 (`!p nu a b c P.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p nu P /\
        ~rat_pmult p (nu + 1) (ec_tcoord P)
        ==> ec_curve(rational_field,&0,a,&0,b,c)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P p) /\
            ec_pfilt p (nu + 1)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P p) /\
            ~rat_pmult p (nu + 2)
              (ec_tcoord
                (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `P:(real#real)option`] EC_PFILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `P:(real#real)option`; `p:num`] EC_PFILT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = group_pow (ec_group(rational_field,&0,a,&0,b,c)) P p` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rat_pmult p (nu + 1) (&p * ec_tcoord P)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_PMULT_P_MUL_EQ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_PFILT_LEVEL_GEN THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_PFILT_MONO THEN EXISTS_TAC `nu:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_tcoord Q =
                  (ec_tcoord Q - &p * ec_tcoord P) + &p * ec_tcoord P`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `3 * nu` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN
    UNDISCH_TAC `~rat_pmult p (nu + 1) (ec_tcoord P)` THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `nu + 1`; `ec_tcoord P`] RAT_PMULT_P_MUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `&p * ec_tcoord P =
                  ec_tcoord Q - (ec_tcoord Q - &p * ec_tcoord P)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PMULT_SUB THEN ASM_REWRITE_TAC[ARITH_RULE
     `(nu + 1) + 1 = nu + 2`] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `3 * nu` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let EC_PFILT_EXACT_PRIMEPOW = prove
 (`!p nu a b c P e.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p nu P /\
        ~rat_pmult p (nu + 1) (ec_tcoord P)
        ==> ec_curve(rational_field,&0,a,&0,b,c)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P (p EXP e)) /\
            ec_pfilt p (nu + e)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P (p EXP e)) /\
            ~rat_pmult p ((nu + e) + 1)
              (ec_tcoord
                (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P
                           (p EXP e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL; RATIONAL_NUM]; STRIP_TAC] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; ADD_CLAUSES; GROUP_POW_1; IN]; ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,a,&0,b,c)) P (p EXP SUC e) =
    group_pow (ec_group(rational_field,&0,a,&0,b,c))
     (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P (p EXP e)) p`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    MATCH_MP_TAC GROUP_POW_MUL THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `nu + SUC e = (nu + e) + 1 /\
                          ((nu + e) + 1) + 1 = (nu + e) + 2`] THEN
  MATCH_MP_TAC EC_PFILT_EXACT_PRIME THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let EC_PFILT_EXACT_MUL = prove
 (`!p nu a b c P n.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p nu P /\
        ~rat_pmult p (nu + 1) (ec_tcoord P) /\ ~(n = 0)
        ==> ec_curve(rational_field,&0,a,&0,b,c)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n) /\
            ec_pfilt p (nu + index p n)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n) /\
            ~rat_pmult p ((nu + index p n) + 1)
              (ec_tcoord
                (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL; RATIONAL_NUM]; STRIP_TAC] THEN
  ABBREV_TAC `e = index p n` THEN
  MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p divides m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n:num`)) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,a,&0,b,c)) P (m * p EXP e) =
    group_pow (ec_group(rational_field,&0,a,&0,b,c))
     (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m) (p EXP e)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_POW_MUL THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `P:(real#real)option`; `m:num`] EC_PFILT_EXACT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_PFILT_EXACT_PRIMEPOW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Elliptic divisibility sequences: the exact level of a point is the        *)
(* p-adic valuation of its denominator B. Hence v_p(B_mn) = v_p(B_m) +       *)
(* v_p(n) when p | B_m, and the rank of apparition describes v_p(B_n)        *)
(* for every n.                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_DENOM_EXACT_LEVEL = prove
 (`!p a b c Q.
        prime p /\ integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) Q /\
        p divides ec_denom Q /\ ~(ec_denom Q = 0)
        ==> 1 <= index p (ec_denom Q) /\
            ec_pfilt p (index p (ec_denom Q)) Q /\
            ~rat_pmult p (index p (ec_denom Q) + 1) (ec_tcoord Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p a /\ rat_pint p b /\ rat_pint p c`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_INTEGER_IMP]; ALL_TAC] THEN
  ABBREV_TAC `nu = index p (ec_denom Q)` THEN
  SUBGOAL_THEN `1 <= nu` ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN ASM_REWRITE_TAC[LE_INDEX; EXP_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `Q:(real#real)option`] EC_DENOM_PFILT) THEN
  MP_TAC(SPECL [`p:num`; `nu + 1`; `a:real`; `b:real`; `c:real`;
                `Q:(real#real)option`] EC_DENOM_PFILT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= nu + 1`] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN `p EXP nu divides ec_denom Q /\
                ~(p EXP (nu + 1) divides ec_denom Q)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(p EXP (nu + 1) divides ec_denom Q)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `nu + 1`; `a:real`; `b:real`; `c:real`;
                `Q:(real#real)option`] EC_DENOM_PFILT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= nu + 1`] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EC_PFILT_LEVEL_GEN THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_PFILT_MONO THEN EXISTS_TAC `nu:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `Q:(real#real)option`] EC_DENOM_PFILT) THEN
  ASM_REWRITE_TAC[]);;

let EC_DENOM_INDEX_MUL = prove
 (`!p a b c P m n.
        prime p /\ integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        p divides
        ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m) /\
        ~(ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m) =
          0) /\
        ~(n = 0)
        ==> index p (ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                        P (m * n))) =
            index p (ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                        P m)) + index p n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p a /\ rat_pint p b /\ rat_pint p c`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_INTEGER_IMP]; ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL; RATIONAL_NUM]; STRIP_TAC] THEN
  ABBREV_TAC `Q = group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m` THEN
  SUBGOAL_THEN `ec_curve(rational_field,&0,a,&0,b,c) Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    MP_TAC(ISPECL [`ec_group(rational_field,&0,a,&0,b,c)`;
                   `P:(real#real)option`; `m:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,a,&0,b,c)) P (m * n) =
    group_pow (ec_group(rational_field,&0,a,&0,b,c)) Q n`
  SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC GROUP_POW_MUL THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `Q:(real#real)option`]
    EC_DENOM_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `nu = index p (ec_denom Q)` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `Q:(real#real)option`; `n:num`] EC_PFILT_EXACT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `R = group_pow (ec_group(rational_field,&0,a,&0,b,c)) Q n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(R:(real#real)option = NONE)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~rat_pmult p ((nu + index p n) + 1) (ec_tcoord NONE)` THEN
    ASM_SIMP_TAC[ec_tcoord; RAT_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_denom R = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_DENOM_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[INDEX_UNIQUE_ALT] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `nu + index p n`; `a:real`; `b:real`; `c:real`;
                  `R:(real#real)option`] EC_DENOM_PFILT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`p:num`; `(nu + index p n) + 1`; `a:real`; `b:real`;
                  `c:real`; `R:(real#real)option`] EC_DENOM_PFILT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[EC_PFILT_TCOORD]]);;

let EC_DENOM_APPARITION = prove
 (`!p a b c P r.
        prime p /\ integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ~(r = 0) /\
        p divides
        ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P r) /\
        (!k. 0 < k /\ k < r
             ==> ~(p divides
                   ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                      P k)))
        ==> !n. p divides
                ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                   P n) <=>
                r divides n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `P:(real#real)option`;
                  `n:num`; `r:num`] EC_DENOM_GCD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `p divides
      ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P
                         (gcd(n,r)))`
    MP_TAC THENL [ASM_REWRITE_TAC[DIVIDES_GCD]; ALL_TAC] THEN
    ASM_CASES_TAC `gcd(n,r) < r` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `gcd(n,r)`) THEN
      ASM_REWRITE_TAC[DIVIDES_GCD; ARITH_RULE `0 < k <=> ~(k = 0)`;
                      GCD_ZERO];
      DISCH_THEN(K ALL_TAC) THEN
      SUBGOAL_THEN `gcd(n,r) = r` MP_TAC THENL
       [MP_TAC(SPECL [`gcd(n,r)`; `r:num`] DIVIDES_LE) THEN
        ASM_REWRITE_TAC[GCD] THEN ASM_ARITH_TAC;
        CONV_TAC NUMBER_RULE]];
    DISCH_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC
     `ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P r)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_DENOM_DIVIDES THEN
    ASM_REWRITE_TAC[]]);;

let EC_DENOM_INDEX = prove
 (`!p a b c P r.
        prime p /\ integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ~(r = 0) /\
        p divides
        ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P r) /\
        ~(ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P r) =
          0) /\
        (!k. 0 < k /\ k < r
             ==> ~(p divides
                   ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                      P k)))
        ==> !n. index p
                 (ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                     P n)) =
                if r divides n /\ ~(n = 0)
                then index p
                      (ec_denom(group_pow
                                 (ec_group(rational_field,&0,a,&0,b,c)) P r)) +
                     index p (n DIV r)
                else 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[divides; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `d:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN MATCH_MP_TAC EC_DENOM_INDEX_MUL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[INDEX_EQ_0] THEN
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
                  `P:(real#real)option`; `r:num`] EC_DENOM_APPARITION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DE_MORGAN_THM]) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_pow] THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`] EC_PFILT_GROUP) THEN
    ASM_SIMP_TAC[RATIONAL_INTEGER; ec_denom]]);;

(* ------------------------------------------------------------------------- *)
(* Example: P = (-4,6) on y^2 = x^3 - 25x, with B_1 = 1, B_2 = 12, so        *)
(* the rank of apparition is 2 for both p = 2 and p = 3.                     *)
(* ------------------------------------------------------------------------- *)

let EC_DENOM_UNIQUE = prove
 (`!a b c x y m e.
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        &0 < e /\ coprime(m,e) /\ x = real_of_int m / real_of_int e pow 2
        ==> &(ec_denom(SOME(x,y))) = e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_DENOM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `d = ec_denom(SOME(x:real,y:real))` THEN
  DISCH_THEN(X_CHOOSE_THEN `m':int` (X_CHOOSE_THEN `n':int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`m':int`; `&d:int`; `m:int`; `e:int`] E2_LOWEST_UNIQUE) THEN
  REWRITE_TAC[int_of_num_th] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]]);;

let CONG5_DOUBLE = prove
 (`ec_add(rational_field,&0,&0,&0,--(&25),&0) (SOME(--(&4),&6))
         (SOME(--(&4),&6)) = SOME(&1681 / &144,--(&62279) / &1728)`,
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let CONG5_DENOM_INDEX = prove
 (`!n. index 2
        (ec_denom(group_pow (ec_group(rational_field,&0,&0,&0,--(&25),&0))
                            (SOME(--(&4),&6)) n)) =
       (if EVEN n /\ ~(n = 0) then 2 + index 2 (n DIV 2) else 0) /\
       index 3
        (ec_denom(group_pow (ec_group(rational_field,&0,&0,&0,--(&25),&0))
                            (SOME(--(&4),&6)) n)) =
       (if EVEN n /\ ~(n = 0) then 1 + index 3 (n DIV 2) else 0)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `integer(&0) /\ integer(--(&25)) /\
    ~(ec_disc(rational_field,&0,&0,&0,--(&25),&0) = &0) /\
    ec_curve(rational_field,&0,&0,&0,--(&25),&0) (SOME(--(&4),&6)) /\
    ec_curve(rational_field,&0,&0,&0,--(&25),&0)
     (SOME(&1681 / &144,--(&62279) / &1728))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_NEG; INTEGER_CLOSED; EC_CURVE_RATIONAL_SOME;
                RATIONAL_NUM; RATIONAL_NEG_EQ; ec_disc; ec_b2; ec_b4; ec_b6;
                ec_b8; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    SIMP_TAC[RATIONAL_CLOSED] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,&0,&0,--(&25),&0))
              (SOME(--(&4),&6)) 1 = SOME(--(&4),&6) /\
    group_pow (ec_group(rational_field,&0,&0,&0,--(&25),&0))
              (SOME(--(&4),&6)) 2 = SOME(&1681 / &144,--(&62279) / &1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV(RAND_CONV(TOP_DEPTH_CONV num_CONV))) THEN
    ASM_REWRITE_TAC[group_pow; CONG5_DOUBLE; CONJUNCT1(CONJUNCT2 ec_add)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_denom(SOME(--(&4):real,&6:real)) = 1 /\
    ec_denom(SOME(&1681 / &144:real,--(&62279) / &1728:real)) = 12`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC EC_DENOM_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&0`; `--(&25)`; `&0`] THENL
     [EXISTS_TAC `--(&4):int`; EXISTS_TAC `&1681:int`] THEN
    ASM_REWRITE_TAC[GSYM num_coprime; int_neg_th; int_of_num_th] THEN
    CONV_TAC(ONCE_DEPTH_CONV COPRIME_CONV) THEN
    REWRITE_TAC[INT_COPRIME_1] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `index 2 12 = 2 /\ index 3 12 = 1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INDEX_UNIQUE THENL
     [EXISTS_TAC `3`; EXISTS_TAC `4`] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `prime 2 /\ prime 3` STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`3`; `&0`; `--(&25)`; `&0`; `SOME(--(&4):real,&6:real)`; `2`]
    EC_DENOM_INDEX) THEN
  MP_TAC(SPECL [`2`; `&0`; `--(&25)`; `&0`; `SOME(--(&4):real,&6:real)`; `2`]
    EC_DENOM_INDEX) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < k /\ k < 2 <=> k = 1`; ARITH_EQ;
                  FORALL_UNWIND_THM2; DIVIDES_2; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_edsval_iface;;
type_invention_error := ellport_edsval_tie;;
