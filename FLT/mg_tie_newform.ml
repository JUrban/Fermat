(* ========================================================================= *)
(* Primitive forms on Gamma_1(M) are newforms, and the eigenvalue of U_q on  *)
(* a common eigenvector of a higher level.                                   *)
(*                                                                           *)
(* Two developments of classical modular forms meet here: the primitive      *)
(* forms gamma1_primitive_form M k chi gv of FLT/mf_primitiveform.ml         *)
(* (a normalized eigenform with character chi whose system of eigenvalues    *)
(* occurs at no proper divisor of the level) and the newforms                *)
(* hecke_newforms k M of Modular/newforms.ml (the normalized common          *)
(* eigenfunctions in the orthogonal complement of the old subspace). Below,  *)
(* S(n) is cusp_forms k (congruence_subgroup_1 n), T_m is                    *)
(* hecke_operator_level n m k, <d> is diamond_operator n k d, a_m(f) is      *)
(* qcoefficient (&1) f m, and equations between functions hold on the upper  *)
(* half-plane.                                                               *)
(*                                                                           *)
(*   GAMMA1_PRIMITIVE_FORM_HECKE_NEWFORMS: a primitive form of level M and   *)
(*     weight k >= 1 is a newform of level M. (A normalized eigenform is a   *)
(*     combination of the dilations of one newform f of a level l dividing   *)
(*     M; if l were a proper divisor, f would carry the system of            *)
(*     eigenvalues at the level l.)                                          *)
(*   HECKE_OPERATOR_LEVEL_EIGENFUNCTION_PRIMES: if gv in S(n) has, for the   *)
(*     primes p not dividing d, the eigenvalue a_p(f) of T_p and the         *)
(*     eigenvalue c(p) of <p>, where f is a newform of a level l with the    *)
(*     character c, then T_m gv = a_m(f) gv for every m > 0 coprime to d (by *)
(*     the relations T_p T_(p^r) = T_(p^(r+1)) + p^(k-1) <p> T_(p^(r-1))     *)
(*     and T_a T_b = T_(a b) for coprime a and b, which the coefficients of  *)
(*     f satisfy too).                                                       *)
(*   HECKE_NEWFORMS_PRIME_DIVIDES_EIGENVALUE: if moreover gv is not 0, q is  *)
(*     a prime dividing l whose square does not divide n, and T_q gv = u gv  *)
(*     at the level n (where T_q is U_q: a_j(T_q gv) = a_(q j)(gv)), then    *)
(*     u = a_q(f). (gv is a combination of the f(e z), e dividing n / l, and *)
(*     no such e is divisible by q; at the least e0 with a coefficient c     *)
(*     other than 0, a_(e0)(gv) = c and a_(q e0)(gv) = c a_q(f).)            *)
(*                                                                           *)
(* The second and third theorems are stated in the notions of Modular/       *)
(* alone. No new definitions.                                                *)
(* ========================================================================= *)

let mg_tie_newform_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/rds_integral.ml";;
type_invention_error := false;;
needs "Modular/newform_basis.ml";;

let mg_tie_newform_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ========================================================================= *)
(* Eigenfunctions at the primes are eigenfunctions of all T_m.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let f be a newform of level l with the character c. A modular form gv of  *)
(* level n that has the eigenvalues a_p(f) of T_p and c(p) of <p> at the     *)
(* primes p not dividing d has the eigenvalue a_m(f) of T_m for every m > 0  *)
(* coprime to d.                                                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_EIGENFUNCTION_PRIMES = prove
 (`!n l (k:int) d (f:complex->complex) (chr:num->complex)
    (gv:complex->complex).
        ~(n = 0) /\ ~(l = 0) /\
        f IN hecke_newforms k l /\ dirichlet_character l chr /\
        f IN cusp_forms_character k l chr /\
        gv IN modular_forms k (congruence_subgroup_1 n) /\
        (!p z. prime p /\ ~(p divides d) /\ z IN upper_halfplane
               ==> hecke_operator_level n p k gv z =
                   qcoefficient (&1) f p * gv z) /\
        (!p z. prime p /\ ~(p divides d) /\ z IN upper_halfplane
               ==> diamond_operator n k p gv z = chr p * gv z)
        ==> !m z. ~(m = 0) /\ coprime(m,d) /\ z IN upper_halfplane
                  ==> hecke_operator_level n m k gv z =
                      qcoefficient (&1) f m * gv z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "tp") (LABEL_TAC "dp")))))))) THEN
  SUBGOAL_THEN `f IN modular_forms_character k l chr` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> hecke_operator_level n 1 k gv z =
            qcoefficient (&1) f 1 * (gv:complex->complex) z`
  (LABEL_TAC "t1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `l:num`; `f:complex->complex`]
      HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_1 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `gv IN modular_forms k (congruence_subgroup_1 n)` THEN
    REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides d)
        ==> !r z. z IN upper_halfplane
                  ==> hecke_operator_level n (p EXP r) k gv z =
                      qcoefficient (&1) f (p EXP r) * (gv:complex->complex) z`
  (LABEL_TAC "pp") THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!r. (!z. z IN upper_halfplane
               ==> hecke_operator_level n (p EXP r) k gv z =
                   qcoefficient (&1) f (p EXP r) * (gv:complex->complex) z) /\
          (!z. z IN upper_halfplane
               ==> hecke_operator_level n (p EXP (r + 1)) k gv z =
                   qcoefficient (&1) f (p EXP (r + 1)) * gv z)`
     (fun th -> MESON_TAC[th]) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1] THEN
      CONJ_TAC THENL [USE_THEN "t1" ACCEPT_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN USE_THEN "tp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "h0") (LABEL_TAC "h1")) THEN
    REWRITE_TAC[ADD1] THEN
    CONJ_TAC THENL [USE_THEN "h1" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `p:num`; `r + 1`; `k:int`; `gv:complex->complex`; `z:complex`]
     HECKE_OPERATOR_LEVEL_PRIME_POWER) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1`; ADD_SUB;
                    ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    SUBGOAL_THEN
     `hecke_operator_level n p k
        (hecke_operator_level n (p EXP (r + 1)) k gv) z =
      qcoefficient (&1) f (p EXP (r + 1)) *
      (qcoefficient (&1) f p * (gv:complex->complex) z)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `hecke_operator_level n p k
         (\w. qcoefficient (&1) f (p EXP (r + 1)) *
              (gv:complex->complex) w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `diamond_operator n k p (hecke_operator_level n (p EXP r) k gv) z =
      qcoefficient (&1) f (p EXP r) * (chr p * (gv:complex->complex) z)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `diamond_operator n k p
         (\w. qcoefficient (&1) f (p EXP r) * (gv:complex->complex) w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[DIAMOND_OPERATOR_CMUL]];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`l:num`; `k:int`; `chr:num->complex`; `f:complex->complex`; `p:num`;
      `r:num`] HECKE_NEWFORMS_QCOEFFICIENT_PRIME_POWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. 1 < m
        ==> coprime(m,d)
            ==> !z. z IN upper_halfplane
                    ==> hecke_operator_level n m k gv z =
                        qcoefficient (&1) f m * (gv:complex->complex) z`
  (LABEL_TAC "gen") THENL
   [MATCH_MP_TAC INDUCT_COPRIME THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
      REWRITE_TAC[COPRIME_LMUL] THEN STRIP_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(!z. z IN upper_halfplane
             ==> hecke_operator_level n a k gv z =
                 qcoefficient (&1) f a * (gv:complex->complex) z) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n b k gv z =
                 qcoefficient (&1) f b * (gv:complex->complex) z)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(a = 0) /\ ~(b = 0)` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`1 < a`; `1 < b`] THEN ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL
       [`n:num`; `a:num`; `b:num`; `k:int`; `gv:complex->complex`;
        `z:complex`] HECKE_OPERATOR_LEVEL_MUL_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL
       [`l:num`; `k:int`; `f:complex->complex`; `a:num`; `b:num`]
       HECKE_NEWFORMS_QCOEFFICIENT_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      TRANS_TAC EQ_TRANS
       `hecke_operator_level n a k
         (\w. qcoefficient (&1) f b * (gv:complex->complex) w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL] THEN
        CONV_TAC COMPLEX_RING];
      MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN DISCH_TAC THEN
      ASM_CASES_TAC `r = 0` THENL
       [ASM_REWRITE_TAC[EXP] THEN DISCH_TAC THEN
        USE_THEN "t1" ACCEPT_TAC;
        ASM_REWRITE_TAC[COPRIME_LEXP] THEN DISCH_TAC THEN
        USE_THEN "pp" (MP_TAC o SPEC `p:num`) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[PRIME_COPRIME_EQ];
          DISCH_THEN(MP_TAC o SPEC `r:num`) THEN REWRITE_TAC[]]]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 1` THENL
   [UNDISCH_THEN `m = 1` SUBST_ALL_TAC THEN
    USE_THEN "t1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "gen" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(m = 0)`; `~(m = 1)`] THEN ARITH_TAC;
      ASM_SIMP_TAC[]]]);;

(* ========================================================================= *)
(* The eigenvalue of U_q on a common eigenvector of a higher level.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let f be a newform of level l with the character chr, and gv a cusp form  *)
(* of level n, not 0, with the eigenvalues a_p(f) of T_p and chr(p) of <p>   *)
(* at the primes p not dividing d. If q is a prime dividing l whose square   *)
(* does not divide n and T_q gv = u gv at the level n, then u = a_q(f).      *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_PRIME_DIVIDES_EIGENVALUE = prove
 (`!n l (k:int) d (f:complex->complex) (chr:num->complex)
    (gv:complex->complex) q u.
        ~(n = 0) /\ ~(l = 0) /\ ~(d = 0) /\
        f IN hecke_newforms k l /\ dirichlet_character l chr /\
        f IN cusp_forms_character k l chr /\
        gv IN cusp_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> gv z = Cx(&0)) /\
        (!p z. prime p /\ ~(p divides d) /\ z IN upper_halfplane
               ==> hecke_operator_level n p k gv z =
                   qcoefficient (&1) f p * gv z) /\
        (!p z. prime p /\ ~(p divides d) /\ z IN upper_halfplane
               ==> diamond_operator n k p gv z = chr p * gv z) /\
        prime q /\ q divides l /\ ~(q EXP 2 divides n) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n q k gv z = u * gv z)
        ==> u = qcoefficient (&1) f q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `gv IN modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms k (congruence_subgroup_1 l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `l:num`; `k:int`; `d:num`; `f:complex->complex`;
    `chr:num->complex`; `gv:complex->complex`]
   HECKE_OPERATOR_LEVEL_EIGENFUNCTION_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `l:num`; `k:int`; `d:num`; `f:complex->complex`;
    `gv:complex->complex`] CUSP_FORMS_EIGENVALUES_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cv:num->complex` (LABEL_TAC "exp"))) THEN
  SUBGOAL_THEN `(q:num) divides n` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `(n DIV l) * l = n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n DIV l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e divides n DIV l
        ==> ~(e = 0) /\ ~(q divides e) /\
            (\z. (f:complex->complex)(Cx(&e) * z)) IN
            modular_forms k (congruence_subgroup_1 n)`
  (LABEL_TAC "dil") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(l * e) divides n` ASSUME_TAC THENL
     [UNDISCH_TAC `(n DIV l) * l = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `e divides n DIV l` THEN
      SPEC_TAC(`n DIV l`,`m:num`) THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 divides n DIV l` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      DISCH_TAC THEN
      UNDISCH_TAC `~(q EXP 2 divides n)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `(n DIV l) * l = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MAP_EVERY UNDISCH_TAC
       [`(q:num) divides e`; `e divides n DIV l`; `(q:num) divides l`] THEN
      SPEC_TAC(`n DIV l`,`m:num`) THEN REWRITE_TAC[EXP_2] THEN
      CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      MATCH_MP_TAC HECKE_NEWFORMS_DILATION_CUSP_FORMS THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. qcoefficient (&1) gv j =
        vsum {e | e divides n DIV l}
             (\e. cv e *
                  (if e divides j
                   then qcoefficient (&1) (f:complex->complex) (j DIV e)
                   else Cx(&0)))`
  (LABEL_TAC "cf") THENL
   [X_GEN_TAC `j:num` THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1)
        (\z. vsum {e | e divides n DIV l}
                  (\e. (cv:num->complex) e *
                       (f:complex->complex)(Cx(&e) * z))) j` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      BETA_TAC THEN USE_THEN "exp" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`;
      `\e z. (cv:num->complex) e * (f:complex->complex)(Cx(&e) * z)`;
      `{e:num | e divides n DIV l}`; `j:num`]
     QCOEFFICIENT_MODULAR_FORMS_VSUM) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_FORMS_CMUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `(cv:num->complex) e`;
      `\z. (f:complex->complex)(Cx(&e) * z)`; `j:num`]
     QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_DILATION THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 l`] THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?e. e divides n DIV l /\ ~((cv:num->complex) e = Cx(&0))`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    UNDISCH_TAC
     `~(!z. z IN upper_halfplane ==> (gv:complex->complex) z = Cx(&0))` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `~(e0 = 0) /\ ~(q divides e0)` STRIP_ASSUME_TAC THENL
   [USE_THEN "dil" (MP_TAC o SPEC `e0:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e divides n DIV l /\ e divides e0 /\ ~(e = e0)
        ==> (cv:num->complex) e = Cx(&0)`
  (LABEL_TAC "small") THENL
   [X_GEN_TAC `e:num` THEN STRIP_TAC THEN
    USE_THEN "min" (MP_TAC o SPEC `e:num`) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`e:num`; `e0:num`] DIVIDES_LE) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(e:num = e0)` THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `e0 divides q * e0 /\ (q * e0) DIV e0 = q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) gv e0 = (cv:num->complex) e0`
  ASSUME_TAC THENL
   [USE_THEN "cf" (fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS
     `vsum {e | e divides n DIV l}
           (\e. if e = e0 then (cv:num->complex) e0 else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN DISCH_TAC THEN
      ASM_CASES_TAC `e:num = e0` THENL
       [ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_SIMP_TAC[DIV_REFL] THEN
        MP_TAC(SPECL [`k:int`; `l:num`; `f:complex->complex`]
          HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_RID];
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
        USE_THEN "small" (MP_TAC o SPEC `e:num`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO]]];
      REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) gv (q * e0) =
    (cv:num->complex) e0 * qcoefficient (&1) (f:complex->complex) q`
  ASSUME_TAC THENL
   [USE_THEN "cf" (fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS
     `vsum {e | e divides n DIV l}
           (\e. if e = e0
                then (cv:num->complex) e0 *
                     qcoefficient (&1) (f:complex->complex) q
                else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN DISCH_TAC THEN
      ASM_CASES_TAC `e:num = e0` THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
        SUBGOAL_THEN `(e:num) divides e0` ASSUME_TAC THENL
         [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `q:num` THEN
          ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
          ASM_SIMP_TAC[PRIME_COPRIME_EQ];
          ALL_TAC] THEN
        USE_THEN "small" (MP_TAC o SPEC `e:num`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO]]];
      REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "cf" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) gv (q * e0) = u * qcoefficient (&1) gv e0`
  MP_TAC THENL
   [MP_TAC(SPECL [`n:num`; `q:num`; `k:int`; `gv:complex->complex`; `e0:num`]
      QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1) (\z. u * (gv:complex->complex) z) e0` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]];
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((cv:num->complex) e0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* Primitive forms are newforms.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A primitive form gv of level M, weight k >= 1 and character chi is a      *)
(* newform of level M: gv is a normalized common eigenfunction with the      *)
(* character chi, hence a combination of the dilations f(e z) of one newform *)
(* f of a level l dividing M, with e dividing M / l; if l were not M, then f *)
(* would carry the eigenvalues of gv at almost all primes at the level l.    *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_PRIMITIVE_FORM_HECKE_NEWFORMS = prove
 (`!M k (chi:num->complex) (gv:complex->complex).
        ~(M = 0) /\ 1 <= k /\ dirichlet_character M chi /\
        gamma1_primitive_form M k chi gv
        ==> gv IN hecke_newforms (&k) M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gamma1_primitive_form] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (LABEL_TAC "prim"))))) THEN
  ASM_SIMP_TAC[MF_BRIDGE_GAMMA1_EIGENFORM_WITH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "eig"))) THEN
  SUBGOAL_THEN `gv IN cusp_forms (&k) (congruence_subgroup_1 M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `chi:num->complex` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `gv IN modular_forms (&k) (congruence_subgroup_1 M)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!z. z IN upper_halfplane ==> (gv:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `qcoefficient (&1) gv 1 = Cx(&1)` THEN
    SUBGOAL_THEN
     `qcoefficient (&1) gv = qcoefficient (&1) (\z:complex. Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; ARITH_EQ; CX_INJ] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m z. ~(m = 0) /\ coprime(m,1) /\ z IN upper_halfplane
          ==> hecke_operator_level M m (&k) gv z =
              qcoefficient (&1) gv m * gv z`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    REMOVE_THEN "eig" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    MP_TAC(SPECL
     [`M:num`; `m:num`; `&k:int`; `gv:complex->complex`; `a:complex`]
     HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `&k:int`; `1`; `chi:num->complex`; `gv:complex->complex`;
    `qcoefficient (&1) (gv:complex->complex)`]
   CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `c':num->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "chr") (CONJUNCTS_THEN2
           (LABEL_TAC "cf")
           (X_CHOOSE_THEN `a:num->complex` (LABEL_TAC "exp"))))))))))) THEN
  ASM_CASES_TAC `l:num = M` THENL
   [UNDISCH_THEN `l:num = M` SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> (gv:complex->complex) z = a 1 * (f:complex->complex) z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "exp" (MP_TAC o SPEC `z:complex`) THEN
      ASM_SIMP_TAC[DIV_REFL; DIVIDES_ONE; SING_GSPEC; VSUM_SING;
                   COMPLEX_MUL_LID];
      ALL_TAC] THEN
    REMOVE_THEN "exp" (K ALL_TAC) THEN
    SUBGOAL_THEN `(a:num->complex) 1 = Cx(&1)` ASSUME_TAC THENL
     [UNDISCH_TAC `qcoefficient (&1) gv 1 = Cx(&1)` THEN
      SUBGOAL_THEN
       `qcoefficient (&1) gv =
        qcoefficient (&1) (\z. (a:num->complex) 1 * (f:complex->complex) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`&k:int`; `congruence_subgroup_1 M`; `(a:num->complex) 1`;
        `f:complex->complex`; `1`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                     HECKE_NEWFORMS_IMP_MODULAR_FORMS];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`&k:int`; `M:num`; `f:complex->complex`]
        HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC HECKE_NEWFORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REMOVE_THEN "prim" (MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN cusp_forms (&k) (congruence_subgroup_1 l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS]; ALL_TAC] THEN
  REWRITE_TAC[gamma1_eigenpacket_occurs_at] THEN
  MAP_EVERY EXISTS_TAC [`c':num->complex`; `f:complex->complex`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `l:num`] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR; cusp_form_char];
    ALL_TAC] THEN
  EXISTS_TAC `{p:num | p divides M}` THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(p:num,M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "chr" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN
  MP_TAC(SPECL
   [`l:num`; `&k:int`; `c':num->complex`; `f:complex->complex`; `p:num`;
    `j:num`] HECKE_NEWFORMS_QCOEFFICIENT_PRIME_MUL) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) gv p = qcoefficient (&1) f p`
  SUBST1_TAC THENL
   [USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; COMPLEX_ZPOW_NUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tie_newform_saved_interface;;
type_invention_error := mg_tie_newform_saved_tie;;
