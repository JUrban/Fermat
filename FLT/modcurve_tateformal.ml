(* ========================================================================= *)
(* The formal Tate curve over Z[[q]] and over Laurent series.                *)
(*                                                                           *)
(* Power series over the integers are the elements of powser_ring            *)
(* integer_ring {0}, functions (num->num)->int; the q^n coefficient of f is  *)
(* f (\i. if i = 0 then n else 0), with monomial_1 for 1 and monomial_var 0  *)
(* for q. modular_tateb d is (5 * d^3 + 7 * d^5) / 12, which is exact        *)
(* (MODULAR_TATEB_TWELVE). modular_tatea4 and modular_tatea6 are the series  *)
(* with the q^n coefficients -5 sigma_3(n) and minus the sum of              *)
(* modular_tateb d over the divisors d of n, for                             *)
(* n >= 1, and modular_eisen6 is 1 - 504 times the sum of                    *)
(* the sigma_5(n) q^n; their coefficients, constant terms and q coefficients *)
(* are the theorems MODULAR_TATEA4_COEFF to MODULAR_TATEA6_COEFF_1.          *)
(* modular_tatepowser is the Tate curve                                      *)
(* y^2 + xy = x^3 + a4 x + a6 over Z[[q]] as a tuple (ring,a1,a2,a3,a4,a6).  *)
(* Over a ring k, laurent_ofint k maps a series over Z to a Laurent series   *)
(* over k; it is a ring homomorphism into                                    *)
(* laurent_field k when k is a field (RING_HOMOMORPHISM_LAURENT_OFINT).      *)
(* modular_tatelaurent k is the Tate curve over laurent_field k, and its     *)
(* discriminant is a unit there when k is a field                            *)
(* (MODULAR_TATELAURENT_ELLIPTIC).                                           *)
(*                                                                           *)
(* The file needs FLT/modcurve_jq.ml, Elliptic/ectatepar.ml and              *)
(* Elliptic/ectateseries.ml.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 10 theorems of this file are kept.   *)

needs "FLT/modcurve_jq.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ectateseries.ml";;

(* ------------------------------------------------------------------------- *)
(* The coefficient series of the Tate curve over the integers.               *)
(* ------------------------------------------------------------------------- *)

let modular_tateb = new_definition
 `modular_tateb (d:num) = (&5 * &d pow 3 + &7 * &d pow 5) div &12`;;

let MODULAR_TATEB_TWELVE = prove
 (`!d. &12 * modular_tateb d = &5 * &d pow 3 + &7 * &d pow 5`,
  GEN_TAC THEN REWRITE_TAC[modular_tateb] THEN
  SUBGOAL_THEN `(&5 * &d pow 3 + &7 * &d pow 5) rem &12 = &0` ASSUME_TAC THENL
   [REWRITE_TAC[INT_REM_EQ_0; INT_OF_NUM_CLAUSES; GSYM num_divides] THEN
    REWRITE_TAC[DIVIDES_MOD] THEN
    SUBGOAL_THEN
     `(5 * d EXP 3 + 7 * d EXP 5) MOD 12 =
      (5 * (d MOD 12) EXP 3 + 7 * (d MOD 12) EXP 5) MOD 12`
    SUBST1_TAC THENL [CONV_TAC MOD_DOWN_CONV THEN REFL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `d MOD 12 < 12` MP_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`d MOD 12`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`(&5 * &d pow 3 + &7 * &d pow 5):int`; `&12:int`]
      INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let modular_tatea4 = new_definition
 `modular_tatea4 =
        \m:num->num. if !i. ~(i = 0) ==> m i = 0
                     then --isum {d | d divides m 0 /\ ~(m 0 = 0)}
                                 (\d. &5 * &d pow 3)
                     else &0`;;

let modular_tatea6 = new_definition
 `modular_tatea6 =
        \m:num->num. if !i. ~(i = 0) ==> m i = 0
                     then --isum {d | d divides m 0 /\ ~(m 0 = 0)}
                                 (\d. modular_tateb d)
                     else &0`;;

let modular_eisen6 = new_definition
 `modular_eisen6 =
        \m:num->num. if !i. ~(i = 0) ==> m i = 0
                     then if m 0 = 0 then &1
                          else -- &504 * isum {d | d divides m 0}
                                              (\d. &d pow 5)
                     else &0`;;

let MODULAR_TATEA4_COEFF = prove
 (`!n. modular_tatea4 (\i. if i = 0 then n else 0) =
      --isum {d | d divides n /\ ~(n = 0)} (\d. &5 * &d pow 3)`,
  GEN_TAC THEN REWRITE_TAC[modular_tatea4] THEN SIMP_TAC[]);;

let MODULAR_TATEA4_COEFF_0 = prove
 (`modular_tatea4 monomial_1 = &0`,
  REWRITE_TAC[modular_tatea4; monomial_1; EMPTY_GSPEC; ISUM_CLAUSES;
              INT_NEG_0]);;

let MODULAR_TATEA6_COEFF_0 = prove
 (`modular_tatea6 monomial_1 = &0`,
  REWRITE_TAC[modular_tatea6; monomial_1; EMPTY_GSPEC; ISUM_CLAUSES;
              INT_NEG_0]);;

let MODULAR_TATEA6_COEFF_1 = prove
 (`modular_tatea6 (monomial_var 0) = -- &1`,
  SIMP_TAC[modular_tatea6; monomial_var; DIVIDES_ONE; SING_GSPEC; ISUM_SING;
           ARITH_EQ; modular_tateb] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The Tate curve over Z[[q]] and over Laurent series.                       *)
(* ------------------------------------------------------------------------- *)

let modular_tatepowser = new_definition
 `modular_tatepowser =
        (powser_ring integer_ring {0},
         ring_1(powser_ring integer_ring {0}),
         ring_0(powser_ring integer_ring {0}),
         ring_0(powser_ring integer_ring {0}),
         modular_tatea4,modular_tatea6)`;;

let laurent_ofint = new_definition
 `laurent_ofint (k:A ring) (f:(num->num)->int) =
        laurent_embed k
          (\m:1->num. ring_of_int k (f (\i. if i = 0 then m one else 0)))`;;

let RING_HOMOMORPHISM_LAURENT_OFINT = prove
 (`!k:A ring.
        field k
        ==> ring_homomorphism(powser_ring integer_ring {0},laurent_field k)
                             (laurent_ofint k)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `laurent_embed (k:A ring) o
    (\(p:(num->num)->A) (n:1->num).
        if ?m. monomial {0} m /\ (\x:1. m 0) = n
        then p(@m. monomial {0} m /\ (\x:1. m 0) = n) else ring_0 k) o
    (\p:(num->num)->int. (ring_of_int k:int->A) o p)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (k:A ring) {0}` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_RINGS THEN
        REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
        MP_TAC(BETA_RULE(ISPECL
         [`k:A ring`; `{0}`; `(:1)`; `\m:num->num. (\x:1. m 0)`]
         POWSER_MONOMIAL_EMBEDDING)) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[monomial_mul; monomial_1] THEN CONJ_TAC THENL
           [MESON_TAC[monomial; FINITE_SUBSET; FINITE_1; SUBSET_UNIV];
            REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM;
                        IN_SING; FUN_EQ_THM] THEN
            SMT_TAC[]];
          SIMP_TAC[ring_monomorphism]]];
      REWRITE_TAC[laurent_embed; laurent_field; fraction_ring] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
      REWRITE_TAC[RING_MULTSYS_REGULAR]];
    X_GEN_TAC `f:(num->num)->int` THEN DISCH_TAC THEN
    REWRITE_TAC[laurent_ofint; o_THM] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:1->num` THEN
    SUBGOAL_THEN
     `!m:num->num. monomial {0} m /\ (!x:1. m 0 = n x) <=>
                   m = (\i. if i = 0 then n one else 0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num->num` THEN
      REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM; IN_SING] THEN
      EQ_TAC THENL
       [STRIP_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN X_GEN_TAC `i:num` THEN
        COND_CASES_TAC THEN ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `!x. ~((if x = 0 then n one else 0) = 0) ==> x = 0`
        ASSUME_TAC THENL
         [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{0}` THEN
          REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
          FIRST_ASSUM MATCH_ACCEPT_TAC;
          FIRST_ASSUM MATCH_ACCEPT_TAC;
          MESON_TAC[one]]];
      ASM_REWRITE_TAC[EXISTS_REFL; SELECT_REFL; o_THM]]]);;

let modular_tatelaurent = new_definition
 `modular_tatelaurent (k:A ring) =
        (laurent_field k,ring_1(laurent_field k),ring_0(laurent_field k),
         ring_0(laurent_field k),laurent_ofint k modular_tatea4,
         laurent_ofint k modular_tatea6)`;;

let MODULAR_TATELAURENT_ELLIPTIC = prove
 (`!k:A ring.
        field k
        ==> ring_unit (laurent_field k) (ec_disc(modular_tatelaurent k))`,
  let hom = ASSUME
   `ring_homomorphism(powser_ring integer_ring {0},laurent_field k)
                     (laurent_ofint (k:A ring))` in
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN (concl hom) ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_OFINT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(powser_ring integer_ring {0})
        ==> laurent_ofint k x IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(num->num)->int.
        (!m. ~(p m = &0) ==> !i. ~(i = 0) ==> m i = 0)
        ==> p IN ring_carrier(powser_ring integer_ring {0})`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; poly_vars;
                INTEGER_RING; IN_UNIV] THEN
    SUBGOAL_THEN
     `!m. ~((p:(num->num)->int) m = &0) ==> monomial_vars m SUBSET {0}`
    ASSUME_TAC THENL
     [REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `m:num->num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[INFINITE] THEN ASM_MESON_TAC[FINITE_SUBSET; FINITE_SING];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0}) /\
    modular_tatea6 IN ring_carrier(powser_ring integer_ring {0})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[modular_tatea4; modular_tatea6] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[modular_tatelaurent] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 hom);
              GSYM(MATCH_MP RING_HOMOMORPHISM_0 hom)] THEN
  MP_TAC(ISPECL [`powser_ring integer_ring {0}`; `laurent_field(k:A ring)`;
                 `laurent_ofint(k:A ring)`;
                 `ring_1(powser_ring integer_ring {0})`;
                 `ring_0(powser_ring integer_ring {0})`;
                 `ring_0(powser_ring integer_ring {0})`;
                 `modular_tatea4`; `modular_tatea6`] EC_DISC_MAP) THEN
  ASM_REWRITE_TAC[RING_1; RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`modular_tatea4`; `modular_tatea6`;
    `ec_c4(powser_ring integer_ring {0},ring_1(powser_ring integer_ring {0}),
           ring_0(powser_ring integer_ring {0}),
           ring_0(powser_ring integer_ring {0}),modular_tatea4,modular_tatea6)`;
    `ec_disc(powser_ring integer_ring {0},ring_1(powser_ring integer_ring {0}),
             ring_0(powser_ring integer_ring {0}),
             ring_0(powser_ring integer_ring {0}),modular_tatea4,
             modular_tatea6)`]
   TATE_DISC_SERIES) THEN
  ASM_REWRITE_TAC[MODULAR_TATEA4_COEFF_0; MODULAR_TATEA6_COEFF_0;
                  MODULAR_TATEA6_COEFF_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->num)->int`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) o
   CONJUNCT2) THEN
  SUBGOAL_THEN
   `poly_var integer_ring 0 IN ring_carrier(powser_ring integer_ring {0}) /\
    (w:(num->num)->int) IN ring_carrier(powser_ring integer_ring {0})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_VAR; IN_SING] THEN
    UNDISCH_TAC
     `ring_unit (powser_ring integer_ring {0}) (w:(num->num)->int)` THEN
    SIMP_TAC[ring_unit];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL hom; RING_UNIT_MUL_EQ] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `laurent_ofint k (poly_var integer_ring 0) = laurent_t (k:A ring)`
    SUBST1_TAC THENL
     [REWRITE_TAC[laurent_ofint; laurent_t] THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
      REWRITE_TAC[poly_var; monomial_var; INTEGER_RING] THEN
      SUBGOAL_THEN
       `((\i. if i = 0 then m one else 0) = (\i. if i = 0 then 1 else 0) <=>
         m one = 1) /\
        (m = (\i:1. if i = one then 1 else 0) <=> m one = 1)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN EQ_TAC THENL
         [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[];
          DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `one`) THEN REWRITE_TAC[];
          DISCH_TAC THEN X_GEN_TAC `x:1` THEN
          MP_TAC(SPEC `x:1` one) THEN DISCH_THEN SUBST1_TAC THEN
          ASM_REWRITE_TAC[]];
        COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT_1; RING_OF_INT_0]];
      ASM_SIMP_TAC[FIELD_UNIT; LRF_BASICS]];
    UNDISCH_TAC `ring_unit (powser_ring integer_ring {0}) (w:(num->num)->int)`
    THEN REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:(num->num)->int` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `laurent_ofint (k:A ring) v` THEN
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL hom);
                 MATCH_MP RING_HOMOMORPHISM_1 hom]]);;
