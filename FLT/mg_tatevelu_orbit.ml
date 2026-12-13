(* ========================================================================= *)
(* The orbit sums of the toric points of the Tate curve over every field.    *)
(*                                                                           *)
(* For a field k, an element w of order l <> 0 and c <> 0 with c^l <> 1,     *)
(* T_m(c) = modular_toricpoint k m c:                                        *)
(*                                                                           *)
(*   sum over j < l of FST T_m(c w^j) - sum over 1 <= j < l of FST T_m(w^j)  *)
(*     = l^2 FST T_(m l)(c^l) + rho,                                         *)
(*   sum over j < l of SND T_m(c w^j) - sum over 1 <= j < l of SND T_m(w^j)  *)
(*     = l^3 SND T_(m l)(c^l) + l binom(l,2) FST T_(m l)(c^l) - sigma,       *)
(*                                                                           *)
(* with the constants rho = -(sum over 1 <= j < l of w^j/(1 - w^j)^2) and    *)
(* sigma = sum over 1 <= j < l of w^(2j)/(1 - w^j)^3 of k                    *)
(* (MODULAR_TORICPOINT_FST_ORBIT_SUM_LEVEL,                                  *)
(* MODULAR_TORICPOINT_SND_ORBIT_SUM_LEVEL). In characteristic 0 these are    *)
(* MODULAR_TORICPOINT_FST_ORBIT_SUM and MODULAR_TORICPOINT_SND_ORBIT_SUM of  *)
(* FLT/modcurve_toricorbit.ml, where rho = (l^2 - 1)/12 and                  *)
(* sigma = (l^2 - 1)/24. No characteristic is needed: the coefficients of    *)
(* q^n, n >= 1, are compared by the orbit sums of powers, with               *)
(* l binom(l,2) in the place of l^2 (l - 1)/2                                *)
(* (MODULAR_TORICPOINT_SND_ORBIT_COEFF_BINOM, BINOM_2_SCALE), and the        *)
(* constant terms by RING_SUM_ORBIT_DIV_ONE_SUB_POW_2 and                    *)
(* RING_SUM_ORBIT_DIV_ONE_SUB_POW_3; the level m by the expansion q -> q^m   *)
(* (MODULAR_TORICPOINT_QEXPAND).                                             *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs line; the interface is      *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

needs "FLT/mg_tatevelu_sums.ml";;

let mg_tatevelu_orbit_saved_interface = !the_interface;;
let mg_tatevelu_orbit_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* Two identities of binomial coefficients.                                  *)


let BINOM_2_SCALE = prove
 (`(!l d. l * binom(l * d,2) =
          (l * l * l) * binom(d,2) + (l * binom(l,2)) * d) /\
   (!l. 2 * (l * binom(l,2)) + l * l = l * l * l)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `l * d:num` BINOM_SMALL_CLOSED_FORMS)))
    THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `d:num` BINOM_SMALL_CLOSED_FORMS))) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `l:num` BINOM_SMALL_CLOSED_FORMS))) THEN
    SPEC_TAC(`binom(l * d,2)`,`b1:num`) THEN
    SPEC_TAC(`binom(d,2)`,`b2:num`) THEN
    SPEC_TAC(`binom(l,2)`,`b3:num`) THEN CONV_TAC NUM_RING;
    MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `l:num` BINOM_SMALL_CLOSED_FORMS))) THEN
    SPEC_TAC(`binom(l,2)`,`b3:num`) THEN CONV_TAC NUM_RING]);;

(* The coefficients of the second coordinates: the orbit sum without a      *)
(* division by 2. The proof of MODULAR_TORICPOINT_SND_ORBIT_COEFF of        *)
(* FLT/modcurve_toricorbit.ml with a new last step (BINOM_2_SCALE).         *)

let MODULAR_TORICPOINT_SND_ORBIT_COEFF_BINOM = prove
 (`!(k:A ring) l z c m.
     field k /\ ~(l = 0) /\
     z IN ring_carrier k /\ ring_order k z = l /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(m = 0)
     ==> ring_sub k
          (ring_sum k {j | j < l}
            (\j. laurent_coeff k (&m)
                   (SND(modular_toricpoint k 1
                          (ring_mul k c (ring_pow k z j))))))
          (ring_sum k {j | 1 <= j /\ j < l}
            (\j. laurent_coeff k (&m)
                   (SND(modular_toricpoint k 1 (ring_pow k z j))))) =
         ring_add k
          (ring_mul k (ring_pow k (ring_of_num k l) 3)
             (laurent_coeff k (&m)
                (SND(modular_toricpoint k l (ring_pow k c l)))))
          (ring_mul k
             (ring_of_num k (l * binom(l,2)))
             (laurent_coeff k (&m)
                (FST(modular_toricpoint k l (ring_pow k c l)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = l` THEN
    ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k (ring_inv k z:A) = l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ORDER_INV; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> laurent_coeff k (&m) (SND(modular_toricpoint k 1 x)) =
              ring_sum k {e | e divides m /\ ~(m = 0)}
               (\e. ring_add k
                     (ring_sub k
                        (ring_mul k (ring_of_num k (binom(e,2)))
                           (ring_sub k (ring_pow k x e)
                                       (ring_pow k (ring_inv k x) e)))
                        (ring_mul k (ring_of_num k e)
                           (ring_pow k (ring_inv k x) e)))
                     (ring_of_num k e))`
   (fun th -> SIMP_TAC[th; RING_MUL; RING_POW; ASSUME `c:A IN ring_carrier k`;
                       ASSUME `z:A IN ring_carrier k`]) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`; `x:A`; `m:num`]
      MODULAR_TORICPOINT_SND_COEFF_MUL_EQ_SUM_DIVISORS) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {e:num | e divides m /\ ~(m = 0)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o lhand o snd)
    THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `!e. ring_sub (k:A ring)
         (ring_sum k {j | j < l}
           (\a. ring_add k
                 (ring_sub k
                   (ring_mul k (ring_of_num k (binom(e,2)))
                     (ring_sub k
                       (ring_pow k (ring_mul k (c:A) (ring_pow k (z:A) a)) e)
                       (ring_pow k (ring_inv k (ring_mul k c (ring_pow k z a)))
                          e)))
                   (ring_mul k (ring_of_num k e)
                     (ring_pow k (ring_inv k (ring_mul k c (ring_pow k z a)))
                        e)))
                 (ring_of_num k e)))
         (ring_sum k {j | 1 <= j /\ j < l}
           (\a. ring_add k
                 (ring_sub k
                   (ring_mul k (ring_of_num k (binom(e,2)))
                     (ring_sub k (ring_pow k (ring_pow k z a) e)
                       (ring_pow k (ring_inv k (ring_pow k z a)) e)))
                   (ring_mul k (ring_of_num k e)
                     (ring_pow k (ring_inv k (ring_pow k z a)) e)))
                 (ring_of_num k e))) =
        if l divides e
        then ring_mul k (ring_of_num k l)
               (ring_add k
                 (ring_sub k
                   (ring_mul k (ring_of_num k (binom(e,2)))
                     (ring_sub k (ring_pow k c e)
                                 (ring_pow k (ring_inv k c) e)))
                   (ring_mul k (ring_of_num k e)
                     (ring_pow k (ring_inv k c) e)))
                 (ring_of_num k e))
        else ring_0 k`
   (fun th -> REWRITE_TAC[th]) THENL
  [X_GEN_TAC `e:num` THEN
    SUBGOAL_THEN
       `!a:A. a IN ring_carrier k /\ ~(a = ring_0 k)
              ==> ring_sum k {j | j < l}
                   (\j. ring_add k
                     (ring_sub k
                       (ring_mul k (ring_of_num k (binom(e,2)))
                         (ring_sub k
                           (ring_pow k (ring_mul k a (ring_pow k z j)) e)
                           (ring_pow k
                             (ring_inv k (ring_mul k a (ring_pow k z j)))
                              e)))
                       (ring_mul k (ring_of_num k e)
                         (ring_pow k
                           (ring_inv k (ring_mul k a (ring_pow k z j)))
                            e)))
                     (ring_of_num k e)) =
                  ring_add k
                   (ring_sub k
                     (ring_mul k (ring_of_num k (binom(e,2)))
                       (ring_sub k
                         (if l divides e
                          then ring_mul k (ring_of_num k l) (ring_pow k a e)
                          else ring_0 k)
                         (if l divides e
                          then ring_mul k (ring_of_num k l)
                                 (ring_pow k (ring_inv k a) e)
                          else ring_0 k)))
                     (ring_mul k (ring_of_num k e)
                       (if l divides e
                        then ring_mul k (ring_of_num k l)
                               (ring_pow k (ring_inv k a) e)
                        else ring_0 k)))
                   (ring_mul k (ring_of_num k l) (ring_of_num k e))`
       ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_INV_MUL; RING_INV_POW; RING_POW] THEN
        TORICORBIT_SUMRW_TAC RING_SUM_ADD THEN
        TORICORBIT_SUMRW_TAC RING_SUM_SUB THEN
        TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
        TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
        TORICORBIT_SUMRW_TAC RING_SUM_SUB THEN
        ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                     RING_OF_NUM; RING_SUM_ORBIT_POW; RING_INV];
        ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_1 k:A`) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_POW; RING_POW_ONE; RING_INV_1;
                   GSYM TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_1 k:A`) THEN
      SIMP_TAC[RING_1; RING_MUL_LID; RING_POW; RING_POW_ONE; RING_INV_1;
               ASSUME `z:A IN ring_carrier k`] THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING];
        DISCH_TAC] THEN
      W(fun (asl,w) -> let f = rand(rand(lhand w)) in
         MP_TAC(ISPECL [`k:A ring`; `l:num`; f] RING_SUM_SPLIT_0_LT)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      BETA_TAC THEN REWRITE_TAC[RING_POW_0; RING_INV_1; RING_POW_ONE] THEN
    W(fun (asl,w) -> let s1 = rand(lhand(rand w)) in
         SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`, s1),
                               `ring_carrier k:A->bool`)) MP_TAC THENL
          [MATCH_ACCEPT_TAC RING_SUM; SPEC_TAC(s1, `s:A`)]) THEN
      SUBGOAL_THEN `ring_inv k c:A IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      GEN_TAC THEN ASM_CASES_TAC `(l:num) divides e` THEN ASM_REWRITE_TAC[]
        THEN
      RING_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DIVIDES_RESTRICT_MUL o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ring_pow k c l:A IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_COEFF_OF_NOT_DVD;
                 MODULAR_TORICPOINT_SND_COEFF_OF_NOT_DVD; RING_MUL_RZERO;
                 RING_POW; RING_OF_NUM; RING_ADD_LZERO; RING_0] THEN
    MATCH_MP_TAC(RING_RULE
     `!x:A. x IN ring_carrier k
            ==> ring_0 k =
                ring_add k (ring_0 k) (ring_mul k x (ring_0 k))`) THEN
    TORICORBIT_CARR_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MODULAR_TORICPOINT_FST_COEFF_MUL;
               MODULAR_TORICPOINT_SND_COEFF_MUL_EQ_SUM_DIVISORS; LE_1] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BETA_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BETA_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW; RING_INV_POW; RING_OF_NUM_MUL; RING_INV] THEN
  MP_TAC(AP_TERM `ring_of_num (k:A ring)`
    (SPECL [`l:num`; `d:num`] (CONJUNCT1 BINOM_2_SCALE))) THEN
  MP_TAC(AP_TERM `ring_of_num (k:A ring)`
    (SPEC `l:num` (CONJUNCT2 BINOM_2_SCALE))) THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `binom(l * d,2)`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `binom(d,2)`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `binom(l,2)`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`] RING_OF_NUM) THEN
  SUBGOAL_THEN `ring_pow k c (l * d):A IN ring_carrier k /\
                ring_pow k (ring_inv k c) (l * d):A IN ring_carrier k`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow k c (l * d):A`,`u:A`) THEN
  SPEC_TAC(`ring_pow k (ring_inv k c) (l * d):A`,`v:A`) THEN
  SPEC_TAC(`ring_of_num k (binom(l * d,2)):A`,`b1:A`) THEN
  SPEC_TAC(`ring_of_num k (binom(d,2)):A`,`b2:A`) THEN
  SPEC_TAC(`ring_of_num k (binom(l,2)):A`,`b3:A`) THEN
  SPEC_TAC(`ring_of_num k l:A`,`x:A`) THEN
  SPEC_TAC(`ring_of_num k d:A`,`y:A`) THEN
  RING_TAC);;

(* The orbit sum of the first coordinates at level 1 over every field: the  *)
(* constant is minus the sum of w^j/(1 - w^j)^2 over the roots. The proof   *)
(* of MODULAR_TORICPOINT_FST_ORBIT_SUM of FLT/modcurve_toricorbit.ml        *)
(* with the constant term left as it is.                                    *)

let MODULAR_TORICPOINT_FST_ORBIT_SUM_ROOTS = prove
 (`!(k:A ring) l z c.
     field k /\ ~(l = 0) /\
     z IN ring_carrier k /\ ring_order k z = l /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(ring_pow k c l = ring_1 k)
     ==> ring_sub (laurent_field k)
           (ring_sum (laurent_field k) {j | j < l}
              (\j. FST(modular_toricpoint k 1
                         (ring_mul k c (ring_pow k z j)))))
           (ring_sum (laurent_field k) {j | 1 <= j /\ j < l}
              (\j. FST(modular_toricpoint k 1 (ring_pow k z j)))) =
         ring_add (laurent_field k)
           (ring_mul (laurent_field k)
              (ring_pow (laurent_field k) (ring_of_num (laurent_field k) l) 2)
              (FST(modular_toricpoint k l (ring_pow k c l))))
           (laurent_const k
              (ring_neg k (ring_sum k {j | 1 <= j /\ j < l}
   (\j. ring_div k (ring_pow k z j)
          (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 2)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p (x:A). x IN ring_carrier k
      ==> FST(modular_toricpoint k p x) IN ring_carrier(laurent_field k) /\
          !i. i < &0
              ==> laurent_coeff k i (FST(modular_toricpoint k p x)) =
                  ring_0 k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[MODULAR_TORICPOINT_FST] THEN
    SUBGOAL_THEN
     `!s. s IN ring_carrier(powser_ring k (:1))
          ==> laurent_embed k s IN ring_carrier(laurent_field k) /\
              !i. i < &0 ==> laurent_coeff k i (laurent_embed k s) =
                             ring_0 (k:A ring)`
    MATCH_MP_TAC THENL
     [REPEAT STRIP_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LAURENT_FIELD) THEN
        REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[LAURENT_COEFF_EMBED; GSYM INT_NOT_LT]];
      ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                      ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
      GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_POW; RING_1; RING_MUL;
                   RING_OF_NUM; RING_0; RING_ADD; RING_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) (ring_of_num (laurent_field k) l) 2 =
    laurent_const k (ring_pow k (ring_of_num k l) 2:A)`
  SUBST1_TAC THENL
   [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field(k:A ring)`))) THEN
    DISCH_THEN(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
      RING_OF_NUM; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_const k (c:A) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w i. z IN ring_carrier(laurent_field k) /\
            w IN ring_carrier(laurent_field k)
            ==> laurent_coeff k i (ring_sub (laurent_field k) z w) =
                ring_sub k (laurent_coeff k i z) (laurent_coeff k i w):A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_SUM];
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN CONJ_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM; RING_DIV; RING_SUB; RING_1] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `laurent_const (k:A ring)`)) (concl th))) THEN
      TORICORBIT_CARR_TAC;
    X_GEN_TAC `i:int` THEN
    ASM_SIMP_TAC[RING_SUM; LAURENT_COEFF_ADD; LAURENT_COEFF_CONST_MUL_FIELD;
                   LAURENT_COEFF_SUM_FINITE; FINITE_NUMSEG_LT; RING_MUL;
                   RING_POW; RING_OF_NUM; RING_DIV; RING_SUB; RING_1;
                     LAURENT_CONST] THEN
    SUBGOAL_THEN
       `(!j. ring_mul k c (ring_pow k z j):A IN ring_carrier k) /\
        ring_pow k c l:A IN ring_carrier k /\
        ring_pow k (ring_of_num k l) 2:A IN ring_carrier k /\
        ring_neg k (ring_sum k {j | 1 <= j /\ j < l}
   (\j. ring_div k (ring_pow k z j)
          (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 2))):A IN
            ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LAURENT_COEFF_SUM_FINITE; FINITE_NUMSEG_LT;
        LAURENT_COEFF_ADD;
                   RING_MUL; LAURENT_COEFF_CONST_MUL_FIELD; LAURENT_CONST] THEN
    ASM_CASES_TAC `i:int < &0` THENL
       [ASM_SIMP_TAC[RING_SUM_0; RING_MUL_RZERO; RING_ADD_LZERO; RING_SUB_REFL;
                     RING_0; RING_POW; INT_LT_IMP_NE];
        ALL_TAC] THEN
      SUBGOAL_THEN `?n. i:int = &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
       [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN UNDISCH_TAC `~(i:int < &0)` THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_CASES_TAC `n = 0` THEN
      ASM_REWRITE_TAC[] THENL
       [ALL_TAC;
        MP_TAC(ISPECL [`k:A ring`; `l:num`; `z:A`; `c:A`; `n:num`]
          MODULAR_TORICPOINT_FST_ORBIT_COEFF) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_RZERO THEN
        MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]] THEN
    ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_COEFF_ZERO; RING_POW] THEN
      ASM_SIMP_TAC[RING_SUM_ORBIT_DIV_ONE_SUB_POW_2] THEN
      REWRITE_TAC[ring_sub]]);;

(* The orbit sum of the second coordinates at level 1 over every field:     *)
(* the constant is the sum of w^(2j)/(1 - w^j)^3 over the roots. The proof  *)
(* of MODULAR_TORICPOINT_SND_ORBIT_SUM of FLT/modcurve_toricorbit.ml        *)
(* with a new last step.                                                    *)

let MODULAR_TORICPOINT_SND_ORBIT_SUM_ROOTS = prove
 (`!(k:A ring) l z c.
     field k /\ ~(l = 0) /\
     z IN ring_carrier k /\ ring_order k z = l /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(ring_pow k c l = ring_1 k)
     ==> ring_sub (laurent_field k)
           (ring_sum (laurent_field k) {j | j < l}
              (\j. SND(modular_toricpoint k 1
                         (ring_mul k c (ring_pow k z j)))))
           (ring_sum (laurent_field k) {j | 1 <= j /\ j < l}
              (\j. SND(modular_toricpoint k 1 (ring_pow k z j)))) =
         ring_sub (laurent_field k)
           (ring_add (laurent_field k)
             (ring_mul (laurent_field k)
               (ring_pow (laurent_field k) (ring_of_num (laurent_field k) l) 3)
               (SND(modular_toricpoint k l (ring_pow k c l))))
             (ring_mul (laurent_field k)
               (laurent_const k
                 (ring_of_num k (l * binom(l,2))))
               (FST(modular_toricpoint k l (ring_pow k c l)))))
           (laurent_const k
              (ring_sum k {j | 1 <= j /\ j < l}
   (\j. ring_div k (ring_pow k (ring_pow k z j) 2)
          (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 3))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p (x:A). x IN ring_carrier k
      ==> (FST(modular_toricpoint k p x) IN ring_carrier(laurent_field k) /\
           !i. i < &0
               ==> laurent_coeff k i (FST(modular_toricpoint k p x)) =
                   ring_0 k) /\
          (SND(modular_toricpoint k p x) IN ring_carrier(laurent_field k) /\
           !i. i < &0
               ==> laurent_coeff k i (SND(modular_toricpoint k p x)) =
                   ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[MODULAR_TORICPOINT_FST; MODULAR_TORICPOINT_SND] THEN
    SUBGOAL_THEN
     `!s. s IN ring_carrier(powser_ring k (:1))
          ==> laurent_embed k s IN ring_carrier(laurent_field k) /\
              !i. i < &0 ==> laurent_coeff k i (laurent_embed k s) =
                             ring_0 (k:A ring)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LAURENT_FIELD) THEN
        REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[LAURENT_COEFF_EMBED; GSYM INT_NOT_LT]];
      ALL_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                    ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_POW; RING_1; RING_MUL;
                 RING_OF_NUM; RING_0; RING_ADD; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) (ring_of_num (laurent_field k) l) 3 =
    laurent_const k (ring_pow k (ring_of_num k l) 3:A)`
  SUBST1_TAC THENL
   [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field(k:A ring)`))) THEN
    DISCH_THEN(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
      RING_OF_NUM; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_const k (c:A) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w i. z IN ring_carrier(laurent_field k) /\
            w IN ring_carrier(laurent_field k)
            ==> laurent_coeff k i (ring_sub (laurent_field k) z w) =
                ring_sub k (laurent_coeff k i z) (laurent_coeff k i w):A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. ring_mul k c (ring_pow k z j):A IN ring_carrier k) /\
    ring_pow k c l:A IN ring_carrier k /\
    ring_pow k (ring_of_num k l) 3:A IN ring_carrier k /\
    ring_of_num k (l * binom(l,2)):A IN ring_carrier k /\
    ring_sum k {j | 1 <= j /\ j < l}
   (\j. ring_div k (ring_pow k (ring_pow k z j) 2)
          (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 3)):A IN
            ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (ring_pow k (ring_of_num k l) 3:A) IN
      ring_carrier(laurent_field k) /\
    laurent_const k (ring_of_num k (l * binom(l,2)):A) IN
      ring_carrier(laurent_field k) /\
    laurent_const k (ring_sum k {j | 1 <= j /\ j < l}
   (\j. ring_div k (ring_pow k (ring_pow k z j) 2)
          (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 3)):A) IN
            ring_carrier(laurent_field k) /\
    SND(modular_toricpoint k l (ring_pow k c l)) IN
      ring_carrier(laurent_field k) /\
    FST(modular_toricpoint k l (ring_pow k c l)) IN
      ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_SUM] THEN
  X_GEN_TAC `i:int` THEN
  ASM_SIMP_TAC[LAURENT_COEFF_SUM_FINITE; FINITE_NUMSEG_LT; LAURENT_COEFF_ADD;
               RING_MUL; RING_ADD; LAURENT_COEFF_CONST_MUL_FIELD;
               LAURENT_CONST; RING_POW; RING_SUM] THEN
  ASM_CASES_TAC `i:int < &0` THENL
   [ASM_SIMP_TAC[RING_SUM_0; RING_MUL_RZERO; RING_ADD_LZERO; RING_SUB_REFL;
                 RING_SUB_RZERO; RING_0; RING_POW; INT_LT_IMP_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. i:int = &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN UNDISCH_TAC `~(i:int < &0)` THEN
    INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:num`; `z:A`; `c:A`; `n:num`]
      MODULAR_TORICPOINT_SND_ORBIT_COEFF_BINOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_RZERO THEN
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]] THEN
  ASM_SIMP_TAC[MODULAR_TORICPOINT_SND_COEFF_ZERO;
               MODULAR_TORICPOINT_FST_COEFF_ZERO; RING_POW] THEN
  ASM_SIMP_TAC[RING_SUM_ORBIT_DIV_ONE_SUB_POW_3] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_1 k) (ring_pow k c l):A = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_POW] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k (ring_1 k) (ring_pow k c l))
      (ring_inv k (ring_sub k (ring_1 k) (ring_pow k c l))):A = ring_1 k`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MUL_RINV THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_1; RING_POW];
    ALL_TAC] THEN
  MP_TAC(AP_TERM `ring_of_num (k:A ring)`
    (SPEC `l:num` (CONJUNCT2 BINOM_2_SCALE))) THEN
  MP_TAC(AP_TERM `ring_of_num (k:A ring)`
    (CONJUNCT1(SPEC `l:num` BINOM_SMALL_CLOSED_FORMS))) THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_SUB; RING_1; RING_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `binom(l,2)`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `binom(l + 1,2)`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`] RING_OF_NUM) THEN
  SUBGOAL_THEN
   `ring_inv k (ring_sub k (ring_1 k) (ring_pow k c l)):A IN ring_carrier k`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1; RING_POW]; ALL_TAC] THEN
  UNDISCH_TAC `ring_pow k c l:A IN ring_carrier k` THEN
  SPEC_TAC(`ring_inv k (ring_sub k (ring_1 k) (ring_pow k c l)):A`,`h:A`) THEN
  SPEC_TAC(`ring_pow k c l:A`,`u:A`) THEN
  SPEC_TAC(`ring_of_num k (binom(l,2)):A`,`b3:A`) THEN
  SPEC_TAC(`ring_of_num k (binom(l + 1,2)):A`,`b4:A`) THEN
  SPEC_TAC(`ring_of_num k l:A`,`x:A`) THEN
  RING_TAC);;

(* The expansion q -> q^m of a toric point is the toric point at the level   *)
(* m times as high.                                                          *)

let MODULAR_TORICPOINT_QEXPAND = prove
 (`!(k:A ring) m p c.
     field k /\ ~(m = 0) /\ c IN ring_carrier k
     ==> laurent_qexpand k m (FST(modular_toricpoint k p c)) =
         FST(modular_toricpoint k (m * p) c) /\
         laurent_qexpand k m (SND(modular_toricpoint k p c)) =
         SND(modular_toricpoint k (m * p) c)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_TORICPOINT_LEVEL_MUL]);;

(* The orbit sum of the first coordinates at every level m.                  *)

let MODULAR_TORICPOINT_FST_ORBIT_SUM_LEVEL = prove
 (`!(k:A ring) m l z c.
     field k /\ ~(m = 0) /\ ~(l = 0) /\
     z IN ring_carrier k /\ ring_order k z = l /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(ring_pow k c l = ring_1 k)
     ==> ring_sub (laurent_field k)
           (ring_sum (laurent_field k) {j | j < l}
              (\j. FST(modular_toricpoint k m
                         (ring_mul k c (ring_pow k z j)))))
           (ring_sum (laurent_field k) {j | 1 <= j /\ j < l}
              (\j. FST(modular_toricpoint k m (ring_pow k z j)))) =
         ring_add (laurent_field k)
           (ring_mul (laurent_field k)
              (ring_pow (laurent_field k) (ring_of_num (laurent_field k) l) 2)
              (FST(modular_toricpoint k (m * l) (ring_pow k c l))))
           (laurent_const k
              (ring_neg k
                (ring_sum k {j | 1 <= j /\ j < l}
                  (\j. ring_div k (ring_pow k z j)
                         (ring_pow k (ring_sub k (ring_1 k)
                                        (ring_pow k z j)) 2)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. ring_mul k c (ring_pow k z j):A IN ring_carrier k) /\
    ring_pow k c l:A IN ring_carrier k /\
    ring_neg k
     (ring_sum k {j | 1 <= j /\ j < l}
       (\j. ring_div k (ring_pow k z j)
              (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 2))):A
    IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `z:A`; `c:A`]
    MODULAR_TORICPOINT_FST_ORBIT_SUM_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_qexpand (k:A ring) m`) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                 MATCH_MP RING_HOMOMORPHISM_SUM th;
                 RING_SUM; RING_MUL; RING_POW; RING_OF_NUM; RING_NEG;
                 FINITE_NUMSEG_LT; MODULAR_TORICPOINT_IN_CARRIER;
                 LAURENT_QEXPAND_CONST; o_DEF;
                 MODULAR_TORICPOINT_QEXPAND; MULT_CLAUSES]));;

(* The orbit sum of the second coordinates at every level m.                 *)

let MODULAR_TORICPOINT_SND_ORBIT_SUM_LEVEL = prove
 (`!(k:A ring) m l z c.
     field k /\ ~(m = 0) /\ ~(l = 0) /\
     z IN ring_carrier k /\ ring_order k z = l /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(ring_pow k c l = ring_1 k)
     ==> ring_sub (laurent_field k)
           (ring_sum (laurent_field k) {j | j < l}
              (\j. SND(modular_toricpoint k m
                         (ring_mul k c (ring_pow k z j)))))
           (ring_sum (laurent_field k) {j | 1 <= j /\ j < l}
              (\j. SND(modular_toricpoint k m (ring_pow k z j)))) =
         ring_sub (laurent_field k)
           (ring_add (laurent_field k)
             (ring_mul (laurent_field k)
               (ring_pow (laurent_field k) (ring_of_num (laurent_field k) l) 3)
               (SND(modular_toricpoint k (m * l) (ring_pow k c l))))
             (ring_mul (laurent_field k)
               (laurent_const k (ring_of_num k (l * binom(l,2))))
               (FST(modular_toricpoint k (m * l) (ring_pow k c l)))))
           (laurent_const k
              (ring_sum k {j | 1 <= j /\ j < l}
                (\j. ring_div k (ring_pow k (ring_pow k z j) 2)
                       (ring_pow k (ring_sub k (ring_1 k)
                                      (ring_pow k z j)) 3))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. ring_mul k c (ring_pow k z j):A IN ring_carrier k) /\
    ring_pow k c l:A IN ring_carrier k /\
    ring_of_num k (l * binom(l,2)):A IN ring_carrier k /\
    ring_sum k {j | 1 <= j /\ j < l}
      (\j. ring_div k (ring_pow k (ring_pow k z j) 2)
             (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 3)):A
    IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (ring_of_num k (l * binom(l,2)):A) IN
      ring_carrier(laurent_field k) /\
    laurent_const k
     (ring_sum k {j | 1 <= j /\ j < l}
       (\j. ring_div k (ring_pow k (ring_pow k z j) 2)
              (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 3)):A)
      IN ring_carrier(laurent_field k) /\
    SND(modular_toricpoint k l (ring_pow k c l)) IN
      ring_carrier(laurent_field k) /\
    FST(modular_toricpoint k l (ring_pow k c l)) IN
      ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_TORICPOINT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (laurent_field k)
     (ring_mul (laurent_field k)
       (ring_pow (laurent_field k) (ring_of_num (laurent_field k) l) 3)
       (SND(modular_toricpoint (k:A ring) l (ring_pow k c l))))
     (ring_mul (laurent_field k)
       (laurent_const k (ring_of_num k (l * binom(l,2))))
       (FST(modular_toricpoint k l (ring_pow k c l)))) IN
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `z:A`; `c:A`]
    MODULAR_TORICPOINT_SND_ORBIT_SUM_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_qexpand (k:A ring) m`) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                 MATCH_MP RING_HOMOMORPHISM_SUM th;
                 RING_SUM; RING_MUL; RING_ADD; RING_POW; RING_OF_NUM;
                 RING_NEG; FINITE_NUMSEG_LT; MODULAR_TORICPOINT_IN_CARRIER;
                 LAURENT_QEXPAND_CONST; o_DEF;
                 MODULAR_TORICPOINT_QEXPAND; MULT_CLAUSES]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tatevelu_orbit_saved_interface;;
type_invention_error := mg_tatevelu_orbit_saved_tie;;
