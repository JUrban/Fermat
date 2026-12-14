(* ========================================================================= *)
(* The Eisenstein series E4 as an integer power series, the 24th power of    *)
(* the eta product in finite-product form, and the coefficient c4 of the     *)
(* Tate curve over the Laurent field k((q)).                                 *)
(* The series live in powser_ring integer_ring {0}: q is the variable 0 and  *)
(* the coefficient of q^n is the value at the monomial \i. if i = 0 then n   *)
(* else 0.                                                                   *)
(* ========================================================================= *)

needs "FLT/modcurve_tateformal.ml";;

(* ------------------------------------------------------------------------- *)
(* E4 = 1 + 240 sum_n sigma_3(n) q^n over Z, next to modular_eisen6 of       *)
(* FLT/modcurve_tateformal.ml.                                               *)
(* ------------------------------------------------------------------------- *)

let modular_eisen4 = new_definition
 `modular_eisen4 =
        \m:num->num. if !i. ~(i = 0) ==> m i = 0
                     then if m 0 = 0 then &1
                          else &240 * isum {d | d divides m 0}
                                          (\d. &d pow 3)
                     else &0`;;

(* ------------------------------------------------------------------------- *)
(* The power series prod_{j >= 1} (1 - q^j)^24 over Z. Finite-product form:  *)
(* the coefficient of q^n is that of (prod_{j = 1..n} (1 - q^j))^24, since   *)
(* the factors with j > n do not change it. Do not confuse it with           *)
(* dedekind_eta_unit (FLT/mf_etaunit.ml), the real series of prod_{j >= 1}   *)
(* (1 - q^j) itself; TATEJ_RC_ETAUNIT in FLT/modcurve_tatej.ml shows that    *)
(* the real coefficients of modular_etaunit are those of dedekind_eta_unit   *)
(* to the 24th power.                                                        *)
(* ------------------------------------------------------------------------- *)

let modular_etaunit = new_definition
 `modular_etaunit =
        \m:num->num.
          ring_pow (powser_ring integer_ring {0})
           (ring_product (powser_ring integer_ring {0}) (1..m 0)
             (\j. ring_sub (powser_ring integer_ring {0})
                    (ring_1 (powser_ring integer_ring {0}))
                    (ring_pow (powser_ring integer_ring {0})
                       (poly_var integer_ring (0:num)) j)))
           24 m`;;

(* ------------------------------------------------------------------------- *)
(* Carriers: a series over Z whose support has only monomials in the         *)
(* variable 0 is in the ring of power series in {0}, and conversely;         *)
(* modular_etaunit is such a series.                                         *)
(* ------------------------------------------------------------------------- *)

let TATEJ_POWSER0_CARRIER = prove
 (`!p:(num->num)->int.
        (!m. ~(p m = &0) ==> !i. ~(i = 0) ==> m i = 0)
        ==> p IN ring_carrier(powser_ring integer_ring {0})`,
  GEN_TAC THEN DISCH_TAC THEN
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
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_MESON_TAC[]]);;

let TATEJ_POWSER0_SUPPORT = prove
 (`!p:(num->num)->int m.
        p IN ring_carrier(powser_ring integer_ring {0}) /\ ~(p m = &0)
        ==> !i. ~(i = 0) ==> m i = 0`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; poly_vars; INTEGER_RING;
              UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

let TATEJ_ETAUNIT_CARRIER = prove
 (`modular_etaunit IN ring_carrier(powser_ring integer_ring {0:num})`,
  MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[modular_etaunit] THEN DISCH_TAC THEN
  MATCH_MP_TAC TATEJ_POWSER0_SUPPORT THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rator(lhand(rand(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_POW THEN REWRITE_TAC[RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* E4 = 1 - 48 a4 for the coefficient a4 = -5 sum_n sigma_3(n) q^n of the    *)
(* Tate curve (modular_tatea4).                                              *)
(* ------------------------------------------------------------------------- *)

let TATEJ_EISEN4_TATEA4 = prove
 (`modular_eisen4 =
   ring_sub (powser_ring integer_ring {0:num})
    (ring_1 (powser_ring integer_ring {0:num}))
    (ring_mul (powser_ring integer_ring {0:num})
      (ring_of_num (powser_ring integer_ring {0:num}) 48) modular_tatea4)`,
  SUBGOAL_THEN `ring_powerseries integer_ring (modular_tatea4:(num->num)->int)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_powerseries; INTEGER_RING; IN_UNIV; modular_tatea4] THEN
    X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[INFINITE] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{0:num}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; monomial_vars; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING; RING_OF_NUM_POWSER_RING; ring_sub] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; RING_OF_NUM; INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[poly_add; poly_neg; poly_1; poly_const; INTEGER_RING;
              INTEGER_RING_OF_NUM; FUN_EQ_THM] THEN
  X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[modular_eisen4; modular_tatea4; monomial_1] THEN
  ASM_CASES_TAC `!i:num. ~(i = 0) ==> (m:num->num) i = 0` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(!x:num. (m:num->num) x = 0) <=> m 0 = 0` SUBST1_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(m:num->num) 0 = 0` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; ISUM_CLAUSES; INT_MUL_RZERO; INT_NEG_0;
                    INT_SUB_RZERO; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[ISUM_LMUL; GSYM INT_MUL_ASSOC; INT_MUL_RNEG] THEN
    REWRITE_TAC[ISUM_NEG; ISUM_LMUL] THEN
    REWRITE_TAC[INT_NEG_NEG; INT_ADD_LID; INT_MUL_ASSOC] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    SUBGOAL_THEN `~(!x:num. (m:num->num) x = 0)` (fun th -> REWRITE_TAC[th])
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_TATELAURENT_C4: over a field k, c4 of the Tate curve over k((q))  *)
(* is the image of E4. Route: c4 commutes with the ring map laurent_ofint k  *)
(* (e4_ec_c4_map), and c4 of the Tate curve (1, 0, 0, a4, a6) over Z[[q]]    *)
(* is 1 - 48 a4 = E4 (TATEJ_EISEN4_TATEA4).                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TATELAURENT_C4 =
  let e4_ec_c4_map = prove
   (`!k k' (h:A->B) a1 a2 a3 a4 a6.
          ring_homomorphism(k,k') h /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k
          ==> ec_c4(k',h a1,h a2,h a3,h a4,h a6) =
              h(ec_c4(k,a1,a2,a3,a4,a6))`,
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th [])) in
  prove
   (`!k:A ring.
          field k
          ==> ec_c4(modular_tatelaurent k) = laurent_ofint k modular_eisen4`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring integer_ring {0},laurent_field k)
                       (laurent_ofint (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_OFINT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0}) /\
      modular_tatea6 IN ring_carrier(powser_ring integer_ring {0})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
      REWRITE_TAC[modular_tatea4; modular_tatea6] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[modular_tatelaurent] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th);
                  GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    MP_TAC(ISPECL [`powser_ring integer_ring {0}`; `laurent_field(k:A ring)`;
                   `laurent_ofint(k:A ring)`;
                   `ring_1(powser_ring integer_ring {0})`;
                   `ring_0(powser_ring integer_ring {0})`;
                   `ring_0(powser_ring integer_ring {0})`;
                   `modular_tatea4`; `modular_tatea6`] e4_ec_c4_map) THEN
    ASM_REWRITE_TAC[RING_1; RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[TATEJ_EISEN4_TATEA4; ec_c4; ec_b2; ec_b4] THEN
    UNDISCH_TAC
      `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0})` THEN
    SPEC_TAC(`modular_tatea4`,`a:(num->num)->int`) THEN
    SPEC_TAC(`powser_ring integer_ring {0}`,`r:((num->num)->int)ring`) THEN
    RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* 1728 times the discriminant of the Tate curve over Z[[q]] is E4^3 - E6^2, *)
(* from E4 = 1 - 48 a4 and -E6 = -1 + 72 a4 - 864 a6 (e4_eisen6_tatea6);     *)
(* used for the discriminant theorem of FLT/modcurve_tatej.ml.               *)
(* ------------------------------------------------------------------------- *)

let TATEJ_TATEPOWSER_DISC1728 =
  let e4_eisen6_tatea6 = prove
   (`ring_neg (powser_ring integer_ring {0:num}) modular_eisen6 =
     ring_sub (powser_ring integer_ring {0:num})
      (ring_add (powser_ring integer_ring {0:num})
        (ring_neg (powser_ring integer_ring {0:num})
          (ring_1 (powser_ring integer_ring {0:num})))
        (ring_mul (powser_ring integer_ring {0:num})
          (ring_of_num (powser_ring integer_ring {0:num}) 72) modular_tatea4))
      (ring_mul (powser_ring integer_ring {0:num})
        (ring_of_num (powser_ring integer_ring {0:num}) 864) modular_tatea6)`,
    SUBGOAL_THEN
     `ring_powerseries integer_ring (modular_tatea4:(num->num)->int) /\
      ring_powerseries integer_ring (modular_tatea6:(num->num)->int)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ring_powerseries; INTEGER_RING; IN_UNIV; modular_tatea4;
                  modular_tatea6] THEN
      CONJ_TAC THEN
      X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      REWRITE_TAC[INFINITE] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{0:num}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; monomial_vars; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[POWSER_RING; RING_OF_NUM_POWSER_RING; ring_sub] THEN
    ASM_SIMP_TAC[POWSER_MUL_CONST; RING_OF_NUM; INTEGER_RING; IN_UNIV] THEN
    REWRITE_TAC[poly_add; poly_neg; poly_1; poly_const; INTEGER_RING;
                INTEGER_RING_OF_NUM; FUN_EQ_THM] THEN
    X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[modular_eisen6; modular_tatea4; modular_tatea6; monomial_1] THEN
    ASM_CASES_TAC `!i:num. ~(i = 0) ==> (m:num->num) i = 0` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(!x:num. (m:num->num) x = 0) <=> m 0 = 0` SUBST1_TAC
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(m:num->num) 0 = 0` THEN
      ASM_REWRITE_TAC[EMPTY_GSPEC; ISUM_CLAUSES] THENL
       [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
      SUBGOAL_THEN
       `&12 * isum {d | d divides (m:num->num) 0} (\d. modular_tateb d) =
        &5 * isum {d | d divides m 0} (\d. &d pow 3) +
        &7 * isum {d | d divides m 0} (\d. &d pow 5)`
      MP_TAC THENL
       [REWRITE_TAC[GSYM ISUM_LMUL; MODULAR_TATEB_TWELVE] THEN
        ASM_SIMP_TAC[GSYM ISUM_ADD; FINITE_DIVISORS];
        ALL_TAC] THEN
      REWRITE_TAC[ISUM_LMUL; ISUM_NEG] THEN
      W(fun (asl,w) ->
        MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
         (setify Term.(<=) (find_terms (fun t -> try fst(dest_const(rator(rator t))) =
                                 "isum" with Failure _ -> false) w))) THEN
      INT_ARITH_TAC;
      SUBGOAL_THEN `~(!x:num. (m:num->num) x = 0)` (fun th -> REWRITE_TAC[th])
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      CONV_TAC INT_REDUCE_CONV]) in
  prove
   (`ring_mul (powser_ring integer_ring {0:num})
      (ring_of_num (powser_ring integer_ring {0:num}) 1728)
      (ec_disc modular_tatepowser) =
     ring_sub (powser_ring integer_ring {0:num})
      (ring_pow (powser_ring integer_ring {0:num}) modular_eisen4 3)
      (ring_pow (powser_ring integer_ring {0:num}) modular_eisen6 2)`,
    SUBGOAL_THEN
     `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0:num}) /\
      modular_tatea6 IN ring_carrier(powser_ring integer_ring {0:num}) /\
      modular_eisen6 IN ring_carrier(powser_ring integer_ring {0:num})`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
      REWRITE_TAC[modular_tatea4; modular_tatea6; modular_eisen6] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC e4_eisen6_tatea6 THEN
    REWRITE_TAC[TATEJ_EISEN4_TATEA4; modular_tatepowser; ec_disc; ec_b2; ec_b4;
                ec_b6; ec_b8] THEN
    SPEC_TAC(`modular_eisen6`,`e:(num->num)->int`) THEN
    SPEC_TAC(`modular_tatea6`,`b:(num->num)->int`) THEN
    SPEC_TAC(`modular_tatea4`,`a:(num->num)->int`) THEN
    SPEC_TAC(`powser_ring integer_ring {0:num}`,`r:((num->num)->int)ring`) THEN
    RING_TAC);;
