(* ========================================================================= *)
(* Mazur's step three. Let W be a Weierstrass curve over the integers with   *)
(* nonzero discriminant and Q a point of prime order p (p not 2, 3, 5, 7,    *)
(* 13) fixed by the Galois group. If W is multiplicative at 2 and at 3 and Q *)
(* lies off the zero component at the places over 2 and 3, then Q lies off   *)
(* the zero component at every place over a multiplicative prime l != p.     *)
(*                                                                           *)
(* The proof takes the rational place x of X_0(p) given by (W,Q), with       *)
(* j(x) = j(W) and j_p(x) = j(W/<Q>), and the two rational classes           *)
(* y = [x - (0)] and y + c = [x - (inf)] of J_0(p), c the cuspidal class.    *)
(* For a prime q dividing the order of c, with the bound on the quotients of *)
(* the rational classes by their q^m-th multiples (ST3_BQ_COVERING of        *)
(* FLT/mg_step_three_bridge.ml), and r1 one of 2, 3                          *)
(* other than q: the kernel K1 of the specialization at a place over r1      *)
(* holds [x - (inf)] (Q off the zero component: the criterion of the cusps), *)
(* and if Q were in the zero component at a place over l the kernel K2 there *)
(* would hold [x - (0)]. Both kernels have no q-power torsion, are           *)
(* q-divisible and hold a multiple of every class fixed by a Frobenius       *)
(* element, and q is not l (p divides l - 1 or l + 1). Then                  *)
(* TWO_KERNELS_PRIME_TO_ORDER gives that the order of c is prime to q: a     *)
(* contradiction. The commutation of the Hecke operators is used in one      *)
(* place: the Eisenstein ideal kills c.                                      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)

let mg_step_three_saved_tie = !type_invention_error;;
(* FLT/mg_bounded_quotients.ml is read first, as in a load of its own;       *)
(* FLT/curvemultidegree.ml, which uses as a variable a name that a file      *)
(* of the later lines defines as a constant, is read before that file.       *)
type_invention_error := false;;
needs "FLT/mg_bounded_quotients.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_bound_join.ml";;
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_point_end.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cuspinftybar.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_chartfst.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_inftyside.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_step_three_bridge.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0cusp_class_eis.ml";;
type_invention_error := false;;
needs "FLT/mg_x0door_end.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curvebcdegree.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_inertia.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_lift_comp.ml";;
type_invention_error := false;;
needs "FLT/mg_weil_orth.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/primroottower.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/finitefreemodule.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/restrictscalars.ml";;
type_invention_error := false;;
needs "FLT/exterior.ml";;
type_invention_error := false;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/reducedtorsionbound2.ml";;
type_invention_error := false;;
needs "FLT/mg_ec_zero_component_order.ml";;

let mg_step_three_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators commute, at the type of this file.                    *)
(* ------------------------------------------------------------------------- *)

let ST3_HECKE_OPERATORS_COMMUTE = INST_TYPE [`:A`,`:B`] CB1_J0_COMM;;

(* ------------------------------------------------------------------------- *)
(* The end.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ST3_STEP_THREE = prove
( `!(k:A ring) A1 A2 A3 A4 A6 p Q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        ~(p = 2) /\ ~(p = 3) /\ ~(p = 5) /\ ~(p = 7) /\ ~(p = 13) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        Q IN group_carrier
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) /\
        (!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ec_map g Q = Q) /\
        group_element_order
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) Q = p /\
        (&2:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (!v2 m2. valuation_lies_over k (v2,m2) 2
                 ==> ~ec_zero_component k (v2,m2) (A1,A2,A3,A4,A6) Q) /\
        (&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&3:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (!v3 m3. valuation_lies_over k (v3,m3) 3
                 ==> ~ec_zero_component k (v3,m3) (A1,A2,A3,A4,A6) Q) /\
        prime l /\ ~(l = p) /\
        (&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&l:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) l
        ==> ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac c0 gal pp p2 p3 p5 p7 p13 disc qin qfix qord d2 c2 z2 \
             d3 c3 z3 pl lp dl cl vl" THEN
  GEN_REWRITE_TAC I [TAUT `~p <=> p ==> F`] THEN
  DISCH_THEN(LABEL_TAC "zc") THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_HOMOMORPHISM_CHAR_0_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:A ring) h p` ASSUME_TAC THENL
   [MATCH_MP_TAC ST3_HECKE_OPERATORS_COMMUTE THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_BQ_COVERING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `B:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "cover"))))) THEN
  SUBGOAL_THEN
   `~(group_element_order (jzero (k:A ring) h p) (cuspidal_class k h p) =
      0) /\
    q divides p - 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `group_element_order (jzero (k:A ring) h p) (cuspidal_class k h p)
        divides p - 1` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
      MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_SMT_TAC[DIVIDES_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q:num = l)` ASSUME_TAC THENL
   [MATCH_MP_TAC ST3_STEP_ARITH THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_RATIONAL_PRIME_ORDER_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `Q:(A#A)option`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `r1 = if q = 2 then 3 else 2` THEN
  SUBGOAL_THEN
   `prime r1 /\ ~(r1 = q) /\ ~(q = r1) /\ ~(r1 = p) /\ ~(p = r1) /\
    ~(p:num = l) /\
    (&r1:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&r1:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
    (!v2 m2. valuation_lies_over (k:A ring) (v2,m2) r1
             ==> ~ec_zero_component k (v2,m2) (A1,A2,A3,A4,A6) Q)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r1" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[PRIME_2] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[ARITH_EQ] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r1:num`] VALUATION_LIES_OVER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:A->bool`
    (X_CHOOSE_THEN `m1:A->bool` ASSUME_TAC)) THEN
  SUBGOAL_THEN `~ec_zero_component (k:A ring) (v1,m1) (A1,A2,A3,A4,A6) Q`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r1:num`; `v1:A->bool`; `m1:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `sg1:A->A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `sg2:A->A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `r1:num`; `v1:A->bool`;
                 `m1:A->bool`] X0_DOOR_AT_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nt1")
     (CONJUNCTS_THEN2 (LABEL_TAC "dv1") (CONJUNCTS_THEN2 (LABEL_TAC "fr1")
       (LABEL_TAC "cr1")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `l:num`; `v:A->bool`;
                 `m:A->bool`] X0_DOOR_AT_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nt2")
     (CONJUNCTS_THEN2 (LABEL_TAC "dv2") (CONJUNCTS_THEN2 (LABEL_TAC "fr2")
       (LABEL_TAC "cr2")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
    `A6:int`; `p:num`; `Q:(A#A)option`]
   X0_MODULI_POINT_OF_RATIONAL_PRIME_ORDER_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(((1->num)->A)#((1->num)->A)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `Q:(A#A)option`] ST3_STEP_JV) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `r1:num`;
    `v1:A->bool`; `m1:A->bool`; `p:num`; `Q:(A#A)option`]
   TATE_CUSP_CRITERION_JQUOT_VELU) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `l:num`;
    `v:A->bool`; `m:A->bool`; `p:num`; `Q:(A#A)option`]
   TATE_CUSP_CRITERION_JQUOT_VELU) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `jW:A =
    ring_div k
     (ring_pow k (ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)
     (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)))` THEN
  ABBREV_TAC
   `jV:A =
    ring_div k
     (ring_pow k
       (ec_c4(ec_velu_quotient
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         (ec_summing_set
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
           Q ((p - 1) DIV 2)))) 3)
     (ec_disc(ec_velu_quotient
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         (ec_summing_set
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
           Q ((p - 1) DIV 2))))` THEN
  STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(jW:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "jW" THEN SIMP_TAC[RING_DIV; RING_POW; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v1:A->bool`; `m1:A->bool`; `r1:num`;
                 `ring_pow k (jV:A) p`; `jW:A`] ST3_STEP_UNIT) THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`;
                 `jV:A`; `ring_pow k (jW:A) p`] ST3_STEP_UNIT) THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`;
    `x:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   ST3_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "cr1" (MP_TAC o SPECL
   [`x:(((1->num)->A)#((1->num)->A)->bool)->bool`; `jW:A`; `jV:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM jzero_class] o CONJUNCT2) THEN
  REMOVE_THEN "cr2" (MP_TAC o SPECL
   [`x:(((1->num)->A)#((1->num)->A)->bool)->bool`; `jW:A`; `jV:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[GSYM jzero_class] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `r1:num`; `v1:A->bool`;
                 `m1:A->bool`; `sg1:A->A`] ST3_FROB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `l:num`; `v:A->bool`;
                 `m:A->bool`; `sg2:A->A`] ST3_FROB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "fr1" (MP_TAC o SPEC `sg1:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "st1") (X_CHOOSE_THEN `M1:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fp1")))) THEN
  REMOVE_THEN "fr2" (MP_TAC o SPEC `sg2:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "st2") (X_CHOOSE_THEN `M2:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fp2")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `B:num`]
    ST3_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `jzero_class (k:A ring) h p (place_diff x (cusp_zero_bar k h p))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "split") THEN
  SUBGOAL_THEN
   `!y. y IN jzero_rational (k:A ring) h p
        ==> mg_jzero_act k sg1 y = y /\ mg_jzero_act k sg2 y = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[jzero_rational; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y n. y IN K1 /\
           group_pow (jzero (k:A ring) h p) y (q EXP n) =
           group_id (jzero k h p)
           ==> y = group_id (jzero k h p)) /\
    (!y n. y IN K2 /\
           group_pow (jzero (k:A ring) h p) y (q EXP n) =
           group_id (jzero k h p)
           ==> y = group_id (jzero k h p)) /\
    (!y. y IN K1
         ==> ?z. z IN K1 /\ group_pow (jzero (k:A ring) h p) z q = y) /\
    (!y. y IN K2
         ==> ?z. z IN K2 /\ group_pow (jzero (k:A ring) h p) z q = y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`y:mg_jzero_class`; `n:num`] THEN STRIP_TAC THEN
      USE_THEN "nt1" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `n:num`] THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`y:mg_jzero_class`; `n:num`] THEN STRIP_TAC THEN
      USE_THEN "nt2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `n:num`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:mg_jzero_class` THEN DISCH_TAC THEN
      USE_THEN "dv1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:mg_jzero_class` THEN DISCH_TAC THEN
      USE_THEN "dv2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN eisenstein_multipliers (k:A ring) h p q
        ==> group_homomorphism (jzero k h p,jzero k h p) f /\
            (!z. z IN group_carrier (jzero k h p)
                 ==> f (mg_jzero_act k sg1 z) = mg_jzero_act k sg1 (f z) /\
                     f (mg_jzero_act k sg2 z) = mg_jzero_act k sg2 (f z)) /\
            ?n. ~(q divides n) /\
                f (cuspidal_class k h p) =
                group_pow (jzero k h p) (cuspidal_class k h p) n`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:mg_jzero_class->mg_jzero_class` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`;
                   `f:mg_jzero_class->mg_jzero_class`] ST3_MULT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
      MATCH_MP_TAC EISENSTEIN_IDEAL_SMUL_CUSPIDAL_CLASS_HECKE_MODULE_BAR THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) h p`; `jzero_rational (k:A ring) h p`;
    `K1:mg_jzero_class->bool`; `K2:mg_jzero_class->bool`;
    `mg_jzero_act (k:A ring) sg1`; `mg_jzero_act (k:A ring) sg2`;
    `eisenstein_multipliers (k:A ring) h p q`; `q:num`;
    `cuspidal_class (k:A ring) h p`;
    `jzero_class (k:A ring) h p (place_diff x (cusp_zero_bar k h p))`;
    `M1:num`; `M2:num`] TWO_KERNELS_PRIME_TO_ORDER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_step_three_saved_interface;;
type_invention_error := mg_step_three_saved_tie;;
