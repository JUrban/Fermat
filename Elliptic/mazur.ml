(* ========================================================================= *)
(* Mazur's torsion theorem over Q, the classical half, part 1: the Tate      *)
(* normal form (TATE_NORMAL_FORM); Kubert's classification of the curves     *)
(* with a point of order N = 4, ..., 10, 12 in both directions (KUBERT_4,    *)
(* ..., KUBERT_12) and of the families with torsion containing Z/2 x Z/4,    *)
(* Z/2 x Z/6, Z/2 x Z/8 (KUBERT_2X4, KUBERT_2X6, KUBERT_2X8); and explicit   *)
(* curves whose torsion is exactly each of the fifteen groups of Mazur's     *)
(* list (the MAZUR_EXAMPLE theorems), so that every one of them occurs       *)
(* (MAZUR_GROUPS_OCCUR, MAZUR_GROUPS_OCCUR_2X).                              *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectorsion.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/minimal.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mazur_iface = !the_interface;;
let ellport_mazur_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup of E(Q).                                             *)
(* ------------------------------------------------------------------------- *)

let ec_qtorsion = define
 `ec_qtorsion(a1,a2,a3,a4,a6) =
        subgroup_generated (ec_group(rational_field,a1,a2,a3,a4,a6))
         {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
              ?n. ~(n = 0) /\
                  group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                  NONE}`;;

(* ------------------------------------------------------------------------- *)
(* The Tate normal form y^2 + (1 - c) x y - b y = x^3 - b x^2.               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Small multiples and explicit additions on a curve over Q.                 *)
(* ------------------------------------------------------------------------- *)

let STN_GROUP_POW = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6
        ==> group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2 =
            ec_add(rational_field,a1,a2,a3,a4,a6) P P /\
            group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3 =
            ec_add(rational_field,a1,a2,a3,a4,a6) P
             (ec_add(rational_field,a1,a2,a3,a4,a6) P P) /\
            group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 4 =
            ec_add(rational_field,a1,a2,a3,a4,a6) P
             (ec_add(rational_field,a1,a2,a3,a4,a6) P
               (ec_add(rational_field,a1,a2,a3,a4,a6) P P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV(TOP_DEPTH_CONV num_CONV))) THEN
  ASM_REWRITE_TAC[group_pow; CONJUNCT1(CONJUNCT2 ec_add)]);;

let STN_ADD_OPP = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x2 y2.
        x1 = x2 /\ y1 + y2 + a1 * x2 + a3 = &0
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES]);;

let STN_SLOPE_TAC (l:term) : tactic =
  W(fun (asl,w) ->
    let t = find_term (is_binop `(/):real->real->real`) w in
    SUBGOAL_THEN (mk_eq(t,l)) SUBST1_TAC);;

let STN_ADD_CHORD = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x2 y2 x3 y3.
        rational x1 /\ rational x2 /\ ~(x1 = x2) /\
        (?l. l * (x2 - x1) = y2 - y1 /\
             x3 = l pow 2 + a1 * l - (a2 + x1 + x2) /\
             y3 = --((l + a1) * x3 + y1 - l * x1) - a3)
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(x3,y3)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `rational(x2 - x1)` ASSUME_TAC THENL
   [RATIONAL_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  STN_SLOPE_TAC `l:real` THENL
   [UNDISCH_TAC `~(x1:real = x2)` THEN
    UNDISCH_TAC `l * (x2 - x1) = y2 - y1` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RING]);;

let STN_ADD_TANGENT = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x3 y3.
        rational a1 /\ rational a3 /\ rational x1 /\ rational y1 /\
        ~(&2 * y1 + a1 * x1 + a3 = &0) /\
        (?l. l * (&2 * y1 + a1 * x1 + a3) =
             &3 * x1 pow 2 + &2 * a2 * x1 + a4 - a1 * y1 /\
             x3 = l pow 2 + a1 * l - (a2 + x1 + x1) /\
             y3 = --((l + a1) * x3 + y1 - l * x1) - a3)
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x1,y1)) =
            SOME(x3,y3)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC)))))) THEN
  REWRITE_TAC[ec_add] THEN
  SUBGOAL_THEN
   `~(ring_add rational_field y1
       (ring_add rational_field y1
         (ring_add rational_field (ring_mul rational_field a1 x1) a3)) =
      ring_0 rational_field)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN
    UNDISCH_TAC `~(&2 * y1 + a1 * x1 + a3 = &0)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `rational(&2 * y1 + a1 * x1 + a3)` ASSUME_TAC THENL
   [RATIONAL_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  STN_SLOPE_TAC `l:real` THENL
   [UNDISCH_TAC `~(&2 * y1 + a1 * x1 + a3 = &0)` THEN
    UNDISCH_TAC
     `l * (&2 * y1 + a1 * x1 + a3) =
      &3 * x1 pow 2 + &2 * a2 * x1 + a4 - a1 * y1` THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* The Tate normal form.                                                     *)
(* ------------------------------------------------------------------------- *)

let STN_TATE_ALGEBRA = prove
 (`!A D u b c a1 s.
        ~(A = &0) /\ ~(D = &0) /\ u * D = A /\ b * A pow 2 = --(D pow 3) /\
        (&1 - c) * A = (a1 + &2 * s) * D
        ==> ~(u = &0) /\ ~(b = &0) /\
            u * (&1 - c) = a1 + &2 * s /\ u pow 2 * --b = D /\
            u pow 3 * --b = A`,
  CONV_TAC REAL_FIELD);;

let TATE_NORMAL_FORM = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2 = NONE) /\
        ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3 = NONE)
        ==> ?b c f. rational b /\ rational c /\ ~(b = &0) /\
                    ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
                    group_isomorphism
                     (ec_group(rational_field,a1,a2,a3,a4,a6),
                      ec_group(rational_field,&1 - c,--b,--b,&0,&0)) f /\
                    f P = SOME(&0,&0)`,
  MAP_EVERY X_GEN_TAC
   [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `NONE:(real#real)option`] STN_GROUP_POW) THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_add];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:real`; `y0:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `SOME(x0:real,y0:real) IN
    group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `SOME(x0:real,y0:real)`] STN_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN `~(&2 * y0 + a1 * x0 + a3 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x0,y0))
                                               (SOME(x0,y0)) = NONE)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC STN_ADD_OPP THEN
    UNDISCH_TAC `&2 * y0 + a1 * x0 + a3 = &0` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. rational s /\
        s * (&2 * y0 + a1 * x0 + a3) =
        &3 * x0 pow 2 + &2 * a2 * x0 + a4 - a1 * y0`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `(&3 * x0 pow 2 + &2 * a2 * x0 + a4 - a1 * y0) /
      (&2 * y0 + a1 * x0 + a3)` THEN
    CONJ_TAC THENL [RATIONAL_TAC; ASM_SIMP_TAC[REAL_DIV_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(x0,y0)) =
    SOME(s pow 2 + a1 * s - (a2 + x0 + x0),
         --((s + a1) * (s pow 2 + a1 * s - (a2 + x0 + x0)) + y0 - s * x0) -
         a3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STN_ADD_TANGENT THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a2 + &3 * x0 - s * a1 - s pow 2 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x0,y0))
         (ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x0,y0))
                                                 (SOME(x0,y0))) = NONE)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STN_ADD_OPP THEN
    UNDISCH_TAC `a2 + &3 * x0 - s * a1 - s pow 2 = &0` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. rational u /\
        u * (a2 + &3 * x0 - s * a1 - s pow 2) = &2 * y0 + a1 * x0 + a3`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `(&2 * y0 + a1 * x0 + a3) / (a2 + &3 * x0 - s * a1 - s pow 2)` THEN
    CONJ_TAC THENL [RATIONAL_TAC; ASM_SIMP_TAC[REAL_DIV_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. rational b /\
        b * (&2 * y0 + a1 * x0 + a3) pow 2 =
        --((a2 + &3 * x0 - s * a1 - s pow 2) pow 3)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `--((a2 + &3 * x0 - s * a1 - s pow 2) pow 3) /
      (&2 * y0 + a1 * x0 + a3) pow 2` THEN
    CONJ_TAC THENL
     [RATIONAL_TAC; ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_POW_EQ_0; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. rational c /\
        (&1 - c) * (&2 * y0 + a1 * x0 + a3) =
        (a1 + &2 * s) * (a2 + &3 * x0 - s * a1 - s pow 2)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `&1 - ((a1 + &2 * s) * (a2 + &3 * x0 - s * a1 - s pow 2)) /
           (&2 * y0 + a1 * x0 + a3)` THEN
    CONJ_TAC THENL
     [RATIONAL_TAC;
      REWRITE_TAC[REAL_SUB_SUB2] THEN ASM_SIMP_TAC[REAL_DIV_RMUL]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`&2 * y0 + a1 * x0 + a3`; `a2 + &3 * x0 - s * a1 - s pow 2`;
    `u:real`; `b:real`; `c:real`; `a1:real`; `s:real`] STN_TATE_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_cov(rational_field,a1,a2,a3,a4,a6) (u,x0,s,y0) =
    (rational_field,&1 - c,--b,--b,&0,&0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `u:real`; `x0:real`; `s:real`; `y0:real`;
                  `&1 - c`; `--b`; `--b`; `&0`; `&0`] EC_RATIONAL_COV_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
    MAP_EVERY UNDISCH_TAC
     [`y0 pow 2 + a1 * x0 * y0 + a3 * y0 =
       x0 pow 3 + a2 * x0 pow 2 + a4 * x0 + a6`;
      `s * (&2 * y0 + a1 * x0 + a3) =
       &3 * x0 pow 2 + &2 * a2 * x0 + a4 - a1 * y0`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`b:real`; `c:real`;
    `ec_cov_point rational_field (u,x0,s,y0):(real#real)option->
     (real#real)option`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `u:real`; `x0:real`; `s:real`;
                   `y0:real`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[real_div; REAL_ENTIRE; REAL_INV_EQ_0; REAL_POW_EQ_0];
    MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `u:real`; `x0:real`; `s:real`;
                   `y0:real`] EC_COV_GROUP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES];
    REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                 RATIONAL_CLOSED] THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_SUB_RZERO; real_div;
                REAL_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The first multiples of (0,0) on the Tate normal form.                     *)
(* ------------------------------------------------------------------------- *)

let TATE_NORMAL_MULTIPLES = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> SOME(&0,&0) IN
            group_carrier(ec_group(rational_field,&1 - c,--b,--b,&0,&0)) /\
            group_inv (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                      (SOME(&0,&0)) = SOME(&0,b) /\
            group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                      (SOME(&0,&0)) 2 = SOME(b,b * c) /\
            group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                      (SOME(&0,&0)) 3 = SOME(c,b - c) /\
            (~(c = &0)
             ==> group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                           (SOME(&0,&0)) 4 =
                 SOME(b / c * (b / c - &1),
                      (b / c) pow 2 * (c - b / c + &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational(&1 - c) /\ rational(--b)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN RATIONAL_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&1 - c`; `--b`; `--b`; `&0`; `&0`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1 - c`; `--b`; `--b`; `&0`; `&0`;
                `SOME(&0:real,&0:real)`] STN_GROUP_POW) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `~(&0 = b)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(b = &0)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(rational_field,&1 - c,--b,--b,&0,&0) (SOME(&0,&0)) (SOME(&0,&0)) =
    SOME(b,b * c)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC STN_ADD_TANGENT THEN ASM_REWRITE_TAC[RATIONAL_NUM] THEN
    CONJ_TAC THENL [UNDISCH_TAC `~(b = &0)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `&0` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(rational_field,&1 - c,--b,--b,&0,&0) (SOME(&0,&0))
          (SOME(b,b * c)) =
    SOME(c,b - c)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC STN_ADD_CHORD THEN ASM_REWRITE_TAC[RATIONAL_NUM] THEN
    EXISTS_TAC `c:real` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME; RATIONAL_NUM] THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[ec_neg; RATIONAL_FIELD_CLAUSES; option_INJ; PAIR_EQ] THEN
    REAL_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC STN_ADD_CHORD THEN
    ASM_REWRITE_TAC[RATIONAL_NUM] THEN EXISTS_TAC `b / c - &1` THEN
    UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Kubert's classification: points of order 4, 5, 6, 7.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Group lemmas: x^(m + n) = 1 as an equation between powers, and the       *)
(* orders 4 and 6 from the vanishing of the powers at the proper divisors.  *)
(* ------------------------------------------------------------------------- *)

let SKA_POW_ADD_EQ_ID = prove
 (`!G (x:A) m n p.
        x IN group_carrier G /\ m + n = p
        ==> (group_pow G x p = group_id G <=>
             group_inv G (group_pow G x n) = group_pow G x m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_RINV_EQ; GROUP_POW]);;

let SKA_DIVISORS_4 = prove
 (`!d. d divides 4 /\ ~(d divides 1) /\ ~(d divides 2) ==> d = 4`,
  GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(MATCH_MP DIVIDES_LE (CONJUNCT1 th))) THEN
  REWRITE_TAC[ARITH_EQ; ARITH_RULE `d <= 4 <=> d < 5`] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[ARITH_EQ]);;

let SKA_DIVISORS_6 = prove
 (`!d. d divides 6 /\ ~(d divides 1) /\ ~(d divides 2) /\ ~(d divides 3)
       ==> d = 6`,
  GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(MATCH_MP DIVIDES_LE (CONJUNCT1 th))) THEN
  REWRITE_TAC[ARITH_EQ; ARITH_RULE `d <= 6 <=> d < 7`] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[ARITH_EQ]);;

let SKA_ORDER_4 = prove
 (`!G x:A.
        x IN group_carrier G /\ ~(x = group_id G) /\
        ~(group_pow G x 2 = group_id G)
        ==> (group_element_order G x = 4 <=> group_pow G x 4 = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(group_pow G (x:A) 1 = group_id G)` MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_1]; ALL_TAC] THEN
  UNDISCH_TAC `~(group_pow G (x:A) 2 = group_id G)` THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  MESON_TAC[SKA_DIVISORS_4; NUMBER_RULE `(n:num) divides n`]);;

let SKA_ORDER_6 = prove
 (`!G x:A.
        x IN group_carrier G /\ ~(x = group_id G) /\
        ~(group_pow G x 2 = group_id G) /\ ~(group_pow G x 3 = group_id G)
        ==> (group_element_order G x = 6 <=> group_pow G x 6 = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(group_pow G (x:A) 1 = group_id G)` MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_1]; ALL_TAC] THEN
  UNDISCH_TAC `~(group_pow G (x:A) 2 = group_id G)` THEN
  UNDISCH_TAC `~(group_pow G (x:A) 3 = group_id G)` THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  MESON_TAC[SKA_DIVISORS_6; NUMBER_RULE `(n:num) divides n`]);;

(* ------------------------------------------------------------------------- *)
(* The Tate normal form curve: identity, negation, (0,0) and its first      *)
(* multiples are not O.                                                     *)
(* ------------------------------------------------------------------------- *)

let SKA_TATE_GROUP = prove
 (`!b c.
        rational b /\ rational c
        ==> group_id(ec_group(rational_field,&1 - c,--b,--b,&0,&0)) = NONE /\
            group_inv(ec_group(rational_field,&1 - c,--b,--b,&0,&0)) =
            ec_neg(rational_field,&1 - c,--b,--b,&0,&0)`,
  SIMP_TAC[EC_GROUP; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
           RATIONAL_CLOSED]);;

let SKA_TATE_NONTRIVIAL = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> SOME(&0,&0) IN
            group_carrier(ec_group(rational_field,&1 - c,--b,--b,&0,&0)) /\
            group_id(ec_group(rational_field,&1 - c,--b,--b,&0,&0)) = NONE /\
            ~(group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) 2 = NONE) /\
            ~(group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) 3 = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKA_TATE_GROUP) THEN
  ASM_SIMP_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The conditions N P = O for N = 4, 5, 6, 7.                               *)
(* ------------------------------------------------------------------------- *)

let SKA_TATE_POW_4 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 4 = NONE <=> c = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKA_TATE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&1 - c,--b,--b,&0,&0)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:((real#real)option)group`; `SOME(&0:real,&0:real)`;
                 `3`; `1`; `4`] SKA_POW_ADD_EQ_ID) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_1] THEN
  REWRITE_TAC[ec_neg; RATIONAL_FIELD_CLAUSES; option_INJ; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let SKA_TATE_POW_5 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 5 = NONE <=> b = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKA_TATE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&1 - c,--b,--b,&0,&0)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:((real#real)option)group`; `SOME(&0:real,&0:real)`;
                 `3`; `2`; `5`] SKA_POW_ADD_EQ_ID) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_neg; RATIONAL_FIELD_CLAUSES; option_INJ; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let SKA_TATE_POW_6 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 6 = NONE <=> b = c + c pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKA_TATE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&1 - c,--b,--b,&0,&0)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:((real#real)option)group`; `SOME(&0:real,&0:real)`;
                 `3`; `3`; `6`] SKA_POW_ADD_EQ_ID) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_neg; RATIONAL_FIELD_CLAUSES; option_INJ; PAIR_EQ] THEN
  CONV_TAC REAL_RING);;

let SKA_TATE_POW_7 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 7 = NONE <=>
             ?t. rational t /\ b = t pow 3 - t pow 2 /\ c = t pow 2 - t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKA_TATE_POW_4) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKA_TATE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&1 - c,--b,--b,&0,&0)` THEN
  STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:((real#real)option)group`; `SOME(&0:real,&0:real)`;
                 `4`; `3`; `7`] SKA_POW_ADD_EQ_ID) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_neg; RATIONAL_FIELD_CLAUSES] THEN
  ASM_CASES_TAC `c = &0` THENL
   [SUBGOAL_THEN
     `group_pow (G:((real#real)option)group) (SOME(&0,&0)) 4 = NONE`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[option_DISTINCT; NOT_EXISTS_THM] THEN
    X_GEN_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_RING;
    ASM_SIMP_TAC[option_INJ; PAIR_EQ]] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `b / c` THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    UNDISCH_TAC `c = b / c * (b / c - &1)` THEN
    UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `b / c = t` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(c = &0)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Kubert's classification for N = 4, 5, 6, 7.                             *)
(* ------------------------------------------------------------------------- *)

let KUBERT_4 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0)) (SOME(&0,&0)) = 4
             <=> c = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SKA_TATE_POW_4) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SKA_TATE_NONTRIVIAL) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`] SKA_ORDER_4) THEN
  ASM_REWRITE_TAC[option_DISTINCT]);;

let KUBERT_5 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0)) (SOME(&0,&0)) = 5
             <=> b = c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SKA_TATE_POW_5) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SKA_TATE_NONTRIVIAL) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`; `5`]
                GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONV_TAC PRIME_CONV);;

let KUBERT_6 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0)) (SOME(&0,&0)) = 6
             <=> b = c + c pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SKA_TATE_POW_6) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SKA_TATE_NONTRIVIAL) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`] SKA_ORDER_6) THEN
  ASM_REWRITE_TAC[option_DISTINCT]);;

let KUBERT_7 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0)) (SOME(&0,&0)) = 7
             <=> ?t. rational t /\ b = t pow 3 - t pow 2 /\ c = t pow 2 - t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SKA_TATE_POW_7) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SKA_TATE_NONTRIVIAL) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`; `7`]
                GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONV_TAC PRIME_CONV);;

(* ------------------------------------------------------------------------- *)
(* Kubert's classification: points of order 8 and 9.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Elements of order 8 and 9.                                                *)
(* ------------------------------------------------------------------------- *)

let SKB_ORDER_8 = prove
 (`!G x:A.
        x IN group_carrier G
        ==> (group_element_order G x = 8 <=>
             group_pow G x 8 = group_id G /\
             ~(group_pow G x 4 = group_id G))`,
  SIMP_TAC[GROUP_POW_EQ_ID] THEN REPEAT STRIP_TAC THEN
  SPEC_TAC(`group_element_order G (x:A)`,`d:num`) THEN GEN_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    REWRITE_TAC[ARITH_EQ; ARITH_RULE `d <= 8 <=> d < 9`] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    REWRITE_TAC[TAUT `p ==> q ==> r ==> s <=> r ==> p ==> q ==> s`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[ARITH_EQ]]);;

let SKB_ORDER_9 = prove
 (`!G x:A.
        x IN group_carrier G
        ==> (group_element_order G x = 9 <=>
             group_pow G x 9 = group_id G /\
             ~(group_pow G x 3 = group_id G))`,
  SIMP_TAC[GROUP_POW_EQ_ID] THEN REPEAT STRIP_TAC THEN
  SPEC_TAC(`group_element_order G (x:A)`,`d:num`) THEN GEN_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    REWRITE_TAC[ARITH_EQ; ARITH_RULE `d <= 9 <=> d < 10`] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    REWRITE_TAC[TAUT `p ==> q ==> r ==> s <=> r ==> p ==> q ==> s`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[ARITH_EQ]]);;

let SKB_ORDER_NE = prove
 (`!G (x:A) m n.
        x IN group_carrier G /\ group_pow G x m = group_id G /\
        ~(n divides m)
        ==> ~(group_element_order G x = n)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((n:num) divides m)` THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* The chord over Q with a given slope.                                      *)
(* ------------------------------------------------------------------------- *)

let SKB_RATIONAL_CHORD = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x2 y2 l.
        rational x1 /\ rational x2 /\ ~(x1 = x2) /\
        l * (x2 - x1) = y2 - y1
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1))
                  (SOME(x2,y2)) =
            SOME(l pow 2 + a1 * l - (a2 + x1 + x2),
                 --((l + a1) * (l pow 2 + a1 * l - (a2 + x1 + x2)) +
                    (y1 - l * x1)) - a3)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ec_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  SUBGOAL_THEN `ring_div rational_field (y2 - y1) (x2 - x1) = l`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_SUB] THEN
    UNDISCH_TAC `~(x1:real = x2)` THEN
    UNDISCH_TAC `l * (x2 - x1) = y2 - y1` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of (0,0) in the Tate normal form.                               *)
(* ------------------------------------------------------------------------- *)

let SKB_TNF_GROUP = prove
 (`!b c. rational b /\ rational c /\
         ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
         ==> group_id(ec_group(rational_field,&1 - c,--b,--b,&0,&0)) =
             NONE /\
             group_mul(ec_group(rational_field,&1 - c,--b,--b,&0,&0)) =
             ec_add(rational_field,&1 - c,--b,--b,&0,&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1 - c`; `--b`; `--b`; `&0`; `&0`] EC_RATIONAL_GROUP) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED]);;

let SKB_TNF_5 = prove
 (`!b c. rational b /\ rational c /\ ~(b = &0) /\
         ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\ b = c
         ==> group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 5 = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKB_TNF_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`; `3`; `2`] GROUP_POW_ADD) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
  UNDISCH_TAC `b:real = c` THEN CONV_TAC REAL_RING);;

let SKB_TNF_8 = prove
 (`!b c. rational b /\ rational c /\ ~(b = &0) /\
         ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
         ~(c = &0)
         ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) 8 = NONE <=>
              (b / c) pow 2 * (c - b / c + &1) +
              ((b / c) pow 2 * (c - b / c + &1) +
               ((&1 - c) * (b / c * (b / c - &1)) + --b)) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKB_TNF_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`; `4`; `4`] GROUP_POW_ADD) THEN
  ASM_SIMP_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES]);;

let SKB_TNF_9 = prove
 (`!b c l.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        ~(c = &0) /\ ~(b = c) /\ l * (b - c) = b * c - (b - c)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 9 = NONE <=>
             l pow 2 + (&1 - c) * l - (--b + c + b) = b / c * (b / c - &1) /\
             (--((l + &1 - c) * (l pow 2 + (&1 - c) * l - (--b + c + b)) +
                 (b - c) - l * c) - --b) +
             ((b / c) pow 2 * (c - b / c + &1) +
              ((&1 - c) * (b / c * (b / c - &1)) + --b)) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKB_TNF_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`; `3`; `2`] GROUP_POW_ADD) THEN
  ASM_SIMP_TAC[ARITH] THEN
  MP_TAC(SPECL [`&1 - c`; `--b`; `--b`; `&0`; `&0`; `c:real`; `b - c`;
                `b:real`; `b * c`; `l:real`] SKB_RATIONAL_CHORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`; `5`; `4`] GROUP_POW_ADD) THEN
  ASM_SIMP_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The algebra: the conditions in terms of b and c against the families.     *)
(* The propositional variable p stands for the order statement.             *)
(* ------------------------------------------------------------------------- *)

let SKB_ALG8 = prove
 (`!b c p.
        rational b /\ rational c /\ ~(b = &0) /\
        (c = &0 ==> ~p) /\
        (~(c = &0)
         ==> (p <=> (b / c) pow 2 * (c - b / c + &1) +
                    ((b / c) pow 2 * (c - b / c + &1) +
                     ((&1 - c) * (b / c * (b / c - &1)) + --b)) = &0))
        ==> (p <=> ?t. rational t /\ ~(t = &0) /\
                       b = (&2 * t - &1) * (t - &1) /\
                       c = (&2 * t - &1) * (t - &1) / t)`,
  REPEAT GEN_TAC THEN INTRO_TAC "rb rc b0 c0 main" THEN
  ASM_CASES_TAC `c = &0` THENL
   [REMOVE_THEN "c0" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `t:real` THEN
    STRIP_TAC THEN UNDISCH_TAC `~(b = &0)` THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`b = (&2 * t - &1) * (t - &1)`;
      `&0 = (&2 * t - &1) * (t - &1) / t`; `~(t = &0)`] THEN
    CONV_TAC REAL_FIELD;
    REMOVE_THEN "main" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `?r. rational r /\ b = r * c`
   (X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
  THENL
   [EXISTS_TAC `b / c` THEN ASM_SIMP_TAC[RATIONAL_DIV] THEN
    UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(r * c) / c = r` SUBST1_TAC THENL
   [UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `~(r = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(r * c = &0)` THEN
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`r pow 2 * (c - r + &1) +
       (r pow 2 * (c - r + &1) + ((&1 - c) * (r * (r - &1)) + --(r * c))) =
       &0`; `~(r = &0)`] THEN
    CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY UNDISCH_TAC
     [`r * c = (&2 * t - &1) * (t - &1)`;
      `c = (&2 * t - &1) * (t - &1) / t`; `~(t = &0)`; `~(c = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

let SKB_ALG9_POLY = prove
 (`!b c r t l.
        b = r * c /\ c = (r - &1) * t /\ ~(b = &0) /\ ~(c = &0) /\
        l * (b - c) = b * c - (b - c) /\
        l pow 2 + (&1 - c) * l - (--b + c + b) = r * (r - &1)
        ==> b = t pow 2 * (t - &1) * (t pow 2 - t + &1) /\
            c = t pow 2 * (t - &1)`,
  CONV_TAC REAL_RING);;

let SKB_ALG9 = prove
 (`!b c p.
        rational b /\ rational c /\ ~(b = &0) /\
        (c = &0 ==> ~p) /\ (b = c ==> ~p) /\
        (!l. ~(c = &0) /\ ~(b = c) /\ l * (b - c) = b * c - (b - c)
             ==> (p <=>
                  l pow 2 + (&1 - c) * l - (--b + c + b) =
                  b / c * (b / c - &1) /\
                  (--((l + &1 - c) * (l pow 2 + (&1 - c) * l - (--b + c + b)) +
                      (b - c) - l * c) - --b) +
                  ((b / c) pow 2 * (c - b / c + &1) +
                   ((&1 - c) * (b / c * (b / c - &1)) + --b)) = &0))
        ==> (p <=> ?t. rational t /\
                       b = t pow 2 * (t - &1) * (t pow 2 - t + &1) /\
                       c = t pow 2 * (t - &1))`,
  REPEAT GEN_TAC THEN INTRO_TAC "rb rc b0 c0 bc main" THEN
  ASM_CASES_TAC `c = &0` THENL
   [REMOVE_THEN "c0" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `t:real` THEN
    STRIP_TAC THEN UNDISCH_TAC `~(b = &0)` THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`b = t pow 2 * (t - &1) * (t pow 2 - t + &1)`;
      `&0 = t pow 2 * (t - &1)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `b:real = c` THENL
   [REMOVE_THEN "bc" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `t:real` THEN
    STRIP_TAC THEN UNDISCH_TAC `~(c = &0)` THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`c = t pow 2 * (t - &1) * (t pow 2 - t + &1)`;
      `c = t pow 2 * (t - &1)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EQ_TAC THENL
   [SUBGOAL_THEN `?l. l * (b - c) = b * c - (b - c)` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `(b * c - (b - c)) / (b - c)` THEN
      UNDISCH_TAC `~(b:real = c)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REMOVE_THEN "main" (MP_TAC o SPEC `l:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    EXISTS_TAC `c pow 2 / (b - c)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RATIONAL_DIV; RATIONAL_SUB; RATIONAL_POW]; ALL_TAC] THEN
    MATCH_MP_TAC SKB_ALG9_POLY THEN
    MAP_EVERY EXISTS_TAC [`b / c`; `l:real`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`~(c = &0)`; `~(b:real = c)`] THEN
    CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `b / c = t pow 2 - t + &1` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`b = t pow 2 * (t - &1) * (t pow 2 - t + &1)`;
        `c = t pow 2 * (t - &1)`; `~(c = &0)`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REMOVE_THEN "main" (MP_TAC o SPEC `(t - &1) * (t pow 2 + &1)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* Kubert's classification for N = 8 and N = 9.                              *)
(* ------------------------------------------------------------------------- *)

let KUBERT_8 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0)) (SOME(&0,&0)) = 8
             <=> ?t. rational t /\ ~(t = &0) /\
                     b = (&2 * t - &1) * (t - &1) /\
                     c = (&2 * t - &1) * (t - &1) / t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SKB_ALG8 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKB_TNF_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC SKB_ORDER_NE THEN EXISTS_TAC `4` THEN
    ASM_SIMP_TAC[SKA_TATE_POW_4] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    DISCH_TAC THEN
    ASM_SIMP_TAC[SKB_ORDER_8; SKB_TNF_8; option_DISTINCT]]);;

let KUBERT_9 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0)) (SOME(&0,&0)) = 9
             <=> ?t. rational t /\
                     b = t pow 2 * (t - &1) * (t pow 2 - t + &1) /\
                     c = t pow 2 * (t - &1))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SKB_ALG9 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKB_TNF_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC SKB_ORDER_NE THEN EXISTS_TAC `4` THEN
    ASM_SIMP_TAC[SKA_TATE_POW_4] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC SKB_ORDER_NE THEN EXISTS_TAC `5` THEN
    ASM_SIMP_TAC[SKB_TNF_5] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[SKB_ORDER_9; SKB_TNF_9; option_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* Kubert's classification: points of order 10 and 12.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The chord formula over Q with the slope as a parameter.                   *)
(* ------------------------------------------------------------------------- *)

let SKC_EC_ADD_CHORD = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x2 y2 l x3 y3.
        rational x1 /\ rational x2 /\ ~(x1 = x2) /\
        l * (x2 - x1) = y2 - y1 /\
        x3 = l pow 2 + a1 * l - a2 - x1 - x2 /\
        y3 = --((l + a1) * x3 + y1 - l * x1) - a3
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(x3,y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y2 - y1) / (x2 - x1) = l` ASSUME_TAC THENL
   [UNDISCH_TAC `l * (x2 - x1) = y2 - y1` THEN
    UNDISCH_TAC `~(x1:real = x2)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; RATIONAL_SUB] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Elements of order exactly 10 and 12.                                      *)
(* ------------------------------------------------------------------------- *)

let SKC_DIVIDES_10 = prove
 (`!d. d = 10 <=>
       d divides 10 /\ ~(d divides 5) /\ ~(d divides 4) /\ ~(d divides 2)`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(MATCH_MP DIVIDES_LE (CONJUNCT1 th))) THEN
    REWRITE_TAC[ARITH_EQ; ARITH_RULE `(d:num) <= 10 <=> d < 11`] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV]);;

let SKC_DIVIDES_12 = prove
 (`!d. d = 12 <=>
       d divides 12 /\ ~(d divides 6) /\ ~(d divides 5) /\ ~(d divides 4)`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(MATCH_MP DIVIDES_LE (CONJUNCT1 th))) THEN
    REWRITE_TAC[ARITH_EQ; ARITH_RULE `(d:num) <= 12 <=> d < 13`] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV]);;

let SKC_ORDER_10 = prove
 (`!G x:A.
        x IN group_carrier G
        ==> (group_element_order G x = 10 <=>
             group_pow G x 10 = group_id G /\
             ~(group_pow G x 5 = group_id G) /\
             ~(group_pow G x 4 = group_id G) /\
             ~(group_pow G x 2 = group_id G))`,
  SIMP_TAC[GROUP_POW_EQ_ID] THEN REWRITE_TAC[GSYM SKC_DIVIDES_10]);;

let SKC_ORDER_12 = prove
 (`!G x:A.
        x IN group_carrier G
        ==> (group_element_order G x = 12 <=>
             group_pow G x 12 = group_id G /\
             ~(group_pow G x 6 = group_id G) /\
             ~(group_pow G x 5 = group_id G) /\
             ~(group_pow G x 4 = group_id G))`,
  SIMP_TAC[GROUP_POW_EQ_ID] THEN REWRITE_TAC[GSYM SKC_DIVIDES_12]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of (0,0) in the Tate normal form.                               *)
(* ------------------------------------------------------------------------- *)

let SKC_TNF_POW_ADD = prove
 (`!b c m n p.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\ m + n = p
        ==> group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                      (SOME(&0,&0)) p =
            ec_add(rational_field,&1 - c,--b,--b,&0,&0)
             (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) m)
             (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`&1 - c`; `--b`; `--b`; `&0`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED];
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS)] THEN
  EXPAND_TAC "p" THEN MATCH_MP_TAC GROUP_POW_ADD THEN ASM_REWRITE_TAC[]);;

let SKC_TNF_SMALL = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> ~(group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) 2 = NONE) /\
            (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 4 = NONE <=> c = &0) /\
            (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 5 = NONE <=> b = c) /\
            (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 6 = NONE <=> b = c + c pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `2`; `2`; `4`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `2`; `3`; `5`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `3`; `3`; `6`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES; option_DISTINCT] THEN
  UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_RING);;

let SKC_TNF_POW5_RS = prove
 (`!b c r s.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        rational r /\ rational s /\ b = r * s * (r - &1) /\ c = s * (r - &1)
        ==> group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                      (SOME(&0,&0)) 5 =
            SOME(r * s * (s - &1),r * s pow 2 * (r - s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(s = &0) /\ ~(r - &1 = &0)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `~(r * s * (r - &1) = &0)` THEN
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `1`; `4`; `5`]
    SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; ARITH] THEN
  SUBGOAL_THEN `(r * s * (r - &1)) / (s * (r - &1)) = r` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(s = &0)`; `~(r - &1 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SKC_EC_ADD_CHORD THEN EXISTS_TAC `r * (s - &1)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC [`~(r = &0)`; `~(r - &1 = &0)`] THEN
    CONV_TAC REAL_RING;
    CONV_TAC REAL_RING;
    CONV_TAC REAL_RING;
    CONV_TAC REAL_RING]);;

let SKC_TNF_POW10_RS = prove
 (`!b c r s.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        rational r /\ rational s /\ b = r * s * (r - &1) /\ c = s * (r - &1)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 10 = NONE <=>
             r * (s pow 2 - &3 * s + &1) + s pow 2 = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `5`; `5`; `10`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `r:real`; `s:real`] SKC_TNF_POW5_RS) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(s = &0)` MP_TAC THENL
   [UNDISCH_TAC `~(b = &0)` THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING]);;

let SKC_TNF_POW6_RS = prove
 (`!b c r s.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        rational r /\ rational s /\ b = r * s * (r - &1) /\ c = s * (r - &1) /\
        ~(s = &1)
        ==> group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                      (SOME(&0,&0)) 6 =
            SOME(s * (r - &1) * (r - s) / (s - &1) pow 2,
                 s pow 2 * (r - &1) pow 2 * ((s - &2) * r + &1) /
                 (s - &1) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `1`; `5`; `6`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `r:real`; `s:real`] SKC_TNF_POW5_RS) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(s = &0) /\ ~(r - &1 = &0) /\ ~(s - &1 = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(b = &0)` THEN UNDISCH_TAC `~(s = &1)` THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SKC_EC_ADD_CHORD THEN EXISTS_TAC `s * (r - s) / (s - &1)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC [`~(r = &0)`; `~(s = &0)`; `~(s - &1 = &0)`] THEN
    CONV_TAC REAL_RING;
    UNDISCH_TAC `~(s - &1 = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(s - &1 = &0)` THEN
    CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(s - &1 = &0)` THEN
    CONV_TAC REAL_FIELD]);;

let SKC_TNF_POW12_RS = prove
 (`!b c r s.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        rational r /\ rational s /\ b = r * s * (r - &1) /\ c = s * (r - &1) /\
        ~(s = &1)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 12 = NONE <=>
             (s - &3) * r pow 2 + (s + &3) * r - (s pow 2 + &1) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `6`; `6`; `12`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `r:real`; `s:real`] SKC_TNF_POW6_RS) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
  SUBGOAL_THEN `~(s = &0) /\ ~(r - &1 = &0) /\ ~(s - &1 = &0)` MP_TAC THENL
   [UNDISCH_TAC `~(b = &0)` THEN UNDISCH_TAC `~(s = &1)` THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The algebra of the parametrizations.                                      *)
(* ------------------------------------------------------------------------- *)

let SKC_RS_BASIC = prove
 (`!b c r s.
        b = r * s * (r - &1) /\ c = s * (r - &1) /\ ~(b = &0)
        ==> ~(c = &0) /\ ~(b = c) /\ (b = c + c pow 2 <=> s = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  UNDISCH_TAC `~(r * s * (r - &1) = &0)` THEN CONV_TAC REAL_RING);;

let SKC_PARAM_10 = prove
 (`!b c r s.
        b = r * s * (r - &1) /\ c = s * (r - &1) /\
        r * (s pow 2 - &3 * s + &1) + s pow 2 = &0
        ==> ~(s pow 2 - &3 * s + &1 = &0) /\
            b = s pow 3 * (s - &1) * (&2 * s - &1) /
                (s pow 2 - &3 * s + &1) pow 2 /\
            c = --(s * (s - &1) * (&2 * s - &1)) / (s pow 2 - &3 * s + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(s pow 2 - &3 * s + &1 = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `r * (s pow 2 - &3 * s + &1) + s pow 2 = &0` THEN
    CONV_TAC REAL_RING;
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY UNDISCH_TAC
   [`r * (s pow 2 - &3 * s + &1) + s pow 2 = &0`;
    `~(s pow 2 - &3 * s + &1 = &0)`] THEN
  CONV_TAC REAL_FIELD);;

let SKC_PARAM_12 = prove
 (`!b c r s t.
        b = r * s * (r - &1) /\ c = s * (r - &1) /\ ~(r = &1) /\
        ~(s = &1) /\
        (s - &3) * r pow 2 + (s + &3) * r - (s pow 2 + &1) = &0 /\
        t * (s - &1) = s - r
        ==> ~(t = &1) /\
            b = t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1) *
                (&2 * t pow 2 - &2 * t + &1) / (t - &1) pow 4 /\
            c = --(t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1)) /
                (t - &1) pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t - &1 = &0)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`t * (s - &1) = s - r`; `~(r = &1)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r * (t - &1) = --(&2 * t pow 2 - &2 * t + &1) /\
    s * (t - &1) pow 2 = &3 * t pow 2 - &3 * t + &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(s - &3) * r pow 2 + (s + &3) * r - (s pow 2 + &1) = &0`;
      `t * (s - &1) = s - r`; `~(s = &1)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `~(t - &1 = &0)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`r * (t - &1) = --(&2 * t pow 2 - &2 * t + &1)`;
    `s * (t - &1) pow 2 = &3 * t pow 2 - &3 * t + &1`;
    `~(t - &1 = &0)`] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Kubert's families for N = 10 and N = 12.                                  *)
(* ------------------------------------------------------------------------- *)

let KUBERT_10 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
              (SOME(&0,&0)) = 10
             <=> ?t. rational t /\ ~(t pow 2 - &3 * t + &1 = &0) /\
                     b = t pow 3 * (t - &1) * (&2 * t - &1) /
                         (t pow 2 - &3 * t + &1) pow 2 /\
                     c = --(t * (t - &1) * (&2 * t - &1)) /
                         (t pow 2 - &3 * t + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[SKC_ORDER_10] THEN
  MP_TAC(SPECL [`&1 - c`; `--b`; `--b`; `&0`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; STRIP_TAC] THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKC_TNF_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `?r s. rational r /\ rational s /\ b = r * s * (r - &1) /\
            c = s * (r - &1)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC [`b / c`; `c pow 2 / (b - c)`] THEN
      REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN
      MAP_EVERY UNDISCH_TAC [`~(c = &0)`; `~(b:real = c)`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `r:real`; `s:real`]
      SKC_TNF_POW10_RS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `s:real` THEN
    MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `r:real`; `s:real`]
      SKC_PARAM_10) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(SPECL
     [`t pow 3 * (t - &1) * (&2 * t - &1) / (t pow 2 - &3 * t + &1) pow 2`;
      `--(t * (t - &1) * (&2 * t - &1)) / (t pow 2 - &3 * t + &1)`;
      `--(t pow 2) / (t pow 2 - &3 * t + &1)`; `t:real`] SKC_RS_BASIC) THEN
    MP_TAC(SPECL
     [`t pow 3 * (t - &1) * (&2 * t - &1) / (t pow 2 - &3 * t + &1) pow 2`;
      `--(t * (t - &1) * (&2 * t - &1)) / (t pow 2 - &3 * t + &1)`;
      `--(t pow 2) / (t pow 2 - &3 * t + &1)`; `t:real`]
     SKC_TNF_POW10_RS) THEN
    SUBGOAL_THEN
     `rational(--(t pow 2) / (t pow 2 - &3 * t + &1)) /\
      t pow 3 * (t - &1) * (&2 * t - &1) / (t pow 2 - &3 * t + &1) pow 2 =
      --(t pow 2) / (t pow 2 - &3 * t + &1) * t *
      (--(t pow 2) / (t pow 2 - &3 * t + &1) - &1) /\
      --(t * (t - &1) * (&2 * t - &1)) / (t pow 2 - &3 * t + &1) =
      t * (--(t pow 2) / (t pow 2 - &3 * t + &1) - &1) /\
      --(t pow 2) / (t pow 2 - &3 * t + &1) *
      (t pow 2 - &3 * t + &1) + t pow 2 = &0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~(t pow 2 - &3 * t + &1 = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]]);;

let KUBERT_12 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (group_element_order
              (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
              (SOME(&0,&0)) = 12
             <=> ?t. rational t /\ ~(t = &1) /\
                     b = t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1) *
                         (&2 * t pow 2 - &2 * t + &1) / (t - &1) pow 4 /\
                     c = --(t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1)) /
                         (t - &1) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[SKC_ORDER_12] THEN
  MP_TAC(SPECL [`&1 - c`; `--b`; `--b`; `&0`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; STRIP_TAC] THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKC_TNF_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `?r s. rational r /\ rational s /\ b = r * s * (r - &1) /\
            c = s * (r - &1)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC [`b / c`; `c pow 2 / (b - c)`] THEN
      REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN
      MAP_EVERY UNDISCH_TAC [`~(c = &0)`; `~(b:real = c)`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `r:real`; `s:real`]
      SKC_RS_BASIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(r = &1)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(r * s * (r - &1) = &0)` THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `r:real`; `s:real`]
      SKC_TNF_POW12_RS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `(s - r) / (s - &1)` THEN
    MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `r:real`; `s:real`;
                  `(s - r) / (s - &1)`] SKC_PARAM_12) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(s = &1)` THEN
      CONV_TAC REAL_FIELD;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN RATIONAL_TAC];
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(SPECL
     [`t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1) *
       (&2 * t pow 2 - &2 * t + &1) / (t - &1) pow 4`;
      `--(t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1)) / (t - &1) pow 3`;
      `--(&2 * t pow 2 - &2 * t + &1) / (t - &1)`;
      `(&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2`] SKC_RS_BASIC) THEN
    MP_TAC(SPECL
     [`t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1) *
       (&2 * t pow 2 - &2 * t + &1) / (t - &1) pow 4`;
      `--(t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1)) / (t - &1) pow 3`;
      `--(&2 * t pow 2 - &2 * t + &1) / (t - &1)`;
      `(&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2`] SKC_TNF_POW12_RS) THEN
    SUBGOAL_THEN
     `rational(--(&2 * t pow 2 - &2 * t + &1) / (t - &1)) /\
      rational((&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2) /\
      t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1) *
      (&2 * t pow 2 - &2 * t + &1) / (t - &1) pow 4 =
      --(&2 * t pow 2 - &2 * t + &1) / (t - &1) *
      (&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2 *
      (--(&2 * t pow 2 - &2 * t + &1) / (t - &1) - &1) /\
      --(t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1)) / (t - &1) pow 3 =
      (&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2 *
      (--(&2 * t pow 2 - &2 * t + &1) / (t - &1) - &1) /\
      ((&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2 - &3) *
      (--(&2 * t pow 2 - &2 * t + &1) / (t - &1)) pow 2 +
      ((&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2 + &3) *
      --(&2 * t pow 2 - &2 * t + &1) / (t - &1) -
      (((&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2) pow 2 + &1) = &0 /\
      ~((&3 * t pow 2 - &3 * t + &1) / (t - &1) pow 2 = &1)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [RATIONAL_TAC;
        RATIONAL_TAC;
        UNDISCH_TAC `~(t = &1)` THEN CONV_TAC REAL_FIELD;
        UNDISCH_TAC `~(t = &1)` THEN CONV_TAC REAL_FIELD;
        UNDISCH_TAC `~(t = &1)` THEN CONV_TAC REAL_FIELD;
        MAP_EVERY UNDISCH_TAC
         [`~(t * (&2 * t - &1) * (&3 * t pow 2 - &3 * t + &1) *
             (&2 * t pow 2 - &2 * t + &1) / (t - &1) pow 4 = &0)`;
          `~(t = &1)`] THEN
        CONV_TAC REAL_FIELD];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Full rational 2-torsion on the families of orders 4, 6 and 8.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The 2-torsion condition on the curve, and the discriminant, in terms of   *)
(* the factorization of the 2-division cubic.                                *)
(* ------------------------------------------------------------------------- *)

let SKF_CURVE_TWO = prove
 (`!a1 a2 a3 a4 a6 x0 p q x y.
        a1 pow 2 + &4 * a2 = p - &4 * x0 /\
        &2 * (&2 * a4 + a1 * a3) = q - p * x0 /\
        a3 pow 2 + &4 * a6 = --(q * x0)
        ==> (y pow 2 + a1 * x * y + a3 * y =
             x pow 3 + a2 * x pow 2 + a4 * x + a6 /\
             y + y + a1 * x + a3 = &0 <=>
             (x - x0) * (&4 * x pow 2 + p * x + q) = &0 /\
             y = --(a1 * x + a3) / &2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH
   `a1 pow 2 + &4 * a2 = p - &4 * x0 <=>
    a2 = (p - &4 * x0 - a1 pow 2) / &4`] THEN
  REWRITE_TAC[REAL_ARITH
   `&2 * (&2 * a4 + a1 * a3) = q - p * x0 <=>
    a4 = ((q - p * x0) / &2 - a1 * a3) / &2`] THEN
  REWRITE_TAC[REAL_ARITH
   `a3 pow 2 + &4 * a6 = --(q * x0) <=>
    a6 = (--(q * x0) - a3 pow 2) / &4`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC(TAUT
   `(b <=> d) /\ (d ==> (a <=> c)) ==> (a /\ b <=> c /\ d)`) THEN
  CONJ_TAC THENL
   [REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN CONV_TAC REAL_RING]);;

let SKF_DISC = prove
 (`!a1 a2 a3 a4 a6 x0 p q.
        a1 pow 2 + &4 * a2 = p - &4 * x0 /\
        &2 * (&2 * a4 + a1 * a3) = q - p * x0 /\
        a3 pow 2 + &4 * a6 = --(q * x0)
        ==> &16 * ec_disc(rational_field,a1,a2,a3,a4,a6) =
            (&4 * x0 pow 2 + p * x0 + q) pow 2 * (p pow 2 - &16 * q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH
   `a1 pow 2 + &4 * a2 = p - &4 * x0 <=>
    a2 = (p - &4 * x0 - a1 pow 2) / &4`] THEN
  REWRITE_TAC[REAL_ARITH
   `&2 * (&2 * a4 + a1 * a3) = q - p * x0 <=>
    a4 = ((q - p * x0) / &2 - a1 * a3) / &2`] THEN
  REWRITE_TAC[REAL_ARITH
   `a3 pow 2 + &4 * a6 = --(q * x0) <=>
    a6 = (--(q * x0) - a3 pow 2) / &4`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Four points of order dividing 2 iff the cofactor has square discriminant. *)
(* ------------------------------------------------------------------------- *)

let SKF_FULL2_CARD = prove
 (`!a1 a2 a3 a4 a6 x0 p q.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ rational x0 /\ rational p /\ rational q /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        a1 pow 2 + &4 * a2 = p - &4 * x0 /\
        &2 * (&2 * a4 + a1 * a3) = q - p * x0 /\
        a3 pow 2 + &4 * a6 = --(q * x0)
        ==> (CARD {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                       group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                 P 2 = NONE} = 4 <=>
             ?s. rational s /\ s pow 2 = p pow 2 - &16 * q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `NONE IN {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                           P 2 = NONE} /\
    !x y. SOME(x,y) IN
          {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
               group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                         P 2 = NONE} <=>
          rational x /\ (x - x0) * (&4 * x pow 2 + p * x + q) = &0 /\
          y = --(a1 * x + a3) / &2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!P. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
          group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2 = NONE <=>
          ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
          ec_add(rational_field,a1,a2,a3,a4,a6) P P = NONE`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      ASM_CASES_TAC `ec_curve(rational_field,a1,a2,a3,a4,a6) P` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                     `P:(real#real)option`] GROUP_POW_2) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[ec_curve; ec_add]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[EC_CURVE_RATIONAL_SOME; EC_ADD_EQ_NONE;
                RATIONAL_FIELD_CLAUSES] THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `x0:real`; `p:real`; `q:real`; `x:real`; `y:real`]
           SKF_CURVE_TWO) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT
     `(rx /\ e ==> ry)
      ==> (c /\ b <=> d /\ e)
      ==> ((rx /\ ry /\ c) /\ b <=> rx /\ d /\ e)`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN RATIONAL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
             group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2 =
             NONE}` THEN
  EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `CARD(S:(real#real)option->bool) <=
      CARD {NONE, SOME(x0,--(a1 * x0 + a3) / &2)}`
    MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
      REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                      PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `x:real = x0` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `&8 * x + p`) THEN REWRITE_TAC[] THEN
      CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`(x - x0) * (&4 * x pow 2 + p * x + q) = &0`; `~(x:real = x0)`] THEN
      CONV_TAC REAL_RING;
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; option_DISTINCT] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `x0:real`; `p:real`; `q:real`] SKF_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(x0 = (s - p) / &8) /\ ~(x0 = (--s - p) / &8) /\
    ~((s - p) / &8 = (--s - p) / &8)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)`;
      `&16 * ec_disc(rational_field,a1,a2,a3,a4,a6) =
       (&4 * x0 pow 2 + p * x0 + q) pow 2 * (p pow 2 - &16 * q)`;
      `s pow 2 = p pow 2 - &16 * q`] THEN
    SPEC_TAC(`ec_disc(rational_field,a1,a2,a3,a4,a6)`,`e:real`) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `S = {NONE, SOME(x0,--(a1 * x0 + a3) / &2),
         SOME((s - p) / &8,--(a1 * (s - p) / &8 + a3) / &2),
         SOME((--s - p) / &8,--(a1 * (--s - p) / &8 + a3) / &2)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                    PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
    SUBGOAL_THEN
     `(x - x0) * (&4 * x pow 2 + p * x + q) = &0 <=>
      x = x0 \/ x = (s - p) / &8 \/ x = (--s - p) / &8`
    SUBST1_TAC THENL
     [UNDISCH_TAC `s pow 2 = p pow 2 - &16 * q` THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN RATIONAL_TAC;
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                    PAIR_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Rescaling a square, and the two conics through t = 0.                     *)
(* ------------------------------------------------------------------------- *)

let SKF_SQUARE_SCALE = prove
 (`!k d e. rational k /\ ~(k = &0) /\ d = k pow 2 * e
           ==> ((?s. rational s /\ s pow 2 = d) <=>
                (?u. rational u /\ u pow 2 = e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `w:real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `w / k` THEN CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`~(k = &0)`; `(w:real) pow 2 = k pow 2 * e`] THEN
    CONV_TAC REAL_FIELD;
    EXISTS_TAC `k * w` THEN CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(w:real) pow 2 = e` THEN CONV_TAC REAL_RING]);;

let SKF_CONIC_6 = prove
 (`!t. rational t /\ ~(t = &0)
       ==> ((?u. rational u /\ u pow 2 = (t + &1) * (&9 * t + &1)) <=>
            (?m. rational m /\ ~(m pow 2 = &9) /\
                 t = (&10 - &2 * m) / (m pow 2 - &9)))`,
  GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u - &1) / t` THEN CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `t * (((u - &1) / t) pow 2 - &9) = &10 - &2 * (u - &1) / t`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`u pow 2 = (t + &1) * (&9 * t + &1)`; `~(t = &0)`] THEN
      CONV_TAC REAL_FIELD;
      SPEC_TAC(`(u - &1) / t`,`m:real`) THEN GEN_TAC THEN DISCH_TAC] THEN
    SUBGOAL_THEN `~(m pow 2 = &9)` ASSUME_TAC THENL
     [UNDISCH_TAC `t * (m pow 2 - &9) = &10 - &2 * m` THEN
      CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[]] THEN
    MAP_EVERY UNDISCH_TAC
     [`t * (m pow 2 - &9) = &10 - &2 * m`; `~(m pow 2 = &9)`] THEN
    CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `&1 + m * t` THEN CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`t = (&10 - &2 * m) / (m pow 2 - &9)`; `~(m pow 2 = &9)`] THEN
    CONV_TAC REAL_FIELD]);;

let SKF_CONIC_8 = prove
 (`!t. rational t /\ ~(t = &0)
       ==> ((?u. rational u /\ u pow 2 = &8 * t pow 2 - &8 * t + &1) <=>
            (?m. rational m /\ t = (&2 * m + &8) / (&8 - m pow 2)))`,
  GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u - &1) / t` THEN CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `t * (&8 - ((u - &1) / t) pow 2) = &2 * (u - &1) / t + &8`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`u pow 2 = &8 * t pow 2 - &8 * t + &1`; `~(t = &0)`] THEN
      CONV_TAC REAL_FIELD;
      SPEC_TAC(`(u - &1) / t`,`m:real`) THEN GEN_TAC THEN DISCH_TAC] THEN
    SUBGOAL_THEN `~(&8 - m pow 2 = &0)` ASSUME_TAC THENL
     [UNDISCH_TAC `t * (&8 - m pow 2) = &2 * m + &8` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`t * (&8 - m pow 2) = &2 * m + &8`; `~(&8 - m pow 2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `&8 - m pow 2 = &0` THENL
     [UNDISCH_TAC `t = (&2 * m + &8) / (&8 - m pow 2)` THEN
      ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO];
      ALL_TAC] THEN
    EXISTS_TAC `&1 + m * t` THEN CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`t = (&2 * m + &8) / (&8 - m pow 2)`; `~(&8 - m pow 2 = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The three families.                                                       *)
(* ------------------------------------------------------------------------- *)

let KUBERT_2X4 = prove
 (`!t. rational t /\ ~(t = &0) /\
      ~(ec_disc(rational_field,&1,--t,--t,&0,&0) = &0)
      ==> (CARD {P | ec_curve(rational_field,&1,--t,--t,&0,&0) P /\
                     group_pow (ec_group(rational_field,&1,--t,--t,&0,&0))
                               P 2 = NONE} = 4
           <=> ?m. rational m /\ t = (m pow 2 - &1) / &16)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `--t:real`; `--t:real`; `&0`; `&0`; `t:real`; `&1`;
                `--t:real`] SKF_FULL2_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(RATIONAL_TAC THEN NO_TAC) THEN CONV_TAC REAL_RING;
    DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;

let KUBERT_2X6 = prove
 (`!t. rational t /\ ~(t + t pow 2 = &0) /\
      ~(ec_disc(rational_field,&1 - t,--(t + t pow 2),--(t + t pow 2),&0,&0) =
        &0)
      ==> (CARD {P | ec_curve(rational_field,&1 - t,--(t + t pow 2),
                              --(t + t pow 2),&0,&0) P /\
                     group_pow (ec_group(rational_field,&1 - t,--(t + t pow 2),
                                         --(t + t pow 2),&0,&0)) P 2 =
                     NONE} = 4
           <=> ?m. rational m /\ ~(m pow 2 = &9) /\
                   t = (&10 - &2 * m) / (m pow 2 - &9))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t = &0) /\ ~(t + &1 = &0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(t + t pow 2 = &0)` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  MP_TAC(SPECL [`&1 - t`; `--(t + t pow 2)`; `--(t + t pow 2)`; `&0`; `&0`;
                `t:real`; `&1 - &2 * t - &3 * t pow 2`;
                `--(t * (t + &1) pow 2)`] SKF_FULL2_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(RATIONAL_TAC THEN NO_TAC) THEN CONV_TAC REAL_RING;
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `?u. rational u /\ u pow 2 = (t + &1) * (&9 * t + &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SKF_SQUARE_SCALE THEN EXISTS_TAC `t + &1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RATIONAL_TAC; CONV_TAC REAL_RING];
    MATCH_MP_TAC SKF_CONIC_6 THEN ASM_REWRITE_TAC[]]);;

let KUBERT_2X8 = prove
 (`!t. rational t /\ ~(t = &0) /\ ~((&2 * t - &1) * (t - &1) = &0) /\
      ~(ec_disc(rational_field,&1 - (&2 * t - &1) * (t - &1) / t,
                --((&2 * t - &1) * (t - &1)),--((&2 * t - &1) * (t - &1)),
                &0,&0) = &0)
      ==> (CARD {P | ec_curve(rational_field,&1 - (&2 * t - &1) * (t - &1) / t,
                              --((&2 * t - &1) * (t - &1)),
                              --((&2 * t - &1) * (t - &1)),&0,&0) P /\
                     group_pow
                      (ec_group(rational_field,
                                &1 - (&2 * t - &1) * (t - &1) / t,
                                --((&2 * t - &1) * (t - &1)),
                                --((&2 * t - &1) * (t - &1)),&0,&0)) P 2 =
                     NONE} = 4
           <=> ?m. rational m /\ t = (&2 * m + &8) / (&8 - m pow 2))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&2 * t - &1 = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((&2 * t - &1) * (t - &1) = &0)` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1 - (&2 * t - &1) * (t - &1) / t`;
                `--((&2 * t - &1) * (t - &1))`;
                `--((&2 * t - &1) * (t - &1))`; `&0`; `&0`; `t pow 2 - t`;
                `(&1 - &8 * t + &16 * t pow 2 - &8 * t pow 3) / t pow 2`;
                `(&1 - &5 * t + &8 * t pow 2 - &4 * t pow 3) / t`]
         SKF_FULL2_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(RATIONAL_TAC THEN NO_TAC) THEN
    UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `?u. rational u /\ u pow 2 = &8 * t pow 2 - &8 * t + &1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SKF_SQUARE_SCALE THEN
    EXISTS_TAC `((&2 * t - &1) / t) pow 2` THEN
    REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      MAP_EVERY UNDISCH_TAC [`~(t = &0)`; `~(&2 * t - &1 = &0)`] THEN
      CONV_TAC REAL_FIELD;
      UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD];
    MATCH_MP_TAC SKF_CONIC_8 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup from its size and generators.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finite subgroups that are cyclic or Z/2 x Z/2n.                           *)
(* ------------------------------------------------------------------------- *)

let SGR_SUBGROUP_CYCLIC = prove
 (`!G (s:A->bool) x n.
        s subgroup_of G /\ FINITE s /\ CARD s = n /\ x IN s /\
        group_element_order G x = n
        ==> subgroup_generated G s isomorphic_group integer_mod_group n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {x:A}) SUBSET s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {x:A}) = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated G s = subgroup_generated G {x:A}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integer_mod_group n = integer_mod_group(group_element_order G (x:A))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC `group_zpow G (x:A)` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_GROUP_ZPOW_GEN]);;

let SGR_SUBGROUP_BICYCLIC = prove
 (`!G (s:A->bool) x y n.
        abelian_group G /\ s subgroup_of G /\ FINITE s /\ CARD s = 4 * n /\
        x IN s /\ y IN s /\
        group_element_order G x = 2 * n /\ group_element_order G y = 2 /\
        (!k. ~(group_pow G x k = y))
        ==> subgroup_generated G s isomorphic_group
            prod_group (integer_mod_group 2) (integer_mod_group (2 * n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {x:A}) SUBSET s /\
    group_carrier(subgroup_generated G {y:A}) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(subgroup_generated G {x:A})) /\
    FINITE(group_carrier(subgroup_generated G {y:A}))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {y:A}) INTER
    group_carrier(subgroup_generated G {x:A}) = {group_id G}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `group_carrier(subgroup_generated G {y:A}) = {group_id G,y}`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `y:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      REWRITE_TAC[ARITH_RULE `(k:num) < 2 <=> k = 0 \/ k = 1`] THEN
      REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2] THEN
      ASM_SIMP_TAC[group_pow; GROUP_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `(a:A) IN t /\ ~(b IN t) ==> {a,b} INTER t = {a}`) THEN
    SIMP_TAC[IN_SUBGROUP_ID; SUBGROUP_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G (group_carrier(subgroup_generated G {y:A}))
                   (group_carrier(subgroup_generated G {x:A})) = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `group_setmul G s (s:A->bool)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_SETMUL_SUBGROUP; SUBSET_REFL]];
      MP_TAC(ISPECL [`G:A group`; `group_carrier(subgroup_generated G {y:A})`;
                     `group_carrier(subgroup_generated G {x:A})`]
        CARD_GROUP_SETMUL_MUL) THEN
      ASM_SIMP_TAC[SUBGROUP_SUBGROUP_GENERATED; CARD_SING;
                   CARD_CYCLIC_SUBGROUP_ORDER] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `group_carrier(subgroup_generated G {y:A})`;
                 `group_carrier(subgroup_generated G {x:A})`]
    ISOMORPHIC_PROD_GROUP_SUBGROUP_GENERATED) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBGROUP_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (subgroup_generated G {y:A}) (subgroup_generated G {x:A})` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    MP_TAC(ISPECL [`G:A group`; `y:A`] GROUP_ISOMORPHISM_GROUP_ZPOW_GEN) THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_ISOMORPHISM_GROUP_ZPOW_GEN) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[GROUP_ISOMORPHISM_IMP_ISOMORPHIC]]);;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup of E(Q).                                             *)
(* ------------------------------------------------------------------------- *)

let SGR_QTORSION_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> abelian_group(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
            {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 ?k. ~(k = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P k = NONE} =
            {P | P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
                 ~(group_element_order
                     (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,a1,a2,a3,a4,a6)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:(real#real)option` THEN
  ASM_CASES_TAC `ec_curve(rational_field,a1,a2,a3,a4,a6) Q` THEN
  ASM_REWRITE_TAC[IN] THEN
  SUBGOAL_THEN `Q IN group_carrier(G:((real#real)option)group)` MP_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let EC_QTORSION_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_qtorsion(a1,a2,a3,a4,a6) =
            subgroup_generated (ec_group(rational_field,a1,a2,a3,a4,a6))
             {P | P IN group_carrier
                         (ec_group(rational_field,a1,a2,a3,a4,a6)) /\
                  ~(group_element_order
                      (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 0)} /\
            group_carrier(ec_qtorsion(a1,a2,a3,a4,a6)) =
            {P | P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
                 ~(group_element_order
                     (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 0)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_qtorsion] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SGR_QTORSION_TORSION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  ASM_SIMP_TAC[SUBGROUP_OF_TORSION]);;

let EC_QTORSION_CYCLIC = prove
 (`!a1 a2 a3 a4 a6 P n.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                    ?k. ~(k = 0) /\
                        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  Q k = NONE} /\
        CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                  ?k. ~(k = 0) /\
                      group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                Q k = NONE} = n /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P = n /\
        1 <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group integer_mod_group n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    SGR_QTORSION_TORSION) THEN
  ASM_REWRITE_TAC[ec_qtorsion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MATCH_MP_TAC SGR_SUBGROUP_CYCLIC THEN
  EXISTS_TAC `P:(real#real)option` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_TORSION; IN_ELIM_THM] THEN
  UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC);;

let EC_QTORSION_BICYCLIC = prove
 (`!a1 a2 a3 a4 a6 P T n.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                    ?k. ~(k = 0) /\
                        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  Q k = NONE} /\
        CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                  ?k. ~(k = 0) /\
                      group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                Q k = NONE} = 4 * n /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        T IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
        2 * n /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) T = 2 /\
        (!k. ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P k = T)) /\
        1 <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group
            prod_group (integer_mod_group 2) (integer_mod_group (2 * n))`,
  MAP_EVERY X_GEN_TAC
   [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
    `P:(real#real)option`; `R:(real#real)option`; `n:num`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    SGR_QTORSION_TORSION) THEN
  ASM_REWRITE_TAC[ec_qtorsion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MATCH_MP_TAC SGR_SUBGROUP_BICYCLIC THEN
  MAP_EVERY EXISTS_TAC [`P:(real#real)option`; `R:(real#real)option`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_TORSION; IN_ELIM_THM; ARITH_EQ] THEN
  UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit point arithmetic and point counts; curves with torsion           *)
(* exactly Z/1, ..., Z/7.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic facts about E(Q) for rational coefficients.                       *)
(* ------------------------------------------------------------------------- *)

let SXA_EC_RATIONAL_GROUP = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) =
            ec_points(rational_field,a1,a2,a3,a4,a6) /\
            group_id(ec_group(rational_field,a1,a2,a3,a4,a6)) = NONE /\
            group_mul(ec_group(rational_field,a1,a2,a3,a4,a6)) =
            ec_add(rational_field,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
  SIMP_TAC[]);;

let SXA_EC_RATIONAL_POW = prove
 (`!a1 a2 a3 a4 a6 P n.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 0 = NONE /\
            group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P (SUC n) =
            ec_add(rational_field,a1,a2,a3,a4,a6) P
             (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SXA_EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[group_pow]);;

let SXA_EC_ORDER = prove
 (`!a1 a2 a3 a4 a6 P n.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_points(rational_field,a1,a2,a3,a4,a6) P /\ ~(n = 0) /\
        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n = NONE /\
        (!m. m < n
             ==> 0 < m
                 ==> ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                 P m = NONE))
        ==> P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
            group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
            n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    SXA_EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_ALT] THEN ASM_MESON_TAC[]);;

let SXA_GROUP_POW_IMAGE_CARD = prove
 (`!G (x:A) n.
        x IN group_carrier G /\ group_element_order G x = n
        ==> FINITE(IMAGE (group_pow G x) {k | k < n}) /\
            CARD(IMAGE (group_pow G x) {k | k < n}) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
  MESON_TAC[CONG_IMP_EQ]);;

let SXA_RAT_PMULT_NUM = prove
 (`!p n. prime p
         ==> (rat_pmult p 1 (&n) <=> p divides n) /\
             (rat_pmult p 1 (--(&n)) <=> p divides n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th] THEN
  ASM_SIMP_TAC[RAT_PMULT_INT; INT_DIVIDES_RNEG; GSYM num_divides]);;

let SXA_RAT_REDUCE_NUM = prove
 (`!p n. prime p
         ==> rat_reduce p (&n) = &(n MOD p) /\
             rat_reduce p (--(&n)) = --(&n) rem &p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th] THEN
  ASM_SIMP_TAC[RAT_REDUCE_INT; INT_OF_NUM_REM]);;

(* ------------------------------------------------------------------------- *)
(* A point P of order n, and at most n points over F_p at an odd prime p of  *)
(* good reduction: the torsion subgroup is cyclic of order n.                *)
(* ------------------------------------------------------------------------- *)

let SXA_QTORSION_CYCLIC_ODD = prove
 (`!p a1 a2 a3 a4 a6 P n.
        prime p /\ ~(p = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P = n /\
        ~(n = 0) /\
        CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)) <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group integer_mod_group n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`; `n:num`] SXA_GROUP_POW_IMAGE_CARD) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`] GROUP_POW_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
         ?k. ~(k = 0) /\
             group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q k = NONE} =
    IMAGE (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P) {k | k < n}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`; `n:num`; `k:num`]
      GROUP_POW_TORSION_MULTIPLE) THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_QTORSION_CYCLIC THEN
  EXISTS_TAC `P:(real#real)option` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit arithmetic. SXA_EC_ADD_CONV evaluates                            *)
(* ec_add(rational_field,a1,a2,a3,a4,a6) P Q for rational constants;         *)
(* SXA_EC_POWERS cs P lists |- group_pow G P k = kP for k = 0, ..., n with   *)
(* nP = NONE (cs = [a1; a2; a3; a4; a6]); SXA_EC_ORDER_RULE cs P proves      *)
(* P IN group_carrier G /\ group_element_order G P = n.                      *)
(* ------------------------------------------------------------------------- *)

let SXA_EC_ADD_CONV =
  GEN_REWRITE_CONV I [ec_add] THENC
  REWRITE_CONV[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THENC
  TOP_DEPTH_CONV let_CONV THENC
  REAL_RAT_REDUCE_CONV THENC
  SIMP_CONV[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THENC
  REAL_RAT_REDUCE_CONV;;

let SXA_RATIONAL_RULE =
  let rat_tm = `rational` in
  fun tms ->
    EQT_ELIM(SIMP_CONV[RATIONAL_CLOSED]
      (list_mk_conj(map (curry mk_comb rat_tm) tms)));;

let SXA_EC_POWERS =
  let none_tm = `NONE:(real#real)option` and n_tm = `n:num` in
  fun cs pt ->
    let th = MP (SPECL (cs @ [pt; n_tm]) SXA_EC_RATIONAL_POW)
                (SXA_RATIONAL_RULE cs) in
    let th0 = CONJUNCT1 th and thsuc = GEN n_tm (CONJUNCT2 th) in
    let rec loop k thk acc =
      if k > 64 then failwith "SXA_EC_POWERS: no small order" else
      let eq1 = AP_TERM (rator(lhs(concl thk)))
                        (num_CONV(mk_small_numeral(k + 1))) in
      let eq2 = SPEC (mk_small_numeral k) thsuc in
      let eq3 = AP_TERM (rator(rhs(concl eq2))) thk in
      let eq4 = SXA_EC_ADD_CONV(rhs(concl eq3)) in
      let thk1 = TRANS eq1 (TRANS eq2 (TRANS eq3 eq4)) in
      if rhs(concl thk1) = none_tm then rev(thk1::acc)
      else loop (k + 1) thk1 (thk1::acc) in
    loop 0 th0 [th0];;

let SXA_EC_POINTS_RULE =
  fun tm ->
    EQT_ELIM((REWRITE_CONV[ec_points; ec_curve; RATIONAL_FIELD_CLAUSES;
                           RATIONAL_FIELD_OPS; IN_ELIM_THM] THENC
              REAL_RAT_REDUCE_CONV THENC
              SIMP_CONV[RATIONAL_CLOSED]) tm);;

let SXA_EC_ORDER_RULE =
  let rf_tm = `rational_field` in
  fun cs pt ->
    let ths = SXA_EC_POWERS cs pt in
    let ntm = mk_small_numeral(length ths - 1) in
    let th = SPECL (cs @ [pt; ntm]) SXA_EC_ORDER in
    let e = end_itlist (curry mk_pair) (rf_tm::cs) in
    let ptsth = SXA_EC_POINTS_RULE
                  (mk_comb(list_mk_icomb "ec_points" [e],pt)) in
    let antth =
      prove(lhand(concl th),
        REWRITE_TAC[SXA_RATIONAL_RULE cs; ptsth; last ths] THEN
        CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
        REWRITE_TAC(option_DISTINCT :: ths) THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
    MP th antth;;

(* ------------------------------------------------------------------------- *)
(* Discriminants, reductions of integer coefficients, cardinalities of       *)
(* explicit finite sets and point counts over F_p. SXA_EC_MODP_CARD p cs     *)
(* proves |- CARD(ec_curve(integer_mod_ring p,c1,c2,c3,c4,c6)) = N for       *)
(* residues ci = &k (0 <= k < p), listing the points by enumeration.         *)
(* ------------------------------------------------------------------------- *)

let SXA_EC_DISC_CONV =
  REWRITE_CONV[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
               RATIONAL_FIELD_OPS] THENC
  REAL_RAT_REDUCE_CONV;;

let SXA_RAT_REDUCE_RULE =
  let rr_tm = `rat_reduce` in
  fun pth tm ->
    let th = MATCH_MP SXA_RAT_REDUCE_NUM pth in
    (REWRITE_CONV[th] THENC INT_REDUCE_CONV THENC NUM_REDUCE_CONV)
      (mk_comb(mk_comb(rr_tm,rand(concl pth)),tm));;

let SXA_CARD_CONV =
  let pth = CONJUNCT1 CARD_CLAUSES and suc_tm = `SUC` in
  let fin_rule tm =
    EQT_ELIM(REWRITE_CONV[FINITE_INSERT; FINITE_EMPTY] tm)
  and notin_rule tm =
    EQT_ELIM((REWRITE_CONV[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
                           option_INJ; PAIR_EQ] THENC
              REAL_RAT_REDUCE_CONV THENC INT_REDUCE_CONV THENC
              REWRITE_CONV[]) tm) in
  let rec conv tm =
    let s = rand tm in
    if is_const s then INST_TYPE [hd(snd(dest_type(type_of s))),aty] pth
    else
      let ins,t = dest_comb s in
      let th = ISPECL [rand ins; t] FLT3_CARD_INSERT in
      let ant = lhand(concl th) in
      let th1 = MP th (CONJ (fin_rule(lhand ant)) (notin_rule(rand ant))) in
      let th2 = conv(mk_comb(rator tm,t)) in
      TRANS th1 (CONV_RULE(RAND_CONV NUM_SUC_CONV) (AP_TERM suc_tm th2)) in
  conv;;

let SXA_EC_MODP_CARD =
  let none_tm = `NONE:(int#int)option`
  and some_tm = `SOME:int#int->(int#int)option`
  and card_tm = `CARD:((int#int)option->bool)->num`
  and ty = `:(int#int)option` in
  let mk_int i = mk_comb(`int_of_num`,mk_small_numeral i) in
  let dest_int tm = dest_small_numeral(rand tm) in
  fun p cs ->
    let c1,c2,c3,c4,c6 =
      match map dest_int cs with
        [c1;c2;c3;c4;c6] -> c1,c2,c3,c4,c6
      | _ -> failwith "SXA_EC_MODP_CARD" in
    let md x = ((x mod p) + p) mod p in
    let pts = ref [] in
    for x = p - 1 downto 0 do
      for y = p - 1 downto 0 do
        if md(y * y + c1 * x * y + c3 * y) =
           md(x * x * x + c2 * x * x + c4 * x + c6)
        then pts := mk_comb(some_tm,mk_pair(mk_int x,mk_int y)) :: !pts
      done
    done;
    let s = mk_setenum(none_tm :: !pts,ty) in
    let e = list_mk_icomb "ec_curve"
      [end_itlist (curry mk_pair)
        (mk_comb(`integer_mod_ring`,mk_small_numeral p)::cs)] in
    let sth = prove(mk_eq(e,s),EC_CURVE_MODP_TAC p) in
    TRANS (AP_TERM card_tm sth) (SXA_CARD_CONV(mk_comb(card_tm,s)));;

(* ------------------------------------------------------------------------- *)
(* Tactics for goals ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group            *)
(* integer_mod_group n with integer constants a_i: SXA_CYCLIC_TAC p P uses   *)
(* the reduction at the odd prime p, SXA_CYCLIC_SET_TAC th P a theorem th    *)
(* stating that the torsion points form an explicit finite set.              *)
(* ------------------------------------------------------------------------- *)

let SXA_CYCLIC_TAC =
  let rf_tm = `rational_field` and prime_tm = `prime` in
  fun p pt (asl,w as gl) ->
    let cs = striplist dest_pair (rand(lhand w)) in
    let ptm = mk_small_numeral p in
    let pth = EQT_ELIM(PRIME_CONV(mk_comb(prime_tm,ptm))) in
    let ordth = SXA_EC_ORDER_RULE cs pt in
    let redths = map (SXA_RAT_REDUCE_RULE pth) cs in
    let cardth = SXA_EC_MODP_CARD p (map (rhs o concl) redths) in
    let discth = SXA_EC_DISC_CONV
      (list_mk_icomb "ec_disc" [end_itlist (curry mk_pair) (rf_tm::cs)]) in
    (MATCH_MP_TAC SXA_QTORSION_CYCLIC_ODD THEN
     MAP_EVERY EXISTS_TAC [ptm; pt] THEN
     REWRITE_TAC[pth; ordth; discth; MATCH_MP SXA_RAT_PMULT_NUM pth] THEN
     REWRITE_TAC redths THEN REWRITE_TAC[cardth] THEN
     CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
     SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH]) gl;;

let SXA_CYCLIC_SET_TAC =
  let rf_tm = `rational_field`
  and fin_tm = `FINITE:((real#real)option->bool)->bool`
  and card_tm = `CARD:((real#real)option->bool)->num` in
  fun th pt (asl,w as gl) ->
    let cs = striplist dest_pair (rand(lhand w)) in
    let s = rand(concl th) in
    let ordth = SXA_EC_ORDER_RULE cs pt in
    let discth = SXA_EC_DISC_CONV
      (list_mk_icomb "ec_disc" [end_itlist (curry mk_pair) (rf_tm::cs)]) in
    let finth = EQT_ELIM(REWRITE_CONV[FINITE_INSERT; FINITE_EMPTY]
                                     (mk_comb(fin_tm,s))) in
    let cardth = SXA_CARD_CONV(mk_comb(card_tm,s)) in
    (MATCH_MP_TAC EC_QTORSION_CYCLIC THEN EXISTS_TAC pt THEN
     REWRITE_TAC[th; ordth; discth; finth; cardth] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV THEN
     SIMP_TAC[RATIONAL_CLOSED; ARITH]) gl;;

(* ------------------------------------------------------------------------- *)
(* The examples: 37a1 (trivial torsion, by EC_37A_TORSION), then torsion     *)
(* Z/2, Z/3, Z/4 generated by (0,0), (0,0), (2,4), the curve 11a1 (Z/5,      *)
(* by EC_11A_TORSION) and torsion Z/6, Z/7 generated by (9,23), (-1,2).      *)
(* ------------------------------------------------------------------------- *)

let MAZUR_EXAMPLE_1 = prove
 (`ec_qtorsion(&0,&0,&1,--(&1),&0) isomorphic_group integer_mod_group 1`,
  SXA_CYCLIC_SET_TAC EC_37A_TORSION `NONE:(real#real)option`);;

let MAZUR_EXAMPLE_2 = prove
 (`ec_qtorsion(&0,--(&5),&0,--(&3),&0) isomorphic_group integer_mod_group 2`,
  SXA_CYCLIC_TAC 5 `SOME(&0,&0)`);;

let MAZUR_EXAMPLE_3 = prove
 (`ec_qtorsion(&1,&0,&1,&0,&0) isomorphic_group integer_mod_group 3`,
  SXA_CYCLIC_TAC 3 `SOME(&0,&0)`);;

let MAZUR_EXAMPLE_4 = prove
 (`ec_qtorsion(&0,&0,&0,&4,&0) isomorphic_group integer_mod_group 4`,
  SXA_CYCLIC_TAC 3 `SOME(&2,&4)`);;

let MAZUR_EXAMPLE_5 = prove
 (`ec_qtorsion(&0,--(&1),&1,--(&10),--(&20)) isomorphic_group
  integer_mod_group 5`,
  SXA_CYCLIC_SET_TAC EC_11A_TORSION `SOME(&5,&5)`);;

let MAZUR_EXAMPLE_6 = prove
 (`ec_qtorsion(&1,&0,&1,&4,--(&6)) isomorphic_group integer_mod_group 6`,
  SXA_CYCLIC_TAC 3 `SOME(&9,&23)`);;

let MAZUR_EXAMPLE_7 = prove
 (`ec_qtorsion(&1,--(&1),&1,--(&3),&3) isomorphic_group integer_mod_group 7`,
  SXA_CYCLIC_TAC 3 `SOME(--(&1),&2)`);;

(* ------------------------------------------------------------------------- *)
(* Curves with torsion exactly Z/8, Z/9, Z/10, Z/12.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Explicit point arithmetic over Q: SXB_EC_ADD_CONV evaluates ec_add on     *)
(* NONE and points SOME(x,y) with rational literal coordinates, and          *)
(* SXB_EC_POWERS tm n, for the term tm = group_pow (ec_group(rational_field, *)
(* a1,a2,a3,a4,a6)) P, returns the theorems tm k = kP for k = 0, ..., n.     *)
(* ------------------------------------------------------------------------- *)

let SXB_EC_GROUP_POW = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 0 = NONE /\
            !n. group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P
                          (SUC n) =
                ec_add(rational_field,a1,a2,a3,a4,a6) P
                 (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[group_pow] THEN
  ASM_SIMP_TAC[EC_GROUP; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD]);;

let SXB_EC_ADD_CONV =
  let rf = `rational_field` in
  let conv =
    REWRITE_CONV[ec_add; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THENC
    TOP_DEPTH_CONV let_CONV THENC REAL_RAT_REDUCE_CONV THENC
    SIMP_CONV[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THENC
    REAL_RAT_REDUCE_CONV in
  let is_point tm =
    match tm with
      Const("NONE",_) -> true
    | Comb(Const("SOME",_),xy) ->
        let x,y = dest_pair xy in can rat_of_term x && can rat_of_term y
    | _ -> false in
  fun tm ->
    match tm with
      Comb(Comb(Comb(Const("ec_add",_),fa),p),q)
        when fst(dest_pair fa) = rf && is_point p && is_point q ->
        let th = conv tm in
        if is_point(rand(concl th)) then th
        else failwith "SXB_EC_ADD_CONV: evaluation incomplete"
    | _ -> failwith "SXB_EC_ADD_CONV";;

let SXB_EC_POWERS =
  let rconv = EQT_ELIM o SIMP_CONV[RATIONAL_CLOSED] in
  fun tm n ->
    let gp,p = dest_comb tm in
    let al = striplist dest_pair (snd(dest_pair(rand(rand gp)))) in
    let th0 = SPECL (al @ [p]) SXB_EC_GROUP_POW in
    let zth,sth = CONJ_PAIR(MP th0 (rconv(lhand(concl th0)))) in
    let rec loop k thk acc =
      if k >= n then rev(thk::acc) else
      let th = SPEC (mk_small_numeral k) sth in
      let th' = CONV_RULE(RAND_CONV(RAND_CONV(REWR_CONV thk) THENC
                                    SXB_EC_ADD_CONV)) th in
      let th'' = CONV_RULE(LAND_CONV(RAND_CONV NUM_SUC_CONV)) th' in
      loop (k + 1) th'' (thk::acc) in
    loop 0 zth [];;

(* ------------------------------------------------------------------------- *)
(* Reduction data for integer coefficients: the discriminant, the test       *)
(* rat_pmult p 1 (an integer literal), the residues rat_reduce p a, and the  *)
(* points and their number over F_p (found by enumeration in OCaml, checked  *)
(* by EC_CURVE_MODP_TAC).                                                    *)
(* ------------------------------------------------------------------------- *)

let SXB_INT_OF_LIT =
  let rec lit tm =
    match tm with
      Comb(Const(("real_neg"|"int_neg"),_),t) -> -(lit t)
    | Comb(Const(("real_of_num"|"int_of_num"),_),n) -> dest_small_numeral n
    | _ -> failwith "SXB_INT_OF_LIT" in
  lit;;

let SXB_EC_DISC_CONV =
  let rf = `rational_field` in
  let conv =
    REWRITE_CONV[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
                 RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THENC
    REAL_RAT_REDUCE_CONV in
  fun tm ->
    match tm with
      Comb(Const("ec_disc",_),fa) when fst(dest_pair fa) = rf -> conv tm
    | _ -> failwith "SXB_EC_DISC_CONV";;

let SXB_RAT_PMULT_CONV tm =
  match tm with
    Comb(Comb(Comb(Const("rat_pmult",_),pt),k),c)
      when k = `1` && can SXB_INT_OF_LIT c ->
      let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,pt))) in
      (RAND_CONV(REWRITE_CONV[GSYM int_of_num_th; GSYM int_neg_th]) THENC
       REWR_CONV(MATCH_MP RAT_PMULT_INT pth) THENC
       REWR_CONV(GSYM INT_REM_EQ_0) THENC INT_REDUCE_CONV) tm
  | _ -> failwith "SXB_RAT_PMULT_CONV";;

let SXB_RAT_REDUCE_CONV tm =
  match tm with
    Comb(Comb(Const("rat_reduce",_),pt),c) when can SXB_INT_OF_LIT c ->
      let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,pt))) in
      (RAND_CONV(REWRITE_CONV[GSYM int_of_num_th; GSYM int_neg_th]) THENC
       REWR_CONV(MATCH_MP RAT_REDUCE_INT pth) THENC INT_REDUCE_CONV) tm
  | _ -> failwith "SXB_RAT_REDUCE_CONV";;

let SXB_EC_CURVE_MODP_CONV =
  let ity = `:int#int` in
  let some_tm = mk_const("SOME",[ity,aty])
  and none_tm = mk_const("NONE",[ity,aty]) in
  let mk_int i = mk_comb(`int_of_num`,mk_small_numeral i) in
  fun tm ->
    match tm with
      Comb(Const("ec_curve",_),fa) ->
        let r,bs = dest_pair fa in
        let pt = match r with
                   Comb(Const("integer_mod_ring",_),pt) -> pt
                 | _ -> failwith "SXB_EC_CURVE_MODP_CONV" in
        let p = dest_small_numeral pt in
        let b1,b2,b3,b4,b6 =
          match map SXB_INT_OF_LIT (striplist dest_pair bs) with
            [b1;b2;b3;b4;b6] -> b1,b2,b3,b4,b6
          | _ -> failwith "SXB_EC_CURVE_MODP_CONV" in
        let md v = ((v mod p) + p) mod p in
        let on x y =
          md(y * y + b1 * x * y + b3 * y -
             (x * x * x + b2 * x * x + b4 * x + b6)) = 0 in
        let pts = List.concat
          (map (fun x -> map (fun y -> x,y) (filter (on x) (0--(p-1))))
               (0--(p-1))) in
        let s = mk_setenum
         (none_tm::map (fun (x,y) -> mk_comb(some_tm,
                                             mk_pair(mk_int x,mk_int y))) pts,
          type_of none_tm) in
        TAC_PROOF(([],mk_eq(tm,s)),EC_CURVE_MODP_TAC p)
    | _ -> failwith "SXB_EC_CURVE_MODP_CONV";;

let SXB_EC_CARD_MODP_CONV =
  let conv =
    SIMP_CONV[FLT3_CARD_INSERT; CONJUNCT1 CARD_CLAUSES; FINITE_INSERT;
              FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
              option_INJ; PAIR_EQ; INT_OF_NUM_EQ; ARITH_EQ] THENC
    NUM_REDUCE_CONV in
  fun tm ->
    match tm with
      Comb(Const("CARD",_),_) ->
        let th = (RAND_CONV SXB_EC_CURVE_MODP_CONV THENC conv) tm in
        if is_numeral(rand(concl th)) then th
        else failwith "SXB_EC_CARD_MODP_CONV: count incomplete"
    | _ -> failwith "SXB_EC_CARD_MODP_CONV";;

(* ------------------------------------------------------------------------- *)
(* A point P of order n and an odd prime p of good reduction with at most n  *)
(* points over F_p: the torsion subgroup is cyclic of order n.               *)
(* ------------------------------------------------------------------------- *)

let SXB_EC_QTORSION_CYCLIC_MODP = prove
 (`!p a1 a2 a3 a4 a6 P n.
        prime p /\ ~(p = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P /\ ~(n = 0) /\
        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n = NONE /\
        (!m. 0 < m /\ m < n
             ==> ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P m =
                   NONE)) /\
        CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)) <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group integer_mod_group n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P = n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`; `n:num`]
      GROUP_ELEMENT_ORDER_UNIQUE_ALT) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`; `n:num`]
    SXA_GROUP_POW_IMAGE_CARD) THEN
  ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
    `IMAGE (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P)
           {k | k < n}`]
   EC_TORSION_FROM_REDUCTION_ODD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`; `n:num`; `k:num`]
      GROUP_POW_TORSION_MULTIPLE) THEN
    ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC EC_QTORSION_CYCLIC THEN EXISTS_TAC `P:(real#real)option` THEN
  ASM_REWRITE_TAC[IN; ARITH_RULE `1 <= n <=> ~(n = 0)`]);;

(* ------------------------------------------------------------------------- *)
(* Expansion of !m. 0 < m /\ m < n ==> P m for a numeral n into the          *)
(* conjunction P 1 /\ ... /\ P (n - 1), one step at a time (ARITH_RULE on    *)
(* the corresponding disjunction is exponential in n). Then the tactic:      *)
(* SXB_CYCLIC_TAC p P proves ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group    *)
(* integer_mod_group n for integer coefficients, a generator P and a prime   *)
(* p as in SXB_EC_QTORSION_CYCLIC_MODP.                                      *)
(* ------------------------------------------------------------------------- *)

let SXB_FORALL_RANGE_CONV =
  let pth_0 = prove
   (`!P:num->bool. (!m. 0 < m /\ m < 0 ==> P m) <=> T`,
    REWRITE_TAC[LT])
  and pth_suc = prove
   (`!(P:num->bool) n.
        (!m. 0 < m /\ m < SUC n ==> P m) <=>
        (!m. 0 < m /\ m < n ==> P m) /\ (0 < n ==> P n)`,
    REWRITE_TAC[LT] THEN MESON_TAC[]) in
  let base_conv = GEN_REWRITE_CONV I [pth_0]
  and step_conv =
    BINDER_CONV(LAND_CONV(RAND_CONV(RAND_CONV num_CONV))) THENC
    GEN_REWRITE_CONV I [pth_suc] in
  let rec conv tm =
    (base_conv ORELSEC (step_conv THENC LAND_CONV conv)) tm in
  conv THENC NUM_REDUCE_CONV THENC REWRITE_CONV[];;

let SXB_CYCLIC_TAC p ptm (asl,w as gl) =
  let n = dest_small_numeral(rand(rand w)) in
  let coeffs = rand(lhand w) in
  let g = list_mk_icomb "ec_group" [mk_pair(`rational_field`,coeffs)] in
  let pows = SXB_EC_POWERS (list_mk_icomb "group_pow" [g; ptm]) n in
  let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,mk_small_numeral p))) in
  (MATCH_MP_TAC SXB_EC_QTORSION_CYCLIC_MODP THEN
   MAP_EVERY EXISTS_TAC [mk_small_numeral p; ptm] THEN
   REPEAT CONJ_TAC THEN
   FIRST (map (fun t -> t THEN NO_TAC)
    [REWRITE_TAC[pth; ARITH_EQ];
     SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ];
     CONV_TAC(ONCE_DEPTH_CONV SXB_EC_DISC_CONV THENC
              ONCE_DEPTH_CONV SXB_RAT_PMULT_CONV) THEN
     REWRITE_TAC[];
     SIMP_TAC[EC_CURVE_RATIONAL_SOME; RATIONAL_CLOSED] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV;
     REWRITE_TAC pows;
     CONV_TAC SXB_FORALL_RANGE_CONV THEN REWRITE_TAC(option_DISTINCT::pows);
     CONV_TAC(ONCE_DEPTH_CONV SXB_RAT_REDUCE_CONV THENC
              ONCE_DEPTH_CONV SXB_EC_CARD_MODP_CONV THENC
              NUM_REDUCE_CONV)])) gl;;

(* ------------------------------------------------------------------------- *)
(* The examples.                                                             *)
(* ------------------------------------------------------------------------- *)

(* y^2 + xy + y = x^3 + x^2 + 35x - 28: (2,6) has order 8, 4(2,6) is         *)
(* (3/4,-7/8), and there are 8 points over F_7.                              *)

let MAZUR_EXAMPLE_8 = prove
 (`ec_qtorsion(&1,&1,&1,&35,--(&28)) isomorphic_group integer_mod_group 8`,
  SXB_CYCLIC_TAC 7 `SOME(&2:real,&6:real)`);;

(* y^2 + xy + y = x^3 - x^2 - 14x + 29: (-3,7) has order 9, and there are    *)
(* 9 points over F_5.                                                        *)

let MAZUR_EXAMPLE_9 = prove
 (`ec_qtorsion(&1,--(&1),&1,--(&14),&29) isomorphic_group integer_mod_group 9`,
  SXB_CYCLIC_TAC 5 `SOME(--(&3):real,&7:real)`);;

(* y^2 + xy = x^3 - 45x + 81: (0,9) has order 10, and there are 10 points    *)
(* over F_5.                                                                 *)

let MAZUR_EXAMPLE_10 = prove
 (`ec_qtorsion(&1,&0,&0,--(&45),&81) isomorphic_group integer_mod_group 10`,
  SXB_CYCLIC_TAC 5 `SOME(&0:real,&9:real)`);;

(* y^2 + xy + y = x^3 - x^2 - 122x + 1721: (-9,49) has order 12, and there   *)
(* are 12 points over F_7.                                                   *)

let MAZUR_EXAMPLE_12 = prove
 (`ec_qtorsion(&1,--(&1),&1,--(&122),&1721) isomorphic_group
  integer_mod_group 12`,
  SXB_CYCLIC_TAC 7 `SOME(--(&9):real,&49:real)`);;

(* ------------------------------------------------------------------------- *)
(* Curves with torsion exactly Z/2 x Z/2n; every group of Mazur's list       *)
(* occurs.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The group law on explicit rational points.                                *)
(* ------------------------------------------------------------------------- *)

let SXC_EC_ADD_RATIONAL = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x2 y2.
        rational a1 /\ rational a3 /\ rational x1 /\ rational y1 /\
        rational x2
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            if x1 = x2 /\ y1 + y2 + a1 * x2 + a3 = &0 then NONE
            else let l = if x1 = x2
                         then ((&3 * x1 pow 2 + &2 * a2 * x1 + a4) - a1 * y1) /
                              (&2 * y1 + a1 * x1 + a3)
                         else (y2 - y1) / (x2 - x1) in
                 let x3 = (l pow 2 + a1 * l) - (a2 + x1 + x2) in
                 let y3 = --((l + a1) * x3 + y1 - l * x1) - a3 in
                 SOME(x3,y3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rational(&2 * y1 + a1 * x1 + a3) /\ rational(x2 - x1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP (last(CONJUNCTS RATIONAL_FIELD_OPS)) th])));;

let SXC_RATIONAL_CONV tm =
  EQT_ELIM(SIMP_CONV[RATIONAL_CLOSED] tm);;

let SXC_EC_ADD_CONV =
  let lth = CONJUNCT1 ec_add
  and rth = CONJUNCT1(CONJUNCT2 ec_add) in
  let eval = REAL_RAT_REDUCE_CONV THENC REWRITE_CONV[] THENC
             TOP_DEPTH_CONV let_CONV THENC REAL_RAT_REDUCE_CONV in
  fun tm ->
    try REWR_CONV lth tm with Failure _ ->
    try REWR_CONV rth tm with Failure _ ->
    let th = PART_MATCH (lhs o rand) SXC_EC_ADD_RATIONAL tm in
    let ath = end_itlist CONJ
                (map SXC_RATIONAL_CONV (conjuncts(lhand(concl th)))) in
    CONV_RULE(RAND_CONV eval) (MP th ath);;

(* ------------------------------------------------------------------------- *)
(* Discriminants, points on the curve and the group of an explicit curve:    *)
(* SXC_EC_GROUP_RULE `(a1,a2,a3,a4,a6)` instantiates EC_RATIONAL_GROUP.      *)
(* ------------------------------------------------------------------------- *)

let SXC_EC_DISC_CONV =
  REWRITE_CONV[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
               RATIONAL_FIELD_OPS] THENC
  REAL_RAT_REDUCE_CONV;;

let SXC_EC_CURVE_CONV =
  REWRITE_CONV[EC_CURVE_RATIONAL_SOME; CONJUNCT1 ec_curve] THENC
  REAL_RAT_REDUCE_CONV THENC SIMP_CONV[RATIONAL_CLOSED];;

let SXC_EC_GROUP_RULE tup =
  let cs = striplist dest_pair tup in
  let rats = map (fun a -> SXC_RATIONAL_CONV(mk_comb(`rational`,a))) cs in
  let dtm = list_mk_icomb "ec_disc" [mk_pair(`rational_field`,tup)] in
  let dth = SXC_EC_DISC_CONV dtm in
  let nzth = EQT_ELIM((REWRITE_CONV[dth] THENC REAL_RAT_REDUCE_CONV THENC
                       REWRITE_CONV[]) (mk_neg(mk_eq(dtm,`&0`)))) in
  MP (SPECL cs EC_RATIONAL_GROUP) (end_itlist CONJ (rats @ [nzth]));;

let SXC_EC_CARRIER_RULE gth ptm =
  let cth = el 1 (CONJUNCTS gth) in
  let gtm = rand(lhs(concl cth)) in
  let tm = mk_icomb(mk_icomb(mk_const("IN",[]),ptm),
                    list_mk_icomb "group_carrier" [gtm]) in
  EQT_ELIM((RAND_CONV(REWR_CONV cth) THENC REWR_CONV IN THENC
            SXC_EC_CURVE_CONV) tm);;

(* ------------------------------------------------------------------------- *)
(* Multiples and element orders. SXC_LT_CASES_CONV `m < 3` gives             *)
(* m < 3 <=> m = 2 \/ m = 1 \/ m = 0 in linear time (ARITH_RULE is           *)
(* exponential in the number of cases). SXC_EC_POWERS gth P n lists the      *)
(* theorems group_pow G P k = P_k for k = 0, ..., n.                         *)
(* ------------------------------------------------------------------------- *)

let SXC_LT_CASES_CONV =
  let lt0 = CONJUNCT1 LT and ltS = CONJUNCT2 LT in
  let rec conv tm =
    if dest_small_numeral(rand tm) = 0 then REWR_CONV lt0 tm
    else (RAND_CONV num_CONV THENC REWR_CONV ltS THENC RAND_CONV conv) tm in
  conv THENC REWRITE_CONV[OR_CLAUSES];;

let SXC_EC_POWERS gth ptm n =
  let ths = CONJUNCTS gth in
  let idth = el 2 ths and multh = el 4 ths in
  let gtm = rand(lhs(concl idth)) in
  let gp0 = CONJUNCT1 group_pow and gpS = CONJUNCT2 group_pow in
  let mk_pow k = list_mk_icomb "group_pow" [gtm; ptm; k] in
  let th0 = CONV_RULE(RAND_CONV(REWR_CONV idth))
                     (REWR_CONV gp0 (mk_pow `0`)) in
  let rec powers k thk acc =
    if k >= n then rev(thk::acc) else
    let th1 = REWR_CONV gpS (mk_pow(mk_comb(`SUC`,mk_small_numeral k))) in
    let th2 = CONV_RULE(LAND_CONV(RAND_CONV NUM_SUC_CONV)) th1 in
    let th3 = CONV_RULE(RAND_CONV(RATOR_CONV(RATOR_CONV(REWR_CONV multh))
                THENC RAND_CONV(REWR_CONV thk) THENC SXC_EC_ADD_CONV)) th2 in
    powers (k + 1) th3 (thk::acc) in
  powers 0 th0 [];;

let SXC_EC_ORDER_RULE gth ptm n =
  let ths = SXC_EC_POWERS gth ptm n in
  let idth = el 2 (CONJUNCTS gth) in
  let gtm = rand(lhs(concl idth)) in
  let ntm = mk_small_numeral n in
  let inth = SXC_EC_CARRIER_RULE gth ptm in
  let nzth = EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_eq(ntm,`0`)))) in
  let uth = MP (ISPECL [gtm; ptm; ntm] GROUP_ELEMENT_ORDER_UNIQUE_ALT)
               (CONJ inth nzth) in
  let m = mk_var("m",`:num`) in
  let tac =
    CONJ_TAC THENL
     [REWRITE_TAC(idth :: ths);
      X_GEN_TAC m THEN ONCE_REWRITE_TAC[IMP_CONJ_ALT] THEN
      CONV_TAC(LAND_CONV SXC_LT_CASES_CONV) THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC(idth :: option_DISTINCT :: ths) THEN
      CONV_TAC NUM_REDUCE_CONV] in
  EQ_MP (SYM uth) (prove(rand(concl uth),tac));;

let SXC_EC_NOT_MULTIPLE_RULE gth ptm rtm n =
  let ths = SXC_EC_POWERS gth ptm n in
  let gtm = rand(lhs(concl(el 2 (CONJUNCTS gth)))) in
  let m = mk_var("m",`:num`) in
  let tm = mk_forall(m,mk_imp(mk_binop `(<):num->num->bool` m
                                (mk_small_numeral n),
             mk_neg(mk_eq(list_mk_icomb "group_pow" [gtm; ptm; m],rtm)))) in
  prove(tm,
    X_GEN_TAC m THEN CONV_TAC(LAND_CONV SXC_LT_CASES_CONV) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC ths THEN
    REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo p and point counts. SXC_MODP_CARD_CONV evaluates        *)
(* CARD(ec_curve(integer_mod_ring p,c1,c2,c3,c4,c6)), where the c_i are      *)
(* residues &r or rat_reduce p of integer numerals.                          *)
(* ------------------------------------------------------------------------- *)

let SXC_RAT_REDUCE_CONV =
  let pth = prove
   (`!p n. prime p
           ==> rat_reduce p (&n) = &n rem &p /\
               rat_reduce p (--(&n)) = --(&n) rem &p`,
    SIMP_TAC[GSYM int_of_num_th; GSYM int_neg_th; RAT_REDUCE_INT]) in
  fun pth' ->
    let ths = CONJUNCTS(SPEC_ALL(MATCH_MP pth pth')) in
    FIRST_CONV(map REWR_CONV ths) THENC INT_REDUCE_CONV;;

let SXC_CARD_CONV =
  SIMP_CONV[FLT3_CARD_INSERT; CONJUNCT1 CARD_CLAUSES; FINITE_INSERT;
            FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
            option_INJ; PAIR_EQ; INT_OF_NUM_EQ; ARITH_EQ] THENC
  NUM_REDUCE_CONV;;

let SXC_MODP_CARD_CONV =
  let points p (c1,c2,c3,c4,c6) =
    let md x = ((x mod p) + p) mod p in
    let pts = ref [] in
    for x = 0 to p - 1 do
      for y = 0 to p - 1 do
        if md (y * y + c1 * x * y + c3 * y -
               (x * x * x + c2 * x * x + c4 * x + c6)) = 0
        then pts := (x,y) :: !pts
      done
    done;
    rev !pts in
  let mk_point (x,y) =
    let mk i = mk_comb(`int_of_num`,mk_small_numeral i) in
    mk_comb(`SOME:int#int->(int#int)option`,mk_pair(mk x,mk y)) in
  fun tm ->
    let tup = rand(rand tm) in
    let p = dest_small_numeral(rand(lhand tup)) in
    let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,mk_small_numeral p))) in
    let th1 = RAND_CONV(RAND_CONV(RAND_CONV
                (DEPTH_CONV(SXC_RAT_REDUCE_CONV pth)))) tm in
    let ctm = rand(rand(concl th1)) in
    let rs = map (dest_small_numeral o rand)
                 (striplist dest_pair (rand(rand ctm))) in
    let cs = match rs with
               [c1;c2;c3;c4;c6] -> (c1,c2,c3,c4,c6)
             | _ -> failwith "SXC_MODP_CARD_CONV" in
    let stm = mk_setenum(`NONE:(int#int)option` ::
                         map mk_point (points p cs),`:(int#int)option`) in
    let sth = prove(mk_eq(ctm,stm),EC_CURVE_MODP_TAC p) in
    CONV_RULE(RAND_CONV(RAND_CONV(K sth) THENC SXC_CARD_CONV)) th1;;

(* ------------------------------------------------------------------------- *)
(* Group theory: if P has order 2n, R^2 = 1 and R is no power of P, the 4n   *)
(* elements P^i and P^i R (i < 2n) are distinct and killed by 2n.            *)
(* ------------------------------------------------------------------------- *)

let SXC_GROUP_POW_SHIFT = prove
 (`!G (x:A) y i j n.
        x IN group_carrier G /\ y IN group_carrier G /\
        group_pow G x n = group_id G /\ j <= n /\
        group_pow G x i = group_mul G (group_pow G x j) y
        ==> y = group_pow G x ((n - j) + i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW; GROUP_MUL_ASSOC] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_ADD; SUB_ADD; GROUP_MUL_LID]);;

let SXC_BICYCLIC_SET = prove
 (`!G (P:A) R n.
        abelian_group G /\ P IN group_carrier G /\ R IN group_carrier G /\
        group_element_order G P = 2 * n /\ group_pow G R 2 = group_id G /\
        (!k. ~(group_pow G P k = R)) /\ ~(n = 0)
        ==> ?s. FINITE s /\ CARD s = 4 * n /\
                !Q. Q IN s ==> Q IN group_carrier G /\
                               group_pow G Q (2 * n) = group_id G`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\i. group_pow G (P:A) i) {i | i < 2 * n} UNION
              IMAGE (\i. group_mul G (group_pow G P i) R) {i | i < 2 * n}` THEN
  SUBGOAL_THEN `group_pow G (P:A) (2 * n) = group_id G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_POW_ELEMENT_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_pow G (group_pow G (P:A) i) (2 * n) = group_id G`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (R:A) (2 * n) = group_id G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 * n /\ j < 2 * n /\ group_pow G (P:A) i = group_pow G P j
          ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `2 * n` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `i:num`; `j:num`] GROUP_POW_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 * n /\ j < 2 * n
          ==> ~(group_pow G (P:A) i = group_mul G (group_pow G P j) R)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `R:A`; `i:num`; `j:num`; `2 * n`]
      SXC_GROUP_POW_SHIFT) THEN
    ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC;
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_MUL; ABELIAN_GROUP_MUL_POW] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE
   `(a:num) = 2 * n /\ b = 2 * n ==> a + b = 4 * n`) THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The torsion is Z/2 x Z/2n once P of order 2n and R of order 2 outside    *)
(* <P> are found and an odd good prime p has #E(F_p) <= 4n.                  *)
(* ------------------------------------------------------------------------- *)

let SXC_QTORSION_BICYCLIC_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6 P R n.
        prime p /\ ~(p = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6))
        <= 4 * n /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) R /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
        2 * n /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) R = 2 /\
        (!k. k < 2 * n
             ==> ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P k =
                   R)) /\
        1 <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group
            prod_group (integer_mod_group 2) (integer_mod_group (2 * n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:(real#real)option) IN
    group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
    (R:(real#real)option) IN
    group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P k =
          (R:(real#real)option))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`; `k:num`]
      GROUP_POW_MOD_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN
    UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`; `R:(real#real)option`; `n:num`]
    SXC_BICYCLIC_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_id(ec_group(rational_field,a1,a2,a3,a4,a6)) =
                    NONE`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_element_order
                     (ec_group(rational_field,a1,a2,a3,a4,a6)) R = 2`)) THEN
      ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER];
      UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `s:(real#real)option->bool`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `{Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
         ?k. ~(k = 0) /\
             group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q k =
             NONE} = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:(real#real)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(real#real)option`) THEN
    ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `2 * n` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EC_QTORSION_BICYCLIC THEN
  MAP_EVERY EXISTS_TAC [`P:(real#real)option`; `R:(real#real)option`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* SXC_EC_FACT_TAC proves the computational hypotheses for explicit data:    *)
(* primality, p-integrality, good reduction, a point count over F_p, points  *)
(* on the curve, element orders and "R is no multiple of P below n".         *)
(* SXC_BICYCLIC_TAC p P R then proves ec_qtorsion(...) isomorphic_group      *)
(* prod_group (integer_mod_group 2) (integer_mod_group N).                   *)
(* ------------------------------------------------------------------------- *)

let SXC_EC_FACT_TAC : tactic = fun (asl,w as gl) ->
  let has_head s tm =
    let h,_ = strip_comb tm in is_const h && fst(dest_const h) = s in
  let gtup g = snd(dest_pair(rand g)) in
  if has_head "prime" w then CONV_TAC PRIME_CONV gl
  else if has_head "rat_pint" w then
    SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] gl
  else if is_neg w && can (term_match [] `rat_pmult p 1 x`) (rand w) then
    let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,lhand(rator(rand w))))) in
    (CONV_TAC(RAND_CONV(RAND_CONV SXC_EC_DISC_CONV)) THEN
     REWRITE_TAC[MATCH_MP SXA_RAT_PMULT_NUM pth] THEN
     CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]) gl
  else if can (term_match []
     `CARD(ec_curve(integer_mod_ring p,c:int#int#int#int#int)) <= n`) w then
    (CONV_TAC(LAND_CONV SXC_MODP_CARD_CONV) THEN CONV_TAC NUM_REDUCE_CONV) gl
  else if can (term_match []
     `ec_curve(rational_field,c:real#real#real#real#real) P`) w then
    CONV_TAC SXC_EC_CURVE_CONV gl
  else if can (term_match []
     `group_element_order G (P:(real#real)option) = n`) w then
    let g = lhand(lhs w) and ptm = rand(lhs w) in
    let gth = SXC_EC_GROUP_RULE (gtup g) in
    ACCEPT_TAC(SXC_EC_ORDER_RULE gth ptm (dest_small_numeral(rhs w))) gl
  else if can (term_match []
     `!k. k < n ==> ~(group_pow G (P:(real#real)option) k = R)`) w then
    let k,bod = dest_forall w in
    let ntm = rand(lhand bod) and eq = rand(rand bod) in
    let g = lhand(rator(lhs eq)) and ptm = rand(rator(lhs eq)) in
    let gth = SXC_EC_GROUP_RULE (gtup g) in
    MATCH_ACCEPT_TAC(SXC_EC_NOT_MULTIPLE_RULE gth ptm (rhs eq)
                       (dest_small_numeral ntm)) gl
  else CONV_TAC NUM_REDUCE_CONV gl;;

let SXC_BICYCLIC_TAC p ptm rtm : tactic = fun (asl,w as gl) ->
  let tup = rand(lhand w) in
  let nn = dest_small_numeral(rand(rand(rand w))) in
  if nn mod 2 <> 0 then failwith "SXC_BICYCLIC_TAC" else
  let th0 = SPECL ([mk_small_numeral p] @ striplist dest_pair tup @
                   [ptm; rtm; mk_small_numeral(nn / 2)])
                  SXC_QTORSION_BICYCLIC_REDUCTION in
  let th1 = CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
              NUM_MULT_CONV)))) th0 in
  (MATCH_MP_TAC th1 THEN REPEAT CONJ_TAC THEN
   TRY(CONV_TAC NUM_REDUCE_CONV) THEN SXC_EC_FACT_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* The four curves.                                                          *)
(* ------------------------------------------------------------------------- *)

let MAZUR_EXAMPLE_2X2 = prove
 (`ec_qtorsion(&0,&0,&0,--(&1),&0) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 2)`,
  SXC_BICYCLIC_TAC 3 `SOME(--(&1),&0)` `SOME(&0,&0)`);;

let MAZUR_EXAMPLE_2X4 = prove
 (`ec_qtorsion(&1,&1,&1,--(&10),--(&10)) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 4)`,
  SXC_BICYCLIC_TAC 7 `SOME(--(&2),&3)` `SOME(--(&1),&0)`);;

let MAZUR_EXAMPLE_2X6 = prove
 (`ec_qtorsion(&1,&0,&1,--(&19),&26) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 6)`,
  SXC_BICYCLIC_TAC 7 `SOME(&1,&2)` `SOME(&3,--(&2))`);;

let MAZUR_EXAMPLE_2X8 = prove
 (`ec_qtorsion(&1,&0,&0,--(&1070),&7812) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 8)`,
  SXC_BICYCLIC_TAC 11 `SOME(&4,&58)` `SOME(--(&36),&18)`);;

(* ------------------------------------------------------------------------- *)
(* Every group of Mazur's list occurs, with integer coefficients.            *)
(* ------------------------------------------------------------------------- *)

let SXC_OCCUR_TAC ths : tactic = fun (asl,w as gl) ->
  let h = rand(last(conjuncts(snd(strip_exists w)))) in
  let th = find (fun th -> aconv (rand(concl th)) h) ths in
  (MAP_EVERY EXISTS_TAC (striplist dest_pair (rand(lhand(concl th)))) THEN
   REWRITE_TAC[th] THEN CONV_TAC SXC_EC_DISC_CONV THEN
   REWRITE_TAC[INTEGER_CLOSED; INTEGER_NEG]) gl;;

let MAZUR_GROUPS_OCCUR = prove
 (`!n. 1 <= n /\ n <= 10 \/ n = 12
      ==> ?a1 a2 a3 a4 a6.
            integer a1 /\ integer a2 /\ integer a3 /\ integer a4 /\
            integer a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
            ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group integer_mod_group n`,
  GEN_TAC THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`] THEN
  REWRITE_TAC[ARITH_RULE `1 <= n /\ n <= 10 <=> (n:num) < 11 /\ ~(n = 0)`] THEN
  CONV_TAC(ONCE_DEPTH_CONV SXC_LT_CASES_CONV) THEN
  REWRITE_TAC[IMP_CONJ; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`] THEN
  REPEAT CONJ_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
  SXC_OCCUR_TAC
   [MAZUR_EXAMPLE_1; MAZUR_EXAMPLE_2; MAZUR_EXAMPLE_3; MAZUR_EXAMPLE_4;
    MAZUR_EXAMPLE_5; MAZUR_EXAMPLE_6; MAZUR_EXAMPLE_7; MAZUR_EXAMPLE_8;
    MAZUR_EXAMPLE_9; MAZUR_EXAMPLE_10; MAZUR_EXAMPLE_12]);;

let MAZUR_GROUPS_OCCUR_2X = prove
 (`!n. 1 <= n /\ n <= 4
      ==> ?a1 a2 a3 a4 a6.
            integer a1 /\ integer a2 /\ integer a3 /\ integer a4 /\
            integer a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
            ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group
            prod_group (integer_mod_group 2) (integer_mod_group (2 * n))`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= n /\ n <= 4 <=> (n:num) < 5 /\ ~(n = 0)`] THEN
  CONV_TAC(ONCE_DEPTH_CONV SXC_LT_CASES_CONV) THEN
  REWRITE_TAC[IMP_CONJ; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`] THEN
  REPEAT CONJ_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SXC_OCCUR_TAC
   [MAZUR_EXAMPLE_2X2; MAZUR_EXAMPLE_2X4; MAZUR_EXAMPLE_2X6;
    MAZUR_EXAMPLE_2X8]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mazur_iface;;
type_invention_error := ellport_mazur_tie;;
