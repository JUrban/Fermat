(* ========================================================================= *)
(* Mordell-Weil for every elliptic curve over Q with a rational point of     *)
(* order 3, by descent through a 3-isogeny. This generalizes descent3.ml     *)
(* from y^2 = x^3 + k^2 to the family                                        *)
(*   E_D(a,b): y^2 = x^3 + D (a x + b)^2       (ec_fam3 D a b).              *)
(* * Normal form: a curve with a rational point of order 3 is isomorphic     *)
(*   to E_1(a,b), with the point at (0,b) (EC_RATIONAL_3TORSION_FORM).       *)
(* * The 3-isogeny ec_iso3g D a b : E_D(a,b) -> E_{-3D}(a,(27b - 4Da^3)/9)   *)
(*   (Velu) is additive (EC_ISO3G_ADD). Followed by the same construction    *)
(*   and the scaling (x,y) |-> (x/9,y/27), it is multiplication by 3         *)
(*   (EC_ISO3G_TRIPLE).                                                      *)
(* * Kummer maps: y - (ax + b) in Q*/Q*^3 on E_1 and y - sqrt(-3)(ax + c)    *)
(*   in Q(sqrt -3)*/cubes on E_{-3}. Each is multiplicative, has the image   *)
(*   of the incoming isogeny as kernel, and takes finitely many values mod   *)
(*   cubes (by unique factorization in ZZ and ZZ[omega]).                    *)
(* * MORDELL_WEIL_3_TORSION: E(Q) is finitely generated. Example: the curve  *)
(*   y^2 + xy + y = x^3 of discriminant -26 (EC_26_MORDELL_WEIL).            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/minimal.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mordell3_iface = !the_interface;;
let ellport_mordell3_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The family E_D(a,b), its 3-isogeny, the scaling map and the Kummer        *)
(* maps.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ec_fam3 = new_definition
 `ec_fam3 (D:real) a b =
        (rational_field,&0,D * a pow 2,&0,&2 * D * a * b,D * b pow 2)`;;

let ec_iso3g = define
 `(ec_iso3g (D:real) (a:real) (b:real) NONE = NONE) /\
  (ec_iso3g D a b (SOME(x:real,y:real)) =
        if x = &0 then NONE
        else SOME((x pow 3 + &4 * D * a * b * x + &4 * D * b pow 2) / x pow 2 +
                  &4 * D * a pow 2 / &3,
                  y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2) /
                  x pow 3))`;;

let ec_scale3 = define
 `(ec_scale3 NONE = NONE) /\
  (ec_scale3 (SOME(x:real,y:real)) = SOME(x / &9,y / &27))`;;

let ec_kummer3g = define
 `(ec_kummer3g (a:real) (b:real) NONE = &1) /\
  (ec_kummer3g a b (SOME(x:real,y:real)) =
        if y = a * x + b then &4 * b pow 2 else y - (a * x + b))`;;

let ec_ekummer3g = define
 `(ec_ekummer3g (a:real) (b:real) NONE = (&1,&0)) /\
  (ec_ekummer3g a b (SOME(x:real,y:real)) = (y,--(a * x + b)))`;;

let EC_FAM3_CURVE = prove
 (`!D a b x y.
        (ec_curve(ec_fam3 D a b) NONE <=> T) /\
        (ec_curve(ec_fam3 D a b) (SOME(x,y)) <=>
         rational x /\ rational y /\
         y pow 2 = x pow 3 + D * (a * x + b) pow 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_fam3; EC_CURVE_RATIONAL_SOME; ec_curve] THEN
  MATCH_MP_TAC(TAUT `(c <=> d) ==> (a /\ b /\ c <=> a /\ b /\ d)`) THEN
  REAL_ARITH_TAC);;
let EC_FAM3_DISC = prove
 (`!D a b. ec_disc(ec_fam3 D a b) =
           &16 * D pow 2 * b pow 3 * (&4 * D * a pow 3 - &27 * b)`,
  REWRITE_TAC[ec_fam3; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REAL_ARITH_TAC);;

let EC_FAM3_GROUP = prove
 (`!D a b.
        rational D /\ rational a /\ rational b /\ ~(D = &0) /\ ~(b = &0) /\
        ~(&4 * D * a pow 3 = &27 * b)
        ==> abelian_group(ec_group(ec_fam3 D a b)) /\
            group_carrier(ec_group(ec_fam3 D a b)) = ec_curve(ec_fam3 D a b) /\
            group_id(ec_group(ec_fam3 D a b)) = NONE /\
            group_inv(ec_group(ec_fam3 D a b)) = ec_neg(ec_fam3 D a b) /\
            group_mul(ec_group(ec_fam3 D a b)) = ec_add(ec_fam3 D a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fam3] THEN
  MATCH_MP_TAC EC_RATIONAL_GROUP THEN
  REWRITE_TAC[GSYM ec_fam3; EC_FAM3_DISC] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE; REAL_POW_EQ_0; REAL_SUB_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let EC_ISO3G_CURVE = prove
 (`!D a b P.
        rational D /\ rational a /\ rational b /\ ec_curve(ec_fam3 D a b) P
        ==> ec_curve(ec_fam3 (--(&3) * D) a
                      ((&27 * b - &4 * D * a pow 3) / &9))
                    (ec_iso3g D a b P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_iso3g; EC_FAM3_CURVE] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[EC_FAM3_CURVE] THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC; RATIONAL_TAC;
    UNDISCH_TAC `y pow 2 = x pow 3 + D * (a * x + b) pow 2` THEN
    UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD]);;

let EC_SCALE3_CURVE = prove
 (`!D a b P.
        ec_curve(ec_fam3 (&9 * D) a (&9 * b)) P
        ==> ec_curve(ec_fam3 D a b) (ec_scale3 P)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_scale3;
              EC_FAM3_CURVE] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC; RATIONAL_TAC;
    UNDISCH_TAC `y pow 2 = x pow 3 + (&9 * D) * (a * x + &9 * b) pow 2` THEN
    CONV_TAC REAL_FIELD]);;

let EC_FAM3_TWICE = prove
 (`!D a b.
        ec_fam3 (--(&3) * (--(&3) * D)) a
         ((&27 * ((&27 * b - &4 * D * a pow 3) / &9) -
           &4 * (--(&3) * D) * a pow 3) / &9) =
        ec_fam3 (&9 * D) a (&9 * b)`,
  REWRITE_TAC[ec_fam3; PAIR_EQ] THEN CONV_TAC REAL_RING);;
(* ------------------------------------------------------------------------- *)
(* The normal form of a curve with a rational point of order 3.              *)
(* ------------------------------------------------------------------------- *)

let EC_FAM3_FLEX = prove
 (`!A2 A4 A6 b.
        rational A2 /\ rational A4 /\ rational A6 /\ rational b /\
        ~(b = &0) /\ ~(ec_disc(rational_field,&0,A2,&0,A4,A6) = &0) /\
        b pow 2 = A6 /\
        group_pow (ec_group(rational_field,&0,A2,&0,A4,A6)) (SOME(&0,b)) 3 =
        NONE
        ==> (rational_field,&0,A2,&0,A4,A6) = ec_fam3 (&1) (A4 / (&2 * b)) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `A2:real`; `&0`; `A4:real`; `A6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(rational_field,&0,A2,&0,A4,A6) (SOME(&0,b))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EC_CURVE_RATIONAL_SOME; RATIONAL_NUM] THEN
    UNDISCH_TAC `b pow 2 = A6` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `group_pow (ec_group(rational_field,&0,A2,&0,A4,A6))
                 (SOME(&0,b)) 3 = NONE` THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`ec_group(rational_field,&0,A2,&0,A4,A6)`;
     `SOME(&0,b):(real#real)option`] GROUP_POW_3)) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
  ASM_REWRITE_TAC[REAL_ARITH `b + b + &0 * &0 + &0 = &0 <=> b = &0`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [ALL_TAC;
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[option_DISTINCT]] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_conj(concl th))) THEN
  REWRITE_TAC[NOPAIR_RATIONAL_DIV] THEN
  SUBGOAL_THEN `rational(&2 * b + &0 * &0 + &0)` (fun th -> REWRITE_TAC[th])
  THENL [RATIONAL_TAC; ALL_TAC] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS] THEN
  REWRITE_TAC[ec_fam3; PAIR_EQ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `b pow 2 = A6` THEN UNDISCH_TAC `~(b = &0)` THEN
  CONV_TAC REAL_FIELD);;

let EC_RATIONAL_3TORSION_FORM = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P /\ ~(P = NONE) /\
        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3 = NONE
        ==> ?a b. rational a /\ rational b /\ ~(b = &0) /\
                  ~(&4 * a pow 3 = &27 * b) /\
                  ec_group(rational_field,a1,a2,a3,a4,a6) isomorphic_group
                  ec_group(ec_fam3 (&1) a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `P:(real#real)option` (cases "option")) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:real` (X_CHOOSE_THEN `y0:real`
    SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EC_CURVE_RATIONAL_SOME]) THEN
  SUBGOAL_THEN `rational x0 /\ rational y0 /\ rational(--(a1 / &2)) /\
                rational(--((a1 * x0 + a3) / &2))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RATIONAL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `&1`; `x0:real`; `--(a1 / &2)`;
                 `--((a1 * x0 + a3) / &2)`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
               RATIONAL_FIELD_CLAUSES; RATIONAL_NUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&1`; `x0:real`; `--(a1 / &2)`; `--((a1 * x0 + a3) / &2)`]
    EC_COV_RATIONAL) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `A2:real`
   (X_CHOOSE_THEN `B3:real` (X_CHOOSE_THEN `A4:real`
    (X_CHOOSE_THEN `A6:real` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `B1 = &0 /\ B3 = &0` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (term_match [] `ec_cov x y = z:(real ring#real#real#real#real#real)`)
      (concl th))) THEN
    REWRITE_TAC[ec_cov; PAIR_EQ; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_NUM; REAL_POW_ONE; REAL_DIV_1] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `B1 = &0`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `B3 = &0`)) THEN
  ABBREV_TAC `b = (&2 * y0 + a1 * x0 + a3) / &2` THEN
  SUBGOAL_THEN
   `ec_cov_point rational_field (&1,x0,--(a1 / &2),--((a1 * x0 + a3) / &2))
      (SOME(x0,y0)) = SOME(&0,b)`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_NUM; REAL_POW_ONE; REAL_DIV_1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPECL [`SOME(x0:real,y0:real)`; `3`]) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME; ec_cov_point] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,&0,A2,&0,A4,A6) = &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `x0:real`; `--(a1 / &2)`;
                   `--((a1 * x0 + a3) / &2)`] EC_COV_DISC_1) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                RATIONAL_FIELD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rational b /\ b pow 2 = A6` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `&1`; `x0:real`; `--(a1 / &2)`;
                   `--((a1 * x0 + a3) / &2)`; `SOME(x0:real,y0:real)`]
      EC_COV_CURVE) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                RATIONAL_FIELD_CLAUSES; RATIONAL_NUM] THEN
    ASM_REWRITE_TAC[EC_CURVE_RATIONAL_SOME; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID; REAL_ADD_LID;
                REAL_POW_ZERO; ARITH_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(rational_field,&0,A2,&0,A4,A6) (SOME(&0,b))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EC_CURVE_RATIONAL_SOME; RATIONAL_NUM] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID; REAL_ADD_LID;
                REAL_POW_ZERO; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `group_pow (ec_group (rational_field,&0,A2,&0,A4,A6))
                   (SOME (&0,&0)) 3 = NONE` THEN
    MP_TAC(SPECL [`&0`; `A2:real`; `&0`; `A4:real`; `A6:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`ec_group(rational_field,&0,A2,&0,A4,A6)`;
       `SOME(&0,&0):(real#real)option`] GROUP_POW_3)) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
    REWRITE_TAC[REAL_ARITH `&0 + &0 + &0 * &0 + &0 = &0`] THEN
    REWRITE_TAC[ec_add; option_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A2:real`; `A4:real`; `A6:real`; `b:real`] EC_FAM3_FLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`A4 / (&2 * b)`; `b:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    UNDISCH_TAC `~(ec_disc(rational_field,&0,A2,&0,A4,A6) = &0)` THEN
    ASM_REWRITE_TAC[EC_FAM3_DISC] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_SUB_0; DE_MORGAN_THM] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN
    REWRITE_TAC[REAL_MUL_LID] THEN SIMP_TAC[];
    REWRITE_TAC[isomorphic_group] THEN
    EXISTS_TAC `ec_cov_point rational_field
                 (&1,x0,--(a1 / &2),--((a1 * x0 + a3) / &2))` THEN
    UNDISCH_TAC
     `group_isomorphism
       (ec_group (rational_field,a1,a2,a3,a4,a6),
        ec_group (ec_cov (rational_field,a1,a2,a3,a4,a6)
                  (&1,x0,--(a1 / &2),--((a1 * x0 + a3) / &2))))
       (ec_cov_point rational_field
         (&1,x0,--(a1 / &2),--((a1 * x0 + a3) / &2)))` THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Scaling: E_D(a,b) is isomorphic to E_D(la,l^3 b), and the Kummer maps     *)
(* change by cubes; the scaling (x/9,y/27) as a change of variables.         *)
(* ------------------------------------------------------------------------- *)

let EC_FAM3_SCALE = prove
 (`!D a b l.
        rational D /\ rational a /\ rational b /\ rational l /\ ~(l = &0)
        ==> ec_cov(ec_fam3 D a b) (inv l,&0,&0,&0) =
            ec_fam3 D (l * a) (l pow 3 * b) /\
            !x y. ec_cov_point rational_field (inv l,&0,&0,&0) (SOME(x,y)) =
                  SOME(l pow 2 * x,l pow 3 * y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_fam3; ec_cov; ec_cov_point; PAIR_EQ; option_INJ;
              RATIONAL_FIELD_CLAUSES] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY GEN_TAC THEN
  TRY CONJ_TAC THEN UNDISCH_TAC `~(l = &0)` THEN CONV_TAC REAL_FIELD);;

let EC_FAM3_SCALE_ISOMORPHIC = prove
 (`!D a b l.
        rational D /\ rational a /\ rational b /\ rational l /\ ~(l = &0)
        ==> ec_group(ec_fam3 D a b) isomorphic_group
            ec_group(ec_fam3 D (l * a) (l pow 3 * b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`] EC_FAM3_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  REWRITE_TAC[ec_fam3] THEN MATCH_MP_TAC EC_COV_ISOMORPHIC_GROUP THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
               RATIONAL_FIELD_CLAUSES; REAL_INV_EQ_0]);;

let FAM3_KUMMER_SCALE = prove
 (`!a b l x y.
        rational l /\ ~(l = &0)
        ==> ?c. rational c /\ ~(c = &0) /\
                ec_kummer3g (l * a) (l pow 3 * b)
                  (SOME(l pow 2 * x,l pow 3 * y)) =
                ec_kummer3g a b (SOME(x,y)) * c pow 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_kummer3g] THEN
  SUBGOAL_THEN `l pow 3 * y = (l * a) * (l pow 2 * x) + l pow 3 * b <=>
                y = a * x + b`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `~(l = &0) ==> (l pow 3 * y = (l * a) * (l pow 2 * x) + l pow 3 * b <=>
                     y = a * x + b)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [EXISTS_TAC `l pow 2`; EXISTS_TAC `l:real`] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0] THEN CONV_TAC REAL_RING);;

let FAM3_EKUMMER_SCALE = prove
 (`!a c l x y.
        ec_ekummer3g (l * a) (l pow 3 * c) (SOME(l pow 2 * x,l pow 3 * y)) =
        ring_mul eisk_field (ring_pow eisk_field (l,&0) 3)
                 (ec_ekummer3g a c (SOME(x,y)))`,
  REWRITE_TAC[ec_ekummer3g; EISK_FIELD; eisk_mul; eisk_cube; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC REAL_RING);;

let EC_SCALE3_COV = prove
 (`!D a b. ec_cov(ec_fam3 (&9 * D) a (&9 * b)) (&3,&0,&0,&0) = ec_fam3 D a b /\
           !P. ec_scale3 P = ec_cov_point rational_field (&3,&0,&0,&0) P`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_fam3; ec_cov; PAIR_EQ; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT CONJ_TAC THEN CONV_TAC REAL_RING;
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_scale3; ec_cov_point;
                RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC REAL_FIELD]);;

let EC_SCALE3_ADD = prove
 (`!D a b P Q.
        rational D /\ rational a /\ rational b /\
        ec_curve(ec_fam3 (&9 * D) a (&9 * b)) P /\
        ec_curve(ec_fam3 (&9 * D) a (&9 * b)) Q
        ==> ec_scale3(ec_add(ec_fam3 (&9 * D) a (&9 * b)) P Q) =
            ec_add(ec_fam3 D a b) (ec_scale3 P) (ec_scale3 Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EC_SCALE3_COV] THEN
  SUBST1_TAC(SYM(CONJUNCT1(SPECL [`D:real`; `a:real`; `b:real`]
    EC_SCALE3_COV))) THEN
  UNDISCH_TAC `ec_curve(ec_fam3 (&9 * D) a (&9 * b)) P` THEN
  UNDISCH_TAC `ec_curve(ec_fam3 (&9 * D) a (&9 * b)) Q` THEN
  REWRITE_TAC[ec_fam3] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC EC_COV_ADD THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
              RATIONAL_FIELD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RATIONAL_TAC);;
(* ------------------------------------------------------------------------- *)
(* The isogeny is additive (helper package).                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The 3-isogeny ec_iso3g D a b from y^2 = x^3 + D (a x + b)^2 to the curve  *)
(* with D' = -3 D and b' = (27 b - 4 D a^3) / 9 is additive. As for          *)
(* EC_ISOG3_ADD (the case a = 0): a line y = l x + nu meets the curve at     *)
(* x1, x2, x3 with symmetric functions l^2 - D a^2, 2 D a b - 2 l nu and     *)
(* nu^2 - D b^2. If no xi is zero the images lie on the line Y = L X + M,    *)
(* where e = nu^2 - D b^2, e L = l nu^2 + 3 D b^2 l - 4 D a b nu and         *)
(* 3 e M = 3 nu^3 - 27 D b^2 nu - 12 D b^2 l^3 + 12 D a b l^2 nu             *)
(*         - 4 D a^2 l nu^2 + 4 D^2 a^3 b nu,                                *)
(* and the Xi have the right first two symmetric functions; if one xi is     *)
(* zero (a kernel point) the other two images are opposite.                  *)
(* ------------------------------------------------------------------------- *)

let ISO3GADD_FAM3_ADD = prove
 (`!D a b x1 y1 x2 y2.
        rational D /\ rational a /\ rational b /\
        rational x1 /\ rational y1 /\ rational x2 /\ rational y2
        ==> ec_add(ec_fam3 D a b) (SOME(x1,y1)) (SOME(x2,y2)) =
            if x1 = x2 /\ y1 + y2 = &0 then NONE
            else let l = if x1 = x2
                         then (&3 * x1 pow 2 + &2 * D * a pow 2 * x1 +
                               &2 * D * a * b) / (&2 * y1)
                         else (y2 - y1) / (x2 - x1) in
                 SOME(l pow 2 - D * a pow 2 - (x1 + x2),
                      --(l * (l pow 2 - D * a pow 2 - (x1 + x2) - x1) +
                         y1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_fam3; ec_add; RATIONAL_FIELD_CLAUSES] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_ADD_LID] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RATIONAL_FIELD_OPS; REAL_MUL_RZERO; REAL_ADD_RID;
              REAL_SUB_RZERO; REAL_MUL_LZERO] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN CONV_TAC REAL_RING);;

let ISO3GADD_FAM3_NONE = prove
 (`!D a b P. ec_add(ec_fam3 D a b) NONE P = P /\
             ec_add(ec_fam3 D a b) P NONE = P`,
  REWRITE_TAC[ec_fam3; ec_add]);;

let ISO3GADD_FAM3_NEG = prove
 (`!D a b x1 y1 x2 y2.
        x1 = x2 /\ y1 + y2 = &0
        ==> ec_add(ec_fam3 D a b) (SOME(x1,y1)) (SOME(x2,y2)) = NONE`,
  SIMP_TAC[ec_fam3; ec_add; RATIONAL_FIELD_CLAUSES; REAL_MUL_LZERO;
           REAL_ADD_RID]);;

let ISO3GADD_TARGET = prove
 (`!D a b.
        rational D /\ rational a /\ rational b /\
        ~(D = &0) /\ ~(b = &0) /\ ~(&4 * D * a pow 3 = &27 * b)
        ==> rational(--(&3) * D) /\
            rational((&27 * b - &4 * D * a pow 3) / &9) /\
            ~(--(&3) * D = &0) /\
            ~((&27 * b - &4 * D * a pow 3) / &9 = &0) /\
            ~(&4 * (--(&3) * D) * a pow 3 =
              &27 * ((&27 * b - &4 * D * a pow 3) / &9))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [RATIONAL_TAC; RATIONAL_TAC; ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `~(&4 * D * a pow 3 = &27 * b)` THEN CONV_TAC REAL_RING;
    UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_RING]);;

let ISO3GADD_EC_ADD = prove
 (`!D a b x1 y1 x2 y2 x3 y3 l n.
        rational D /\ rational a /\ rational b /\
        ~(D = &0) /\ ~(b = &0) /\ ~(&4 * D * a pow 3 = &27 * b) /\
        rational x1 /\ rational y1 /\ rational x2 /\ rational y2 /\
        rational x3 /\ rational l /\ rational n /\
        y1 pow 2 = x1 pow 3 + D * (a * x1 + b) pow 2 /\
        y2 pow 2 = x2 pow 3 + D * (a * x2 + b) pow 2 /\
        y1 = l * x1 + n /\ y2 = l * x2 + n /\
        x1 + x2 + x3 = l pow 2 - D * a pow 2 /\
        x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * n /\
        y3 = --(l * x3 + n)
        ==> ec_add(ec_fam3 D a b) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(x3,y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `D * a pow 2`; `&2 * D * a * b`;
                 `D * b pow 2`; `x1:real`; `y1:real`; `x2:real`; `y2:real`;
                 `x3:real`; `y3:real`; `l:real`; `n:real`]
    EC_ADD_COLLINEAR) THEN
  REWRITE_TAC[ec_nonsingular] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REWRITE_TAC[GSYM ec_fam3; EC_FAM3_DISC; EC_FAM3_CURVE;
              FIELD_RATIONAL_FIELD; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY RATIONAL_TAC THEN
  TRY(ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_SUB_0;
                      REAL_OF_NUM_EQ; ARITH_EQ] THEN NO_TAC) THEN
  ASM_REAL_ARITH_TAC);;

let ISO3GADD_CHORD = prove
 (`!D a b x1 y1 x2 y2 l nu x3.
        y1 pow 2 = x1 pow 3 + D * (a * x1 + b) pow 2 /\
        y2 pow 2 = x2 pow 3 + D * (a * x2 + b) pow 2 /\
        ~(x1 = x2) /\ l * (x2 - x1) = y2 - y1 /\ nu = y1 - l * x1 /\
        x3 = l pow 2 - D * a pow 2 - (x1 + x2)
        ==> x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu /\
            x1 * x2 * x3 = nu pow 2 - D * b pow 2`,
  CONV_TAC REAL_RING);;

let ISO3GADD_TANGENT = prove
 (`!D a b x1 y1 l nu x3.
        y1 pow 2 = x1 pow 3 + D * (a * x1 + b) pow 2 /\
        l * (&2 * y1) =
        &3 * x1 pow 2 + &2 * D * a pow 2 * x1 + &2 * D * a * b /\
        nu = y1 - l * x1 /\ x3 = l pow 2 - D * a pow 2 - (x1 + x1)
        ==> x1 * x1 + x1 * x3 + x1 * x3 = &2 * D * a * b - &2 * l * nu /\
            x1 * x1 * x3 = nu pow 2 - D * b pow 2`,
  CONV_TAC REAL_RING);;

let ISO3GADD_KERNEL = prove
 (`!D a b l nu x1 y1 x2 y2 X1 Y1 X2 Y2.
        ~(x1 = &0) /\ ~(x2 = &0) /\
        x1 + x2 = l pow 2 - D * a pow 2 /\
        x1 * x2 = &2 * D * a * b - &2 * l * nu /\ nu pow 2 = D * b pow 2 /\
        y1 = l * x1 + nu /\ y2 = l * x2 + nu /\
        &3 * X1 * x1 pow 2 =
        &3 * x1 pow 3 + &4 * D * a pow 2 * x1 pow 2 +
        &12 * D * a * b * x1 + &12 * D * b pow 2 /\
        Y1 * x1 pow 3 =
        y1 * (x1 pow 3 - &4 * D * a * b * x1 - &8 * D * b pow 2) /\
        &3 * X2 * x2 pow 2 =
        &3 * x2 pow 3 + &4 * D * a pow 2 * x2 pow 2 +
        &12 * D * a * b * x2 + &12 * D * b pow 2 /\
        Y2 * x2 pow 3 =
        y2 * (x2 pow 3 - &4 * D * a * b * x2 - &8 * D * b pow 2)
        ==> X1 = X2 /\ Y1 + Y2 = &0`,
  CONV_TAC REAL_RING);;

let ISO3GADD_IMAGE_LINE = prove
 (`!D a b l nu x y X Y L M.
        ~(x = &0) /\ ~(nu pow 2 - D * b pow 2 = &0) /\
        y = l * x + nu /\ y pow 2 = x pow 3 + D * (a * x + b) pow 2 /\
        &3 * X * x pow 2 =
        &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 +
        &12 * D * a * b * x + &12 * D * b pow 2 /\
        Y * x pow 3 = y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2) /\
        L * (nu pow 2 - D * b pow 2) =
        l * nu pow 2 + &3 * D * b pow 2 * l - &4 * D * a * b * nu /\
        &3 * M * (nu pow 2 - D * b pow 2) =
        &3 * nu pow 3 - &27 * D * b pow 2 * nu - &12 * D * b pow 2 * l pow 3 +
        &12 * D * a * b * l pow 2 * nu - &4 * D * a pow 2 * l * nu pow 2 +
        &4 * D pow 2 * a pow 3 * b * nu
        ==> Y = L * X + M`,
  CONV_TAC REAL_RING);;

let ISO3GADD_SYM_X = prove
 (`!D a b x1 x2 x3 X1 X2 X3 s1 s2 s3.
        &3 * X1 * x1 pow 2 =
        &3 * x1 pow 3 + &4 * D * a pow 2 * x1 pow 2 +
        &12 * D * a * b * x1 + &12 * D * b pow 2 /\
        &3 * X2 * x2 pow 2 =
        &3 * x2 pow 3 + &4 * D * a pow 2 * x2 pow 2 +
        &12 * D * a * b * x2 + &12 * D * b pow 2 /\
        &3 * X3 * x3 pow 2 =
        &3 * x3 pow 3 + &4 * D * a pow 2 * x3 pow 2 +
        &12 * D * a * b * x3 + &12 * D * b pow 2 /\
        x1 + x2 + x3 = s1 /\ x1 * x2 + x1 * x3 + x2 * x3 = s2 /\
        x1 * x2 * x3 = s3
        ==> &3 * (X1 + X2 + X3) * s3 pow 2 =
            &3 * s1 * s3 pow 2 + &12 * D * a pow 2 * s3 pow 2 +
            &12 * D * a * b * s2 * s3 + &12 * D * b pow 2 * s2 pow 2 -
            &24 * D * b pow 2 * s1 * s3 /\
            &9 * (X1 * X2 + X1 * X3 + X2 * X3) * s3 pow 2 =
            &9 * s2 * s3 pow 2 + &24 * D * a pow 2 * s1 * s3 pow 2 +
            &36 * D * a * b * s1 * s2 * s3 +
            &36 * D * b pow 2 * s1 * s2 pow 2 -
            &72 * D * b pow 2 * s1 pow 2 * s3 +
            (&48 * D pow 2 * a pow 4 - &108 * D * a * b) * s3 pow 2 +
            (&96 * D pow 2 * a pow 3 * b - &36 * D * b pow 2) * s2 * s3 +
            &144 * D pow 2 * a * b pow 3 * s1 * s2 -
            &48 * D pow 2 * a pow 2 * b pow 2 * s1 * s3 +
            &96 * D pow 2 * a pow 2 * b pow 2 * s2 pow 2 +
            &144 * D pow 2 * b pow 4 * s1 pow 2 -
            &288 * D pow 2 * b pow 4 * s2 -
            &432 * D pow 2 * a * b pow 3 * s3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(&3 * X1 * x1 pow 2) * (x2 * x3) pow 2 +
      (&3 * X2 * x2 pow 2) * (x1 * x3) pow 2 +
      (&3 * X3 * x3 pow 2) * (x1 * x2) pow 2`;
    TRANS_TAC EQ_TRANS
     `(&3 * X1 * x1 pow 2) * (&3 * X2 * x2 pow 2) * x3 pow 2 +
      (&3 * X1 * x1 pow 2) * (&3 * X3 * x3 pow 2) * x2 pow 2 +
      (&3 * X2 * x2 pow 2) * (&3 * X3 * x3 pow 2) * x1 pow 2`] THEN
  (CONJ_TAC THENL [CONV_TAC REAL_RING; ASM_REWRITE_TAC[]]) THEN
  CONV_TAC REAL_RING);;

let ISO3GADD_IMAGE_SUM = prove
 (`!D a b l nu x1 x2 x3 X1 X2 X3 L M.
        x1 + x2 + x3 = l pow 2 - D * a pow 2 /\
        x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu /\
        x1 * x2 * x3 = nu pow 2 - D * b pow 2 /\
        ~(nu pow 2 - D * b pow 2 = &0) /\
        &3 * X1 * x1 pow 2 =
        &3 * x1 pow 3 + &4 * D * a pow 2 * x1 pow 2 +
        &12 * D * a * b * x1 + &12 * D * b pow 2 /\
        &3 * X2 * x2 pow 2 =
        &3 * x2 pow 3 + &4 * D * a pow 2 * x2 pow 2 +
        &12 * D * a * b * x2 + &12 * D * b pow 2 /\
        &3 * X3 * x3 pow 2 =
        &3 * x3 pow 3 + &4 * D * a pow 2 * x3 pow 2 +
        &12 * D * a * b * x3 + &12 * D * b pow 2 /\
        L * (nu pow 2 - D * b pow 2) =
        l * nu pow 2 + &3 * D * b pow 2 * l - &4 * D * a * b * nu /\
        &3 * M * (nu pow 2 - D * b pow 2) =
        &3 * nu pow 3 - &27 * D * b pow 2 * nu - &12 * D * b pow 2 * l pow 3 +
        &12 * D * a * b * l pow 2 * nu - &4 * D * a pow 2 * l * nu pow 2 +
        &4 * D pow 2 * a pow 3 * b * nu
        ==> X1 + X2 + X3 = L pow 2 - (--(&3) * D) * a pow 2 /\
            X1 * X2 + X1 * X3 + X2 * X3 =
            &2 * (--(&3) * D) * a * ((&27 * b - &4 * D * a pow 3) / &9) -
            &2 * L * M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x1:real`; `x2:real`;
                `x3:real`; `X1:real`; `X2:real`; `X3:real`;
                `l pow 2 - D * a pow 2`; `&2 * D * a * b - &2 * l * nu`;
                `nu pow 2 - D * b pow 2`] ISO3GADD_SYM_X) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `!u v e. ~(e = &0) /\ &3 * u * e pow 2 = &3 * v * e pow 2 ==> u = v`);
    MATCH_MP_TAC(REAL_FIELD
     `!u v e. ~(e = &0) /\ &9 * u * e pow 2 = &9 * v * e pow 2 ==> u = v`)]
  THEN EXISTS_TAC `nu pow 2 - D * b pow 2` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`L * (nu pow 2 - D * b pow 2) =
     l * nu pow 2 + &3 * D * b pow 2 * l - &4 * D * a * b * nu`;
    `&3 * M * (nu pow 2 - D * b pow 2) =
     &3 * nu pow 3 - &27 * D * b pow 2 * nu - &12 * D * b pow 2 * l pow 3 +
     &12 * D * a * b * l pow 2 * nu - &4 * D * a pow 2 * l * nu pow 2 +
     &4 * D pow 2 * a pow 3 * b * nu`] THEN
  CONV_TAC REAL_RING);;

let ISO3GADD_XY = prove
 (`!D a b x y X Y.
        ~(x = &0) /\
        (x pow 3 + &4 * D * a * b * x + &4 * D * b pow 2) / x pow 2 +
        &4 * D * a pow 2 / &3 = X /\
        y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2) / x pow 3 = Y
        ==> &3 * X * x pow 2 =
            &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 +
            &12 * D * a * b * x + &12 * D * b pow 2 /\
            Y * x pow 3 =
            y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD);;

let ISO3GADD_COLLINEAR = prove
 (`!D a b x1 y1 x2 y2 x3 y3 l nu.
        rational D /\ rational a /\ rational b /\
        ~(D = &0) /\ ~(b = &0) /\ ~(&4 * D * a pow 3 = &27 * b) /\
        rational x1 /\ rational y1 /\ rational x2 /\ rational y2 /\
        rational l /\ rational nu /\
        y1 pow 2 = x1 pow 3 + D * (a * x1 + b) pow 2 /\
        y2 pow 2 = x2 pow 3 + D * (a * x2 + b) pow 2 /\
        y1 = l * x1 + nu /\ y2 = l * x2 + nu /\ --y3 = l * x3 + nu /\
        x1 + x2 + x3 = l pow 2 - D * a pow 2 /\
        x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu /\
        x1 * x2 * x3 = nu pow 2 - D * b pow 2
        ==> ec_iso3g D a b (SOME(x3,y3)) =
            ec_add(ec_fam3 (--(&3) * D) a ((&27 * b - &4 * D * a pow 3) / &9))
             (ec_iso3g D a b (SOME(x1,y1))) (ec_iso3g D a b (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational x3` ASSUME_TAC THENL
   [SUBGOAL_THEN `x3 = l pow 2 - D * a pow 2 - x1 - x2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; RATIONAL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `rational y3` ASSUME_TAC THENL
   [SUBGOAL_THEN `y3 = --(l * x3 + nu)` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; RATIONAL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(--y3) pow 2 = x3 pow 3 + D * (a * x3 + b) pow 2 /\
    y3 pow 2 = x3 pow 3 + D * (a * x3 + b) pow 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`--y3 = l * x3 + nu`; `x1 + x2 + x3 = l pow 2 - D * a pow 2`;
      `x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu`;
      `x1 * x2 * x3 = nu pow 2 - D * b pow 2`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check ((=) t o concl)))
   [`y1 = l * x1 + nu`; `y2 = l * x2 + nu`; `--y3 = l * x3 + nu`] THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`] ISO3GADD_TARGET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `SOME(x1:real,y1:real)`]
    EC_ISO3G_CURVE) THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `SOME(x2:real,y2:real)`]
    EC_ISO3G_CURVE) THEN
  ASM_REWRITE_TAC[EC_FAM3_CURVE] THEN REWRITE_TAC[ec_iso3g] THEN
  ABBREV_TAC `X1 = (x1 pow 3 + &4 * D * a * b * x1 + &4 * D * b pow 2) /
                   x1 pow 2 + &4 * D * a pow 2 / &3` THEN
  ABBREV_TAC `Y1 = y1 * (x1 pow 3 - &4 * D * a * b * x1 - &8 * D * b pow 2) /
                   x1 pow 3` THEN
  ABBREV_TAC `X2 = (x2 pow 3 + &4 * D * a * b * x2 + &4 * D * b pow 2) /
                   x2 pow 2 + &4 * D * a pow 2 / &3` THEN
  ABBREV_TAC `Y2 = y2 * (x2 pow 3 - &4 * D * a * b * x2 - &8 * D * b pow 2) /
                   x2 pow 3` THEN
  ABBREV_TAC `X3 = (x3 pow 3 + &4 * D * a * b * x3 + &4 * D * b pow 2) /
                   x3 pow 2 + &4 * D * a pow 2 / &3` THEN
  ABBREV_TAC `Y3 = y3 * (x3 pow 3 - &4 * D * a * b * x3 - &8 * D * b pow 2) /
                   x3 pow 3` THEN
  ASM_CASES_TAC `x1 = &0` THEN ASM_CASES_TAC `x2 = &0` THEN
  ASM_REWRITE_TAC[EC_FAM3_CURVE] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `x3 = &0` (fun th -> REWRITE_TAC[th; ISO3GADD_FAM3_NONE]) THEN
    MAP_EVERY UNDISCH_TAC
     [`~(D = &0)`; `~(b = &0)`; `x1 = &0`; `x2 = &0`;
      `x1 + x2 + x3 = l pow 2 - D * a pow 2`;
      `x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu`;
      `x1 * x2 * x3 = nu pow 2 - D * b pow 2`] THEN
    CONV_TAC REAL_RING;
    SUBGOAL_THEN
     `x2 + x3 = l pow 2 - D * a pow 2 /\
      x2 * x3 = &2 * D * a * b - &2 * l * nu /\ nu pow 2 = D * b pow 2`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x1 = &0`; `x1 + x2 + x3 = l pow 2 - D * a pow 2`;
        `x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu`;
        `x1 * x2 * x3 = nu pow 2 - D * b pow 2`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x3 = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x2 = &0)` THEN REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(D = &0)`; `~(b = &0)`; `x3 = &0`;
        `x2 + x3 = l pow 2 - D * a pow 2`;
        `x2 * x3 = &2 * D * a * b - &2 * l * nu`;
        `nu pow 2 = D * b pow 2`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[ISO3GADD_FAM3_NONE; ASSUME `~(x3 = &0)`] THEN
    MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x2:real`; `y2:real`;
                  `X2:real`; `Y2:real`] ISO3GADD_XY) THEN
    MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x3:real`; `y3:real`;
                  `X3:real`; `Y3:real`] ISO3GADD_XY) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`; `nu:real`;
                  `x2:real`; `y2:real`; `x3:real`; `--y3`; `X2:real`;
                  `Y2:real`; `X3:real`; `--Y3`] ISO3GADD_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `x1 + x3 = l pow 2 - D * a pow 2 /\
      x1 * x3 = &2 * D * a * b - &2 * l * nu /\ nu pow 2 = D * b pow 2`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x2 = &0`; `x1 + x2 + x3 = l pow 2 - D * a pow 2`;
        `x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu`;
        `x1 * x2 * x3 = nu pow 2 - D * b pow 2`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x3 = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x1 = &0)` THEN REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(D = &0)`; `~(b = &0)`; `x3 = &0`;
        `x1 + x3 = l pow 2 - D * a pow 2`;
        `x1 * x3 = &2 * D * a * b - &2 * l * nu`;
        `nu pow 2 = D * b pow 2`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[ISO3GADD_FAM3_NONE; ASSUME `~(x3 = &0)`] THEN
    MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x1:real`; `y1:real`;
                  `X1:real`; `Y1:real`] ISO3GADD_XY) THEN
    MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x3:real`; `y3:real`;
                  `X3:real`; `Y3:real`] ISO3GADD_XY) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`; `nu:real`;
                  `x1:real`; `y1:real`; `x3:real`; `--y3`; `X1:real`;
                  `Y1:real`; `X3:real`; `--Y3`] ISO3GADD_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x1:real`; `y1:real`;
                `X1:real`; `Y1:real`] ISO3GADD_XY) THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x2:real`; `y2:real`;
                `X2:real`; `Y2:real`] ISO3GADD_XY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x3 = &0` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`; `nu:real`;
                  `x1:real`; `y1:real`; `x2:real`; `y2:real`; `X1:real`;
                  `Y1:real`; `X2:real`; `Y2:real`] ISO3GADD_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x3 = &0`; `x1 + x2 + x3 = l pow 2 - D * a pow 2`;
        `x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu`;
        `x1 * x2 * x3 = nu pow 2 - D * b pow 2`] THEN
      CONV_TAC REAL_RING;
      STRIP_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISO3GADD_FAM3_NEG THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x3:real`; `y3:real`;
                `X3:real`; `Y3:real`] ISO3GADD_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `--Y3 * x3 pow 3 =
    --y3 * (x3 pow 3 - &4 * D * a * b * x3 - &8 * D * b pow 2)`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(nu pow 2 - D * b pow 2 = &0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `nu pow 2 - D * b pow 2 = x1 * x2 * x3` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[REAL_ENTIRE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `L = (l * nu pow 2 + &3 * D * b pow 2 * l - &4 * D * a * b * nu) /
        (nu pow 2 - D * b pow 2)` THEN
  ABBREV_TAC
   `M = (&3 * nu pow 3 - &27 * D * b pow 2 * nu -
         &12 * D * b pow 2 * l pow 3 + &12 * D * a * b * l pow 2 * nu -
         &4 * D * a pow 2 * l * nu pow 2 + &4 * D pow 2 * a pow 3 * b * nu) /
        (&3 * (nu pow 2 - D * b pow 2))` THEN
  SUBGOAL_THEN
   `L * (nu pow 2 - D * b pow 2) =
    l * nu pow 2 + &3 * D * b pow 2 * l - &4 * D * a * b * nu /\
    &3 * M * (nu pow 2 - D * b pow 2) =
    &3 * nu pow 3 - &27 * D * b pow 2 * nu - &12 * D * b pow 2 * l pow 3 +
    &12 * D * a * b * l pow 2 * nu - &4 * D * a pow 2 * l * nu pow 2 +
    &4 * D pow 2 * a pow 3 * b * nu`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "M"] THEN
    UNDISCH_TAC `~(nu pow 2 - D * b pow 2 = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `rational L /\ rational M /\ rational X3` STRIP_ASSUME_TAC
  THENL [MAP_EVERY EXPAND_TAC ["L"; "M"; "X3"] THEN RATIONAL_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`; `nu:real`;
                `x1:real`; `y1:real`; `X1:real`; `Y1:real`; `L:real`;
                `M:real`] ISO3GADD_IMAGE_LINE) THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`; `nu:real`;
                `x2:real`; `y2:real`; `X2:real`; `Y2:real`; `L:real`;
                `M:real`] ISO3GADD_IMAGE_LINE) THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`; `nu:real`;
                `x3:real`; `--y3`; `X3:real`; `--Y3`; `L:real`;
                `M:real`] ISO3GADD_IMAGE_LINE) THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `l:real`; `nu:real`;
                `x1:real`; `x2:real`; `x3:real`; `X1:real`; `X2:real`;
                `X3:real`; `L:real`; `M:real`] ISO3GADD_IMAGE_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISO3GADD_EC_ADD THEN
  MAP_EVERY EXISTS_TAC [`L:real`; `M:real`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  UNDISCH_TAC `--Y3 = L * X3 + M` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 3-isogeny is a homomorphism.                                          *)
(* ------------------------------------------------------------------------- *)

let EC_ISO3G_ADD = prove
 (`!D a b P Q.
        rational D /\ rational a /\ rational b /\
        ~(D = &0) /\ ~(b = &0) /\ ~(&4 * D * a pow 3 = &27 * b) /\
        ec_curve(ec_fam3 D a b) P /\ ec_curve(ec_fam3 D a b) Q
        ==> ec_iso3g D a b (ec_add(ec_fam3 D a b) P Q) =
            ec_add(ec_fam3 (--(&3) * D) a ((&27 * b - &4 * D * a pow 3) / &9))
                  (ec_iso3g D a b P) (ec_iso3g D a b Q)`,
  MAP_EVERY X_GEN_TAC [`D:real`; `a:real`; `b:real`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_iso3g; ISO3GADD_FAM3_NONE] THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`; `x2:real`; `y2:real`] THEN
  REWRITE_TAC[EC_FAM3_CURVE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x1:real`; `y1:real`;
                `x2:real`; `y2:real`] ISO3GADD_FAM3_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
    REWRITE_TAC[REAL_ARITH `y1 + y2 = &0 <=> y2 = --y1`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[ec_iso3g] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ISO3GADD_FAM3_NONE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISO3GADD_FAM3_NEG THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `l = if x1 = x2
                  then (&3 * x1 pow 2 + &2 * D * a pow 2 * x1 +
                        &2 * D * a * b) / (&2 * y1)
                  else (y2 - y1) / (x2 - x1)` THEN
  ABBREV_TAC `x3 = l pow 2 - D * a pow 2 - (x1 + x2)` THEN
  ABBREV_TAC `y3 = --(l * (x3 - x1) + y1)` THEN
  ABBREV_TAC `nu = y1 - l * x1` THEN
  SUBGOAL_THEN `rational l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN COND_CASES_TAC THEN RATIONAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `rational nu` ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN RATIONAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `y2 = l * x2 + nu /\
    x1 * x2 + x1 * x3 + x2 * x3 = &2 * D * a * b - &2 * l * nu /\
    x1 * x2 * x3 = nu pow 2 - D * b pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `x1:real = x2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      SUBGOAL_THEN `y2:real = y1` SUBST_ALL_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`~(y1 + y2 = &0)`; `y1 pow 2 = x2 pow 3 + D * (a * x2 + b) pow 2`;
          `y2 pow 2 = x2 pow 3 + D * (a * x2 + b) pow 2`] THEN
        CONV_TAC REAL_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `l * (&2 * y1) =
        &3 * x2 pow 2 + &2 * D * a pow 2 * x2 + &2 * D * a * b`
      ASSUME_TAC THENL
       [EXPAND_TAC "l" THEN UNDISCH_TAC `~(y1 + y1 = &0)` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x2:real`; `y1:real`;
                    `l:real`; `nu:real`; `x3:real`] ISO3GADD_TANGENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `l * (x2 - x1) = y2 - y1` ASSUME_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[ASSUME `~(x1:real = x2)`] THEN
        UNDISCH_TAC `~(x1:real = x2)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x1:real`; `y1:real`;
                    `x2:real`; `y2:real`; `l:real`; `nu:real`; `x3:real`]
        ISO3GADD_CHORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ISO3GADD_COLLINEAR THEN
  MAP_EVERY EXISTS_TAC [`l:real`; `nu:real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* The composite of the two isogenies and the scaling is multiplication      *)
(* by 3 (helper package).                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The 3-isogeny ec_iso3g followed by the isogeny of the same family in the  *)
(* other direction and the scaling ec_scale3 is multiplication by 3.         *)
(* ------------------------------------------------------------------------- *)

let ISO3GTRIPLE_KEY = prove
 (`!x y D a b l x2 X.
        y pow 2 = x pow 3 + D * (a * x + b) pow 2 /\
        l * (&2 * y) = &3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b /\
        x2 = l pow 2 - D * a pow 2 - (x + x) /\
        X * (&3 * x pow 2) =
        &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
        &12 * D * b pow 2
        ==> (x2 - x) * (&4 * y pow 2) = --(&3 * x pow 3 * X)`,
  CONV_TAC REAL_RING);;

let ISO3GTRIPLE_X3 = prove
 (`!x y D a l x2 y2 m x3.
        x2 = l pow 2 - D * a pow 2 - (x + x) /\
        y2 = --(l * (x2 - x) + y) /\
        m * (x2 - x) = y2 - y /\
        x3 = m pow 2 - D * a pow 2 - (x + x2)
        ==> x3 * (x2 - x) pow 2 =
            x * (x2 - x) pow 2 + &4 * l * y * (x2 - x) + &4 * y pow 2`,
  CONV_TAC REAL_RING);;

let ISO3GTRIPLE_XPOLY = prove
 (`!x D a b E c X.
        X * (&3 * x pow 2) =
        &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
        &12 * D * b pow 2 /\
        E = --(&3) * D /\ c = (&27 * b - &4 * D * a pow 3) / &9
        ==> x pow 6 * (&3 * X pow 3 + &4 * E * a pow 2 * X pow 2 +
                       &12 * E * a * c * X + &12 * E * c pow 2) =
            &27 * x pow 7 * X pow 2 -
            &72 * x pow 3 * (x pow 3 + D * (a * x + b) pow 2) *
            (&3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b) * X +
            &192 * (x pow 3 + D * (a * x + b) pow 2) pow 3`,
  CONV_TAC REAL_RING);;

let ISO3GTRIPLE_YPOLY = prove
 (`!x D a b E c X.
        X * (&3 * x pow 2) =
        &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
        &12 * D * b pow 2 /\
        E = --(&3) * D /\ c = (&27 * b - &4 * D * a pow 3) / &9
        ==> --(&512 * (x pow 3 + D * (a * x + b) pow 2) pow 4 -
               &96 * (&3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b) *
               (x pow 3 + D * (a * x + b) pow 2) pow 2 * (&3 * x pow 3 * X) +
               &4 * (&3 * x pow 2 + &2 * D * a pow 2 * x +
                     &2 * D * a * b) pow 2 *
               (&3 * x pow 3 * X) pow 2 +
               (&3 * x pow 3 * X) pow 3) =
            (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2) * x pow 6 *
            (X pow 3 - &4 * E * a * c * X - &8 * E * c pow 2)`,
  CONV_TAC REAL_RING);;

let ISO3GTRIPLE_X = prove
 (`!x y D a b E c l x2 x3 X.
        y pow 2 = x pow 3 + D * (a * x + b) pow 2 /\ ~(x = &0) /\
        l * (&2 * y) = &3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b /\
        (x2 - x) * (&4 * y pow 2) = --(&3 * x pow 3 * X) /\
        x3 * (x2 - x) pow 2 =
        x * (x2 - x) pow 2 + &4 * l * y * (x2 - x) + &4 * y pow 2 /\
        X * (&3 * x pow 2) =
        &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
        &12 * D * b pow 2 /\
        E = --(&3) * D /\ c = (&27 * b - &4 * D * a pow 3) / &9
        ==> &27 * x3 * X pow 2 =
            &3 * X pow 3 + &4 * E * a pow 2 * X pow 2 +
            &12 * E * a * c * X + &12 * E * c pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `D:real`; `a:real`; `b:real`; `E:real`; `c:real`;
                `X:real`] ISO3GTRIPLE_XPOLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `x3 * (&3 * x pow 3 * X) pow 2 =
    x * (&3 * x pow 3 * X) pow 2 -
    &16 * (l * y) * (&3 * x pow 3 * X) * y pow 2 + &64 * (y pow 2) pow 3`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x2 - x) * (&4 * y pow 2) = --(&3 * x pow 3 * X)`;
      `x3 * (x2 - x) pow 2 =
       x * (x2 - x) pow 2 + &4 * l * y * (x2 - x) + &4 * y pow 2`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&3 * x3 * (&3 * x pow 3 * X) pow 2 =
    &27 * x pow 7 * X pow 2 -
    &72 * x pow 3 * (x pow 3 + D * (a * x + b) pow 2) *
    (&3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b) * X +
    &192 * (x pow 3 + D * (a * x + b) pow 2) pow 3`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + D * (a * x + b) pow 2`;
      `l * (&2 * y) = &3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b`;
      `x3 * (&3 * x pow 3 * X) pow 2 =
       x * (&3 * x pow 3 * X) pow 2 -
       &16 * (l * y) * (&3 * x pow 3 * X) * y pow 2 +
       &64 * (y pow 2) pow 3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x pow 6 * (&27 * x3 * X pow 2) =
    x pow 6 * (&3 * X pow 3 + &4 * E * a pow 2 * X pow 2 +
               &12 * E * a * c * X + &12 * E * c pow 2)`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_EQ_MUL_LCANCEL; REAL_POW_EQ_0] THEN
    ASM_REWRITE_TAC[]]);;

let ISO3GTRIPLE_Y = prove
 (`!x y D a b E c l x2 y2 m x3 y3 X Y.
        y pow 2 = x pow 3 + D * (a * x + b) pow 2 /\ ~(x = &0) /\
        l * (&2 * y) = &3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b /\
        (x2 - x) * (&4 * y pow 2) = --(&3 * x pow 3 * X) /\
        x3 * (x2 - x) pow 2 =
        x * (x2 - x) pow 2 + &4 * l * y * (x2 - x) + &4 * y pow 2 /\
        y2 = --(l * (x2 - x) + y) /\ m * (x2 - x) = y2 - y /\
        y3 = --(m * (x3 - x) + y) /\
        X * (&3 * x pow 2) =
        &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
        &12 * D * b pow 2 /\
        Y * x pow 3 = y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2) /\
        E = --(&3) * D /\ c = (&27 * b - &4 * D * a pow 3) / &9
        ==> &27 * y3 * X pow 3 =
            Y * (X pow 3 - &4 * E * a * c * X - &8 * E * c pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `D:real`; `a:real`; `b:real`; `E:real`; `c:real`;
                `X:real`] ISO3GTRIPLE_YPOLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `y3 * (x2 - x) pow 3 =
    y * (&4 * (l * (x2 - x) + &2 * y) * (l * (x2 - x) + y) - (x2 - x) pow 3)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y3 = --(m * (x3 - x) + y)`; `m * (x2 - x) = y2 - y`;
      `y2 = --(l * (x2 - x) + y)`;
      `x3 * (x2 - x) pow 2 =
       x * (x2 - x) pow 2 + &4 * l * y * (x2 - x) + &4 * y pow 2`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `--(y3 * (&3 * x pow 3 * X) pow 3) =
    y * (&16 * y pow 2 * (&8 * y pow 3 - l * (&3 * x pow 3 * X)) *
         (&4 * y pow 3 - l * (&3 * x pow 3 * X)) +
         (&3 * x pow 3 * X) pow 3)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x2 - x) * (&4 * y pow 2) = --(&3 * x pow 3 * X)`;
      `y3 * (x2 - x) pow 3 =
       y * (&4 * (l * (x2 - x) + &2 * y) * (l * (x2 - x) + y) -
            (x2 - x) pow 3)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&16 * y pow 2 * (&8 * y pow 3 - l * (&3 * x pow 3 * X)) *
    (&4 * y pow 3 - l * (&3 * x pow 3 * X)) =
    &512 * (x pow 3 + D * (a * x + b) pow 2) pow 4 -
    &96 * (&3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b) *
    (x pow 3 + D * (a * x + b) pow 2) pow 2 * (&3 * x pow 3 * X) +
    &4 * (&3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b) pow 2 *
    (&3 * x pow 3 * X) pow 2`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + D * (a * x + b) pow 2`;
      `l * (&2 * y) =
       &3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x pow 9 * (&27 * y3 * X pow 3) =
    x pow 9 * (Y * (X pow 3 - &4 * E * a * c * X - &8 * E * c pow 2))`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    UNDISCH_TAC
     `Y * x pow 3 = y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2)` THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_EQ_MUL_LCANCEL; REAL_POW_EQ_0] THEN
    ASM_REWRITE_TAC[]]);;

let ISO3GTRIPLE_TWO = prove
 (`!x D a b E c X.
        x pow 3 + D * (a * x + b) pow 2 = &0 /\ ~(x = &0) /\
        ~(D = &0) /\ ~(b = &0) /\ ~(&4 * D * a pow 3 = &27 * b) /\
        X * (&3 * x pow 2) =
        &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
        &12 * D * b pow 2 /\
        E = --(&3) * D /\ c = (&27 * b - &4 * D * a pow 3) / &9
        ==> ~(X = &0) /\
            &27 * x * X pow 2 =
            &3 * X pow 3 + &4 * E * a pow 2 * X pow 2 +
            &12 * E * a * c * X + &12 * E * c pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY UNDISCH_TAC
     [`x pow 3 + D * (a * x + b) pow 2 = &0`; `~(D = &0)`; `~(b = &0)`;
      `~(&4 * D * a pow 3 = &27 * b)`;
      `X * (&3 * x pow 2) =
       &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
       &12 * D * b pow 2`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `D:real`; `a:real`; `b:real`; `E:real`; `c:real`;
                `X:real`] ISO3GTRIPLE_XPOLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `x pow 3 + D * (a * x + b) pow 2 = &0`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `x pow 6 * (&27 * x * X pow 2) =
    x pow 6 * (&3 * X pow 3 + &4 * E * a pow 2 * X pow 2 +
               &12 * E * a * c * X + &12 * E * c pow 2)`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_EQ_MUL_LCANCEL; REAL_POW_EQ_0] THEN
    ASM_REWRITE_TAC[]]);;

let EC_ISO3G_TRIPLE = prove
 (`!D a b P.
        rational D /\ rational a /\ rational b /\
        ~(D = &0) /\ ~(b = &0) /\ ~(&4 * D * a pow 3 = &27 * b) /\
        ec_curve(ec_fam3 D a b) P
        ==> ec_scale3
             (ec_iso3g (--(&3) * D) a ((&27 * b - &4 * D * a pow 3) / &9)
               (ec_iso3g D a b P)) =
            group_pow (ec_group(ec_fam3 D a b)) P 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`] EC_FAM3_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun gth ->
    MP_TAC(ISPECL [`ec_group(ec_fam3 D a b)`; `P:(real#real)option`]
      GROUP_POW_3) THEN
    REWRITE_TAC[gth; IN] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC) THEN
  UNDISCH_TAC `ec_curve(ec_fam3 D a b) P` THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; EC_FAM3_CURVE] THEN
  REWRITE_TAC[ec_iso3g; ec_scale3; ISO3GADD_FAM3_NONE] THEN
  ABBREV_TAC `E = --(&3) * D` THEN
  ABBREV_TAC `c = (&27 * b - &4 * D * a pow 3) / &9` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x:real`; `y:real`; `x:real`;
                `y:real`] ISO3GADD_FAM3_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `y = &0` THENL
   [SUBGOAL_THEN `y + y = &0`
     (fun th -> REWRITE_TAC[th; ISO3GADD_FAM3_NONE])
    THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(x = &0)` (fun th -> ASSUME_TAC th THEN REWRITE_TAC[th])
    THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `y pow 2 = x pow 3 + D * (a * x + b) pow 2` THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`~(D = &0)`; `~(b = &0)`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    ABBREV_TAC
     `X = (x pow 3 + &4 * D * a * b * x + &4 * D * b pow 2) / x pow 2 +
          &4 * D * a pow 2 / &3` THEN
    MP_TAC(SPECL [`x:real`; `D:real`; `a:real`; `b:real`; `E:real`;
                  `c:real`; `X:real`] ISO3GTRIPLE_TWO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `y pow 2 = x pow 3 + D * (a * x + b) pow 2` THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        EXPAND_TAC "X" THEN UNDISCH_TAC `~(x = &0)` THEN
        CONV_TAC REAL_FIELD];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[ec_iso3g; ec_scale3; option_INJ; PAIR_EQ] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_ARITH `!x. &0 / x = &0`] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(X = &0)`;
      `&27 * x * X pow 2 =
       &3 * X pow 3 + &4 * E * a pow 2 * X pow 2 +
       &12 * E * a * c * X + &12 * E * c pow 2`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y + y = &0)`
   (fun th -> REWRITE_TAC[th; LET_DEF; LET_END_DEF])
  THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `l = (&3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b) / (&2 * y)` THEN
  ABBREV_TAC `x2 = l pow 2 - D * a pow 2 - (x + x)` THEN
  ABBREV_TAC `y2 = --(l * (x2 - x) + y)` THEN
  SUBGOAL_THEN `rational l /\ rational x2 /\ rational y2` STRIP_ASSUME_TAC
  THENL
   [MAP_EVERY EXPAND_TAC ["y2"; "x2"; "l"] THEN REPEAT CONJ_TAC THEN
    RATIONAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `l * (&2 * y) = &3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b`
  ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:real`; `a:real`; `b:real`; `x:real`; `y:real`; `x2:real`;
                `y2:real`] ISO3GADD_FAM3_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `x = &0` THENL
   [SUBGOAL_THEN `x2:real = x` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`l pow 2 - D * a pow 2 - (x + x) = x2`;
        `l * (&2 * y) = &3 * x pow 2 + &2 * D * a pow 2 * x + &2 * D * a * b`;
        `y pow 2 = x pow 3 + D * (a * x + b) pow 2`; `x = &0`;
        `~(D = &0)`; `~(b = &0)`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `y + y2 = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `x2:real = x` THEN EXPAND_TAC "y2" THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_iso3g; ec_scale3];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(x = &0)`] THEN
  ABBREV_TAC
   `X = (x pow 3 + &4 * D * a * b * x + &4 * D * b pow 2) / x pow 2 +
        &4 * D * a pow 2 / &3` THEN
  ABBREV_TAC
   `Y = y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2) / x pow 3` THEN
  REWRITE_TAC[ec_iso3g] THEN
  SUBGOAL_THEN
   `X * (&3 * x pow 2) =
    &3 * x pow 3 + &4 * D * a pow 2 * x pow 2 + &12 * D * a * b * x +
    &12 * D * b pow 2 /\
    Y * x pow 3 = y * (x pow 3 - &4 * D * a * b * x - &8 * D * b pow 2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN UNDISCH_TAC `~(x = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `D:real`; `a:real`; `b:real`; `l:real`;
                `x2:real`; `X:real`] ISO3GTRIPLE_KEY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC `x2:real = x` THENL
   [SUBGOAL_THEN `X = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `(x2 - x) * (&4 * y pow 2) = --(&3 * x pow 3 * X)` THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO] THEN
      UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `y + y2 = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `x2:real = x` THEN EXPAND_TAC "y2" THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_scale3];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(X = &0)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x2 - x) * (&4 * y pow 2) = --(&3 * x pow 3 * X)`;
      `~(x2:real = x)`; `~(y = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:real = x2)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `m = (y2 - y) / (x2 - x)` THEN
  ABBREV_TAC `x3 = m pow 2 - D * a pow 2 - (x + x2)` THEN
  ABBREV_TAC `y3 = --(m * (x3 - x) + y)` THEN
  SUBGOAL_THEN `m * (x2 - x) = y2 - y` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN UNDISCH_TAC `~(x2:real = x)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `D:real`; `a:real`; `l:real`; `x2:real`;
                `y2:real`; `m:real`; `x3:real`] ISO3GTRIPLE_X3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `D:real`; `a:real`; `b:real`; `E:real`;
                `c:real`; `l:real`; `x2:real`; `x3:real`; `X:real`]
    ISO3GTRIPLE_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `D:real`; `a:real`; `b:real`; `E:real`;
                `c:real`; `l:real`; `x2:real`; `y2:real`; `m:real`; `x3:real`;
                `y3:real`; `X:real`; `Y:real`] ISO3GTRIPLE_Y) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[ec_scale3; option_INJ; PAIR_EQ] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(X = &0)`;
    `&27 * x3 * X pow 2 =
     &3 * X pow 3 + &4 * E * a pow 2 * X pow 2 + &12 * E * a * c * X +
     &12 * E * c pow 2`;
    `&27 * y3 * X pow 3 =
     Y * (X pow 3 - &4 * E * a * c * X - &8 * E * c pow 2)`] THEN
  CONV_TAC REAL_FIELD);;
(* ------------------------------------------------------------------------- *)
(* The incoming isogeny of E_1(a,b), packaged as ec_dual3g.                  *)
(* ------------------------------------------------------------------------- *)

let ec_dual3g = new_definition
 `ec_dual3g a b P =
        ec_scale3(ec_iso3g (--(&3)) a ((&27 * b - &4 * a pow 3) / &9) P)`;;

let EC_FAM3_TWICE_1 = prove
 (`!a b. ec_fam3 (--(&3) * --(&3)) a
          ((&27 * ((&27 * b - &4 * a pow 3) / &9) - &4 * --(&3) * a pow 3) /
           &9) =
         ec_fam3 (&9 * &1) a (&9 * b)`,
  REWRITE_TAC[ec_fam3; PAIR_EQ] THEN CONV_TAC REAL_RING);;

let EC_DUAL3G_CURVE = prove
 (`!a b P.
        rational a /\ rational b /\
        ec_curve(ec_fam3 (--(&3)) a ((&27 * b - &4 * a pow 3) / &9)) P
        ==> ec_curve(ec_fam3 (&1) a b) (ec_dual3g a b P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_dual3g] THEN
  MATCH_MP_TAC(REWRITE_RULE[REAL_MUL_RID] (SPEC `&1` EC_SCALE3_CURVE)) THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[REAL_MUL_RID] (SPEC_ALL EC_FAM3_TWICE_1))] THEN
  MATCH_MP_TAC EC_ISO3G_CURVE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN RATIONAL_TAC);;

let EC_DUAL3G_ADD = prove
 (`!a b P Q.
        rational a /\ rational b /\ ~(b = &0) /\ ~(&4 * a pow 3 = &27 * b) /\
        ec_curve(ec_fam3 (--(&3)) a ((&27 * b - &4 * a pow 3) / &9)) P /\
        ec_curve(ec_fam3 (--(&3)) a ((&27 * b - &4 * a pow 3) / &9)) Q
        ==> ec_dual3g a b
             (ec_add(ec_fam3 (--(&3)) a ((&27 * b - &4 * a pow 3) / &9)) P Q) =
            ec_add(ec_fam3 (&1) a b) (ec_dual3g a b P) (ec_dual3g a b Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_dual3g] THEN
  SUBGOAL_THEN `rational((&27 * b - &4 * a pow 3) / &9) /\
                ~((&27 * b - &4 * a pow 3) / &9 = &0) /\
                ~(&4 * --(&3) * a pow 3 =
                  &27 * ((&27 * b - &4 * a pow 3) / &9))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      UNDISCH_TAC `~(&4 * a pow 3 = &27 * b)` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `~(b = &0)` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`--(&3)`; `a:real`; `(&27 * b - &4 * a pow 3) / &9`;
                `P:(real#real)option`; `Q:(real#real)option`]
    EC_ISO3G_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RATIONAL_TAC; REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[REAL_MUL_RID] (SPEC_ALL EC_FAM3_TWICE_1)] THEN
  MATCH_MP_TAC(REWRITE_RULE[REAL_MUL_RID] (SPEC `&1` EC_SCALE3_ADD)) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[REAL_MUL_RID] (SPEC_ALL EC_FAM3_TWICE_1))] THEN
  CONJ_TAC THEN MATCH_MP_TAC EC_ISO3G_CURVE THEN ASM_REWRITE_TAC[] THEN
  RATIONAL_TAC);;

let EC_DUAL3G_TRIPLE = prove
 (`!a b P.
        rational a /\ rational b /\ ~(b = &0) /\ ~(&4 * a pow 3 = &27 * b) /\
        ec_curve(ec_fam3 (&1) a b) P
        ==> ec_dual3g a b (ec_iso3g (&1) a b P) =
            group_pow (ec_group(ec_fam3 (&1) a b)) P 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_dual3g] THEN
  MP_TAC(SPECL [`&1`; `a:real`; `b:real`; `P:(real#real)option`]
    EC_ISO3G_TRIPLE) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; REAL_MUL_RID; REAL_MUL_LID] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The Kummer map on E_1(a,b) with values in Q (helper package).             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Kummer map of phihat on y^2 = x^3 + (a x + b)^2: P = (x,y) goes to    *)
(* y - (a x + b) in Q* / Q*^3, with 4 b^2 at T = (0,b). A line y = l x + nu  *)
(* meets the curve in three points whose values multiply to (nu - b)^3, and  *)
(* (y - (a x + b)) (y + (a x + b)) = x^3.                                    *)
(* ------------------------------------------------------------------------- *)

let KUMMER3G_CHORD = prove
 (`!a b x1 y1 x2 y2 l x3 y3.
     y1 pow 2 = x1 pow 3 + (a * x1 + b) pow 2 /\
     y2 pow 2 = x2 pow 3 + (a * x2 + b) pow 2 /\
     ~(x2 - x1 = &0) /\ l * (x2 - x1) = y2 - y1 /\
     x3 = l pow 2 - (a pow 2 + x1 + x2) /\ y3 = --(l * (x3 - x1) + y1)
     ==> (y1 - (a * x1 + b)) * (y2 - (a * x2 + b)) *
         (--y3 - (a * x3 + b)) = ((y1 - l * x1) - b) pow 3 /\
         (y1 + (a * x1 + b)) * (y2 + (a * x2 + b)) *
         (--y3 + (a * x3 + b)) = ((y1 - l * x1) + b) pow 3`,
  CONV_TAC REAL_RING);;

let KUMMER3G_TANGENT = prove
 (`!a b x1 y1 l x3 y3.
     y1 pow 2 = x1 pow 3 + (a * x1 + b) pow 2 /\ ~(y1 = &0) /\
     l * (&2 * y1) = &3 * x1 pow 2 + &2 * a pow 2 * x1 + &2 * a * b /\
     x3 = l pow 2 - (a pow 2 + x1 + x1) /\ y3 = --(l * (x3 - x1) + y1)
     ==> (y1 - (a * x1 + b)) * (y1 - (a * x1 + b)) *
         (--y3 - (a * x3 + b)) = ((y1 - l * x1) - b) pow 3 /\
         (y1 + (a * x1 + b)) * (y1 + (a * x1 + b)) *
         (--y3 + (a * x3 + b)) = ((y1 - l * x1) + b) pow 3`,
  CONV_TAC REAL_RING);;

let KUMMER3G_EC_ADD = prove
 (`!a b x1 y1 x2 y2.
        rational a /\ rational b /\
        rational x1 /\ rational y1 /\ rational x2 /\ rational y2
        ==> ec_add(ec_fam3 (&1) a b) (SOME(x1,y1)) (SOME(x2,y2)) =
            if x1 = x2 /\ y1 + y2 = &0 then NONE
            else let l = if x1 = x2
                         then (&3 * x1 pow 2 + &2 * a pow 2 * x1 +
                               &2 * a * b) / (&2 * y1)
                         else (y2 - y1) / (x2 - x1) in
                 SOME(l pow 2 - (a pow 2 + x1 + x2),
                      --(l * (l pow 2 - (a pow 2 + x1 + x2) - x1) + y1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_fam3; ec_add; RATIONAL_FIELD_CLAUSES; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_ADD_LID] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RATIONAL_FIELD_OPS; REAL_MUL_RZERO; REAL_ADD_RID;
              REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC REAL_RING);;

let KUMMER3G_MUL = prove
 (`!a b x1 y1 x2 y2 x3 y3.
        rational a /\ rational b /\
        ec_curve(ec_fam3 (&1) a b) (SOME(x1,y1)) /\
        ec_curve(ec_fam3 (&1) a b) (SOME(x2,y2)) /\
        ec_add(ec_fam3 (&1) a b) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ?nu. rational nu /\
                 (y1 - (a * x1 + b)) * (y2 - (a * x2 + b)) *
                 (--y3 - (a * x3 + b)) = (nu - b) pow 3 /\
                 (y1 + (a * x1 + b)) * (y2 + (a * x2 + b)) *
                 (--y3 + (a * x3 + b)) = (nu + b) pow 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_FAM3_CURVE; REAL_MUL_LID] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `ec_add(ec_fam3 (&1) a b) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)` THEN
  ASM_SIMP_TAC[KUMMER3G_EC_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; option_INJ; PAIR_EQ] THEN
  ABBREV_TAC `l = if x1 = x2
                  then (&3 * x2 pow 2 + &2 * a pow 2 * x2 + &2 * a * b) /
                       (&2 * y1)
                  else (y2 - y1) / (x2 - x1)` THEN
  SUBGOAL_THEN `rational l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN COND_CASES_TAC THEN RATIONAL_TAC; ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `y1 - l * x1` THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y3 = --(l * (x3 - x1) + y1)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`l pow 2 - (a pow 2 + x1 + x2) = x3`;
      `--(l * (l pow 2 - (a pow 2 + x1 + x2) - x1) + y1) = y3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:real = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y2:real = y1` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(x2:real = x2 /\ y1 + y2 = &0)`;
        `y1 pow 2 = x2 pow 3 + (a * x2 + b) pow 2`;
        `y2 pow 2 = x2 pow 3 + (a * x2 + b) pow 2`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y1 = &0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(x2:real = x2 /\ y1 + y1 = &0)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `l * (&2 * y1) = &3 * x2 pow 2 + &2 * a pow 2 * x2 + &2 * a * b`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `l = (&3 * x2 pow 2 + &2 * a pow 2 * x2 + &2 * a * b) / (&2 * y1)`
      SUBST1_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(y1 = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC KUMMER3G_TANGENT;
    SUBGOAL_THEN `l * (x2 - x1) = y2 - y1` ASSUME_TAC THENL
     [SUBGOAL_THEN `l = (y2 - y1) / (x2 - x1)` SUBST1_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[ASSUME `~(x1:real = x2)`];
        ALL_TAC] THEN
      UNDISCH_TAC `~(x1:real = x2)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC KUMMER3G_CHORD] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let KUMMER3G_REP = prove
 (`!a b x y. rational a /\ rational b /\
             ec_curve(ec_fam3 (&1) a b) (SOME(x,y)) /\
             ~(y + (a * x + b) = &0)
             ==> ?c. rational c /\ ~(c = &0) /\
                     ec_kummer3g a b (SOME(x,y)) =
                     (y + (a * x + b)) pow 2 * c pow 3`,
  REWRITE_TAC[EC_FAM3_CURVE; REAL_MUL_LID; ec_kummer3g] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + (a * x + b) pow 2`; `y = a * x + b`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `y pow 2 = x pow 3 + (a * x + b) pow 2` THEN
    MAP_EVERY UNDISCH_TAC
     [`x = &0`; `~(y = a * x + b)`; `~(y + (a * x + b) = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `x / (y + (a * x + b))` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    ASM_REWRITE_TAC[REAL_DIV_EQ_0];
    UNDISCH_TAC `y pow 2 = x pow 3 + (a * x + b) pow 2` THEN
    UNDISCH_TAC `~(y + (a * x + b) = &0)` THEN CONV_TAC REAL_FIELD]);;

let KUMMER3G_NEG = prove
 (`!a b x y. rational a /\ rational b /\ ~(b = &0) /\
             ec_curve(ec_fam3 (&1) a b) (SOME(x,y))
             ==> ?w. rational w /\ ~(w = &0) /\
                     &1 = ec_kummer3g a b (SOME(x,y)) *
                          ec_kummer3g a b (SOME(x,--y)) * w pow 3`,
  REWRITE_TAC[EC_FAM3_CURVE; REAL_MUL_LID; ec_kummer3g] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `y = a * x + b` THENL
   [SUBGOAL_THEN `x = &0` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`y pow 2 = x pow 3 + (a * x + b) pow 2`; `y = a * x + b`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID;
                    REAL_ARITH `--b = b <=> b = &0`] THEN
    EXISTS_TAC `--inv(&2 * b)` THEN
    REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_CASES_TAC `--y = a * x + b` THENL
   [SUBGOAL_THEN `x = &0` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`y pow 2 = x pow 3 + (a * x + b) pow 2`; `--y = a * x + b`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `--inv(&2 * b)` THEN
    REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `--y = a * &0 + b` THEN UNDISCH_TAC `~(b = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `y pow 2 = x pow 3 + (a * x + b) pow 2` THEN
    MAP_EVERY UNDISCH_TAC
     [`x = &0`; `~(y = a * x + b)`; `~(--y = a * x + b)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `--inv x` THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `y pow 2 = x pow 3 + (a * x + b) pow 2` THEN
  UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD);;

let KUMMER3G_ADD_SOME = prove
 (`!a b x1 y1 x2 y2 x3 y3 nu.
        rational a /\ rational b /\ ~(b = &0) /\
        ec_curve(ec_fam3 (&1) a b) (SOME(x1,y1)) /\
        ec_curve(ec_fam3 (&1) a b) (SOME(x2,y2)) /\
        ec_curve(ec_fam3 (&1) a b) (SOME(x3,y3)) /\
        rational nu /\
        (y1 - (a * x1 + b)) * (y2 - (a * x2 + b)) *
        (--y3 - (a * x3 + b)) = (nu - b) pow 3 /\
        (y1 + (a * x1 + b)) * (y2 + (a * x2 + b)) *
        (--y3 + (a * x3 + b)) = (nu + b) pow 3
        ==> ?w. rational w /\ ~(w = &0) /\
                ec_kummer3g a b (SOME(x3,y3)) =
                ec_kummer3g a b (SOME(x1,y1)) *
                ec_kummer3g a b (SOME(x2,y2)) * w pow 3`,
  REWRITE_TAC[EC_FAM3_CURVE; REAL_MUL_LID] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_CASES_TAC `nu:real = b` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `~(y1 + (a * x1 + b) = &0) /\ ~(y2 + (a * x2 + b) = &0) /\
      ~(y3 = a * x3 + b)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC
       `(y1 + (a * x1 + b)) * (y2 + (a * x2 + b)) *
        (--y3 + (a * x3 + b)) = (b + b) pow 3` THEN
      UNDISCH_TAC `~(b = &0)` THEN POP_ASSUM MP_TAC THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `x1:real`; `y1:real`] KUMMER3G_REP) THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `x2:real`; `y2:real`] KUMMER3G_REP) THEN
    ASM_REWRITE_TAC[EC_FAM3_CURVE; REAL_MUL_LID] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_kummer3g] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `--(&2 * b) /
                ((y1 + (a * x1 + b)) * (y2 + (a * x2 + b)) * c1 * c2)` THEN
    REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      MAP_EVERY UNDISCH_TAC
       [`~(b = &0)`; `~(y1 + (a * x1 + b) = &0)`;
        `~(y2 + (a * x2 + b) = &0)`; `~(c1 = &0)`; `~(c2 = &0)`] THEN
      CONV_TAC REAL_FIELD;
      MAP_EVERY UNDISCH_TAC
       [`(y1 + (a * x1 + b)) * (y2 + (a * x2 + b)) *
         (--y3 + (a * x3 + b)) = (b + b) pow 3`;
        `~(y1 + (a * x1 + b) = &0)`; `~(y2 + (a * x2 + b) = &0)`;
        `~(c1 = &0)`; `~(c2 = &0)`] THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(y1 = a * x1 + b) /\ ~(y2 = a * x2 + b) /\
    ~(--y3 - (a * x3 + b) = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(y1 - (a * x1 + b)) * (y2 - (a * x2 + b)) *
      (--y3 - (a * x3 + b)) = (nu - b) pow 3` THEN
    UNDISCH_TAC `~(nu:real = b)` THEN POP_ASSUM MP_TAC THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_kummer3g] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `x3 = &0` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`y3 pow 2 = x3 pow 3 + (a * x3 + b) pow 2`; `y3 = a * x3 + b`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `nu = --b` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(y1 + (a * x1 + b)) * (y2 + (a * x2 + b)) *
         (--y3 + (a * &0 + b)) = (nu + b) pow 3`; `y3 = a * &0 + b`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MAP_EVERY UNDISCH_TAC
     [`(y1 - (a * x1 + b)) * (y2 - (a * x2 + b)) *
       (--y3 - (a * &0 + b)) = (--b - b) pow 3`;
      `y3 = a * &0 + b`; `~(b = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x3 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `y3 pow 2 = x3 pow 3 + (a * x3 + b) pow 2` THEN
    MAP_EVERY UNDISCH_TAC
     [`x3 = &0`; `~(y3 = a * x3 + b)`; `~(--y3 - (a * x3 + b) = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `--x3 / (nu - b)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC [`~(x3 = &0)`; `~(nu:real = b)`] THEN
    CONV_TAC REAL_FIELD;
    MAP_EVERY UNDISCH_TAC
     [`(y1 - (a * x1 + b)) * (y2 - (a * x2 + b)) *
       (--y3 - (a * x3 + b)) = (nu - b) pow 3`;
      `y3 pow 2 = x3 pow 3 + (a * x3 + b) pow 2`;
      `~(--y3 - (a * x3 + b) = &0)`; `~(nu:real = b)`] THEN
    CONV_TAC REAL_FIELD]);;

let KUMMER3G_ADD_NONE = prove
 (`(!D a b q. ec_add(ec_fam3 D a b) NONE q = q) /\
   (!D a b p. ec_add(ec_fam3 D a b) p NONE = p)`,
  REWRITE_TAC[ec_fam3; ec_add]);;

let KUMMER3G_CURVE_ADD = prove
 (`!D a b P Q.
        rational D /\ rational a /\ rational b /\
        ec_curve(ec_fam3 D a b) P /\ ec_curve(ec_fam3 D a b) Q
        ==> ec_curve(ec_fam3 D a b) (ec_add(ec_fam3 D a b) P Q)`,
  REWRITE_TAC[ec_fam3] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EC_CURVE_ADD THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
  RATIONAL_TAC);;

let EC_KUMMER3G_NONZERO = prove
 (`!a b P. rational a /\ rational b /\ ~(b = &0) /\
           ~(&4 * a pow 3 = &27 * b) /\ ec_curve(ec_fam3 (&1) a b) P
           ==> rational(ec_kummer3g a b P) /\ ~(ec_kummer3g a b P = &0)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_kummer3g; EC_FAM3_CURVE; RATIONAL_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[REAL_SUB_0; REAL_ENTIRE; REAL_POW_EQ_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN RATIONAL_TAC);;

let EC_KUMMER3G_ADD = prove
 (`!a b P Q. rational a /\ rational b /\ ~(b = &0) /\
             ~(&4 * a pow 3 = &27 * b) /\
             ec_curve(ec_fam3 (&1) a b) P /\ ec_curve(ec_fam3 (&1) a b) Q
             ==> ?w. rational w /\ ~(w = &0) /\
                     ec_kummer3g a b (ec_add(ec_fam3 (&1) a b) P Q) =
                     ec_kummer3g a b P * ec_kummer3g a b Q * w pow 3`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[KUMMER3G_ADD_NONE; CONJUNCT1 ec_kummer3g; REAL_MUL_LID;
              REAL_MUL_RID] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN REPEAT CONJ_TAC THEN
  TRY(REPEAT GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `&1` THEN
      REWRITE_TAC[RATIONAL_NUM; REAL_POW_ONE; REAL_MUL_RID] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`; `x2:real`; `y2:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `a:real`; `b:real`; `SOME(x1:real,y1:real)`;
                `SOME(x2:real,y2:real)`] KUMMER3G_CURVE_ADD) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  MP_TAC(ISPEC `ec_add(ec_fam3 (&1) a b) (SOME(x1,y1)) (SOME(x2,y2))`
    (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x3:real` (X_CHOOSE_THEN `y3:real` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [UNDISCH_TAC
     `ec_add(ec_fam3 (&1) a b) (SOME(x1,y1)) (SOME(x2,y2)) = NONE` THEN
    REWRITE_TAC[ec_fam3; EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `y2 = --y1` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1 ec_kummer3g] THEN
    MATCH_MP_TAC KUMMER3G_NEG THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`a:real`; `b:real`; `x1:real`; `y1:real`; `x2:real`;
                  `y2:real`; `x3:real`; `y3:real`] KUMMER3G_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nu:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC KUMMER3G_ADD_SOME THEN EXISTS_TAC `nu:real` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A cube value comes from phihat = ec_scale3 o ec_iso3g on                  *)
(* y^2 = x^3 - 3 (a x + b')^2, b' = (27 b - 4 a^3) / 9: if y - (a x + b) =   *)
(* w^3 then X = 6 b' w / (3 x - 3 w^2 - 2 a w), Y = (3 w + a) X + 3 b', and  *)
(* if 4 b^2 = w^3 then X = (4 a^2 + 6 a t + 9 t^2) / 3 with t = 2 b / w.     *)
(* ------------------------------------------------------------------------- *)

let KUMMER3G_IMAGE_T = prove
 (`!a b w.
        rational a /\ rational b /\ ~(b = &0) /\ rational w /\
        &4 * b pow 2 = w pow 3
        ==> ?R. ec_curve(ec_fam3 (--(&3)) a ((&27 * b - &4 * a pow 3) / &9))
                  R /\
                ec_scale3(ec_iso3g (--(&3)) a ((&27 * b - &4 * a pow 3) / &9)
                            R) = SOME(&0,b)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = (&27 * b - &4 * a pow 3) / &9` THEN
  SUBGOAL_THEN `rational c /\ &9 * c = &27 * b - &4 * a pow 3`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN CONJ_TAC THENL [RATIONAL_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&4 * b pow 2 = w pow 3` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `t = &2 * b / w` THEN
  SUBGOAL_THEN `rational t /\ ~(t = &0) /\ t pow 3 = &2 * b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_ENTIRE] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      UNDISCH_TAC `&4 * b pow 2 = w pow 3` THEN UNDISCH_TAC `~(w = &0)` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `X = (&4 * a pow 2 + &6 * a * t + &9 * t pow 2) / &3` THEN
  SUBGOAL_THEN
   `rational X /\ ~(X = &0) /\
    &3 * X = &4 * a pow 2 + &6 * a * t + &9 * t pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      MP_TAC(SPEC `&2 * a + &3 / &2 * t` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `t:real` REAL_LT_SQUARE) THEN
      REWRITE_TAC[ASSUME `~(t = &0)`] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `SOME(X:real,a * X + &3 * c)` THEN
  ASM_REWRITE_TAC[EC_FAM3_CURVE; ec_iso3g; ec_scale3; option_INJ; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`&3 * X = &4 * a pow 2 + &6 * a * t + &9 * t pow 2`; `~(X = &0)`;
    `&9 * c = &27 * b - &4 * a pow 3`; `t pow 3 = &2 * b`] THEN
  CONV_TAC REAL_FIELD);;

let KUMMER3G_IMAGE = prove
 (`!a b x y w.
        rational a /\ rational b /\ ~(b = &0) /\
        ~(&4 * a pow 3 = &27 * b) /\ rational w /\ ~(w = &0) /\
        ec_curve(ec_fam3 (&1) a b) (SOME(x,y)) /\
        y - (a * x + b) = w pow 3
        ==> ?R. ec_curve(ec_fam3 (--(&3)) a ((&27 * b - &4 * a pow 3) / &9))
                  R /\
                ec_scale3(ec_iso3g (--(&3)) a ((&27 * b - &4 * a pow 3) / &9)
                            R) = SOME(x,y)`,
  REWRITE_TAC[EC_FAM3_CURVE; REAL_MUL_LID] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = (&27 * b - &4 * a pow 3) / &9` THEN
  SUBGOAL_THEN `rational c /\ ~(c = &0) /\ &9 * c = &27 * b - &4 * a pow 3`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      UNDISCH_TAC `~(&4 * a pow 3 = &27 * b)` THEN CONV_TAC REAL_FIELD;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y = a * x + b + w pow 3 /\
    x pow 3 = w pow 3 * (&2 * (a * x + b) + w pow 3)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + (a * x + b) pow 2`;
      `y - (a * x + b) = w pow 3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&3 * x - &3 * w pow 2 - &2 * a * w = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(&4 * a pow 3 = &27 * b)` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`&3 * x - &3 * w pow 2 - &2 * a * w = &0`; `~(w = &0)`;
      `x pow 3 = w pow 3 * (&2 * (a * x + b) + w pow 3)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `X = &6 * c * w / (&3 * x - &3 * w pow 2 - &2 * a * w)` THEN
  SUBGOAL_THEN
   `rational X /\ ~(X = &0) /\
    X * (&3 * x - &3 * w pow 2 - &2 * a * w) = &6 * c * w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_ENTIRE] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      UNDISCH_TAC `~(&3 * x - &3 * w pow 2 - &2 * a * w = &0)` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC `SOME(X:real,(&3 * w + a) * X + &3 * c)` THEN
  ASM_REWRITE_TAC[EC_FAM3_CURVE; ec_iso3g; ec_scale3; option_INJ; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`X * (&3 * x - &3 * w pow 2 - &2 * a * w) = &6 * c * w`;
    `~(&3 * x - &3 * w pow 2 - &2 * a * w = &0)`; `~(X = &0)`;
    `&9 * c = &27 * b - &4 * a pow 3`;
    `x pow 3 = w pow 3 * (&2 * (a * x + b) + w pow 3)`] THEN
  CONV_TAC REAL_FIELD);;

let EC_KUMMER3G_CUBE = prove
 (`!a b P w. rational a /\ rational b /\ ~(b = &0) /\
             ~(&4 * a pow 3 = &27 * b) /\ rational w /\
             ec_curve(ec_fam3 (&1) a b) P /\ ec_kummer3g a b P = w pow 3
             ==> ?R. ec_curve(ec_fam3 (--(&3)) a
                               ((&27 * b - &4 * a pow 3) / &9)) R /\
                     ec_scale3(ec_iso3g (--(&3)) a
                               ((&27 * b - &4 * a pow 3) / &9) R) =
                     P`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `NONE:(real#real)option` THEN
    REWRITE_TAC[ec_iso3g; ec_scale3; EC_FAM3_CURVE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `w:real`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `y = a * x + b` THENL
   [SUBGOAL_THEN `x = &0 /\ y:real = b` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [UNDISCH_TAC `ec_curve (ec_fam3 (&1) a b) (SOME(x,y))` THEN
      REWRITE_TAC[EC_FAM3_CURVE] THEN UNDISCH_TAC `y = a * x + b` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC KUMMER3G_IMAGE_T THEN EXISTS_TAC `w:real` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_kummer3g a b (SOME(&0,b)) = w pow 3` THEN
    REWRITE_TAC[ec_kummer3g; REAL_MUL_RZERO; REAL_ADD_LID];
    UNDISCH_TAC `ec_kummer3g a b (SOME(x,y)) = w pow 3` THEN
    ASM_REWRITE_TAC[ec_kummer3g] THEN DISCH_TAC THEN
    MATCH_MP_TAC KUMMER3G_IMAGE THEN EXISTS_TAC `w:real` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `y - (a * x + b) = w pow 3` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(y = a * x + b)` THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness modulo cubes: in lowest terms x = m/e^2, y = n/e^3 we get      *)
(* n^2 = m^3 + L^2 with L = a m e + b e^3, the value is (n - L)/e^3, and     *)
(* every common divisor of n - L and n + L divides 8 b^3.                    *)
(* ------------------------------------------------------------------------- *)

let KUMMER3G_INT_SPLIT = prove
 (`!a b m n e:int.
        coprime(m,e) /\ coprime(n,e) /\
        n pow 2 = m pow 3 + (a * m * e + b * e pow 3) pow 2
        ==> ?d g. d divides (&8 * b pow 3) pow 2 /\
                  n - (a * m * e + b * e pow 3) = d * g pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `n - (a * m * e + b * e pow 3):int`;
                 `n + (a * m * e + b * e pow 3):int`; `m:int`;
                 `(&8 * b pow 3):int`] UFD_CUBE_SPLIT) THEN
  REWRITE_TAC[UFD_INTEGER_RING; INTEGER_RING; INTEGER_RING_POW;
              INTEGER_RING_DIVIDES; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(n:int) pow 2 = m pow 3 + (a * m * e + b * e pow 3) pow 2` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  X_GEN_TAC `g:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:int) divides &2 * (a * m + b * e pow 2)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(n:int,e)`; `(g:int) divides n - (a * m * e + b * e pow 3)`;
      `(g:int) divides n + (a * m * e + b * e pow 3)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:int) divides m pow 3` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(m:int) pow 3 =
      (n - (a * m * e + b * e pow 3)) * (n + (a * m * e + b * e pow 3))`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `(n:int) pow 2 = m pow 3 + (a * m * e + b * e pow 3) pow 2` THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[INT_DIVIDES_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:int) divides &8 * b pow 3 * (e pow 2) pow 3`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(g:int) divides &2 * (a * m + b * e pow 2)`;
      `(g:int) divides m pow 3`] THEN
    SPEC_TAC(`(e:int) pow 2`,`E:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime((m:int) pow 3,(e pow 2) pow 3)` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(g:int) divides &8 * b pow 3 * (e pow 2) pow 3`;
    `(g:int) divides m pow 3`] THEN
  SPEC_TAC(`((e:int) pow 2) pow 3`,`E:int`) THEN
  SPEC_TAC(`(m:int) pow 3`,`M:int`) THEN CONV_TAC INTEGER_RULE);;

let EC_KUMMER3G_FINITE = prove
 (`!a b:int. ~(b = &0) /\ ~(&4 * a pow 3 = &27 * b)
             ==> ?C. FINITE C /\
                     !P. ec_curve(ec_fam3 (&1) (real_of_int a)
                                              (real_of_int b)) P
                         ==> ?s w. s IN C /\ rational s /\ rational w /\
                                   ec_kummer3g (real_of_int a)
                                               (real_of_int b) P =
                                   s * w pow 3`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE real_of_int {d | d divides (&8 * b pow 3) pow 2}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC INT_DIVISORS_FINITE THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_kummer3g; IN_IMAGE;
              IN_ELIM_THM; EC_FAM3_CURVE; REAL_MUL_LID] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; REAL_POW_ONE; REAL_MUL_LID] THEN
    EXISTS_TAC `&1:int` THEN REWRITE_TAC[INT_DIVIDES_1; int_of_num_th];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&4 * real_of_int b pow 2`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; REAL_POW_ONE; REAL_MUL_RID] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
    EXISTS_TAC `(&4 * b pow 2):int` THEN
    REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th; int_divides] THEN
    EXISTS_TAC `(&16 * b pow 4):int` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`real_of_int a pow 2`; `&2 * real_of_int a * real_of_int b`;
                `real_of_int b pow 2`; `x:real`; `y:real`]
    RATIONAL_POINT_CUBIC_E2E3) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
    UNDISCH_TAC
     `y pow 2 = x pow 3 + (real_of_int a * x + real_of_int b) pow 2` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
   (X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:int) pow 2 = m pow 3 + (a * m * e + b * e pow 3) pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th] THEN
    UNDISCH_TAC
     `y pow 2 = x pow 3 + (real_of_int a * x + real_of_int b) pow 2` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(real_of_int e = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `m:int`; `n:int`; `e:int`]
    KUMMER3G_INT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `g:int`
   STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`real_of_int d`; `real_of_int g / real_of_int e`] THEN
  SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
  CONJ_TAC THENL [EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `n - (a * m * e + b * e pow 3) = d * (g:int) pow 3` THEN
  ASM_REWRITE_TAC[int_eq; int_sub_th; int_add_th; int_mul_th; int_pow_th] THEN
  UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD);;
(* ------------------------------------------------------------------------- *)
(* The Kummer map on E_{-3}(a,c) with values in Q(sqrt -3) (helper           *)
(* package), and its finiteness for rational parameters.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Kummer map (x,y) |-> y - sqrt(-3) (a x + c) on y^2 = x^3 - 3(ax+c)^2  *)
(* with values in Q(sqrt -3): nonzero, multiplicative modulo cubes, a cube   *)
(* exactly on the image of the 3-isogeny, and with finitely many values      *)
(* modulo cubes.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Chord and tangent: if the line y = l x + nu meets the curve at x1, x2, x3 *)
(* then the values at P1, P2 and -P3 multiply to (nu - c sqrt(-3))^3.        *)
(* ------------------------------------------------------------------------- *)

let EKUMMER3G_CORE = prove
 (`!a c x1 x2 x3 l nu u v.
     x1 + x2 + x3 = l pow 2 + &3 * a pow 2 /\
     x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu + &6 * a * c) /\
     x1 * x2 * x3 = nu pow 2 + &3 * c pow 2 /\
     ~(nu pow 2 + &3 * c pow 2 = &0) /\
     u * (nu pow 2 + &3 * c pow 2) = --(nu * x3) /\
     v * (nu pow 2 + &3 * c pow 2) = --(c * x3)
     ==> (--(l * x3 + nu),--(a * x3 + c)) =
         eisk_mul (eisk_mul (l * x1 + nu,--(a * x1 + c))
                            (l * x2 + nu,--(a * x2 + c)))
                  (eisk_cube(u,v))`,
  REWRITE_TAC[eisk_mul; eisk_cube; PAIR_EQ] THEN CONV_TAC REAL_RING);;

let EKUMMER3G_CHORD = prove
 (`!a c x1 y1 x2 y2 l nu x3.
     y1 pow 2 = x1 pow 3 + --(&3) * (a * x1 + c) pow 2 /\
     y2 pow 2 = x2 pow 3 + --(&3) * (a * x2 + c) pow 2 /\
     ~(x2 - x1 = &0) /\ l * (x2 - x1) = y2 - y1 /\
     nu = y1 - l * x1 /\ x3 = l pow 2 - --(&3) * a pow 2 - (x1 + x2)
     ==> y1 = l * x1 + nu /\ y2 = l * x2 + nu /\
         x1 + x2 + x3 = l pow 2 + &3 * a pow 2 /\
         x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu + &6 * a * c) /\
         x1 * x2 * x3 = nu pow 2 + &3 * c pow 2`,
  CONV_TAC REAL_RING);;

let EKUMMER3G_TANGENT = prove
 (`!a c x1 y1 l nu x3.
     y1 pow 2 = x1 pow 3 + --(&3) * (a * x1 + c) pow 2 /\
     l * (&2 * y1) =
     &3 * x1 pow 2 + &2 * (--(&3) * a pow 2) * x1 + &2 * --(&3) * a * c /\
     nu = y1 - l * x1 /\ x3 = l pow 2 - --(&3) * a pow 2 - (x1 + x1)
     ==> y1 = l * x1 + nu /\
         x1 + x1 + x3 = l pow 2 + &3 * a pow 2 /\
         x1 * x1 + x1 * x3 + x1 * x3 = --(&2 * l * nu + &6 * a * c) /\
         x1 * x1 * x3 = nu pow 2 + &3 * c pow 2`,
  CONV_TAC REAL_RING);;

let EKUMMER3G_MUL = prove
 (`!a c x1 y1 x2 y2 x3 y3.
        rational a /\ rational c /\ ~(c = &0) /\
        ec_curve(ec_fam3 (--(&3)) a c) (SOME(x1,y1)) /\
        ec_curve(ec_fam3 (--(&3)) a c) (SOME(x2,y2)) /\
        ec_add(ec_fam3 (--(&3)) a c) (SOME(x1,y1)) (SOME(x2,y2)) =
        SOME(x3,y3)
        ==> ?u v. rational u /\ rational v /\
                  (y3,--(a * x3 + c)) =
                  eisk_mul (eisk_mul (y1,--(a * x1 + c)) (y2,--(a * x2 + c)))
                           (eisk_cube(u,v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_FAM3_CURVE] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_add(ec_fam3 (--(&3)) a c) (SOME(x1,y1)) (SOME(x2,y2)) =
    SOME(x3,y3)` THEN
  REWRITE_TAC[ec_fam3] THEN
  MP_TAC(SPECL [`--(&3) * a pow 2`; `&2 * --(&3) * a * c`;
                `--(&3) * c pow 2`; `x1:real`; `y1:real`; `x2:real`;
                `y2:real`] EC_ADD_RATIONAL_A2A4) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RATIONAL_TAC;
                  DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; option_INJ; PAIR_EQ] THEN
  ABBREV_TAC `l = if x1 = x2
                  then (&3 * x1 pow 2 + &2 * (--(&3) * a pow 2) * x1 +
                        &2 * --(&3) * a * c) / (&2 * y1)
                  else (y2 - y1) / (x2 - x1)` THEN
  SUBGOAL_THEN `rational l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN COND_CASES_TAC THEN RATIONAL_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `nu = y1 - l * x1` THEN
  SUBGOAL_THEN `rational nu /\ rational x3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `x3:real`)) THEN
    CONJ_TAC THEN RATIONAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < nu pow 2 + &3 * c pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> &0 < a + &3 * b`) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_LT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `y3 = --(l * (x3 - x1) + y1)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`l pow 2 - --(&3) * a pow 2 - (x1 + x2) = x3`;
      `--(l * (l pow 2 - --(&3) * a pow 2 - (x1 + x2) - x1) + y1) = y3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`--(nu * x3) / (nu pow 2 + &3 * c pow 2)`;
    `--(c * x3) / (nu pow 2 + &3 * c pow 2)`] THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `--(nu * x3) / (nu pow 2 + &3 * c pow 2) * (nu pow 2 + &3 * c pow 2) =
    --(nu * x3) /\
    --(c * x3) / (nu pow 2 + &3 * c pow 2) * (nu pow 2 + &3 * c pow 2) =
    --(c * x3)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `y1 = l * x1 + nu /\ y2 = l * x2 + nu /\
    x1 + x2 + x3 = l pow 2 + &3 * a pow 2 /\
    x1 * x2 + x1 * x3 + x2 * x3 = --(&2 * l * nu + &6 * a * c) /\
    x1 * x2 * x3 = nu pow 2 + &3 * c pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `x1:real = x2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `y2:real = y1` SUBST_ALL_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`~(x2:real = x2 /\ y1 + y2 = &0)`;
          `y1 pow 2 = x2 pow 3 + --(&3) * (a * x2 + c) pow 2`;
          `y2 pow 2 = x2 pow 3 + --(&3) * (a * x2 + c) pow 2`] THEN
        CONV_TAC REAL_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `l * (&2 * y1) =
        &3 * x2 pow 2 + &2 * (--(&3) * a pow 2) * x2 + &2 * --(&3) * a * c`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `~(y1 = &0)` ASSUME_TAC THENL
         [UNDISCH_TAC `~(x2:real = x2 /\ y1 + y1 = &0)` THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `l = (&3 * x2 pow 2 + &2 * (--(&3) * a pow 2) * x2 +
               &2 * --(&3) * a * c) / (&2 * y1)`
        SUBST1_TAC THENL
         [EXPAND_TAC "l" THEN REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `~(y1 = &0)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`a:real`; `c:real`; `x2:real`; `y1:real`; `l:real`;
                    `nu:real`; `x3:real`] EKUMMER3G_TANGENT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[];
      SUBGOAL_THEN `l * (x2 - x1) = y2 - y1` ASSUME_TAC THENL
       [SUBGOAL_THEN `l = (y2 - y1) / (x2 - x1)` SUBST1_TAC THENL
         [EXPAND_TAC "l" THEN REWRITE_TAC[ASSUME `~(x1:real = x2)`];
          ALL_TAC] THEN
        UNDISCH_TAC `~(x1:real = x2)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`a:real`; `c:real`; `x1:real`; `y1:real`; `x2:real`;
                    `y2:real`; `l:real`; `nu:real`; `x3:real`]
        EKUMMER3G_CHORD) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `y3 = --(l * x3 + nu)` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EKUMMER3G_CORE THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;

let EKUMMER3G_ADD_NONE = prove
 (`!(E:A ring#A#A#A#A#A) p. ec_add E NONE p = p /\ ec_add E p NONE = p`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_add]);;

(* ------------------------------------------------------------------------- *)
(* The four properties of the Kummer map.                                    *)
(* ------------------------------------------------------------------------- *)

let EC_EKUMMER3G_NONZERO = prove
 (`!a c P. rational a /\ rational c /\ ~(c = &0) /\
           ec_curve(ec_fam3 (--(&3)) a c) P
           ==> ec_ekummer3g a c P IN ring_carrier eisk_field /\
               ~(ec_ekummer3g a c P = ring_0 eisk_field)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_ekummer3g; EISK_FIELD;
              EC_FAM3_CURVE; PAIR_EQ] THEN
  CONJ_TAC THENL [REWRITE_TAC[RATIONAL_NUM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(c = &0)` THEN REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`y pow 2 = x pow 3 + --(&3) * (a * x + c) pow 2`;
    `y = &0`; `--(a * x + c) = &0`] THEN
  CONV_TAC REAL_RING);;

let EC_EKUMMER3G_ADD = prove
 (`!a c P Q. rational a /\ rational c /\ ~(c = &0) /\
             ~(&4 * a pow 3 = --(&9) * c) /\
             ec_curve(ec_fam3 (--(&3)) a c) P /\
             ec_curve(ec_fam3 (--(&3)) a c) Q
             ==> ?w. w IN ring_carrier eisk_field /\
                     ec_ekummer3g a c (ec_add(ec_fam3 (--(&3)) a c) P Q) =
                     ring_mul eisk_field
                      (ring_mul eisk_field (ec_ekummer3g a c P)
                                           (ec_ekummer3g a c Q))
                      (ring_pow eisk_field w 3)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[EISK_FIELD; EXISTS_PAIR_THM] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[EKUMMER3G_ADD_NONE; CONJUNCT1 ec_ekummer3g] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN REPEAT CONJ_TAC THEN
  TRY(REPEAT GEN_TAC THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
      REWRITE_TAC[RATIONAL_NUM; ec_ekummer3g; eisk_mul; eisk_cube;
                  PAIR_EQ] THEN
      REAL_ARITH_TAC THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`; `x2:real`; `y2:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `ec_add(ec_fam3 (--(&3)) a c) (SOME(x1,y1)) (SOME(x2,y2))`
    (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x3:real` (X_CHOOSE_THEN `y3:real` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MP_TAC(SPECL [`a:real`; `c:real`; `x1:real`; `y1:real`; `x2:real`;
                  `y2:real`; `x3:real`; `y3:real`] EKUMMER3G_MUL) THEN
    ASM_REWRITE_TAC[ec_ekummer3g] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:real` THEN
    SIMP_TAC[]] THEN
  UNDISCH_TAC
   `ec_add(ec_fam3 (--(&3)) a c) (SOME(x1,y1)) (SOME(x2,y2)) = NONE` THEN
  REWRITE_TAC[ec_fam3; EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `y2 = --y1` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EC_FAM3_CURVE]) THEN
  SUBGOAL_THEN `~(x2 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `y1:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `c:real` REAL_LT_POW_2) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`--inv(x2:real)`; `&0`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ec_ekummer3g; eisk_mul; eisk_cube;
               PAIR_EQ] THEN
  UNDISCH_TAC `y1 pow 2 = x2 pow 3 + --(&3) * (a * x2 + c) pow 2` THEN
  UNDISCH_TAC `~(x2 = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A cube value (y,-(a x + c)) = (s,t)^3 forces x = s^2 + 3 t^2, and         *)
(* R = (X,s X) with X = s^2 - (2a/3 - t)^2 maps to (x,y). X = 0 would give   *)
(* 4 a^3 = -9 c, since 9 c + 4 a^3 = -9 (3 t + a) X.                         *)
(* ------------------------------------------------------------------------- *)

let EKUMMER3G_IMAGE = prove
 (`!a c x y s t.
        rational a /\ rational c /\ ~(&4 * a pow 3 = --(&9) * c) /\
        rational s /\ rational t /\
        ec_curve(ec_fam3 (--(&3)) a c) (SOME(x,y)) /\
        (y,--(a * x + c)) = eisk_cube(s,t)
        ==> ?R. ec_curve(ec_fam3 (&1) a ((&9 * c + &4 * a pow 3) / &27)) R /\
                ec_iso3g (&1) a ((&9 * c + &4 * a pow 3) / &27) R =
                SOME(x,y)`,
  REWRITE_TAC[EC_FAM3_CURVE; eisk_cube; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x = s pow 2 + &3 * t pow 2` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC REAL_POW_EQ_ODD THEN EXISTS_TAC `3` THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ODD_CONV) THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + --(&3) * (a * x + c) pow 2`;
      `y = s pow 3 - &9 * s * t pow 2`;
      `--(a * x + c) = &3 * s pow 2 * t - &3 * t pow 3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:real`)) THEN
  SUBGOAL_THEN
   `c = &3 * t pow 3 - &3 * s pow 2 * t - a * (s pow 2 + &3 * t pow 2)`
  SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `rational(s pow 2 - (&2 * a / &3 - t) pow 2)` MP_TAC THENL
   [RATIONAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(s pow 2 - (&2 * a / &3 - t) pow 2 = &0)` MP_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(&4 * a pow 3 =
        --(&9) * (&3 * t pow 3 - &3 * s pow 2 * t -
                  a * (s pow 2 + &3 * t pow 2)))` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `s pow 2 - (&2 * a / &3 - t) pow 2 = &0` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `X = s pow 2 - (&2 * a / &3 - t) pow 2` THEN
  REPEAT DISCH_TAC THEN
  EXISTS_TAC `SOME(X:real,s * X)` THEN
  ASM_REWRITE_TAC[EC_FAM3_CURVE; ec_iso3g; option_INJ; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    UNDISCH_TAC `s pow 2 - (&2 * a / &3 - t) pow 2 = X` THEN
    CONV_TAC REAL_RING;
    UNDISCH_TAC `s pow 2 - (&2 * a / &3 - t) pow 2 = X` THEN
    UNDISCH_TAC `~(X = &0)` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `s pow 2 - (&2 * a / &3 - t) pow 2 = X` THEN
    UNDISCH_TAC `~(X = &0)` THEN CONV_TAC REAL_FIELD]);;

let EC_EKUMMER3G_CUBE = prove
 (`!a c P w. rational a /\ rational c /\ ~(c = &0) /\
             ~(&4 * a pow 3 = --(&9) * c) /\ w IN ring_carrier eisk_field /\
             ec_curve(ec_fam3 (--(&3)) a c) P /\
             ec_ekummer3g a c P = ring_pow eisk_field w 3
             ==> ?R. ec_curve(ec_fam3 (&1) a
                                ((&9 * c + &4 * a pow 3) / &27)) R /\
                     ec_iso3g (&1) a ((&9 * c + &4 * a pow 3) / &27) R = P`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[EISK_FIELD; ec_ekummer3g] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `NONE:(real#real)option` THEN
    REWRITE_TAC[ec_iso3g; EC_FAM3_CURVE];
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `s:real`; `t:real`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EKUMMER3G_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`s:real`; `t:real`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness. For x = m/e^2, y = n/e^3 in lowest terms, L = a m e + c e^3,  *)
(* we have (n - L sqrt(-3)) (n + L sqrt(-3)) = m^3 in ZZ[omega], and every   *)
(* common divisor of the two factors divides 72 c^3: it divides 2n and       *)
(* 2 L sqrt(-3), hence 2 (a m + c e^2) sqrt(-3) as gcd(n,e) = 1, hence       *)
(* (2 c e^2 sqrt(-3))^3 as it divides m^3, hence 8 c^3 sqrt(-3)^3 as         *)
(* gcd(m,e) = 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let EKUMMER3G_SPLIT = prove
 (`!a c m n e L:int.
        coprime(m,e) /\ coprime(n,e) /\ L = a * m * e + c * e pow 3 /\
        n pow 2 + &3 * L pow 2 = m pow 3
        ==> ?d g. ring_divides eisenstein_ring d (&5184 * c pow 6,&0) /\
                  (n - L,--(&2) * L) =
                  ring_mul eisenstein_ring d (ring_pow eisenstein_ring g 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`eisenstein_ring`; `(n - L,--(&2) * L):int#int`;
                 `(n + L,&2 * L):int#int`; `(m,&0):int#int`;
                 `(&72 * c pow 3,&0):int#int`] UFD_CUBE_SPLIT) THEN
  REWRITE_TAC[UFD_EISENSTEIN_RING; EISENSTEIN_CARRIER;
              EISENSTEIN_RING_POW_INT] THEN
  SUBGOAL_THEN `(&72 * c pow 3) pow 2 = &5184 * (c:int) pow 6`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
    UNDISCH_TAC `n pow 2 + &3 * L pow 2 = (m:int) pow 3` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  X_GEN_TAC `g:int#int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?u v:int. u * n + v * e = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(n:int,e)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?U V:int. U * m pow 3 + V * e pow 6 = &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime((m:int) pow 3,e pow 6)` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW]; ALL_TAC] THEN
    SPEC_TAC(`(e:int) pow 6`,`E:int`) THEN
    SPEC_TAC(`(m:int) pow 3`,`M:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides eisenstein_ring g (&2 * n,&0) /\
                ring_divides eisenstein_ring g (&2 * L,&4 * L) /\
                ring_divides eisenstein_ring g (m pow 3,&0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(&2 * n,&0) = ring_add eisenstein_ring (n - L,--(&2) * L)
                                               (n + L,&2 * L)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_DIVIDES_ADD]];
      SUBGOAL_THEN
       `(&2 * L,&4 * L) = ring_sub eisenstein_ring (n + L,&2 * L)
                                                   (n - L,--(&2) * L)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_DIVIDES_SUB]];
      SUBGOAL_THEN
       `(m pow 3,&0) = ring_mul eisenstein_ring (n - L,--(&2) * L)
                                                (n + L,&2 * L)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
        UNDISCH_TAC `n pow 2 + &3 * L pow 2 = (m:int) pow 3` THEN
        CONV_TAC INT_RING;
        ASM_SIMP_TAC[RING_DIVIDES_RMUL; EISENSTEIN_CARRIER]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring g
     (&2 * (a * m + c * e pow 2),&4 * (a * m + c * e pow 2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(&2 * (a * m + c * e pow 2),&4 * (a * m + c * e pow 2)) =
      ring_add eisenstein_ring
       (ring_mul eisenstein_ring
         (u * (a * m + c * e pow 2),&2 * u * (a * m + c * e pow 2))
         (&2 * n,&0))
       (ring_mul eisenstein_ring (v,&0) (&2 * L,&4 * L))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
      MAP_EVERY UNDISCH_TAC
       [`u * n + v * (e:int) = &1`; `L = a * m * e + c * (e:int) pow 3`] THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[RING_DIVIDES_ADD; RING_DIVIDES_LMUL; EISENSTEIN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring g
     (--(&24) * c pow 3 * e pow 6,--(&48) * c pow 3 * e pow 6)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(--(&24) * c pow 3 * e pow 6,--(&48) * c pow 3 * e pow 6) =
      ring_sub eisenstein_ring
       (ring_mul eisenstein_ring
         (--(&12) * (a * m + c * e pow 2) pow 2 +
          &36 * a * m * (a * m + c * e pow 2) - &36 * a pow 2 * m pow 2,&0)
         (&2 * (a * m + c * e pow 2),&4 * (a * m + c * e pow 2)))
       (ring_mul eisenstein_ring (--(&24) * a pow 3,--(&48) * a pow 3)
         (m pow 3,&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN CONV_TAC INT_RING;
      ASM_SIMP_TAC[RING_DIVIDES_SUB; RING_DIVIDES_LMUL; EISENSTEIN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring g (--(&24) * c pow 3,--(&48) * c pow 3)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(--(&24) * c pow 3,--(&48) * c pow 3) =
      ring_add eisenstein_ring
       (ring_mul eisenstein_ring
         (--(&24) * c pow 3 * U,--(&48) * c pow 3 * U) (m pow 3,&0))
       (ring_mul eisenstein_ring (V,&0)
         (--(&24) * c pow 3 * e pow 6,--(&48) * c pow 3 * e pow 6))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
      UNDISCH_TAC `U * m pow 3 + V * (e:int) pow 6 = &1` THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[RING_DIVIDES_ADD; RING_DIVIDES_LMUL; EISENSTEIN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&72 * c pow 3,&0) =
    ring_mul eisenstein_ring (&1,&2) (--(&24) * c pow 3,--(&48) * c pow 3)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN CONV_TAC INT_RING;
    ASM_SIMP_TAC[RING_DIVIDES_LMUL; EISENSTEIN_CARRIER]]);;

let EC_EKUMMER3G_FINITE = prove
 (`!a c:int. ~(c = &0) /\ ~(&4 * a pow 3 = --(&9) * c)
             ==> ?C. FINITE C /\
                     !P. ec_curve(ec_fam3 (--(&3)) (real_of_int a)
                                          (real_of_int c)) P
                         ==> ?s w. s IN C /\ s IN ring_carrier eisk_field /\
                                   w IN ring_carrier eisk_field /\
                                   ec_ekummer3g (real_of_int a)
                                                (real_of_int c) P =
                                   ring_mul eisk_field s
                                            (ring_pow eisk_field w 3)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE eisk_of
     {d | ring_divides eisenstein_ring d (&5184 * c pow 6,&0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC EISENSTEIN_DIVISORS_FINITE THEN
    ASM_REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ; INT_ENTIRE;
                    INT_POW_EQ_0] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_ekummer3g; IN_IMAGE;
              IN_ELIM_THM; EC_FAM3_CURVE] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`(&1,&0):real#real`; `(&1,&0):real#real`] THEN
    REWRITE_TAC[EISK_FIELD; RATIONAL_NUM; eisk_mul; eisk_cube; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN EXISTS_TAC `(&1,&0):int#int` THEN
    REWRITE_TAC[eisk_of; int_of_num_th; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 EISENSTEIN_RING_CLAUSES)))]
    THEN REWRITE_TAC[RING_DIVIDES_1; EISENSTEIN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--(&3) * real_of_int a pow 2`;
                `--(&6) * real_of_int a * real_of_int c`;
                `--(&3) * real_of_int c pow 2`; `x:real`; `y:real`]
    RATIONAL_POINT_CUBIC_E2E3) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
    UNDISCH_TAC
     `y pow 2 = x pow 3 + --(&3) * (real_of_int a * x + real_of_int c) pow 2`
    THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
   (X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(n:int) pow 2 + &3 * (a * m * e + c * e pow 3) pow 2 = m pow 3`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th;
                int_of_num_th] THEN
    UNDISCH_TAC
     `y pow 2 = x pow 3 + --(&3) * (real_of_int a * x + real_of_int c) pow 2`
    THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0:int < e` THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `c:int`; `m:int`; `n:int`; `e:int`;
                `a * m * e + c * (e:int) pow 3`] EKUMMER3G_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int#int` (X_CHOOSE_THEN `g:int#int`
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!z:int#int. eisk_of z IN ring_carrier eisk_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; eisk_of; EISK_FIELD] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(inv(real_of_int e),&0) IN ring_carrier eisk_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[EISK_FIELD] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  EXISTS_TAC `eisk_of d` THEN
  EXISTS_TAC `ring_mul eisk_field (eisk_of g) (inv(real_of_int e),&0)` THEN
  CONJ_TAC THENL [EXISTS_TAC `d:int#int` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `eisk_of` o check
   (fun th -> is_eq(concl th) && is_pair(lhs(concl th)))) THEN
  REWRITE_TAC[EISK_OF_MUL; EISK_OF_CUBE; EISK_FIELD; EISK_CUBE_MUL] THEN
  SPEC_TAC(`eisk_cube(eisk_of g)`,`cc:real#real`) THEN
  SPEC_TAC(`eisk_of d`,`dd:real#real`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; eisk_of; eisk_mul; eisk_cube; PAIR_EQ] THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_pow_th; int_neg_th; int_add_th;
              int_of_num_th] THEN
  MAP_EVERY X_GEN_TAC [`D1:real`; `D2:real`; `C1:real`; `C2:real`] THEN
  UNDISCH_TAC `&0:int < e` THEN REWRITE_TAC[int_lt; int_of_num_th] THEN
  CONV_TAC REAL_FIELD);;

let EC_EKUMMER3G_FINITE_RAT = prove
 (`!a b:int.
        ~(b = &0) /\ ~(&4 * a pow 3 = &27 * b)
        ==> ?C. FINITE C /\
                !P. ec_curve(ec_fam3 (--(&3)) (real_of_int a)
                      ((&27 * real_of_int b - &4 * real_of_int a pow 3) /
                       &9)) P
                    ==> ?s w. s IN C /\ s IN ring_carrier eisk_field /\
                              w IN ring_carrier eisk_field /\
                              ec_ekummer3g (real_of_int a)
                               ((&27 * real_of_int b -
                                 &4 * real_of_int a pow 3) /
                                &9) P =
                              ring_mul eisk_field s (ring_pow eisk_field w 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&3 * a:int`; `(&81 * b - &12 * a pow 3):int`]
    EC_EKUMMER3G_FINITE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(b:int = &0)` THEN
    UNDISCH_TAC `~(&4 * a pow 3 = &27 * (b:int))` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real#real->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `A = real_of_int a` THEN ABBREV_TAC `B = real_of_int b` THEN
  SUBGOAL_THEN `rational A /\ rational B` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[RATIONAL_REAL_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `NONE:(real#real)option`) THEN
    REWRITE_TAC[EC_FAM3_CURVE; ec_ekummer3g];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SOME(&9 * x,&27 * y)`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ec_curve (ec_fam3 (--(&3)) A ((&27 * B - &4 * A pow 3) / &9))
                  (SOME(x,y))` THEN
    MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
    REWRITE_TAC[EC_FAM3_CURVE; int_mul_th; int_sub_th; int_pow_th;
                int_of_num_th] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + --(&3) *
       (real_of_int a * x + (&27 * real_of_int b - &4 * real_of_int a pow 3) /
        &9) pow 2` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real`; `(&27 * B - &4 * A pow 3) / &9`; `&3`; `x:real`;
                `y:real`] FAM3_EKUMMER_SCALE) THEN
  SUBGOAL_THEN
   `ec_ekummer3g (real_of_int (&3 * a))
     (real_of_int (&81 * b - &12 * a pow 3)) (SOME (&9 * x,&27 * y)) =
    ec_ekummer3g (&3 * A) (&3 pow 3 * (&27 * B - &4 * A pow 3) / &9)
     (SOME (&3 pow 2 * x,&3 pow 3 * y))` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
    REWRITE_TAC[int_mul_th; int_sub_th; int_pow_th; int_of_num_th] THEN
    REWRITE_TAC[ec_ekummer3g; PAIR_EQ] THEN CONV_TAC REAL_RING;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real#real` (X_CHOOSE_THEN `w:real#real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`s:real#real`;
    `ring_mul eisk_field (w:real#real) (inv(&3),&0)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[EISK_FIELD] THEN
    RATIONAL_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul eisk_field (ring_pow eisk_field (&3,&0) 3)
                (ec_ekummer3g A ((&27 * B - &4 * A pow 3) / &9) (SOME (x,y))) =
               ring_mul eisk_field s (ring_pow eisk_field w 3)` THEN
  SPEC_TAC(`w:real#real`,`w:real#real`) THEN
  SPEC_TAC(`s:real#real`,`s:real#real`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; EISK_FIELD; eisk_mul; eisk_cube;
              ec_ekummer3g; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;
(* ------------------------------------------------------------------------- *)
(* Weak Mordell-Weil and Mordell-Weil.                                       *)
(* ------------------------------------------------------------------------- *)

let EC_FAM3_WEAK_MORDELL_WEIL = prove
 (`!a b:int.
        ~(b = &0) /\ ~(&4 * a pow 3 = &27 * b)
        ==> ?s. FINITE s /\
                (!t. t IN s
                     ==> ec_curve(ec_fam3 (&1) (real_of_int a)
                                           (real_of_int b)) t) /\
                !P. ec_curve(ec_fam3 (&1) (real_of_int a) (real_of_int b)) P
                    ==> ?t Q. t IN s /\
                              ec_curve(ec_fam3 (&1) (real_of_int a)
                                                    (real_of_int b)) Q /\
                              P = ec_add(ec_fam3 (&1) (real_of_int a)
                                                      (real_of_int b)) t
                                   (group_pow (ec_group(ec_fam3 (&1)
                                      (real_of_int a) (real_of_int b))) Q 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] EC_KUMMER3G_FINITE) THEN
  MP_TAC(SPECL [`a:int`; `b:int`] EC_EKUMMER3G_FINITE_RAT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rational(real_of_int a) /\ rational(real_of_int b) /\
    ~(real_of_int b = &0) /\
    ~(&4 * real_of_int a pow 3 = &27 * real_of_int b)`
  MP_TAC THENL
   [REWRITE_TAC[RATIONAL_REAL_OF_INT; GSYM int_of_num_th; GSYM int_pow_th;
                GSYM int_mul_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`real_of_int a`,`A:real`) THEN
  SPEC_TAC(`real_of_int b`,`B:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `CB:real#real->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `CA:real->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `B' = (&27 * B - &4 * A pow 3) / &9` THEN
  SUBGOAL_THEN `rational B' /\ ~(B' = &0) /\
                ~(&4 * --(&3) * A pow 3 = &27 * B') /\
                ~(&4 * A pow 3 = --(&9) * B') /\
                (&9 * B' + &4 * A pow 3) / &27 = B`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B'" THEN REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      UNDISCH_TAC `~(&4 * A pow 3 = &27 * B)` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `~(B = &0)` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `~(B = &0)` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `A:real`; `B:real`] EC_FAM3_GROUP) THEN
  MP_TAC(SPECL [`--(&3)`; `A:real`; `B':real`] EC_FAM3_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; REAL_MUL_LID] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN
  ASM_REWRITE_TAC[RATIONAL_NEG_EQ; RATIONAL_NUM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(ec_fam3 (--(&3)) A B')`;
    `eisk_field`; `ec_ekummer3g A B'`;
    `{P | ?R. ec_curve(ec_fam3 (&1) A B) R /\ ec_iso3g (&1) A B R = P}`;
    `CB:real#real->bool`] GROUP_KUMMER_COKERNEL) THEN
  ASM_REWRITE_TAC[FIELD_EISK_FIELD; IN_EC_CURVE; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[EC_EKUMMER3G_NONZERO];
      ASM_SIMP_TAC[EC_EKUMMER3G_ADD];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`A:real`; `B':real`; `x:(real#real)option`; `w:real#real`]
        EC_EKUMMER3G_CUBE) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `SB:(real#real)option->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`ec_group(ec_fam3 (&1) A B)`;
    `rational_field`; `ec_kummer3g A B`;
    `{P | ?R. ec_curve(ec_fam3 (--(&3)) A B') R /\ ec_dual3g A B R = P}`;
    `CA:real->bool`] GROUP_KUMMER_COKERNEL) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_EC_CURVE; IN_ELIM_THM;
                  IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  RATIONAL_FIELD_OPS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[EC_KUMMER3G_NONZERO];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`A:real`; `B:real`; `x:(real#real)option`;
                    `y:(real#real)option`] EC_KUMMER3G_ADD) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[REAL_MUL_ASSOC];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`A:real`; `B:real`; `x:(real#real)option`; `w:real`]
        EC_KUMMER3G_CUBE) THEN
      ASM_REWRITE_TAC[ec_dual3g]];
    DISCH_THEN(X_CHOOSE_THEN `SA:(real#real)option->bool`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `IMAGE (\(t,u). ec_add(ec_fam3 (&1) A B) t (ec_dual3g A B u))
          ((SA:(real#real)option->bool) CROSS
           (SB:(real#real)option->bool))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS];
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `u:(real#real)option`] THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM IN_EC_CURVE] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) o
      check (fun th -> is_eq(concl th) &&
             rand(concl th) = `ec_curve(ec_fam3 (&1) A B)`)) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o
      check (fun th -> is_eq(concl th) &&
             rand(concl th) = `ec_add(ec_fam3 (&1) A B)`)) THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[IN_EC_CURVE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[SUBSET; IN_EC_CURVE]; ALL_TAC] THEN
    MATCH_MP_TAC EC_DUAL3G_CURVE THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "B'" THEN ASM_SMT_TAC[SUBSET; IN_EC_CURVE];
    ALL_TAC] THEN
  X_GEN_TAC `P:(real#real)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
   `ec_curve(ec_fam3 (&1) A B) P`) o
    check (free_in `SA:(real#real)option->bool` o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `h:(real#real)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R:(real#real)option` STRIP_ASSUME_TAC)
   STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
   `ec_curve(ec_fam3 (--(&3)) A B') R`) o
    check (free_in `SB:(real#real)option->bool` o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(real#real)option`; `h':(real#real)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC)
   STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ec_add(ec_fam3 (&1) A B) t (ec_dual3g A B u)`; `Q:(real#real)option`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC [`t:(real#real)option`; `u:(real#real)option`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(ec_fam3 (--(&3)) A B') u /\
                ec_curve(ec_fam3 (&1) A B) t`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET; IN_EC_CURVE]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(ec_fam3 (--(&3)) A B') (ec_iso3g (&1) A B Q)`
  ASSUME_TAC THENL
   [EXPAND_TAC "B'" THEN
    MP_TAC(SPECL [`&1`; `A:real`; `B:real`; `Q:(real#real)option`]
      EC_ISO3G_CURVE) THEN
    ASM_REWRITE_TAC[RATIONAL_NUM; REAL_MUL_RID; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real`; `B:real`; `u:(real#real)option`;
                `ec_iso3g (&1) A B Q`] EC_DUAL3G_ADD) THEN
  MP_TAC(SPECL [`A:real`; `B:real`; `Q:(real#real)option`]
    EC_DUAL3G_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `h = ec_add(ec_fam3 (&1) A B) (ec_dual3g A B u)
         (group_pow (ec_group(ec_fam3 (&1) A B)) Q 3)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fam3 (&1) A B)
     (group_pow (ec_group(ec_fam3 (&1) A B)) Q 3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_EC_CURVE] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) o
      check (fun th -> is_eq(concl th) &&
             rand(concl th) = `ec_curve(ec_fam3 (&1) A B)`)) THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN_EC_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(ec_fam3 (&1) A B)`;
    `t:(real#real)option`; `ec_dual3g A B u`;
    `group_pow (ec_group(ec_fam3 (&1) A B)) Q 3`] GROUP_MUL_ASSOC) THEN
  SUBGOAL_THEN `ec_curve(ec_fam3 (&1) A B) (ec_dual3g A B u)` ASSUME_TAC THENL
   [MATCH_MP_TAC EC_DUAL3G_CURVE THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "B'" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_EC_CURVE]);;

let EC_FAM3_MORDELL_WEIL_INT = prove
 (`!a b:int.
        ~(b = &0) /\ ~(&4 * a pow 3 = &27 * b)
        ==> finitely_generated_group
             (ec_group(ec_fam3 (&1) (real_of_int a) (real_of_int b)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_FAM3_WEAK_MORDELL_WEIL) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(real#real)option->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ec_disc(ec_fam3 (&1) (real_of_int a) (real_of_int b)) = &0)`
  MP_TAC THENL
   [REWRITE_TAC[EC_FAM3_DISC; REAL_ENTIRE; REAL_POW_EQ_0; REAL_SUB_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN
    REWRITE_TAC[REAL_MUL_LID; GSYM int_of_num_th; GSYM int_pow_th;
                GSYM int_mul_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_fam3]) THEN REWRITE_TAC[ec_fam3] THEN
  DISCH_TAC THEN MATCH_MP_TAC EC_CANHEIGHT_MORDELL_WEIL THEN
  MAP_EVERY EXISTS_TAC [`3`; `s:(real#real)option->bool`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[RATIONAL_NUM] THEN RATIONAL_TAC THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT]);;

let EC_FAM3_MORDELL_WEIL = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(&4 * a pow 3 = &27 * b)
        ==> finitely_generated_group(ec_group(ec_fam3 (&1) a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `a:real` RATIONAL_INT_FRAC) THEN
  MP_TAC(ISPEC `b:real` RATIONAL_INT_FRAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(real_of_int q = &0) /\ ~(real_of_int s = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `a:real`; `b:real`; `real_of_int(q * s)`]
    EC_FAM3_SCALE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT; int_mul_th;
                  REAL_ENTIRE] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_FINITE_GENERATION th]) THEN
  SUBGOAL_THEN
   `(real_of_int q * real_of_int s) * real_of_int p / real_of_int q =
    real_of_int(p * s) /\
    (real_of_int q * real_of_int s) pow 3 * real_of_int r / real_of_int s =
    real_of_int(q pow 3 * s pow 2 * r)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[int_mul_th; int_pow_th] THEN CONJ_TAC THEN
    UNDISCH_TAC `~(real_of_int q = &0)` THEN
    UNDISCH_TAC `~(real_of_int s = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC EC_FAM3_MORDELL_WEIL_INT THEN
  REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
  UNDISCH_TAC `~(&4 * a pow 3 = &27 * b)` THEN UNDISCH_TAC `~(b = &0)` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(real_of_int q = &0)` THEN
  UNDISCH_TAC `~(real_of_int s = &0)` THEN CONV_TAC REAL_FIELD);;

let MORDELL_WEIL_3_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        (?P. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\ ~(P = NONE) /\
             group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3 = NONE)
        ==> finitely_generated_group(ec_group(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `P:(real#real)option` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `P:(real#real)option`] EC_RATIONAL_3TORSION_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_FINITE_GENERATION
                                    th]) THEN
  MATCH_MP_TAC EC_FAM3_MORDELL_WEIL THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Example: y^2 + xy + y = x^3 (discriminant -26).                           *)
(* ------------------------------------------------------------------------- *)

let EC_26_MORDELL_WEIL = prove
 (`finitely_generated_group(ec_group(rational_field,&1,&0,&1,&0,&0))`,
  SUBGOAL_THEN `ec_disc(rational_field,&1,&0,&1,&0,&0) = --(&26)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC MORDELL_WEIL_3_TORSION THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN
  EXISTS_TAC `SOME(&0,&0):(real#real)option` THEN
  REWRITE_TAC[option_DISTINCT] THEN
  SUBGOAL_THEN `ec_curve(rational_field,&1,&0,&1,&0,&0) (SOME(&0,&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[EC_CURVE_RATIONAL_SOME; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`&1`; `&0`; `&1`; `&0`; `&0`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`ec_group(rational_field,&1,&0,&1,&0,&0)`;
     `SOME(&0,&0):(real#real)option`] GROUP_POW_3)) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[NOPAIR_RATIONAL_DIV; RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[RATIONAL_NUM] THEN
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mordell3_iface;;
type_invention_error := ellport_mordell3_tie;;
