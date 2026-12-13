(* ========================================================================= *)
(* Congruent numbers. A rational n > 0 is congruent if it is the area of a   *)
(* right triangle with rational sides, i.e. if y^2 = x^3 - n^2 x has a       *)
(* rational point with y <> 0. A finiteness criterion for E(Q) from a        *)
(* rational 2-isogeny, plus torsion from one good reduction, shows that for  *)
(* n = 1, 2, 3 these curves have only their 2-torsion points over Q. So 1,   *)
(* 2 and 3, and hence q^2, 2 q^2 and 3 q^2, are not congruent; Fermat's      *)
(* theorem that no rational right triangle has square area follows. Since    *)
(* 5, 6 and 7 are congruent, 5 is the least congruent positive integer.      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_congruent_iface = !the_interface;;
let ellport_congruent_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Congruent numbers and the curves y^2 = x^3 - n^2 x.                       *)
(* ------------------------------------------------------------------------- *)

let congruent_number = new_definition
 `congruent_number n <=>
        ?a b c. rational a /\ rational b /\ rational c /\
                &0 < a /\ &0 < b /\ a pow 2 + b pow 2 = c pow 2 /\
                a * b / &2 = n`;;

let RATIONAL_TAC =
  REPEAT(CONJ_TAC ORELSE FIRST_ASSUM ACCEPT_TAC ORELSE
         MATCH_ACCEPT_TAC RATIONAL_NUM ORELSE
         FIRST(map MATCH_MP_TAC [RATIONAL_ADD; RATIONAL_SUB; RATIONAL_MUL;
                                 RATIONAL_DIV; RATIONAL_POW; RATIONAL_NEG;
                                 RATIONAL_INV]));;

let CONGRUENT_NUMBER_CURVE = prove
 (`!n. congruent_number n
       ==> ?x y. ec_curve(rational_field,&0,&0,&0,--(n pow 2),&0)
                   (SOME(x,y)) /\
                 ~(y = &0)`,
  GEN_TAC THEN REWRITE_TAC[congruent_number; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`n * (a + c) / b`; `&2 * n pow 2 * (a + c) / b pow 2`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(a = &0) /\ ~(a + c = &0)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN DISCH_TAC THEN
    SUBGOAL_THEN `b pow 2 = &0` MP_TAC THENL
     [UNDISCH_TAC `a pow 2 + b pow 2 = c pow 2` THEN
      SUBGOAL_THEN `c = --a` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING];
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    RATIONAL_TAC;
    UNDISCH_TAC `a pow 2 + b pow 2 = c pow 2` THEN
    MAP_EVERY UNDISCH_TAC [`~(b = &0)`; `~(a = &0)`] THEN CONV_TAC REAL_FIELD;
    MAP_EVERY UNDISCH_TAC [`~(b = &0)`; `~(a = &0)`; `~(a + c = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

let CONGRUENT_NUMBER_CURVE_EQ = prove
 (`!n. rational n /\ &0 < n
       ==> (congruent_number n <=>
            ?x y. ec_curve(rational_field,&0,&0,&0,--(n pow 2),&0)
                    (SOME(x,y)) /\
                  ~(y = &0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [MATCH_ACCEPT_TAC CONGRUENT_NUMBER_CURVE; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; EC_CURVE_RATIONAL_SOME] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!A B C. rational A /\ rational B /\ rational C /\
            ~(A = &0) /\ ~(B = &0) /\
            A pow 2 + B pow 2 = C pow 2 /\ A * B = &2 * n
            ==> congruent_number n`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[congruent_number] THEN
    MAP_EVERY EXISTS_TAC [`abs A`; `abs B`; `C:real`] THEN
    ASM_SIMP_TAC[RATIONAL_ABS; GSYM REAL_ABS_NZ; REAL_POW2_ABS] THEN
    REWRITE_TAC[REAL_ARITH `x * y / &2 = (x * y) / &2`;
                GSYM REAL_ABS_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = &0) /\ ~(x pow 2 - n pow 2 = &0)` STRIP_ASSUME_TAC
  THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `~(y = &0)` THEN REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(x pow 2 - n pow 2) / y`; `&2 * n * x / y`;
    `(x pow 2 + n pow 2) / y`] THEN
  REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_ENTIRE; REAL_LT_IMP_NZ; REAL_OF_NUM_EQ;
               ARITH_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD);;

let CONGRUENT_NUMBER_SCALE = prove
 (`!n q. rational q /\ ~(q = &0)
         ==> (congruent_number(q pow 2 * n) <=> congruent_number n)`,
  SUBGOAL_THEN
   `!n q. rational q /\ ~(q = &0) /\ congruent_number n
          ==> congruent_number(q pow 2 * n)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[congruent_number] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`abs q * a`; `abs q * b`; `abs q * c`] THEN
    ASM_SIMP_TAC[RATIONAL_MUL; RATIONAL_ABS; REAL_LT_MUL;
                 GSYM REAL_ABS_NZ] THEN
    MP_TAC(SPEC `q:real` REAL_POW2_ABS) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q pow 2 * n`; `inv q`]) THEN
    ASM_SIMP_TAC[RATIONAL_INV; REAL_INV_EQ_0] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(q = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of E(Q) for y^2 = x^3 + a x^2 + b x from the 2-isogeny to      *)
(* y^2 = x^3 - 2a x^2 + (a^2 - 4b) x, when the images of both descent maps   *)
(* alpha and alpha-bar are covered by explicitly given points.               *)
(* ------------------------------------------------------------------------- *)

let ISOG2_RAT_HYPS = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
         ==> field rational_field /\
             ~(ring_of_num rational_field 2 = ring_0 rational_field) /\
             a IN ring_carrier rational_field /\
             b IN ring_carrier rational_field /\
             ~(b = ring_0 rational_field) /\
             ~(ring_sub rational_field (ring_pow rational_field a 2)
                (ring_mul rational_field (ring_of_num rational_field 4) b) =
               ring_0 rational_field) /\
             ring_neg rational_field
              (ring_mul rational_field (ring_of_num rational_field 2) a) =
             --(&2 * a) /\
             ring_sub rational_field (ring_pow rational_field a 2)
              (ring_mul rational_field (ring_of_num rational_field 4) b) =
             a pow 2 - &4 * b /\
             ring_0 rational_field = &0 /\
             rational(--(&2 * a)) /\ rational(a pow 2 - &4 * b) /\
             ~(a pow 2 - &4 * b = &0) /\
             ~((--(&2 * a)) pow 2 - &4 * (a pow 2 - &4 * b) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  RATIONAL_FIELD_OPS; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_RING);;

let ISOG2_RAT_FACTS = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
   ==> (!p. ec_curve(rational_field,&0,a,&0,b,&0) p
            ==> ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0)
                 (ec_isog2 rational_field (a,b) p) /\
                ec_isog2_dual rational_field (a,b)
                 (ec_isog2 rational_field (a,b) p) =
                ec_add(rational_field,&0,a,&0,b,&0) p p /\
                rational(ec_isog2_alpha rational_field (a,b) p) /\
                ~(ec_isog2_alpha rational_field (a,b) p = &0)) /\
       (!p q. ec_curve(rational_field,&0,a,&0,b,&0) p /\
              ec_curve(rational_field,&0,a,&0,b,&0) q
              ==> ?w. rational w /\
                      ec_isog2_alpha rational_field (a,b)
                       (ec_add(rational_field,&0,a,&0,b,&0) p q) *
                      (ec_isog2_alpha rational_field (a,b) p *
                       ec_isog2_alpha rational_field (a,b) q) = w pow 2) /\
       (!q. ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) q
            ==> rational(ec_isog2_alpha rational_field
                          (--(&2 * a),a pow 2 - &4 * b) q) /\
                ~(ec_isog2_alpha rational_field
                   (--(&2 * a),a pow 2 - &4 * b) q = &0)) /\
       (!q r. ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0)
                q /\
              ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0)
                r
              ==> ?w. rational w /\
                      ec_isog2_alpha rational_field
                       (--(&2 * a),a pow 2 - &4 * b)
                       (ec_add(rational_field,&0,--(&2 * a),&0,
                               a pow 2 - &4 * b,&0) q r) *
                      (ec_isog2_alpha rational_field
                        (--(&2 * a),a pow 2 - &4 * b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * a),a pow 2 - &4 * b) r) = w pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISOG2_RAT_HYPS) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`]
                                th))
   [EC_ISOG2_CURVE; EC_ISOG2_DUAL_ISOG2; EC_ISOG2_ALPHA_NONZERO;
    EC_ISOG2_ALPHA_MUL] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`rational_field`;
     `ring_neg rational_field
       (ring_mul rational_field (ring_of_num rational_field 2) a)`;
     `ring_sub rational_field (ring_pow rational_field a 2)
       (ring_mul rational_field (ring_of_num rational_field 4) b)`] th))
   [EC_ISOG2_ALPHA_NONZERO; EC_ISOG2_ALPHA_MUL] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

let ISOG2_RAT_IMAGES = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
   ==> (!r. ec_curve(rational_field,&0,a,&0,b,&0) r
            ==> ((?q. ec_curve(rational_field,&0,--(&2 * a),&0,
                               a pow 2 - &4 * b,&0) q /\
                      ec_isog2_dual rational_field (a,b) q = r) <=>
                 ?w. rational w /\
                     ec_isog2_alpha rational_field (a,b) r = w pow 2)) /\
       (!q. ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) q
            ==> ((?p. ec_curve(rational_field,&0,a,&0,b,&0) p /\
                      ec_isog2 rational_field (a,b) p = q) <=>
                 ?w. rational w /\
                     ec_isog2_alpha rational_field
                      (--(&2 * a),a pow 2 - &4 * b) q = w pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISOG2_RAT_HYPS) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (p <=> q)`) THEN CONJ_TAC THENL
     [EXISTS_TAC `NONE:(real#real)option` THEN
      REWRITE_TAC[ec_curve; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point];
      EXISTS_TAC `&1` THEN REWRITE_TAC[RATIONAL_NUM] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`]
      EC_ISOG2_DUAL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM];
    DISCH_TAC THEN REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (p <=> q)`) THEN CONJ_TAC THENL
     [EXISTS_TAC `NONE:(real#real)option` THEN
      REWRITE_TAC[ec_curve; ec_isog2];
      EXISTS_TAC `&1` THEN REWRITE_TAC[RATIONAL_NUM] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`] EC_ISOG2_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM]]);;

let ISOG2_RAT_GROUPS = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
   ==> abelian_group(ec_group(rational_field,&0,a,&0,b,&0)) /\
       group_carrier(ec_group(rational_field,&0,a,&0,b,&0)) =
       ec_curve(rational_field,&0,a,&0,b,&0) /\
       group_id(ec_group(rational_field,&0,a,&0,b,&0)) = NONE /\
       group_inv(ec_group(rational_field,&0,a,&0,b,&0)) =
       ec_neg(rational_field,&0,a,&0,b,&0) /\
       group_mul(ec_group(rational_field,&0,a,&0,b,&0)) =
       ec_add(rational_field,&0,a,&0,b,&0) /\
       abelian_group(ec_group(rational_field,&0,--(&2 * a),&0,
                              a pow 2 - &4 * b,&0)) /\
       group_carrier(ec_group(rational_field,&0,--(&2 * a),&0,
                              a pow 2 - &4 * b,&0)) =
       ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) /\
       group_id(ec_group(rational_field,&0,--(&2 * a),&0,
                         a pow 2 - &4 * b,&0)) = NONE /\
       group_inv(ec_group(rational_field,&0,--(&2 * a),&0,
                          a pow 2 - &4 * b,&0)) =
       ec_neg(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) /\
       group_mul(ec_group(rational_field,&0,--(&2 * a),&0,
                          a pow 2 - &4 * b,&0)) =
       ec_add(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) /\
       group_homomorphism
        (ec_group(rational_field,&0,a,&0,b,&0),
         ec_group(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0))
        (ec_isog2 rational_field (a,b)) /\
       group_homomorphism
        (ec_group(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0),
         ec_group(rational_field,&0,a,&0,b,&0))
        (ec_isog2_dual rational_field (a,b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISOG2_RAT_HYPS) THEN
  MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`]
    EC_ISOG2_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`]
    EC_ISOG2_DUAL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `&0`] EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`&0`; `--(&2 * a)`; `&0`; `a pow 2 - &4 * b`; `&0`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; EC_DISC_ISOG2_FORM] THEN
  REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; DE_MORGAN_THM] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let GROUP_ISOGENY_HALVING = prove
 (`!G H (phi:A->B) (psi:B->A) t0 s0 x.
        group_homomorphism(G,H) phi /\ group_homomorphism(H,G) psi /\
        (!y. y IN group_carrier G ==> psi(phi y) = group_mul G y y) /\
        (!y. y IN group_carrier G
             ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                       y = group_mul G t (psi q)) /\
        (!q. q IN group_carrier H
             ==> ?s r. s IN s0 /\ r IN group_carrier G /\
                       q = group_mul H s (phi r)) /\
        t0 SUBSET group_carrier G /\ s0 SUBSET group_carrier H /\
        x IN group_carrier G
        ==> ?t s r. t IN t0 /\ s IN s0 /\ r IN group_carrier G /\
                    x = group_mul G (group_mul G t (psi s)) (group_mul G r r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
    length(fst(strip_forall(concl th))) = 1 &&
    can (find_term ((=) `t0:A->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:B` o check (fun th ->
    length(fst(strip_forall(concl th))) = 1 &&
    can (find_term ((=) `s0:B->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`t:A`; `s:B`; `r:A`] THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                              FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]);;

let ISOG2_INT_HYPS = prove
 (`!a b:int.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
        ==> rational(real_of_int a) /\ rational(real_of_int b) /\
            ~(real_of_int b = &0) /\
            ~(real_of_int a pow 2 - &4 * real_of_int b = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
              GSYM int_sub_th; GSYM int_eq] THEN
  ASM_REWRITE_TAC[]);;

let EC_ISOG2_DUAL_COVER = prove
 (`!a b:int t0 p.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,&0) p /\
        (?t w. t IN t0 /\ rational w /\
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) p *
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t =
               w pow 2)
        ==> ?t q. t IN t0 /\
                  ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0) q /\
                  p = ec_add(rational_field,&0,real_of_int a,&0,
                             real_of_int b,&0) t
                       (ec_isog2_dual rational_field
                         (real_of_int a,real_of_int b) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOG2_INT_HYPS o
    CONJ (ASSUME `~(b:int = &0)`)) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_IMAGES) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:(real#real)option` o check (fun th ->
    can (find_term ((=) `t0:(real#real)option->bool`)) (concl th) &&
    length(fst(strip_forall(concl th))) = 1)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `t:(real#real)option` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?w2. rational w2 /\
         ec_isog2_alpha rational_field (real_of_int a,real_of_int b)
          (ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
            p t) = w2 pow 2`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`p:(real#real)option`; `t:(real#real)option`] o check (fun th ->
       length(fst(strip_forall(concl th))) = 2 &&
       can (find_term ((=) `ec_isog2_alpha rational_field
             (real_of_int a,real_of_int b)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(w = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `~(ec_isog2_alpha rational_field (real_of_int a,real_of_int b) p =
          &0) /\
        ~(ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t =
          &0)`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `(w:real) pow 2`)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    EXISTS_TAC `w1 / w` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RATIONAL_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(w1:real) pow 2`)) THEN
    UNDISCH_TAC `~(w = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
     (ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0) p t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_CURVE_ADD; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                 RATIONAL_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0) p t` o
   check (fun th -> can (find_term ((=) `ec_isog2_dual rational_field
          (real_of_int a,real_of_int b)`)) (concl th) &&
          length(fst(strip_forall(concl th))) = 1 &&
          is_iff(rand(snd(strip_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:(real#real)option` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul G t (group_mul G p t) = (p:(real#real)option)`
  MP_TAC THENL
   [SUBGOAL_THEN `(p:(real#real)option) IN group_carrier G /\
                  (t:(real#real)option) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G p t = group_mul G t (p:(real#real)option)`
    SUBST1_TAC THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    SUBGOAL_THEN `group_mul G t t = group_id G:(real#real)option`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[GROUP_MUL_LID] THEN REWRITE_TAC[ec_add]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let EC_ISOG2_COVER = prove
 (`!a b:int s0 q.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2) /\
        ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                 real_of_int a pow 2 - &4 * real_of_int b,&0) q
        ==> ?s r. s IN s0 /\
                  ec_curve(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0) r /\
                  q = ec_add(rational_field,&0,--(&2 * real_of_int a),&0,
                             real_of_int a pow 2 - &4 * real_of_int b,&0)
                       (ec_neg(rational_field,&0,--(&2 * real_of_int a),&0,
                               real_of_int a pow 2 - &4 * real_of_int b,&0) s)
                       (ec_isog2 rational_field (real_of_int a,real_of_int b)
                         r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOG2_INT_HYPS o
    CONJ (ASSUME `~(b:int = &0)`)) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_IMAGES) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `H = ec_group(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:(real#real)option` o check (fun th ->
    length(fst(strip_forall(concl th))) = 1 &&
    can (find_term ((=) `s0:(real#real)option->bool`)) (concl th) &&
    can (find_term is_exists) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(real#real)option` (X_CHOOSE_THEN `w:real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
             real_of_int a pow 2 - &4 * real_of_int b,&0) s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
             real_of_int a pow 2 - &4 * real_of_int b,&0)
     (ec_add(rational_field,&0,--(&2 * real_of_int a),&0,
             real_of_int a pow 2 - &4 * real_of_int b,&0) q s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
    RATIONAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w2. rational w2 /\
         ec_isog2_alpha rational_field
          (--(&2 * real_of_int a),real_of_int a pow 2 - &4 * real_of_int b)
          (ec_add(rational_field,&0,--(&2 * real_of_int a),&0,
                  real_of_int a pow 2 - &4 * real_of_int b,&0) q s) =
         w2 pow 2`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`q:(real#real)option`; `s:(real#real)option`] o check (fun th ->
       length(fst(strip_forall(concl th))) = 2 &&
       can (find_term ((=) `ec_isog2_alpha rational_field
         (--(&2 * real_of_int a),real_of_int a pow 2 - &4 * real_of_int b)`))
         (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w1 / w` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RATIONAL_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_isog2_alpha rational_field
         (--(&2 * real_of_int a),real_of_int a pow 2 - &4 * real_of_int b)
         q = &0) /\
      ~(ec_isog2_alpha rational_field
         (--(&2 * real_of_int a),real_of_int a pow 2 - &4 * real_of_int b)
         s = &0)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(w:real) pow 2`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(w1:real) pow 2`)) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ec_add(rational_field,&0,--(&2 * real_of_int a),&0,
           real_of_int a pow 2 - &4 * real_of_int b,&0) q s` o
   check (fun th -> can (find_term ((=) `ec_isog2 rational_field
          (real_of_int a,real_of_int b)`)) (concl th) &&
          length(fst(strip_forall(concl th))) = 1 &&
          is_iff(rand(snd(strip_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(real#real)option` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`s:(real#real)option`; `r:(real#real)option`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(q:(real#real)option) IN group_carrier H /\
    (s:(real#real)option) IN group_carrier H`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `q = group_mul H (group_inv H s) (group_mul H q s:(real#real)option)`
  MP_TAC THENL
   [SUBGOAL_THEN `group_mul H q s = group_mul H s (q:(real#real)option)`
    SUBST1_TAC THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID] THEN
    REWRITE_TAC[ec_add];
    ASM_REWRITE_TAC[]]);;

let EC_ISOG2_FINITE_POINTS = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!p. ec_curve(rational_field,&0,real_of_int a,&0,
                      real_of_int b,&0) p
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) p *
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s) = NONE) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> FINITE(group_carrier(ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOG2_INT_HYPS o
    CONJ (ASSUME `~(b:int = &0)`)) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] MORDELL_WEIL_ISOG2) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0)` THEN
  ABBREV_TAC `H = ec_group(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0)` THEN
  ABBREV_TAC `fi = ec_isog2 rational_field (real_of_int a,real_of_int b)` THEN
  ABBREV_TAC
   `fd = ec_isog2_dual rational_field (real_of_int a,real_of_int b)` THEN
  DISCH_THEN(fun gth ->
    let ths = CONJUNCTS gth in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 5 ths; el 10 ths; el 11 ths] THEN
    let gr = REWRITE_RULE[IN] (end_itlist CONJ
              [el 1 ths; el 2 ths; el 3 ths; el 4 ths;
               el 6 ths; el 7 ths; el 8 ths; el 9 ths]) in
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t0:(real#real)option->bool) SUBSET group_carrier G /\
      (s0:(real#real)option->bool) SUBSET group_carrier H /\
      (!t. t IN t0 ==> group_mul G t t = group_id G) /\
      (!s. s IN s0 ==> group_mul G (fd s) (fd s) = group_id G) /\
      (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
      (!y. y IN group_carrier G
           ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                     y = group_mul G t (fd q)) /\
      (!q. q IN group_carrier H
           ==> ?s r. s IN IMAGE (group_inv H) s0 /\ r IN group_carrier G /\
                     q = group_mul H s (fi r))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[gr; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `s:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN EXPAND_TAC "fd" THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fd" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `t0:(real#real)option->bool`;
                       `y:(real#real)option`] EC_ISOG2_DUAL_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[];
        X_GEN_TAC `q:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `s0:(real#real)option->bool`;
                       `q:(real#real)option`] EC_ISOG2_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[]];
      ALL_TAC]) THEN
  MATCH_MP_TAC GROUP_FG_DOUBLING_FINITE THEN
  EXISTS_TAC `{group_mul G t ((fd:(real#real)option->(real#real)option)
                (group_inv H s)) | t IN t0 /\ s IN s0}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `group_homomorphism(H,G)
      (fd:(real#real)option->(real#real)option)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC GROUP_INV THEN ASM_SMT_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN
     `(t:(real#real)option) IN group_carrier G /\
      (s:(real#real)option) IN group_carrier H`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME `group_homomorphism(H,G)
        (fd:(real#real)option->(real#real)option)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(fd:(real#real)option->(real#real)option) s IN
                  group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(H,G)
        (fd:(real#real)option->(real#real)option)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW;
                 GROUP_POW_2] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    X_GEN_TAC `x:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `H:((real#real)option)group`;
                   `fi:(real#real)option->(real#real)option`;
                   `fd:(real#real)option->(real#real)option`;
                   `t0:(real#real)option->bool`;
                   `IMAGE (group_inv H) (s0:(real#real)option->bool)`;
                   `x:(real#real)option`] GROUP_ISOGENY_HALVING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s0:(real#real)option->bool) SUBSET group_carrier H` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]]);;

let RATIONAL_ISOG2_ALPHA_POINTS = prove
 (`!a b:int t0.
        ~(b = &0) /\
        (!d. d divides b /\ ~(d = &0)
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t * real_of_int d =
                       w pow 2)
        ==> !p. ec_curve(rational_field,&0,real_of_int a,&0,
                         real_of_int b,&0) p
                ==> ?t w. t IN t0 /\ rational w /\
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) p *
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) t =
                          w pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:(real#real)option` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`a:int`; `b:int`; `p:(real#real)option`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `w1:real`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(real#real)option` (X_CHOOSE_THEN `w2:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`t:(real#real)option`; `w1 * w2 / real_of_int d`] THEN
  ASM_SIMP_TAC[RATIONAL_MUL; RATIONAL_DIV; RATIONAL_REAL_OF_INT] THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ec_isog2_alpha rational_field (real_of_int a,real_of_int b) p *
     real_of_int d = w1 pow 2`;
    `ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t *
     real_of_int d = w2 pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let EC_ISOG2_FINITE = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!d. d divides b /\ ~(d = &0)
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t * real_of_int d =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s) = NONE) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> FINITE(group_carrier(ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EC_ISOG2_FINITE_POINTS THEN
  MAP_EVERY EXISTS_TAC
   [`t0:(real#real)option->bool`; `s0:(real#real)option->bool`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RATIONAL_ISOG2_ALPHA_POINTS THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Torsion from one good reduction; a finite E(Q) is all torsion.            *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_FROM_REDUCTION = prove
 (`!p a b c s.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        FINITE s /\
        s SUBSET {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                    P n = NONE} /\
        CARD(group_carrier(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                                    rat_reduce p b,rat_reduce p c)))
        <= CARD s
        ==> {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,&0,a,&0,b,c))
                               P n = NONE} = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`]
    EC_REDUCE_CURVE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                                  rat_reduce p b,rat_reduce p c))) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `&0:int`; `rat_reduce p a`;
                   `&0:int`; `rat_reduce p b`; `rat_reduce p c`]
      EC_CARD_FIBRES) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `NONE:(int#int)option` THEN REWRITE_TAC[IN; ec_curve];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`]
    EC_TORSION_REDUCTION_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
             ?n. ~(n = 0) /\
                 group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n =
                 NONE}` THEN
  ABBREV_TAC
   `N = CARD(group_carrier(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                                    rat_reduce p b,rat_reduce p c)))` THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(real#real)option->bool`; `t:(real#real)option->bool`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`CARD(t:(real#real)option->bool)`; `N:num`] DIVIDES_LE) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `x <= CARD(s:(real#real)option->bool)`)
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(N = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[]; ARITH_TAC]);;

let EC_RATIONAL_FINITE_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE(group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)))
        ==> {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                     NONE} =
            ec_curve(rational_field,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun gth ->
    RULE_ASSUM_TAC(REWRITE_RULE[gth]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
    X_GEN_TAC `P:(real#real)option` THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> (p /\ q <=> p)`) THEN DISCH_TAC THEN
    EXISTS_TAC `group_element_order
                 (ec_group(rational_field,a1,a2,a3,a4,a6)) P` THEN
    MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`]
      FINITE_GROUP_ELEMENT_ORDER_NONZERO) THEN
    MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`] GROUP_POW_ELEMENT_ORDER) THEN
    REWRITE_TAC[gth; IN] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* n = 1: y^2 = x^3 - x, isogenous to y^2 = x^3 + 4x.                        *)
(* ------------------------------------------------------------------------- *)

let CONG_INT_DIVIDES_NEG1 = prove
 (`!d:int. d divides --(&1) /\ ~(d = &0) ==> d = &1 \/ d = --(&1)`,
  REWRITE_TAC[INT_DIVIDES_RNEG; INT_DIVIDES_ONE] THEN INT_ARITH_TAC);;

let CONG_INT_DIVIDES_4 = prove
 (`!d:int. d divides &4 /\ &0 < d ==> d = &1 \/ d = &2 \/ d = &4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `4`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:int = &n` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  UNDISCH_TAC `n divides 4` THEN UNDISCH_TAC `n <= 4` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  REWRITE_TAC[ARITH_RULE `(n:num) <= 4 <=> n < 5`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CONG1_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&1),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&4,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &4 * x)`,
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT STRIP_TAC THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN REAL_ARITH_TAC);;

let CONG1_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&0,&0,--(&1),&0)))`,
  MP_TAC(SPECL [`&0:int`; `--(&1):int`;
                `{NONE, SOME(&0:real,&0:real)}`;
                `{NONE, SOME(&2:real,&4:real)}`] EC_ISOG2_FINITE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &0) = &0`;
              REAL_ARITH `&0 pow 2 - &4 * --(&1) = &4`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONG1_CURVE_CLAUSES; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
                EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CONG_INT_DIVIDES_NEG1) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THENL
     [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&1`]] THEN
    REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                int_neg_th; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONG1_CURVE_CLAUSES; CONJUNCT1 ec_curve; RATIONAL_NUM] THEN
    REWRITE_TAC[ec_isog2_dual; o_THM; ec_isog2; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[ec_cov_point; CONJUNCT1 ec_add] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_NUM; RATIONAL_CLOSED] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&2`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0:int`; `&4:int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONG1_CURVE_CLAUSES]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &4`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `~(real_of_int d = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` CONG_INT_DIVIDES_4) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MAP_EVERY EXISTS_TAC [`SOME(&2:real,&4:real)`; `w:real`];
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &2`]] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
  CONV_TAC REAL_FIELD);;

let CONG1_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&1),&0) =
   {NONE, SOME(&0,&0), SOME(&1,&0), SOME(--(&1),&0)}`,
  REWRITE_TAC[GSYM EC_X3_MINUS_X_TORSION] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EC_RATIONAL_FINITE_TORSION THEN
  REWRITE_TAC[CONG1_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* n = 2: y^2 = x^3 - 4x, whose points were found in flt4.ml.                *)
(* ------------------------------------------------------------------------- *)

let CONG2_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&4),&0) =
   {NONE, SOME(&0,&0), SOME(&2,&0), SOME(--(&2),&0)}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  REWRITE_TAC[IN] THEN CONJ_TAC THENL [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(MATCH_MP FLT4_CURVE_EXPONENT_TWO th)) THEN
    REWRITE_TAC[FLT4_CURVE_CLAUSES; EC_ADD_EQ_NONE;
                RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[FLT4_CURVE_CLAUSES; RATIONAL_NUM;
                                   RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* n = 3: y^2 = x^3 - 9x, isogenous to y^2 = x^3 + 36x. The descent on       *)
(* the latter needs k^2 = a m^4 + b n^4 to have no coprime solutions for     *)
(* (a,b) one of (2,18), (18,2), (3,12), (12,3) and (6,6): look mod 3.        *)
(* The torsion is computed by reduction mod 5.                               *)
(* ------------------------------------------------------------------------- *)

let CONG3_INT_REM_CASES = prove
 (`!x:int. x rem &3 = &0 \/ x rem &3 = &1 \/ x rem &3 = &2`,
  GEN_TAC THEN MP_TAC(SPECL [`x:int`; `&3:int`] INT_DIVISION) THEN
  INT_ARITH_TAC);;

let CONG3_INT_DIVIDES_SQUARE = prove
 (`!x:int. &3 divides x pow 2 <=> &3 divides x`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG3_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG3_INT_SQUARE_NE_2 = prove
 (`!x:int. ~((x pow 2 == &2) (mod &3))`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG3_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG3_INT_FOURTH = prove
 (`!x:int. ~(&3 divides x) ==> (x pow 4 == &1) (mod &3)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0; GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG3_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG3_INT_SUM4 = prove
 (`!m n:int. coprime(m,n) ==> ~(&3 divides m pow 4 + n pow 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_COPRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `&3:int`) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `m:int` CONG3_INT_REM_CASES) THEN
  STRIP_ASSUME_TAC(SPEC `n:int` CONG3_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG3_INT_CASES = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + &18 * n pow 4) /\
            ~(k pow 2 = &3 * m pow 4 + &12 * n pow 4) /\
            ~(k pow 2 = &6 * m pow 4 + &6 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [ASM_CASES_TAC `&3 divides (m:int)` THENL
     [ALL_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP CONG3_INT_FOURTH) THEN
      REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
      MP_TAC(SPEC `k:int` CONG3_INT_SQUARE_NE_2) THEN
      REWRITE_TAC[int_congruent] THEN
      EXISTS_TAC `&2 * d + &6 * (n:int) pow 4` THEN ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN `~(&3 divides (n:int))` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&3:int` o
        GEN_REWRITE_RULE I [INT_COPRIME]) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
      CONV_TAC INT_REDUCE_CONV;
      UNDISCH_TAC `&3 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
    SUBGOAL_THEN `&3 divides (k:int)` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
      ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&54 * (b:int) pow 4 + &6 * n pow 4` THEN CONV_TAC INT_RING;
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CONG3_INT_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    MP_TAC(SPEC `a:int` CONG3_INT_SQUARE_NE_2) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `&6 * (b:int) pow 4 + &2 * d` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    SUBGOAL_THEN `&3 divides (k:int)` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
      ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `(m:int) pow 4 + &4 * n pow 4` THEN INT_ARITH_TAC;
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
    MP_TAC(SPECL [`m:int`; `n:int`] CONG3_INT_SUM4) THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(a:int) pow 2 - n pow 4` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    SUBGOAL_THEN `&3 divides (k:int)` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
      ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&2 * (m:int) pow 4 + &2 * n pow 4` THEN INT_ARITH_TAC;
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
    MP_TAC(SPECL [`m:int`; `n:int`] CONG3_INT_SUM4) THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(m:int) pow 4 + n pow 4 - a pow 2` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING]);;

let CONG3_INT_NO_SOLUTIONS = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + &18 * n pow 4) /\
            ~(k pow 2 = &18 * m pow 4 + &2 * n pow 4) /\
            ~(k pow 2 = &3 * m pow 4 + &12 * n pow 4) /\
            ~(k pow 2 = &12 * m pow 4 + &3 * n pow 4) /\
            ~(k pow 2 = &6 * m pow 4 + &6 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o ONCE_REWRITE_RULE[INT_COPRIME_SYM]) THEN
  ASM_SIMP_TAC[CONG3_INT_CASES] THEN
  ONCE_REWRITE_TAC[INT_ADD_SYM] THEN ASM_SIMP_TAC[CONG3_INT_CASES]);;

let CONG3_BAR_DESCENT = prove
 (`!x y u d. rational y /\ rational u /\ ~(x = &0) /\
             y pow 2 = x pow 3 + &36 * x /\
             (d = &2 \/ d = &3 \/ d = &6 \/ d = &12 \/ d = &18)
             ==> ~(x = d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `~(d = &0) /\ rational d` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[RATIONAL_NUM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN SUBST_ALL_TAC THEN
   MP_TAC(MATCH_MP RATIONAL_COPRIME_FRAC (ASSUME `rational u`)) THEN
   REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
   MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
     is_eq(concl th) && lhs(concl th) = `u:real`)) THEN
   SUBGOAL_THEN `~(real_of_int m = &0) /\ ~(real_of_int n = &0)`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
         can (find_term ((=) `real_of_int m`)) (concl th))) THEN
       ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_POW_ZERO; ARITH_EQ;
                       REAL_MUL_RZERO];
       ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]];
     ALL_TAC] THEN
   ABBREV_TAC `k = y * real_of_int n pow 3 / (d * real_of_int m)` THEN
   SUBGOAL_THEN
    `k pow 2 = d * real_of_int m pow 4 + (&36 / d) * real_of_int n pow 4`
   ASSUME_TAC THENL
    [EXPAND_TAC "k" THEN
     FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       lhs(concl th) = `(y:real) pow 2`)) THEN
     MAP_EVERY UNDISCH_TAC
      [`~(d = &0)`; `~(real_of_int m = &0)`; `~(real_of_int n = &0)`] THEN
     CONV_TAC REAL_FIELD;
     ALL_TAC] THEN
   SUBGOAL_THEN `rational k` ASSUME_TAC THENL
    [EXPAND_TAC "k" THEN
     REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RATIONAL_MUL ORELSE
            MATCH_MP_TAC RATIONAL_DIV ORELSE MATCH_MP_TAC RATIONAL_POW) THEN
     ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
     ALL_TAC] THEN
   FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
     is_eq(concl th) && lhs(concl th) = `d:real`)) THEN
   RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV REAL_RAT_DIV_CONV)) THEN
   SUBGOAL_THEN `integer k` MP_TAC THENL
    [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN ASM_REWRITE_TAC[] THEN
     REPEAT(MATCH_MP_TAC INTEGER_ADD ORELSE MATCH_MP_TAC INTEGER_MUL ORELSE
            MATCH_MP_TAC INTEGER_POW ORELSE CONJ_TAC) THEN
     REWRITE_TAC[INTEGER_REAL_OF_INT; INTEGER_CLOSED];
     DISCH_THEN(MP_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
   DISCH_TAC THEN
   MP_TAC(SPECL [`m:int`; `n:int`; `int_of_real k`]
     CONG3_INT_NO_SOLUTIONS) THEN
   ASM_REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th;
                   int_of_num_th]));;

let CONG_INT_DIVIDES_NEG9 = prove
 (`!d:int. d divides --(&9) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &3 \/ d = --(&3) \/
               d = &9 \/ d = --(&9)`,
  REWRITE_TAC[INT_DIVIDES_RNEG] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `9`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `n = 1 \/ n = 3 \/ n = 9` MP_TAC THENL
   [UNDISCH_TAC `n divides 9` THEN UNDISCH_TAC `n <= 9` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 9 <=> n < 10`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC]);;

let CONG_INT_DIVIDES_36 = prove
 (`!d:int. d divides &36 /\ &0 < d
           ==> d = &1 \/ d = &2 \/ d = &3 \/ d = &4 \/ d = &6 \/ d = &9 \/
               d = &12 \/ d = &18 \/ d = &36`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `36`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:int = &n` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  UNDISCH_TAC `n divides 36` THEN UNDISCH_TAC `n <= 36` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  REWRITE_TAC[ARITH_RULE `(n:num) <= 36 <=> n < 37`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CONG3_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&9),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - &9 * x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&36,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &36 * x)`,
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT STRIP_TAC THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN REAL_ARITH_TAC);;

let CONG3_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&0,&0,--(&9),&0)))`,
  MP_TAC(SPECL [`&0:int`; `--(&9):int`;
                `{NONE, SOME(&0:real,&0:real), SOME(&3,&0), SOME(--(&3),&0)}`;
                `{NONE:(real#real)option}`] EC_ISOG2_FINITE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &0) = &0`;
              REAL_ARITH `&0 pow 2 - &4 * --(&9) = &36`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONG3_CURVE_CLAUSES; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
                EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES; RATIONAL_NUM;
                RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CONG_INT_DIVIDES_NEG9) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THENL
     [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&3`];
      MAP_EVERY EXISTS_TAC [`SOME(&3:real,&0:real)`; `&3`];
      MAP_EVERY EXISTS_TAC [`SOME(--(&3):real,&0:real)`; `&3`];
      MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&3`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&9`]] THEN
    REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                int_neg_th; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1 ec_curve; ec_isog2_dual; o_THM; ec_isog2;
                ec_cov_point; CONJUNCT1 ec_add];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&6`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0:int`; `&36:int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONG3_CURVE_CLAUSES]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &36`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `~(real_of_int d = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` CONG_INT_DIVIDES_36) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &2`; `&2`] CONG3_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &3`; `&3`] CONG3_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &2`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &6`; `&6`] CONG3_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &3`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &12`; `&12`] CONG3_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &18`; `&18`] CONG3_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &6`]] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  TRY(MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
  CONV_TAC REAL_FIELD);;

let EC_CURVE_X3_PLUS_X_MOD5 = prove
 (`ec_curve(integer_mod_ring 5,&0,&0,&0,&1,&0) =
   {NONE, SOME(&0,&0), SOME(&2,&0), SOME(&3,&0)}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN; ec_curve; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_POW; ARITH;
           IN_ELIM_THM] THEN
  REWRITE_TAC[INT_ARITH
   `&0:int <= x /\ x < &5 <=>
    x = &0 \/ x = &1 \/ x = &2 \/ x = &3 \/ x = &4`] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `p1:int = &0` THEN ASM_CASES_TAC `p1:int = &1` THEN
  ASM_CASES_TAC `p1:int = &2` THEN ASM_CASES_TAC `p1:int = &3` THEN
  ASM_CASES_TAC `p1:int = &4` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p2:int = &0` THEN ASM_CASES_TAC `p2:int = &1` THEN
  ASM_CASES_TAC `p2:int = &2` THEN ASM_CASES_TAC `p2:int = &3` THEN
  ASM_CASES_TAC `p2:int = &4` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let CONG3_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&0,&0,--(&9),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&0,&0,--(&9),&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&3,&0), SOME(--(&3),&0)}`,
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL
   [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint 5 (&0) /\ rat_pint 5 (--(&9)) /\
    ~rat_pmult 5 1 (ec_disc(rational_field,&0,&0,&0,--(&9),&0))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] THEN
    REWRITE_TAC[EC_DISC_ISOG2_FORM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`5`; `&46656:int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; GSYM num_divides] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION THEN EXISTS_TAC `5` THEN
  MP_TAC(SPECL [`5`; `&0`; `--(&9)`; `&0`] EC_REDUCE_CURVE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rat_reduce 5 (&0) = &0 /\ rat_reduce 5 (--(&9)) = &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RAT_REDUCE_0] THEN
    SUBGOAL_THEN `--(&9) = real_of_int(--(&9))` SUBST1_TAC THENL
     [REWRITE_TAC[int_neg_th; int_of_num_th]; ALL_TAC] THEN
    ASM_SIMP_TAC[RAT_REDUCE_INT] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular;
               EC_CURVE_X3_PLUS_X_MOD5] THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0:int,&0:int), SOME(&2,&0), SOME(&3,&0)} = 4 /\
    FINITE {NONE, SOME(&0:real,&0:real), SOME(&3,&0), SOME(--(&3),&0)} /\
    CARD {NONE, SOME(&0:real,&0:real), SOME(&3,&0), SOME(--(&3),&0)} = 4`
  (fun th -> REWRITE_TAC[th; LE_REFL]) THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&9)`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    STRIP_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
    [REWRITE_TAC[CONG3_CURVE_CLAUSES; ec_curve; RATIONAL_NUM;
                 RATIONAL_NEG_EQ] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV;
     DISCH_TAC THEN EXISTS_TAC `2` THEN
     ASM_SIMP_TAC[ARITH_EQ; GROUP_POW_2; IN] THEN
     REWRITE_TAC[EC_ADD_EQ_NONE; ec_add; RATIONAL_FIELD_CLAUSES] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV]));;

let CONG3_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&9),&0) =
   {NONE, SOME(&0,&0), SOME(&3,&0), SOME(--(&3),&0)}`,
  REWRITE_TAC[GSYM CONG3_TORSION] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EC_RATIONAL_FINITE_TORSION THEN
  REWRITE_TAC[CONG3_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The main results.                                                         *)
(* ------------------------------------------------------------------------- *)

let NOT_CONGRUENT_123 = prove
 (`~congruent_number(&1) /\ ~congruent_number(&2) /\ ~congruent_number(&3)`,
  REPEAT CONJ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONGRUENT_NUMBER_CURVE) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[CONG1_POINTS; CONG2_POINTS; CONG3_POINTS] THEN
  REWRITE_TAC[REWRITE_RULE[IN] (SPEC_ALL IN_INSERT); NOT_IN_EMPTY;
              REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN SMT_TAC[]);;

let NOT_CONGRUENT_123_SQUARES = prove
 (`!q. rational q /\ ~(q = &0)
       ==> ~congruent_number(q pow 2) /\
           ~congruent_number(&2 * q pow 2) /\
           ~congruent_number(&3 * q pow 2)`,
  GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [t; `q:real`] CONGRUENT_NUMBER_SCALE))
   [`&1`; `&2`; `&3`] THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; NOT_CONGRUENT_123] THEN MESON_TAC[]);;

let FERMAT_RIGHT_TRIANGLE = prove
 (`!a b c q. rational a /\ rational b /\ rational c /\ rational q /\
             &0 < a /\ &0 < b /\ a pow 2 + b pow 2 = c pow 2
             ==> ~(a * b / &2 = q pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`] REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a * b / &2 = &0 pow 2` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `q:real` NOT_CONGRUENT_123_SQUARES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[congruent_number] THEN ASM_MESON_TAC[]);;

let CONGRUENT_NUMBER_567 = prove
 (`congruent_number(&5) /\ congruent_number(&6) /\ congruent_number(&7)`,
  REWRITE_TAC[congruent_number] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&3 / &2`; `&20 / &3`; `&41 / &6`];
    MAP_EVERY EXISTS_TAC [`&3`; `&4`; `&5`];
    MAP_EVERY EXISTS_TAC [`&24 / &5`; `&35 / &12`; `&337 / &60`]] THEN
  REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let CONGRUENT_NUMBERS_LE_7 = prove
 (`!n. 1 <= n /\ n <= 7 ==> (congruent_number(&n) <=> 5 <= n)`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE
   `1 <= (n:num) /\ n <= 7 <=>
    n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7`] THEN
  MP_TAC(SPEC `&2` NOT_CONGRUENT_123_SQUARES) THEN
  REWRITE_TAC[RATIONAL_NUM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH; NOT_CONGRUENT_123; CONGRUENT_NUMBER_567]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_congruent_iface;;
type_invention_error := ellport_congruent_tie;;
