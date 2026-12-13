(* ========================================================================= *)
(* The canonical height and the height pairing on E(k) for every             *)
(* Weierstrass curve with Delta <> 0 over a number field k.                  *)
(*                                                                           *)
(* The naive height h(P) = h(x(P)) of nfmw.ml satisfies the doubling and     *)
(* parallelogram bounds on every model, not only on integral ones: every     *)
(* model is isomorphic to one with coefficients in O_k                       *)
(* (NF_EC_INTEGRAL_MODEL), and a change of variables moves h by a bounded    *)
(* amount (NF_ECHEIGHT_COV, from the heights of linear changes of the        *)
(* projective line). The Tate normalization of canheight.ml then gives the   *)
(* canonical height nf_eccanheight: it is quadratic (NF_ECCANHEIGHT_DOUBLE,  *)
(* _PARALLELOGRAM, _POW), differs from h by a bounded amount                 *)
(* (NF_ECCANHEIGHT_NAIVE), is characterized by these two properties          *)
(* (NF_ECCANHEIGHT_UNIQUE), does not depend on the model                     *)
(* (NF_ECCANHEIGHT_COV), has the Northcott property (NF_ECCANHEIGHT_FINITE)  *)
(* and vanishes exactly at the torsion points (NF_ECCANHEIGHT_EQ_0), so      *)
(* E(k)_tors is finite (NF_EC_TORSION_FINITE). The height pairing            *)
(* nf_ecpairing is symmetric and biadditive (NF_ECPAIRING) and positive      *)
(* definite on the real span of independent points                           *)
(* (NF_ECPAIRING_POSITIVE_DEFINITE): the height matrix of points P_0, ...,   *)
(* P_(r-1) is nonsingular iff they are independent                           *)
(* (NF_EC_INDEPENDENT_HEIGHT_MATRIX), as posdef.ml shows over Q.             *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfmw.ml";;
needs "Elliptic/posdef.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfcanheight_iface = !the_interface;;
let ellport_nfcanheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The canonical height: the Tate normalization of the naive height          *)
(* h(P) = h(x(P)) of nfmw.ml.                                                *)

let nf_eccanheight = define
 `nf_eccanheight (k:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) P =
        tate_height (ec_group(k,a1,a2,a3,a4,a6)) (nf_echeight k) P`;;

(* The height pairing <P,Q> = (h^(P + Q) - h^(P) - h^(Q)) / 2.               *)

let nf_ecpairing = define
 `nf_ecpairing (k:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) P Q =
        (nf_eccanheight (k,a1,a2,a3,a4,a6) (ec_add(k,a1,a2,a3,a4,a6) P Q) -
         nf_eccanheight (k,a1,a2,a3,a4,a6) P -
         nf_eccanheight (k,a1,a2,a3,a4,a6) Q) / &2`;;

(* ------------------------------------------------------------------------- *)
(* The naive height on an arbitrary model: common denominators, linear       *)
(* changes of the projective line, and the doubling and parallelogram        *)
(* bounds for every model with Delta <> 0 (NF_ECHEIGHT_BOUNDS).              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Binary forms of degree 0 and 1; linear changes of the projective line.    *)
(* ------------------------------------------------------------------------- *)

let NFNT_BINFORM_CONST = prove
 (`!r a x z:A.
        a IN ring_carrier r ==> ring_binform r 0 (\i. a) (x,z) = a`,
  SIMP_TAC[ring_binform; NUMSEG_SING; RING_SUM_SING; ring_pow; SUB_REFL;
           RING_MUL_LID; RING_MUL_RID; RING_1]);;

let NFNT_BINFORM_LINEAR = prove
 (`!r a b x z:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_binform r 1 (\i. if i = 0 then b else a) (x,z) =
            ring_add r (ring_mul r a x) (ring_mul r b z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_binform] THEN
  REWRITE_TAC[ONE; RING_SUM_CLAUSES_NUMSEG] THEN
  REWRITE_TAC[GSYM ONE; LE_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `ring_mul r b (ring_mul r (ring_pow r x 0) (ring_pow r z 1)) IN
    ring_carrier r /\
    ring_mul r a (ring_mul r (ring_pow r x 1) (ring_pow r z 0)) IN
    ring_carrier (r:A ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; RING_TAC]);;

let NFNT_LINEAR_NOT_BOTH_ZERO = prove
 (`!k a b c d x z:A.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k) /\
        ~(x = ring_0 k /\ z = ring_0 k)
        ==> ~(ring_add k (ring_mul k a x) (ring_mul k b z) = ring_0 k /\
              ring_add k (ring_mul k c x) (ring_mul k d z) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k (ring_mul k a d) (ring_mul k b c)) x =
    ring_0 k /\
    ring_mul k (ring_sub k (ring_mul k a d) (ring_mul k b c)) z =
    ring_0 (k:A ring)`
  MP_TAC THENL
   [CONJ_TAC THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_MUL]]);;

let NFNT_PHEIGHT_LINEAR_INTEGRAL = prove
 (`!k a b c d:A.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        d IN ring_carrier(ring_of_integers k) /\
        ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k)
        ==> ?C. !x z. x IN ring_carrier k /\ z IN ring_carrier k /\
                      ~(x = ring_0 k /\ z = ring_0 k)
                      ==> abs(nf_pheight k
                               (ring_add k (ring_mul k a x) (ring_mul k b z),
                                ring_add k (ring_mul k c x) (ring_mul k d z)) -
                              nf_pheight k (x,z)) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASSUME_TAC(ISPEC `k:A ring` (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `\i. if i = 0 then b else a:A`;
                 `\i. if i = 0 then d else c:A`] NF_BINFORM_UPPER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `C1:real`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `0`; `\i. if i = 0 then b else a:A`;
                 `\i. if i = 0 then d else c:A`;
                 `\i:num. ring_neg k c:A`; `\i:num. a:A`;
                 `\i:num. d:A`; `\i:num. ring_neg k b:A`;
                 `ring_sub k (ring_mul k a d) (ring_mul k b c):A`]
    NF_BINFORM_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NEG];
      ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
      MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NFNT_BINFORM_CONST; NFNT_BINFORM_LINEAR; RING_NEG] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN RING_TAC];
    DISCH_THEN(X_CHOOSE_TAC `C2:real`)] THEN
  EXISTS_TAC `abs(C1:real) + abs(C2:real)` THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `z:A`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `z:A`]) THEN
  ASM_SIMP_TAC[NFNT_BINFORM_LINEAR] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:A`; `x:A`; `z:A`]
    NFNT_LINEAR_NOT_BOTH_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NFNT_PHEIGHT_LINEAR = prove
 (`!k a b c d:A.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k)
        ==> ?C. !x z. x IN ring_carrier k /\ z IN ring_carrier k /\
                      ~(x = ring_0 k /\ z = ring_0 k)
                      ==> abs(nf_pheight k
                               (ring_add k (ring_mul k a x) (ring_mul k b z),
                                ring_add k (ring_mul k c x) (ring_mul k d z)) -
                              nf_pheight k (x,z)) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `{a:A,b,c,d}`; `\z:A. z`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k e a:A`; `ring_mul k e b:A`;
                 `ring_mul k e c:A`; `ring_mul k e d:A`]
    NFNT_PHEIGHT_LINEAR_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_mul k e a) (ring_mul k e d))
                 (ring_mul k (ring_mul k e b) (ring_mul k e c)) =
      ring_mul k (ring_pow k e 2)
                 (ring_sub k (ring_mul k a d) (ring_mul k b (c:A)))`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `z:A`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!h h' h0 C:real. h = h' ==> abs(h - h0) <= C ==> abs(h' - h0) <= C`) THEN
  TRANS_TAC EQ_TRANS
   `nf_pheight k
     (ring_mul k e (ring_add k (ring_mul k a x) (ring_mul k b z)),
      ring_mul k e (ring_add k (ring_mul k c x) (ring_mul k d (z:A))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN RING_TAC;
    MATCH_MP_TAC NF_PHEIGHT_SCALE THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; NFNT_LINEAR_NOT_BOTH_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The four results.                                                         *)
(* ------------------------------------------------------------------------- *)

let NF_EC_INTEGRAL_MODEL = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ?u b1 b2 b3 b4 b6.
                u IN ring_carrier k /\ ~(u = ring_0 k) /\
                b1 IN ring_carrier(ring_of_integers k) /\
                b2 IN ring_carrier(ring_of_integers k) /\
                b3 IN ring_carrier(ring_of_integers k) /\
                b4 IN ring_carrier(ring_of_integers k) /\
                b6 IN ring_carrier(ring_of_integers k) /\
                ec_cov(k,a1,a2,a3,a4,a6) (u,ring_0 k,ring_0 k,ring_0 k) =
                (k,b1,b2,b3,b4,b6)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `{a1:A,a2,a3,a4,a6}`; `\z:A. z`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv k d:A` THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k d a1:A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a2) d:A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a3)
       (ring_pow (ring_of_integers k) d 2):A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a4)
       (ring_pow (ring_of_integers k) d 3):A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a6)
       (ring_pow (ring_of_integers k) d 5):A`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  REPEAT(CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[EC_COV_SCALE; RING_INV; FIELD_INV_EQ_0] THEN
  REWRITE_TAC[ring_div; RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_INV; RING_INV_INV; FIELD_UNIT] THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let NF_HEIGHT_AFFINE = prove
 (`!k:A ring w r.
        number_field k /\ w IN ring_carrier k /\ ~(w = ring_0 k) /\
        r IN ring_carrier k
        ==> ?c. !x. x IN ring_carrier k
                    ==> abs(nf_height k (ring_div k (ring_sub k x r) w) -
                            nf_height k x) <= c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`; `ring_neg k r:A`; `ring_0 k:A`;
                 `w:A`] NFNT_PHEIGHT_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_NEG; RING_0] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_1 k) w)
                 (ring_mul k (ring_neg k r) (ring_0 k)) = w:A`
    SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `ring_1 k:A`]) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_1 k) x)
               (ring_mul k (ring_neg k r) (ring_1 k)) = ring_sub k x r /\
    ring_add k (ring_mul k (ring_0 k) x) (ring_mul k w (ring_1 k)) = w:A`
  (fun th -> REWRITE_TAC[th]) THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NF_PHEIGHT_DIV; RING_SUB; GSYM nf_height]);;

let NF_ECHEIGHT_COV = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k)
        ==> ?c. !P. ec_curve(k,a1,a2,a3,a4,a6) P
                    ==> abs(nf_echeight k (ec_cov_point k (u,r,s,t) P) -
                            nf_echeight k P) <= c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_pow k u 2:A`; `r:A`] NF_HEIGHT_AFFINE) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN EXISTS_TAC `abs(c:real)` THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
              nf_echeight; ec_curve] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NF_ECHEIGHT_BOUNDS = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?c d. (!P. ec_curve(k,a1,a2,a3,a4,a6) P
                       ==> abs(nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P P) -
                               &4 * nf_echeight k P) <= c) /\
                  (!P Q. ec_curve(k,a1,a2,a3,a4,a6) P /\
                         ec_curve(k,a1,a2,a3,a4,a6) Q
                         ==> nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P Q) +
                             nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P
                                             (ec_neg(k,a1,a2,a3,a4,a6) Q)) <=
                             &2 * nf_echeight k P + &2 * nf_echeight k Q + d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
    b4 IN ring_carrier k /\ b6 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_COV_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_ECHEIGHT_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (LABEL_TAC "dbl")) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_ECHEIGHT_PARALLELOGRAM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (LABEL_TAC "par")) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
    NF_ECHEIGHT_COV) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (LABEL_TAC "cov")) THEN
  ABBREV_TAC
   `g = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k):
        (A#A)option->(A#A)option` THEN
  SUBGOAL_THEN
   `(!P. ec_curve(k,a1,a2,a3,a4,a6) P
         ==> ec_curve(k,b1,b2,b3,b4,b6) ((g:(A#A)option->(A#A)option) P)) /\
    (!P Q. ec_curve(k,a1,a2,a3,a4,a6) P /\ ec_curve(k,a1,a2,a3,a4,a6) Q
           ==> g(ec_add(k,a1,a2,a3,a4,a6) P Q) =
               ec_add(k,b1,b2,b3,b4,b6) (g P) (g Q)) /\
    (!P. ec_curve(k,a1,a2,a3,a4,a6) P
         ==> g(ec_neg(k,a1,a2,a3,a4,a6) P) = ec_neg(k,b1,b2,b3,b4,b6) (g P))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> rand(concl th) = `(k,b1,b2,b3,b4,b6):A ring#A#A#A#A#A`)) THEN
    ASM_SIMP_TAC[EC_COV_CURVE; EC_COV_ADD; EC_COV_NEG; RING_0];
    ALL_TAC] THEN
  EXISTS_TAC `c1 + &5 * abs(c0:real)` THEN
  EXISTS_TAC `d1 + &6 * abs(c0:real)` THEN CONJ_TAC THENL
   [X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_curve(k:A ring,a1,a2,a3,a4,a6) (ec_add(k,a1,a2,a3,a4,a6) P P)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[EC_CURVE_ADD]; ALL_TAC] THEN
    USE_THEN "cov" (MP_TAC o SPEC `P:(A#A)option`) THEN
    USE_THEN "cov" (MP_TAC o SPEC `ec_add(k:A ring,a1,a2,a3,a4,a6) P P`) THEN
    USE_THEN "dbl" (MP_TAC o SPEC `(g:(A#A)option->(A#A)option) P`) THEN
    MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC)) ["cov"; "dbl"; "par"] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`P:(A#A)option`; `Q:(A#A)option`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve(k:A ring,a1,a2,a3,a4,a6) (ec_neg(k,a1,a2,a3,a4,a6) Q) /\
      ec_curve(k:A ring,a1,a2,a3,a4,a6) (ec_add(k,a1,a2,a3,a4,a6) P Q) /\
      ec_curve(k:A ring,a1,a2,a3,a4,a6)
       (ec_add(k,a1,a2,a3,a4,a6) P (ec_neg(k,a1,a2,a3,a4,a6) Q))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG]; ALL_TAC] THEN
    USE_THEN "cov" (MP_TAC o SPEC `P:(A#A)option`) THEN
    USE_THEN "cov" (MP_TAC o SPEC `Q:(A#A)option`) THEN
    USE_THEN "cov" (MP_TAC o SPEC `ec_add(k:A ring,a1,a2,a3,a4,a6) P Q`) THEN
    USE_THEN "cov" (MP_TAC o SPEC
     `ec_add(k:A ring,a1,a2,a3,a4,a6) P (ec_neg(k,a1,a2,a3,a4,a6) Q)`) THEN
    USE_THEN "par" (MP_TAC o SPECL
     [`(g:(A#A)option->(A#A)option) P`; `(g:(A#A)option->(A#A)option) Q`]) THEN
    MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC)) ["cov"; "dbl"; "par"] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Tate normalization along a homomorphism that changes the function     *)
(* by a bounded amount (TATE_HEIGHT_HOMOMORPHISM); the canonical height      *)
(* and the pairing on E(k), following canheight.ml and posdef.ml.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Tate normalization along a group homomorphism that changes the       *)
(* function by a bounded amount.                                             *)
(* ------------------------------------------------------------------------- *)

let TATE_HEIGHT_HOMOMORPHISM = prove
 (`!G H (f:A->B) (h:A->real) (h':B->real) c e.
        group_homomorphism(G,H) f /\
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        (!x. x IN group_carrier G ==> abs(h'(f x) - h x) <= e)
        ==> !x. x IN group_carrier G
                ==> tate_height H h' (f x) = tate_height G h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `c:real`]
    TATE_HEIGHT_CONVERGES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `((\n. (h':B->real)(group_pow H (f(x:A)) (2 EXP n)) / &4 pow n) --->
     tate_height G h x) sequentially`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_TRANSFORM THEN
    EXISTS_TAC `\n. (h:A->real)(group_pow G x (2 EXP n)) / &4 pow n` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\n. e * inv(&4) pow n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `2 EXP n`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_pow G (x:A) (2 EXP n)`) THEN
      ASM_SIMP_TAC[GROUP_POW] THEN
      SUBGOAL_THEN `&0 < &4 pow n` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_INV] THEN
      SPEC_TAC(`&4 pow n`,`z:real`) THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[real_div; GSYM REAL_SUB_RDISTRIB; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < z ==> abs z = z`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      ASM_MESON_TAC[REAL_ABS_SUB];
      REWRITE_TAC[] THEN MATCH_MP_TAC REALLIM_NULL_LMUL THEN
      MATCH_MP_TAC REALLIM_POWN THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TATE_REALLIM) THEN
  REWRITE_TAC[GSYM tate_height] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n. (h':B->real)(group_pow H (f(x:A)) (2 EXP n)) / &4 pow n` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY]);;

(* ------------------------------------------------------------------------- *)
(* The naive height on E(k) has the properties needed for the Tate           *)
(* normalization, on every model with Delta <> 0.                            *)
(* ------------------------------------------------------------------------- *)

let NF_ECHEIGHT_TATE = prove
 (`!k:A ring a1 a2 a3 a4 a6 G.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        G = ec_group(k,a1,a2,a3,a4,a6)
        ==> ?c d. abelian_group G /\
                  (!x. x IN group_carrier G
                       ==> abs(nf_echeight k (group_mul G x x) -
                               &4 * nf_echeight k x) <= c) /\
                  (!x y. x IN group_carrier G /\ y IN group_carrier G
                         ==> nf_echeight k (group_mul G x y) +
                             nf_echeight k (group_mul G x (group_inv G y)) <=
                             &2 * nf_echeight k x + &2 * nf_echeight k y +
                             d) /\
                  (!B. FINITE {x | x IN group_carrier G /\
                                   nf_echeight k x <= B}) /\
                  (!x. x IN group_carrier G ==> &0 <= nf_echeight k x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECHEIGHT_BOUNDS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:real`; `d:real`] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_POINTS_NONSINGULAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[IN] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `B:real` THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `B:real`] NF_ECHEIGHT_FINITE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM];
    ASM_MESON_TAC[NF_ECHEIGHT_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The canonical height on E(k): the group-level facts.                      *)
(* ------------------------------------------------------------------------- *)

let NF_ECCANHEIGHT_GROUP = prove
 (`!k:A ring a1 a2 a3 a4 a6 G.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        G = ec_group(k,a1,a2,a3,a4,a6)
        ==> ?c. (!x. x IN group_carrier G
                     ==> abs(tate_height G (nf_echeight k) x -
                             nf_echeight k x) <= c) /\
                (!x. x IN group_carrier G
                     ==> tate_height G (nf_echeight k) (group_mul G x x) =
                         &4 * tate_height G (nf_echeight k) x) /\
                (!x y. x IN group_carrier G /\ y IN group_carrier G
                       ==> tate_height G (nf_echeight k) (group_mul G x y) +
                           tate_height G (nf_echeight k)
                             (group_mul G x (group_inv G y)) =
                           &2 * tate_height G (nf_echeight k) x +
                           &2 * tate_height G (nf_echeight k) y) /\
                tate_height G (nf_echeight k) (group_id G) = &0 /\
                (!x. x IN group_carrier G
                     ==> tate_height G (nf_echeight k) (group_inv G x) =
                         tate_height G (nf_echeight k) x) /\
                (!x n. x IN group_carrier G
                       ==> tate_height G (nf_echeight k) (group_pow G x n) =
                           &n pow 2 * tate_height G (nf_echeight k) x) /\
                (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                         z IN group_carrier G
                         ==> tate_height G (nf_echeight k)
                               (group_mul G (group_mul G x y) z) -
                             tate_height G (nf_echeight k) (group_mul G x y) -
                             tate_height G (nf_echeight k) z =
                             (tate_height G (nf_echeight k) (group_mul G x z) -
                              tate_height G (nf_echeight k) x -
                              tate_height G (nf_echeight k) z) +
                             (tate_height G (nf_echeight k) (group_mul G y z) -
                              tate_height G (nf_echeight k) y -
                              tate_height G (nf_echeight k) z)) /\
                (!x. x IN group_carrier G
                     ==> &0 <= tate_height G (nf_echeight k) x) /\
                (!B. FINITE {x | x IN group_carrier G /\
                                 tate_height G (nf_echeight k) x <= B}) /\
                (!x. x IN group_carrier G
                     ==> (tate_height G (nf_echeight k) x = &0 <=>
                          ?n. ~(n = 0) /\ group_pow G x n = group_id G))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF_ECHEIGHT_TATE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `c / &3` THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `nf_echeight (k:A ring)`; `c:real`]
    TATE_HEIGHT_CONVERGES) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `nf_echeight (k:A ring)`; `c:real`]
    TATE_HEIGHT_DOUBLE) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `nf_echeight (k:A ring)`;
                 `c:real`; `d:real`] TATE_HEIGHT_PARALLELOGRAM) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `nf_echeight (k:A ring)`;
                 `c:real`; `d:real`] TATE_HEIGHT_QUADRATIC) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `nf_echeight (k:A ring)`; `c:real`]
    TATE_HEIGHT_POS) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `nf_echeight (k:A ring)`; `c:real`]
    TATE_HEIGHT_FINITE) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `nf_echeight (k:A ring)`;
                 `c:real`; `d:real`] TATE_HEIGHT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* Sets up the group-level facts above for (k,a1,...,a6).                    *)

let NF_ECCANHEIGHT_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_group(k:A ring,a1,a2,a3,a4,a6)`]
    NF_ECCANHEIGHT_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_POINTS_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[IN; GSYM nf_eccanheight] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC);;

let NF_ECCANHEIGHT_NAIVE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?c. !P. ec_curve(k,a1,a2,a3,a4,a6) P
                    ==> abs(nf_eccanheight(k,a1,a2,a3,a4,a6) P -
                            nf_echeight k P) <= c`,
  NF_ECCANHEIGHT_TAC THEN EXISTS_TAC `c:real` THEN FIRST_ASSUM ACCEPT_TAC);;

let NF_EC_GROUP = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> abelian_group(ec_group(k,a1,a2,a3,a4,a6)) /\
            group_carrier(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_curve(k,a1,a2,a3,a4,a6) /\
            group_id(ec_group(k,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(k,a1,a2,a3,a4,a6)) = ec_neg(k,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(k,a1,a2,a3,a4,a6)) = ec_add(k,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
    ASM_SIMP_TAC[EC_GROUP]]);;

let NF_ECCANHEIGHT_DOUBLE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                ==> nf_eccanheight(k,a1,a2,a3,a4,a6)
                     (ec_add(k,a1,a2,a3,a4,a6) P P) =
                    &4 * nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_PARALLELOGRAM = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P Q. ec_curve(k,a1,a2,a3,a4,a6) P /\
                  ec_curve(k,a1,a2,a3,a4,a6) Q
                  ==> nf_eccanheight(k,a1,a2,a3,a4,a6)
                       (ec_add(k,a1,a2,a3,a4,a6) P Q) +
                      nf_eccanheight(k,a1,a2,a3,a4,a6)
                       (ec_add(k,a1,a2,a3,a4,a6) P
                         (ec_neg(k,a1,a2,a3,a4,a6) Q)) =
                      &2 * nf_eccanheight(k,a1,a2,a3,a4,a6) P +
                      &2 * nf_eccanheight(k,a1,a2,a3,a4,a6) Q`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_NONE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> nf_eccanheight(k,a1,a2,a3,a4,a6) NONE = &0`,
  NF_ECCANHEIGHT_TAC);;

let NF_ECCANHEIGHT_NEG = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                ==> nf_eccanheight(k,a1,a2,a3,a4,a6)
                     (ec_neg(k,a1,a2,a3,a4,a6) P) =
                    nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_POW = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P n. ec_curve(k,a1,a2,a3,a4,a6) P
                  ==> nf_eccanheight(k,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(k,a1,a2,a3,a4,a6))
                                  P n) =
                      &n pow 2 *
                      nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_POS = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                ==> &0 <= nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_FINITE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !B. FINITE {P | ec_curve(k,a1,a2,a3,a4,a6) P /\
                            nf_eccanheight(k,a1,a2,a3,a4,a6) P
                            <= B}`,
  NF_ECCANHEIGHT_TAC THEN ASM_REWRITE_TAC[]);;

let NF_ECCANHEIGHT_EQ_0 = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                ==> (nf_eccanheight(k,a1,a2,a3,a4,a6) P = &0 <=>
                     ?n. ~(n = 0) /\
                         group_pow (ec_group(k,a1,a2,a3,a4,a6))
                                   P n = NONE)`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECPAIRING = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (!P Q. ec_curve(k,a1,a2,a3,a4,a6) P /\
                   ec_curve(k,a1,a2,a3,a4,a6) Q
                   ==> nf_ecpairing(k,a1,a2,a3,a4,a6) P Q =
                       nf_ecpairing(k,a1,a2,a3,a4,a6) Q P) /\
            (!P. ec_curve(k,a1,a2,a3,a4,a6) P
                 ==> nf_ecpairing(k,a1,a2,a3,a4,a6) P P =
                     nf_eccanheight(k,a1,a2,a3,a4,a6) P) /\
            (!P Q R. ec_curve(k,a1,a2,a3,a4,a6) P /\
                     ec_curve(k,a1,a2,a3,a4,a6) Q /\
                     ec_curve(k,a1,a2,a3,a4,a6) R
                     ==> nf_ecpairing(k,a1,a2,a3,a4,a6)
                          (ec_add(k,a1,a2,a3,a4,a6) P Q) R =
                         nf_ecpairing(k,a1,a2,a3,a4,a6)
                          P R +
                         nf_ecpairing(k,a1,a2,a3,a4,a6)
                          Q R)`,
  NF_ECCANHEIGHT_TAC THEN REWRITE_TAC[nf_ecpairing] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`P:(A#A)option`; `Q:(A#A)option`; `R:(A#A)option`] o
     check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NF_ECPAIRING_TORSION = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P Q n. ec_curve(k,a1,a2,a3,a4,a6) P /\
                    ec_curve(k,a1,a2,a3,a4,a6) Q /\
                    ~(n = 0) /\
                    group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n =
                    NONE
                    ==> nf_ecpairing(k,a1,a2,a3,a4,a6)
                         P Q = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NF_ECPAIRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NF_ECCANHEIGHT_NONE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NF_EC_GROUP) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. nf_ecpairing(k:A ring,a1,a2,a3,a4,a6)
         (group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) Q m) P =
        &m * nf_ecpairing(k:A ring,a1,a2,a3,a4,a6) Q P`
  MP_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THENL
     [ASM_REWRITE_TAC[nf_ecpairing; ec_add] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_curve(k:A ring,a1,a2,a3,a4,a6)
       (group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) Q m)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                     `Q:(A#A)option`; `m:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[IN];
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `nf_ecpairing(k:A ring,a1,a2,a3,a4,a6) NONE P = &0`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[nf_ecpairing; ec_add] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; REAL_OF_NUM_EQ] THEN ASM_SIMP_TAC[]]);;

let NF_ECCANHEIGHT_ADD_TORSION = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P Q n. ec_curve(k,a1,a2,a3,a4,a6) P /\
                    ec_curve(k,a1,a2,a3,a4,a6) Q /\
                    ~(n = 0) /\
                    group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n =
                    NONE
                    ==> nf_eccanheight(k,a1,a2,a3,a4,a6)
                         (ec_add(k,a1,a2,a3,a4,a6) P Q) =
                        nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`P:(A#A)option`; `Q:(A#A)option`; `n:num`] o
   MATCH_MP NF_ECPAIRING_TORSION) THEN
  ASM_REWRITE_TAC[nf_ecpairing] THEN
  SUBGOAL_THEN `nf_eccanheight(k:A ring,a1,a2,a3,a4,a6) Q = &0`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `Q:(A#A)option` o
      MATCH_MP NF_ECCANHEIGHT_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

let NF_ECPAIRING_NONE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !Q. nf_ecpairing(k,a1,a2,a3,a4,a6) NONE Q = &0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[nf_ecpairing; CONJUNCT1 ec_add; NF_ECCANHEIGHT_NONE] THEN
  REAL_ARITH_TAC);;

let NF_ECPAIRING_LINCOMB = prove
 (`!k:A ring a1 a2 a3 a4 a6 (P:num->(A#A)option) r.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        (!i. i < r ==> ec_curve(k,a1,a2,a3,a4,a6) (P i))
        ==> !c Q. ec_curve(k,a1,a2,a3,a4,a6) Q
                  ==> nf_ecpairing(k,a1,a2,a3,a4,a6)
                       (group_lincomb (ec_group(k,a1,a2,a3,a4,a6))
                                      P c r) Q =
                      sum {i | i < r}
                       (\i. real_of_int(c i) *
                            nf_ecpairing(k,a1,a2,a3,a4,a6)
                             (P i) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECPAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                 `nf_ecpairing(k:A ring,a1,a2,a3,a4,a6)`;
                 `P:num->(A#A)option`; `c:num->int`;
                 `Q:(A#A)option`; `r:num`] GROUP_PAIRING_LINCOMB) THEN
  ASM_REWRITE_TAC[IN]);;

let NF_ECCANHEIGHT_LINCOMB = prove
 (`!k:A ring a1 a2 a3 a4 a6 (P:num->(A#A)option) r.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        (!i. i < r ==> ec_curve(k,a1,a2,a3,a4,a6) (P i))
        ==> !c. nf_eccanheight(k,a1,a2,a3,a4,a6)
                 (group_lincomb (ec_group(k,a1,a2,a3,a4,a6))
                                P c r) =
                sum {i | i < r}
                 (\i. sum {j | j < r}
                       (\j. real_of_int(c i) * real_of_int(c j) *
                            nf_ecpairing(k,a1,a2,a3,a4,a6)
                             (P i) (P j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECPAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                 `nf_ecpairing(k:A ring,a1,a2,a3,a4,a6)`;
                 `P:num->(A#A)option`; `c:num->int`; `r:num`]
                GROUP_PAIRING_LINCOMB_QUADRATIC) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                 `P:num->(A#A)option`; `c:num->int`; `r:num`]
                GROUP_LINCOMB) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_INDEPENDENT_POS = prove
 (`!k:A ring a1 a2 a3 a4 a6 (P:num->(A#A)option) r c.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        group_independent (ec_group(k,a1,a2,a3,a4,a6)) P r /\
        ~(!i. i < r ==> c i = &0)
        ==> &0 < nf_eccanheight(k,a1,a2,a3,a4,a6)
                  (group_lincomb (ec_group(k,a1,a2,a3,a4,a6))
                                 P c r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_independent]) THEN
  ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                 `P:num->(A#A)option`; `c:num->int`; `r:num`]
                GROUP_LINCOMB) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECCANHEIGHT_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECCANHEIGHT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_lincomb (ec_group(k:A ring,a1,a2,a3,a4,a6))
                  (P:num->(A#A)option) c r`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_lincomb (ec_group(k:A ring,a1,a2,a3,a4,a6))
                  (P:num->(A#A)option) c r`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `~(h = &0) ==> &0 <= h ==> &0 < h`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(!i. i < r ==> (c:num->int) i = &0)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `ec_group(k:A ring,a1,a2,a3,a4,a6)`
    GROUP_INDEPENDENT_TORSION) THEN
  MAP_EVERY EXISTS_TAC [`P:num->(A#A)option`; `n:num`] THEN
  ASM_REWRITE_TAC[]);;

let NF_ECPAIRING_POSITIVE_DEFINITE = prove
 (`!k:A ring a1 a2 a3 a4 a6 (P:num->(A#A)option) r x.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        group_independent (ec_group(k,a1,a2,a3,a4,a6)) P r /\
        ~(!i. i < r ==> x i = &0)
        ==> &0 < sum {i | i < r}
                  (\i. sum {j | j < r}
                        (\j. x i * x j *
                             nf_ecpairing(k,a1,a2,a3,a4,a6)
                              (P i) (P j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECPAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_independent]) THEN
  ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `P:num->(A#A)option`; `r:num`] NF_ECCANHEIGHT_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o GSYM) THEN
  MP_TAC(ISPECL
   [`\i j. nf_ecpairing(k:A ring,a1,a2,a3,a4,a6)
            ((P:num->(A#A)option) i) (P j)`; `r:num`]
   QUADFORM_POSDEF_FROM_LATTICE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NF_ECCANHEIGHT_INDEPENDENT_POS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `B:real` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{c | c IN {c:num->int | !i. r <= i ==> c i = &0} /\
           group_lincomb (ec_group(k:A ring,a1,a2,a3,a4,a6))
                         (P:num->(A#A)option) c r IN
           {Q | ec_curve(k:A ring,a1,a2,a3,a4,a6) Q /\
                nf_eccanheight(k:A ring,a1,a2,a3,a4,a6) Q <= B}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN
      ASM_SIMP_TAC[NF_ECCANHEIGHT_FINITE] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:num->int`; `d:num->int`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                     `P:num->(A#A)option`; `c:num->int`; `d:num->int`;
                     `r:num`] GROUP_LINCOMB_EQ_ID) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `(i:num) < r` THENL [ALL_TAC; ASM_SMT_TAC[NOT_LT]] THEN
      FIRST_ASSUM(MP_TAC o SPEC `\i. (c:num->int) i - d i` o
        check (is_imp o snd o dest_forall o concl)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:num->int` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                     `P:num->(A#A)option`; `c:num->int`; `r:num`]
                    GROUP_LINCOMB) THEN
      ASM_REWRITE_TAC[IN]]]);;

let NF_EC_HEIGHT_MATRIX_NONSINGULAR = prove
 (`!k:A ring a1 a2 a3 a4 a6 (P:num->(A#A)option) r x.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        group_independent (ec_group(k,a1,a2,a3,a4,a6)) P r /\
        (!i. i < r
             ==> sum {j | j < r}
                  (\j. nf_ecpairing(k,a1,a2,a3,a4,a6)
                        (P i) (P j) * x j) = &0)
        ==> !i. i < r ==> x i = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `P:num->(A#A)option`; `r:num`; `x:num->real`]
         NF_ECPAIRING_POSITIVE_DEFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `q = &0 ==> ~(&0 < q)`) THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `(x:num->real) i *
    sum {j | j < r}
     (\j. nf_ecpairing(k:A ring,a1,a2,a3,a4,a6)
           ((P:num->(A#A)option) i) (P j) * x j)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_MUL_RZERO]]);;

let NF_EC_INDEPENDENT_HEIGHT_MATRIX = prove
 (`!k:A ring a1 a2 a3 a4 a6 (P:num->(A#A)option) r.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (group_independent (ec_group(k,a1,a2,a3,a4,a6))
                               P r <=>
             (!i. i < r ==> ec_curve(k,a1,a2,a3,a4,a6) (P i)) /\
             !x. (!i. i < r
                      ==> sum {j | j < r}
                           (\j. nf_ecpairing
                                 (k,a1,a2,a3,a4,a6) (P i) (P j) *
                                x j) = &0)
                 ==> !i. i < r ==> x i = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECPAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_independent]) THEN
      ASM_REWRITE_TAC[IN] THEN MESON_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC NF_EC_HEIGHT_MATRIX_NONSINGULAR THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `P:num->(A#A)option`] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[group_independent; IN] THEN
    X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\j. real_of_int((c:num->int) j)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_PAIRING_LINCOMB_ID THEN
      EXISTS_TAC `ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
      ASM_REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_OF_INT_CLAUSES]]]);;

let NF_EC_TORSION_FINITE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> FINITE {P | ec_curve(k,a1,a2,a3,a4,a6) P /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(k,a1,a2,a3,a4,a6)) P n =
                            NONE}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `&0` o MATCH_MP NF_ECCANHEIGHT_FINITE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:(A#A)option` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:(A#A)option` o
    MATCH_MP NF_ECCANHEIGHT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NF_ECCANHEIGHT_UNIQUE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !q. (!P. ec_curve(k,a1,a2,a3,a4,a6) P
                     ==> q(ec_add(k,a1,a2,a3,a4,a6) P P) = &4 * q P) /\
                (?e. !P. ec_curve(k,a1,a2,a3,a4,a6) P
                         ==> abs(q P - nf_echeight k P) <= e)
                ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                        ==> q P = nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e:real`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_ECHEIGHT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `d:real`
    (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `nf_echeight (k:A ring)`;
                 `q:(A#A)option->real`; `c:real`; `e:real`]
    TATE_HEIGHT_UNIQUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN; GSYM nf_eccanheight]);;

let NF_ECCANHEIGHT_COV = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6 P.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        ec_curve(k,a1,a2,a3,a4,a6) P
        ==> nf_eccanheight(k,b1,b2,b3,b4,b6) (ec_cov_point k (u,r,s,t) P) =
            nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[nf_eccanheight] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_group(k:A ring,a1,a2,a3,a4,a6)`] NF_ECHEIGHT_TATE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] NF_ECHEIGHT_COV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(k:A ring,b1,b2,b3,b4,b6)`;
                 `ec_cov_point (k:A ring) (u,r,s,t)`;
                 `nf_echeight (k:A ring)`; `nf_echeight (k:A ring)`;
                 `c:real`; `e:real`] TATE_HEIGHT_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfcanheight_iface;;
type_invention_error := ellport_nfcanheight_tie;;
