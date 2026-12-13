(* ========================================================================= *)
(* The 2-Selmer group of E: y^2 = (x - e1)(x - e2)(x - e3) over a number     *)
(* field k, with local conditions in finite precision: no completion is      *)
(* constructed, and solvability at a prime P means primitive P-integral      *)
(* solutions modulo every power of P (nf_psquare, nf_conic_locsolv,          *)
(* nf_full2_locsolv; by Hensel's lemma and compactness this is solvability   *)
(* over the completion, which is not needed here).                           *)
(*                                                                           *)
(* Solvability of the 2-covering attached to (d1,d2) depends only on the     *)
(* square classes (NF_FULL2_LOCSOLV_SQUARES), and every point of E(k) gives  *)
(* solutions at every prime (NF_EC_FULL2_DESCENT_LOCSOLV), so the descent    *)
(* image lies in the Selmer group nf_full2_selmer (NF_EC_FULL2_SELMER_IMAGE) *)
(* and 2^(rank E(k) + 2) <= |Sel_2| (NF_EC_FULL2_SELMER_RANK_BOUND). The     *)
(* local tools at odd primes: Hensel's lemma for squares (NF_PSQUARE_ODD,    *)
(* NF_PSQUARE_RESIDUE, NF_PSQUARE_UNIT_PRODUCT), conics with unit            *)
(* coefficients are solvable (NF_CONIC_LOCSOLV_UNITS), and for v(c) = 1 the  *)
(* conic is solvable iff -b/a is a square (NF_CONIC_LOCSOLV_ONE); the        *)
(* 2-coverings project to conics (NF_FULL2_LOCSOLV_CONIC).                   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfdescent.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfselmer_iface = !the_interface;;
let ellport_nfselmer_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* u is a square at P: a square to arbitrary P-adic precision.               *)

let nf_psquare = new_definition
 `nf_psquare (k:A ring) P u <=>
        !N. ?z. z IN ring_carrier k /\
                nf_pmult k P N (ring_sub k u (ring_pow k z 2))`;;

(* The conic a X^2 + b Y^2 = c Z^2 is solvable at P.                         *)

let nf_conic_locsolv = new_definition
 `nf_conic_locsolv (k:A ring) P (a,b,c) <=>
        !N. ?x y z.
            nf_pint k P x /\ nf_pint k P y /\ nf_pint k P z /\
            ~(nf_pmult k P 1 x /\ nf_pmult k P 1 y /\ nf_pmult k P 1 z) /\
            nf_pmult k P N
              (ring_sub k
                (ring_add k (ring_mul k a (ring_pow k x 2))
                            (ring_mul k b (ring_pow k y 2)))
                (ring_mul k c (ring_pow k z 2)))`;;

(* The 2-covering of E attached to (d1,d2), the intersection of quadrics     *)
(* d1 z1^2 - d2 z2^2 = (e2 - e1) w^2, d1 z1^2 - d1 d2 z3^2 = (e3 - e1) w^2   *)
(* (x - e1 = d1 z1^2, x - e2 = d2 z2^2, x - e3 = d1 d2 z3^2), is solvable    *)
(* at P.                                                                     *)

let nf_full2_locsolv = new_definition
 `nf_full2_locsolv (k:A ring) P (e1,e2,e3) (d1,d2) <=>
        !N. ?z1 z2 z3 w.
            nf_pint k P z1 /\ nf_pint k P z2 /\ nf_pint k P z3 /\
            nf_pint k P w /\
            ~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z2 /\ nf_pmult k P 1 z3 /\
              nf_pmult k P 1 w) /\
            nf_pmult k P N
              (ring_sub k
                (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                            (ring_mul k d2 (ring_pow k z2 2)))
                (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
            nf_pmult k P N
              (ring_sub k
                (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                            (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
                (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)))`;;

(* The class of x modulo squares (an element of nf_ks2 k S when x has even   *)
(* valuation outside S), and the 2-Selmer group: the pairs of classes in     *)
(* K(S,2)^2 whose 2-covering is solvable at every prime of S.               *)

let nf_sqclass = new_definition
 `nf_sqclass (k:A ring) x =
        right_coset (unit_group k)
          {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)} x`;;

let nf_full2_selmer = new_definition
 `nf_full2_selmer (k:A ring) (e1,e2,e3) =
        {(c1,c2) | c1 IN nf_ks2 k (nf_full2_bad k (e1,e2,e3)) /\
                   c2 IN nf_ks2 k (nf_full2_bad k (e1,e2,e3)) /\
                   !P d1 d2. P IN nf_full2_bad k (e1,e2,e3) /\
                             d1 IN c1 /\ d2 IN c2
                             ==> nf_full2_locsolv k P (e1,e2,e3) (d1,d2)}`;;

(* ------------------------------------------------------------------------- *)
(* Squares at a prime, and Hensel's lemma for squares at odd primes.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Ring identities.                                                          *)
(* ------------------------------------------------------------------------- *)

let SHS_SQ_SCALE_ID = prove
 (`!r:A ring u a z.
        u IN ring_carrier r /\ a IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_sub r (ring_mul r u (ring_pow r a 2))
                       (ring_pow r (ring_mul r z a) 2) =
            ring_mul r (ring_pow r a 2) (ring_sub r u (ring_pow r z 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_SQ_INV_ID = prove
 (`!r:A ring u a b.
        u IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r a b = ring_1 r
        ==> ring_mul r (ring_mul r u (ring_pow r a 2)) (ring_pow r b 2) = u`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_MUL_ID = prove
 (`!r:A ring u v z w.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        z IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r (ring_mul r u v) (ring_pow r (ring_mul r z w) 2) =
            ring_add r (ring_mul r u (ring_sub r v (ring_pow r w 2)))
                       (ring_mul r (ring_pow r w 2)
                                   (ring_sub r u (ring_pow r z 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_BASE_ID = prove
 (`!r:A ring w.
        w IN ring_carrier r
        ==> ring_sub r (ring_pow r (ring_1 r) 2) w =
            ring_neg r (ring_sub r w (ring_1 r))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_ONE_ADD_ID = prove
 (`!r:A ring s.
        s IN ring_carrier r
        ==> ring_add r (ring_1 r) (ring_sub r s (ring_1 r)) = s`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_NEWTON_SUB_ID = prove
 (`!r:A ring s e.
        s IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_sub r (ring_sub r s e) (ring_1 r) =
            ring_sub r (ring_sub r s (ring_1 r)) e`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_NEWTON_ID = prove
 (`!r:A ring s w h.
        s IN ring_carrier r /\ w IN ring_carrier r /\ h IN ring_carrier r /\
        ring_mul r (ring_mul r (ring_of_num r 2) s) h = ring_1 r
        ==> ring_sub r
              (ring_pow r
                (ring_sub r s (ring_mul r h (ring_sub r (ring_pow r s 2) w)))
                2)
              w =
            ring_pow r (ring_mul r h (ring_sub r (ring_pow r s 2) w)) 2`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_INV_SQ_ID = prove
 (`!r:A ring u z t.
        u IN ring_carrier r /\ z IN ring_carrier r /\ t IN ring_carrier r /\
        ring_mul r z t = ring_1 r
        ==> ring_sub r (ring_mul r u (ring_pow r t 2)) (ring_1 r) =
            ring_mul r (ring_sub r u (ring_pow r z 2)) (ring_pow r t 2)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_LIFT_ID = prove
 (`!r:A ring u s t v.
        u IN ring_carrier r /\ s IN ring_carrier r /\
        t IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r t v = ring_1 r
        ==> ring_sub r u (ring_pow r (ring_mul r s v) 2) =
            ring_mul r (ring_neg r (ring_pow r v 2))
              (ring_sub r (ring_pow r s 2) (ring_mul r u (ring_pow r t 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Levels: multiplication by a fixed element shifts levels boundedly.        *)
(* ------------------------------------------------------------------------- *)

let SHS_PMULT_SCALE = prove
 (`!k:A ring P c N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ c IN ring_carrier k
        ==> ?M. !x. nf_pmult k P M x ==> nf_pmult k P N (ring_mul k c x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `N + num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P
                                 (c:A)))` THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[nf_pmult] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_0] THEN
  ASM_CASES_TAC `c:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN DISJ2_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
  UNDISCH_TAC
   `&(N + num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (c:A))))
    <=
    dedekind_valuation (ring_of_integers k,k) I P (x:A)` THEN
  SIMP_TAC[GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  INT_ARITH_TAC);;

let SHS_PMULT_DIV_SQ = prove
 (`!k:A ring P e z N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e IN ring_carrier k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
        nf_pmult k P N e /\
        &1 + dedekind_valuation (ring_of_integers k,k) I P
          (ring_pow k z 2) <= &N
        ==> nf_pmult k P 1 (ring_mul k e (ring_pow k (ring_inv k z) 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `e:A = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_INV; NF_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&N <= dedekind_valuation (ring_of_integers k,k) I P (e:A)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_inv k z:A) IN ring_carrier k /\
                ~(ring_inv k z = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC
   `&1 + dedekind_valuation (ring_of_integers k,k) I P (ring_pow k (z:A) 2)
    <= &N` THEN
  ASM_SIMP_TAC[nf_pmult; RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
               NUMBER_FIELD_VALUATION_INV] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Square classes, products and valuations.                                  *)
(* ------------------------------------------------------------------------- *)

let SHS_PSQUARE_SCALE = prove
 (`!k:A ring P u a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ a IN ring_carrier k /\ nf_psquare k P u
        ==> nf_psquare k P (ring_mul k u (ring_pow k a 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_psquare] THEN STRIP_TAC THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k a 2:A`; `N:num`]
    SHS_PMULT_SCALE) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o SPEC `M:num`) THEN
  EXISTS_TAC `ring_mul k z a:A` THEN
  ASM_SIMP_TAC[RING_MUL; SHS_SQ_SCALE_ID]);;

let NF_PSQUARE_SQUARES = prove
 (`!k:A ring P u a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> (nf_psquare k P (ring_mul k u (ring_pow k a 2)) <=>
             nf_psquare k P u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_mul k u (ring_pow k a 2):A`; `ring_inv k a:A`]
      SHS_PSQUARE_SCALE) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; SHS_SQ_INV_ID;
                 FIELD_MUL_RINV];
    MATCH_MP_TAC SHS_PSQUARE_SCALE THEN ASM_REWRITE_TAC[]]);;

let NF_PSQUARE_MUL = prove
 (`!k:A ring P u v.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ v IN ring_carrier k /\
        nf_psquare k P u /\ nf_psquare k P v
        ==> nf_psquare k P (ring_mul k u v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_psquare] THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `N:num`]
    SHS_PMULT_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M1:num`) THEN
  UNDISCH_TAC `nf_psquare k P (v:A)` THEN REWRITE_TAC[nf_psquare] THEN
  DISCH_THEN(MP_TAC o SPEC `M1:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k w 2:A`; `N:num`]
    SHS_PMULT_SCALE) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(X_CHOOSE_TAC `M2:num`) THEN
  UNDISCH_TAC `nf_psquare k P (u:A)` THEN REWRITE_TAC[nf_psquare] THEN
  DISCH_THEN(MP_TAC o SPEC `M2:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul k z w:A` THEN
  ASM_SIMP_TAC[RING_MUL; SHS_MUL_ID] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_SIMP_TAC[]);;

let SHS_APPROX_VAL = prove
 (`!k:A ring P u z N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\ z IN ring_carrier k /\
        dedekind_valuation (ring_of_integers k,k) I P u < &N /\
        nf_pmult k P N (ring_sub k u (ring_pow k z 2))
        ==> ~(z = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_pow k z 2) =
            dedekind_valuation (ring_of_integers k,k) I P u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `nf_pmult k P N (ring_sub k u (ring_pow k (z:A) 2))` THEN
    ASM_SIMP_TAC[RING_POW_2; RING_MUL_LZERO; RING_0; RING_SUB_RZERO;
                 nf_pmult] THEN
    ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `ring_sub k u (ring_pow k z 2):A = ring_0 k` THENL
   [SUBGOAL_THEN `ring_pow k z 2:A = u` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[RING_SUB_EQ_0; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&N <= dedekind_valuation (ring_of_integers k,k) I P
    (ring_sub k u (ring_pow k z 2):A)`
  ASSUME_TAC THENL [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`;
                 `ring_neg k (ring_sub k u (ring_pow k z 2)):A`]
    NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_POW; NUMBER_FIELD_VALUATION_NEG;
               FND_RING_SUB_LEMMA; NTA_RING_SUB_SUB] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_INT_ARITH_TAC);;

let NF_PSQUARE_EVEN = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\ nf_psquare k P u
        ==> &2 divides dedekind_valuation (ring_of_integers k,k) I P u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_psquare] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A)))
    + 1`) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `z:A`;
     `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A))) +
      1`]
    SHS_APPROX_VAL) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  ANTS_TAC THENL [INT_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW] THEN
  REWRITE_TAC[int_divides] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma for squares at odd P: Newton's iteration.                  *)
(* ------------------------------------------------------------------------- *)

let SHS_TWO_UNIT = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2)
        ==> nf_pint k P (ring_of_num k 2) /\
            ~nf_pmult k P 1 (ring_of_num k 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  UNDISCH_TAC `~(ring_char(nf_residue_field k (P:A->bool)) = 2)` THEN
  ARITH_TAC);;

let SHS_HENSEL_STEP = prove
 (`!k:A ring P w s h n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ s IN ring_carrier k /\ h IN ring_carrier k /\
        nf_pint k P h /\ ~nf_pmult k P 1 h /\
        ring_mul k (ring_mul k (ring_of_num k 2) s) h = ring_1 k /\
        nf_pmult k P 1 (ring_sub k s (ring_1 k)) /\
        nf_pmult k P (n + 1) (ring_sub k (ring_pow k s 2) w)
        ==> ?s'. s' IN ring_carrier k /\
                 nf_pmult k P 1 (ring_sub k s' (ring_1 k)) /\
                 nf_pmult k P (SUC n + 1) (ring_sub k (ring_pow k s' 2) w)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `ring_sub k s (ring_mul k h (ring_sub k (ring_pow k s 2) w)):A` THEN
  SUBGOAL_THEN `(ring_sub k (ring_pow k s 2) w:A) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (n + 1) (ring_mul k h (ring_sub k (ring_pow k s 2) w):A)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NF_PMULT_UNIT_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; SHS_NEWTON_ID; SHS_NEWTON_SUB_ID] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `n + 1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * (n + 1)` THEN
    ASM_SIMP_TAC[NF_PMULT_POW] THEN ARITH_TAC]);;

let SHS_HENSEL = prove
 (`!k:A ring P w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        w IN ring_carrier k /\ nf_pmult k P 1 (ring_sub k w (ring_1 k))
        ==> !n. ?s. s IN ring_carrier k /\
                    nf_pmult k P 1 (ring_sub k s (ring_1 k)) /\
                    nf_pmult k P (n + 1) (ring_sub k (ring_pow k s 2) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] SHS_TWO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `ring_1 k:A` THEN
    ASM_SIMP_TAC[RING_1; RING_SUB_REFL; NF_PMULT_ZERO; ADD_CLAUSES;
                 SHS_BASE_ID; NF_PMULT_NEG];
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_sub k s (ring_1 k):A`]
    NF_PMULT_ONE_ADD) THEN
  ASM_SIMP_TAC[SHS_ONE_ADD_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_mul k (ring_of_num k 2) s:A) /\
                ~nf_pmult k P 1 (ring_mul k (ring_of_num k 2) s:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PMULT_UNIT_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k (ring_of_num k 2) s:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SHS_HENSEL_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`s:A`; `ring_inv k (ring_mul k (ring_of_num k 2) s):A`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_MUL; RING_OF_NUM]);;

let NF_PSQUARE_ODD = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> (nf_psquare k P u <=>
             ?t. t IN ring_carrier k /\ ~(t = ring_0 k) /\
                 nf_pmult k P 1
                   (ring_sub k (ring_mul k u (ring_pow k t 2)) (ring_1 k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EQ_TAC THENL
   [REWRITE_TAC[nf_psquare] THEN
    DISCH_THEN(MP_TAC o SPEC
     `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A)))
      + 1`) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `z:A`;
       `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A))) +
        1`]
      SHS_APPROX_VAL) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; STRIP_TAC] THEN
    EXISTS_TAC `ring_inv k z:A` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `z:A`; `ring_inv k z:A`]
      SHS_INV_SQ_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SHS_PMULT_DIV_SQ THEN
    EXISTS_TAC `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P
                               (u:A))) + 1` THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; GSYM INT_OF_NUM_ADD;
                 INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_mul k u (ring_pow k t 2):A`] SHS_HENSEL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN(LABEL_TAC "h") THEN
    REWRITE_TAC[nf_psquare] THEN X_GEN_TAC `N:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_neg k (ring_pow k (ring_inv k t) 2):A`; `N:num`]
      SHS_PMULT_SCALE) THEN
    ASM_SIMP_TAC[RING_NEG; RING_POW; RING_INV] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (LABEL_TAC "m")) THEN
    REMOVE_THEN "h" (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC o SPEC `M:num`) THEN
    EXISTS_TAC `ring_mul k s (ring_inv k t):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `s:A`; `t:A`; `ring_inv k t:A`]
      SHS_LIFT_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "m" MATCH_MP_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `M + 1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Squares of P-units via the residue field O/P.                             *)
(* ------------------------------------------------------------------------- *)

let SHS_FIELD_SQ_NZ = prove
 (`!f:A ring s a.
        field f /\ s IN ring_carrier f /\ ring_pow f s 2 = a /\
        ~(a = ring_0 f)
        ==> ~(s = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(a:A = ring_0 f)` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SIMP_TAC[RING_POW_2; RING_MUL_LZERO; RING_0]);;

let NF_PSQUARE_RESIDUE = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u
        ==> (nf_psquare k P u <=>
             ?s. s IN ring_carrier(nf_residue_field k P) /\
                 ring_pow (nf_residue_field k P) s 2 = nf_residue k P u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[nf_psquare] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nf_pint k P (ring_sub k u (ring_pow k z 2):A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[LE_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `nf_pint k P (z:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC NFF_PINT_SQUARE THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k z 2:A`; `u:A`]
        NTA_RING_SUB_SUB) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POW]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `nf_residue k P (z:A)` THEN
    ASM_SIMP_TAC[NF_RESIDUE] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `z:A`; `2`] NF_RESIDUE_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k z 2:A`; `u:A`]
      NF_RESIDUE_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `ring_pow k z 2:A`; `u:A`]
      NFR_PMULT_SUB_SYM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(s = ring_0(nf_residue_field k (P:A->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SHS_FIELD_SQ_NZ THEN
      EXISTS_TAC `nf_residue k P (u:A)` THEN
      ASM_SIMP_TAC[NF_RESIDUE_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PSQUARE_ODD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `s:A->bool`]
      NF_RESIDUE_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nf_pint k P (x:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~nf_pmult k P 1 (x:A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_RESIDUE_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_PINT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `nf_pmult k P 1 (ring_sub k u (ring_pow k x 2):A)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `ring_pow k x 2:A`]
        NF_RESIDUE_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[NF_RESIDUE_POW];
      ALL_TAC] THEN
    EXISTS_TAC `ring_inv k x:A` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `x:A`; `ring_inv k x:A`]
      SHS_INV_SQ_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `0`;
                   `ring_sub k u (ring_pow k x 2):A`;
                   `ring_pow k (ring_inv k x) 2:A`] NF_PMULT_MUL) THEN
    ASM_SIMP_TAC[ADD_CLAUSES; NF_PMULT_0]]);;

let SHS_FINITE_FIELD_NONSQUARE = prove
 (`!f:A ring a b.
        field f /\ FINITE(ring_carrier f) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(?s. s IN ring_carrier f /\ ring_pow f s 2 = a) /\
        ~(?s. s IN ring_carrier f /\ ring_pow f s 2 = b)
        ==> ?s. s IN ring_carrier f /\ ring_pow f s 2 = ring_mul f a b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_INTEGRAL_DOMAIN_CYCLIC) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  SUBGOAL_THEN `~EVEN i /\ ~EVEN j` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EVEN_EXISTS] THEN CONJ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
     [UNDISCH_TAC `~(?s. s IN ring_carrier f /\ ring_pow f s 2 = (a:A))`;
      UNDISCH_TAC `~(?s. s IN ring_carrier f /\ ring_pow f s 2 = (b:A))`] THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_pow f g m:A` THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW; ARITH_RULE `(m:num) * 2 = 2 * m`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f a b = ring_pow f g (i + j):A` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `EVEN(i + j)` MP_TAC THENL
   [ASM_REWRITE_TAC[EVEN_ADD]; ALL_TAC] THEN
  REWRITE_TAC[EVEN_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  EXISTS_TAC `ring_pow f g m:A` THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW; ARITH_RULE `(m:num) * 2 = 2 * m`]);;

let NF_PSQUARE_UNIT_PRODUCT = prove
 (`!k:A ring P u v.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\
        nf_pint k P v /\ ~nf_pmult k P 1 v /\
        ~nf_psquare k P u /\ ~nf_psquare k P v
        ==> nf_psquare k P (ring_mul k u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_mul k u v:A) /\
                ~nf_pmult k P 1 (ring_mul k u v:A)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PMULT_UNIT_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PSQUARE_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `v:A`] NF_PSQUARE_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k u v:A`]
    NF_PSQUARE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[NF_RESIDUE_MUL] THEN
  MATCH_MP_TAC SHS_FINITE_FIELD_NONSQUARE THEN
  ASM_SIMP_TAC[NF_RESIDUE; NF_RESIDUE_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Solvability of the 2-coverings, the Selmer group and the rank bound.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Rescaling to primitive P-integral solutions.                              *)
(* ------------------------------------------------------------------------- *)

let SLS_FINITE_MIN = prove
 (`!(v:A->int) s.
        FINITE s /\ ~(s = {}) ==> ?m. m IN s /\ !x. x IN s ==> v m <= v x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (\x:A. real_of_int(v x)) s` INF_FINITE_LEMMA) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
               EXISTS_IN_IMAGE; int_le]);;

let SLS_PMULT_SCALE = prove
 (`!k:A ring P N C u x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P u <= &C /\
        nf_pmult k P (N + 2 * C) x
        ==> nf_pmult k P N (ring_mul k (ring_pow k (ring_inv k u) 2) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_INV; NF_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k u IN ring_carrier k /\ ~(ring_inv k u = ring_0 k) /\
    ring_pow k (ring_inv k u) 2 IN ring_carrier k /\
    ~(ring_pow k (ring_inv k u) 2 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RING_POW; FIELD_POW_EQ_0] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul k (ring_pow k (ring_inv k u) 2) x = ring_0 (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `nf_pmult k P (N + 2 * C) (x:A)` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
               NUMBER_FIELD_VALUATION_INV] THEN
  UNDISCH_TAC `dedekind_valuation (ring_of_integers k,k) I P (u:A) <= &C` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

let SLS_PINT_DIV = prove
 (`!k:A ring P m z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        m IN ring_carrier k /\ ~(m = ring_0 k) /\ z IN ring_carrier k /\
        (~(z = ring_0 k)
         ==> dedekind_valuation (ring_of_integers k,k) I P m <=
             dedekind_valuation (ring_of_integers k,k) I P z)
        ==> nf_pint k P (ring_mul k (ring_inv k m) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `z:A = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV; nf_pint; RING_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv k m IN ring_carrier k /\ ~(ring_inv k m = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[nf_pint; RING_MUL; FIELD_MUL_EQ_0;
               NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_INV] THEN
  ASM_INT_ARITH_TAC);;

let SLS_FORMS_SCALE = prove
 (`!k:A ring c d1 d2 e1 e2 e3 z1 z2 z3 w.
        c IN ring_carrier k /\ d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
        z3 IN ring_carrier k /\ w IN ring_carrier k
        ==> ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k (ring_mul k c z1) 2))
                          (ring_mul k d2 (ring_pow k (ring_mul k c z2) 2)))
              (ring_mul k (ring_sub k e2 e1)
                          (ring_pow k (ring_mul k c w) 2)) =
            ring_mul k (ring_pow k c 2)
             (ring_sub k
               (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                           (ring_mul k d2 (ring_pow k z2 2)))
               (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
            ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k (ring_mul k c z1) 2))
                          (ring_mul k (ring_mul k d1 d2)
                                      (ring_pow k (ring_mul k c z3) 2)))
              (ring_mul k (ring_sub k e3 e1)
                          (ring_pow k (ring_mul k c w) 2)) =
            ring_mul k (ring_pow k c 2)
             (ring_sub k
               (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                           (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
               (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Solutions modulo every power of P with a bounded minimal valuation of    *)
(* the coordinates, after dividing by a coordinate of least valuation.      *)

let SLS_LOCSOLV_WEAK = prove
 (`!k:A ring P e1 e2 e3 d1 d2 C.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        (!N. ?z1 z2 z3 w u.
               z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
               z3 IN ring_carrier k /\ w IN ring_carrier k /\
               (u = z1 \/ u = z2 \/ u = z3 \/ u = w) /\ ~(u = ring_0 k) /\
               dedekind_valuation (ring_of_integers k,k) I P u <= &C /\
               nf_pmult k P (N + 2 * C)
                 (ring_sub k
                   (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                               (ring_mul k d2 (ring_pow k z2 2)))
                   (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
               nf_pmult k P (N + 2 * C)
                 (ring_sub k
                   (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                               (ring_mul k (ring_mul k d1 d2)
                                           (ring_pow k z3 2)))
                   (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2))))
        ==> nf_full2_locsolv k P (e1,e2,e3) (d1,d2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[nf_full2_locsolv] THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`z1:A`; `z2:A`; `z3:A`; `w:A`; `u:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`dedekind_valuation (ring_of_integers k,k) I P:A->int`;
                 `{z | z IN {z1,z2,z3,w} /\ ~(z = ring_0 (k:A ring))}`]
    SLS_FINITE_MIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IN_INSERT;
                  NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY; IMP_CONJ] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:A` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(m:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P (m:A) <= &C`
  ASSUME_TAC THENL
   [TRANS_TAC INT_LE_TRANS
    `dedekind_valuation (ring_of_integers k,k) I P (u:A)` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_inv k m) z1:A`; `ring_mul k (ring_inv k m) z2:A`;
    `ring_mul k (ring_inv k m) z3:A`; `ring_mul k (ring_inv k m) w:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k m:A`; `d1:A`; `d2:A`; `e1:A`;
                 `e2:A`; `e3:A`; `z1:A`; `z2:A`; `z3:A`; `w:A`]
    SLS_FORMS_SCALE) THEN
  ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(K ALL_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SLS_PINT_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SLS_PINT_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SLS_PINT_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SLS_PINT_DIV THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~nf_pmult k P 1 (ring_mul k (ring_inv k m) (m:A))`
    MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_LINV; nf_pmult; RING_1; FIELD_NONTRIVIAL;
                   NUMBER_FIELD_VALUATION_1] THEN
      INT_ARITH_TAC;
      UNDISCH_TAC `m:A = z1 \/ m = z2 \/ m = z3 \/ m = w` THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN MESON_TAC[]];
    MATCH_MP_TAC SLS_PMULT_SCALE THEN EXISTS_TAC `C:num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SLS_PMULT_SCALE THEN EXISTS_TAC `C:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Changing (d1,d2) by squares.                                              *)
(* ------------------------------------------------------------------------- *)

let SLS_FORMS_SQUARES = prove
 (`!k:A ring a b ia ib d1 d2 e1 e2 e3 z1 z2 z3 w.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ia IN ring_carrier k /\ ib IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
        z3 IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k a ia = ring_1 k /\ ring_mul k b ib = ring_1 k
        ==> ring_sub k
              (ring_sub k (ring_mul k (ring_mul k d1 (ring_pow k a 2))
                                      (ring_pow k (ring_mul k ia z1) 2))
                          (ring_mul k (ring_mul k d2 (ring_pow k b 2))
                                      (ring_pow k (ring_mul k ib z2) 2)))
              (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)) =
            ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                          (ring_mul k d2 (ring_pow k z2 2)))
              (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)) /\
            ring_sub k
              (ring_sub k (ring_mul k (ring_mul k d1 (ring_pow k a 2))
                                      (ring_pow k (ring_mul k ia z1) 2))
                          (ring_mul k (ring_mul k (ring_mul k d1
                                                    (ring_pow k a 2))
                                                   (ring_mul k d2
                                                    (ring_pow k b 2)))
                             (ring_pow k (ring_mul k (ring_mul k ia ib) z3)
                                         2)))
              (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)) =
            ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                          (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
              (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SLS_UNIT_SCALE = prove
 (`!k:A ring P c z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        nf_pint k P z /\ ~nf_pmult k P 1 z
        ==> ~(ring_mul k c z = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_mul k c z) =
            dedekind_valuation (ring_of_integers k,k) I P c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `z:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; NUMBER_FIELD_VALUATION_MUL; INT_ADD_RID]);;

let SLS_LOCSOLV_SQUARES_IMP = prove
 (`!k:A ring P e1 e2 e3 d1 d2 a b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_full2_locsolv k P (e1,e2,e3)
              (ring_mul k d1 (ring_pow k a 2),
               ring_mul k d2 (ring_pow k b 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `?C. abs(dedekind_valuation (ring_of_integers k,k) I P (a:A)) +
        abs(dedekind_valuation (ring_of_integers k,k) I P (b:A)) = &C`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SLS_LOCSOLV_WEAK THEN EXISTS_TAC `C:num` THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 2 * C` o
    REWRITE_RULE[nf_full2_locsolv]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`z1:A`; `z2:A`; `z3:A`; `w:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(z1:A) IN ring_carrier k /\ (z2:A) IN ring_carrier k /\
    (z3:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k a IN ring_carrier k /\ ~(ring_inv k a = ring_0 k) /\
    ring_inv k b IN ring_carrier k /\ ~(ring_inv k b = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `ring_inv k a:A`;
                 `ring_inv k b:A`; `d1:A`; `d2:A`; `e1:A`; `e2:A`; `e3:A`;
                 `z1:A`; `z2:A`; `z3:A`; `w:A`] SLS_FORMS_SQUARES) THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_inv k a) z1:A`; `ring_mul k (ring_inv k b) z2:A`;
    `ring_mul k (ring_mul k (ring_inv k a) (ring_inv k b)) z3:A`;
    `w:A`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL] THEN
  UNDISCH_TAC
   `abs(dedekind_valuation (ring_of_integers k,k) I P (a:A)) +
    abs(dedekind_valuation (ring_of_integers k,k) I P (b:A)) = &C` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC
   `~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z2 /\ nf_pmult k P 1 z3 /\
      nf_pmult k P 1 (w:A))` THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
   [EXISTS_TAC `ring_mul k (ring_inv k a) z1:A` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_inv k a:A`; `z1:A`]
      SLS_UNIT_SCALE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INV] THEN INT_ARITH_TAC;
    EXISTS_TAC `ring_mul k (ring_inv k b) z2:A` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_inv k b:A`; `z2:A`]
      SLS_UNIT_SCALE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INV] THEN INT_ARITH_TAC;
    EXISTS_TAC
     `ring_mul k (ring_mul k (ring_inv k a) (ring_inv k b)) z3:A` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_mul k (ring_inv k a) (ring_inv k b):A`; `z3:A`]
      SLS_UNIT_SCALE) THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INV; NUMBER_FIELD_VALUATION_MUL] THEN
    INT_ARITH_TAC;
    EXISTS_TAC `w:A` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`] NF_PINT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC]);;

let SLS_SQUARE_CANCEL = prove
 (`!k:A ring a ia d.
        a IN ring_carrier k /\ ia IN ring_carrier k /\ d IN ring_carrier k /\
        ring_mul k a ia = ring_1 k
        ==> ring_mul k (ring_mul k d (ring_pow k a 2)) (ring_pow k ia 2) = d`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NF_FULL2_LOCSOLV_SQUARES = prove
 (`!k:A ring P e1 e2 e3 d1 d2 a b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> (nf_full2_locsolv k P (e1,e2,e3)
               (ring_mul k d1 (ring_pow k a 2),
                ring_mul k d2 (ring_pow k b 2)) <=>
             nf_full2_locsolv k P (e1,e2,e3) (d1,d2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `e1:A`; `e2:A`; `e3:A`;
                   `ring_mul k d1 (ring_pow k a 2):A`;
                   `ring_mul k d2 (ring_pow k b 2):A`;
                   `ring_inv k a:A`; `ring_inv k b:A`]
      SLS_LOCSOLV_SQUARES_IMP) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; FIELD_INV_EQ_0;
                 SLS_SQUARE_CANCEL; FIELD_MUL_RINV];
    MATCH_MP_TAC SLS_LOCSOLV_SQUARES_IMP THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of E(k) is locally solvable everywhere.                         *)
(* ------------------------------------------------------------------------- *)

let SLS_LOCSOLV_EXACT = prove
 (`!k:A ring P e1 e2 e3 d1 d2 z1 z2 z3 w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
        z3 IN ring_carrier k /\ w IN ring_carrier k /\
        (ring_1 k = z1 \/ ring_1 k = z2 \/ ring_1 k = z3 \/ ring_1 k = w) /\
        ring_sub k
          (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                      (ring_mul k d2 (ring_pow k z2 2)))
          (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)) = ring_0 k /\
        ring_sub k
          (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                      (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
          (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)) = ring_0 k
        ==> nf_full2_locsolv k P (e1,e2,e3) (d1,d2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC SLS_LOCSOLV_WEAK THEN EXISTS_TAC `0` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`z1:A`; `z2:A`; `z3:A`; `w:A`; `ring_1 k:A`] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_VALUATION_1; INT_LE_REFL;
               NF_PMULT_ZERO]);;

let NF_EC_FULL2_DESCENT_LOCSOLV = prove
 (`!k:A ring P e1 e2 e3 p.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p
        ==> nf_full2_locsolv k P (e1,e2,e3)
              (ec_full2_descent k (e1,e2,e3) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `ec_curve(ec_full2 k (e1,e2,e3)) (p:(A#A)option)` THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2_descent] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SLS_LOCSOLV_EXACT THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 k:A`; `ring_1 k:A`; `ring_1 k:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[RING_1; RING_0] THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[EC_FULL2_CURVE] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC SLS_LOCSOLV_EXACT THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 k:A`; `ring_1 k:A`; `ring_inv k (ring_sub k e1 e2):A`;
      `ring_1 k:A`] THEN
    SUBGOAL_THEN `~(ring_sub k e1 e2 = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k e1 e2:A`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k e1 e2:A`] RING_INV) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0; RING_1] THEN
    SPEC_TAC(`ring_inv k (ring_sub k e1 e2):A`,`i:A`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC SLS_LOCSOLV_EXACT THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 k:A`; `ring_0 k:A`; `ring_inv k (ring_sub k e2 e1):A`;
      `ring_1 k:A`] THEN
    SUBGOAL_THEN `~(ring_sub k e2 e1 = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k e2 e1:A`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k e2 e1:A`] RING_INV) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0; RING_1] THEN
    SPEC_TAC(`ring_inv k (ring_sub k e2 e1):A`,`i:A`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SLS_LOCSOLV_EXACT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_1 k:A`; `ring_1 k:A`;
    `ring_mul k y (ring_inv k (ring_mul k (ring_sub k x e1)
                                          (ring_sub k x e2))):A`;
    `ring_1 k:A`] THEN
  SUBGOAL_THEN
   `~(ring_mul k (ring_sub k x e1) (ring_sub k x e2) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k (ring_sub k x e1)
                                         (ring_sub k x e2):A`]
    FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k (ring_sub k x e1)
                                         (ring_sub k x e2):A`] RING_INV) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0; RING_1] THEN
  SPEC_TAC(`ring_inv k (ring_mul k (ring_sub k x e1)
                                   (ring_sub k x e2)):A`,`j:A`) THEN
  UNDISCH_TAC
   `ring_pow k y 2 =
    ring_mul k (ring_sub k x e1)
      (ring_mul k (ring_sub k x e2) (ring_sub k x (e3:A)))` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 2-Selmer group: finite, contains the image of E(k), and the rank      *)
(* bound 2^(rank + 2) <= |Sel_2|.                                            *)
(* ------------------------------------------------------------------------- *)

let SLS_SQCLASS_ELEMENT = prove
 (`!k:A ring x d.
        x IN ring_carrier k
        ==> (d IN nf_sqclass k x <=>
             ?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                 d = ring_mul k x (ring_pow k y 2))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_sqclass; right_coset; group_setmul; UNIT_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`ring_pow k z 2:A`; `x:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]]]);;

let NF_FULL2_SELMER_FINITE = prove
 (`!k:A ring e1 e2 e3.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> FINITE(nf_full2_selmer k (e1,e2,e3))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `nf_ks2 k (nf_full2_bad k (e1,e2,e3)) CROSS
              nf_ks2 k (nf_full2_bad k (e1,e2,e3:A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC THEN
    MATCH_MP_TAC FND_KS2_FINITE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NF_FULL2_BAD_FINITE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; nf_full2_selmer; FORALL_PAIR_THM;
                IN_ELIM_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[]]);;

let NF_EC_FULL2_SELMER_IMAGE = prove
 (`!k:A ring e1 e2 e3 p.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p
        ==> (nf_sqclass k (FST(ec_full2_descent k (e1,e2,e3) p)),
             nf_sqclass k (SND(ec_full2_descent k (e1,e2,e3) p))) IN
            nf_full2_selmer k (e1,e2,e3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
    EC_FULL2_DESCENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[nf_full2_selmer; IN_ELIM_PAIR_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[nf_ks2; nf_sqclass; IN_ELIM_THM] THEN
    EXISTS_TAC `FST(ec_full2_descent k (e1,e2,e3) p):A` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`;
                   `P:A->bool`] NF_EC_FULL2_DESCENT_UNRAMIFIED) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[nf_ks2; nf_sqclass; IN_ELIM_THM] THEN
    EXISTS_TAC `SND(ec_full2_descent k (e1,e2,e3) p):A` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`;
                   `P:A->bool`] NF_EC_FULL2_DESCENT_UNRAMIFIED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:A->bool`; `d1:A`; `d2:A`] THEN
  ASM_SIMP_TAC[SLS_SQCLASS_ELEMENT] THEN
  REWRITE_TAC[nf_full2_bad; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `e1:A`; `e2:A`; `e3:A`;
                 `FST(ec_full2_descent k (e1,e2,e3) p):A`;
                 `SND(ec_full2_descent k (e1,e2,e3) p):A`;
                 `y1:A`; `y2:A`] NF_FULL2_LOCSOLV_SQUARES) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NF_EC_FULL2_DESCENT_LOCSOLV THEN ASM_REWRITE_TAC[]);;

let NF_EC_FULL2_SELMER_RANK_BOUND = prove
 (`!k:A ring e1 e2 e3.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> 2 EXP (group_rank(ec_group(ec_full2 k (e1,e2,e3))) + 2) <=
            CARD(nf_full2_selmer k (e1,e2,e3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) = 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`]
    NF_FULL2_SELMER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ec_group(ec_full2 k (e1,e2,e3)):((A#A)option)group`
    GROUP_SQUARE_CLASSES_CARD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_GROUP) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_FG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] EC_FULL2_TWO_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[EXP_ADD; ARITH_RULE `2 EXP 2 = 4`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
    [`right_coset (ec_group(ec_full2 k (e1,e2,e3)))
       {group_pow (ec_group(ec_full2 k (e1,e2,e3))) y 2 | y |
        y IN group_carrier(ec_group(ec_full2 (k:A ring) (e1,e2,e3)))}`;
     `\p:(A#A)option.
        nf_sqclass k (FST(ec_full2_descent k (e1,e2,e3) p)),
        nf_sqclass k (SND(ec_full2_descent k (e1,e2,e3) p))`;
     `group_carrier(ec_group(ec_full2 (k:A ring) (e1,e2,e3)))`;
     `nf_full2_selmer k (e1,e2,e3:A)`]
   FND_CARD_IMAGE_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC NF_EC_FULL2_SELMER_IMAGE THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `q:(A#A)option`] THEN
    REWRITE_TAC[nf_sqclass] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `q:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`;
                   `q:(A#A)option`] FND_COSET_DESCENT) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Conics at a prime, and the projections of the 2-coverings.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Changes of variables and rescaling: NF_CONIC_LOCSOLV_SCALE.               *)
(* ------------------------------------------------------------------------- *)

(* Multiplication by a fixed nonzero w shifts levels by a bounded amount.    *)
let SCO_PMULT_SHIFT = prove
 (`!k:A ring P w N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ w IN ring_carrier k /\ ~(w = ring_0 k)
        ==> ?M. !e. nf_pmult k P M e ==> nf_pmult k P N (ring_mul k w e)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `N + num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P
                                 (w:A)))` THEN
  X_GEN_TAC `e:A` THEN ASM_CASES_TAC `e:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; NF_PMULT_ZERO] THEN
  REWRITE_TAC[nf_pmult] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[RING_MUL; NUMBER_FIELD_VALUATION_MUL] THEN DISJ2_TAC THEN
  UNDISCH_TAC
   `&(N + num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (w:A))))
    <=
    dedekind_valuation (ring_of_integers k,k) I P (e:A)` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

let SCO_MIN3 = prove
 (`!p q r (a:int) b c.
        ~(p /\ q /\ r)
        ==> (~p /\ (q \/ a <= b) /\ (r \/ a <= c)) \/
            (~q /\ (p \/ b <= a) /\ (r \/ b <= c)) \/
            (~r /\ (p \/ c <= a) /\ (q \/ c <= b))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

let SCO_INV_PINT = prove
 (`!k:A ring P t w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\ w IN ring_carrier k /\
        (w = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P t <=
         dedekind_valuation (ring_of_integers k,k) I P w)
        ==> nf_pint k P (ring_mul k (ring_inv k t) w)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `w:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV; NFV_PINT_CLOSED] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[nf_pint; RING_MUL; RING_INV] THEN DISJ2_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_INV; FIELD_INV_EQ_0;
               NUMBER_FIELD_VALUATION_INV] THEN
  ASM_INT_ARITH_TAC);;

(* A nonzero triple times the inverse of a coordinate of minimal             *)
(* valuation is P-integral and primitive.                                    *)
let SCO_RESCALE = prove
 (`!k:A ring P x y z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ z IN ring_carrier k /\
        ~(x = ring_0 k /\ y = ring_0 k /\ z = ring_0 k)
        ==> ?m. m IN ring_carrier k /\ ~(m = ring_0 k) /\
                nf_pint k P (ring_mul k m x) /\
                nf_pint k P (ring_mul k m y) /\
                nf_pint k P (ring_mul k m z) /\
                ~(nf_pmult k P 1 (ring_mul k m x) /\
                  nf_pmult k P 1 (ring_mul k m y) /\
                  nf_pmult k P 1 (ring_mul k m z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `?t. (t = x \/ t = y \/ t = z) /\ ~(t = ring_0 k) /\
        (x = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P t <=
         dedekind_valuation (ring_of_integers k,k) I P x) /\
        (y = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P t <=
         dedekind_valuation (ring_of_integers k,k) I P y) /\
        (z = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P (t:A) <=
         dedekind_valuation (ring_of_integers k,k) I P z)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`x:A = ring_0 k`; `y:A = ring_0 k`; `z:A = ring_0 k`;
                   `dedekind_valuation (ring_of_integers k,k) I P (x:A)`;
                   `dedekind_valuation (ring_of_integers k,k) I P (y:A)`;
                   `dedekind_valuation (ring_of_integers k,k) I P (z:A)`]
                     SCO_MIN3) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
     [EXISTS_TAC `x:A`; EXISTS_TAC `y:A`; EXISTS_TAC `z:A`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    DISCH_THEN(X_CHOOSE_THEN `t:A`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_inv k t:A` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; SCO_INV_PINT] THEN
  SUBGOAL_THEN `ring_mul k (ring_inv k t) t = ring_1 k:A` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_LINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (fun th ->
    is_disj(concl th) && is_eq(lhand(concl th)) &&
    lhand(lhand(concl th)) = `t:A`)) THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) ORELSE
         DISCH_THEN SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[]);;

let SCO_TRANSFORM_ID = prove
 (`!r:A ring a b c a' b' c' t1 t2 t3 l m x y z t i.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        c' IN ring_carrier r /\
        t1 IN ring_carrier r /\ t2 IN ring_carrier r /\
        t3 IN ring_carrier r /\ l IN ring_carrier r /\
        m IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ z IN ring_carrier r /\
        t IN ring_carrier r /\ i IN ring_carrier r /\
        ring_mul r a' (ring_pow r t1 2) = ring_mul r l a /\
        ring_mul r b' (ring_pow r t2 2) = ring_mul r l b /\
        ring_mul r c' (ring_pow r t3 2) = ring_mul r l c /\
        ring_mul r (ring_pow r t 2) i = ring_1 r
        ==> ring_sub r
             (ring_add r
               (ring_mul r a' (ring_pow r (ring_mul r m (ring_mul r t1 x)) 2))
               (ring_mul r b' (ring_pow r (ring_mul r m (ring_mul r t2 y)) 2)))
             (ring_mul r c' (ring_pow r (ring_mul r m (ring_mul r t3 z)) 2)) =
            ring_mul r (ring_pow r (ring_mul r m t) 2)
             (ring_mul r (ring_mul r l i)
               (ring_sub r
                 (ring_add r (ring_mul r a (ring_pow r x 2))
                             (ring_mul r b (ring_pow r y 2)))
                 (ring_mul r c (ring_pow r z 2))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SCO_TRANSFORM_CASE = prove
 (`!k:A ring P N m t u w e.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        m IN ring_carrier k /\ t IN ring_carrier k /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\
        nf_pint k P (ring_mul k m (ring_mul k t u)) /\
        nf_pmult k P N (ring_mul k w e)
        ==> nf_pmult k P N
              (ring_mul k (ring_pow k (ring_mul k m t) 2) (ring_mul k w e))`,
  REPEAT STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_mul k m t:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `u:A`; `ring_mul k m t:A`]
      NF_PMULT_UNIT_MUL) THEN
    ASM_SIMP_TAC[RING_MUL; NF_PMULT_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_mul k u (ring_mul k m t) =
                  ring_mul k m (ring_mul k t u):A`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(m:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(t:A) IN ring_carrier k` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `N:num`;
                 `ring_pow k (ring_mul k m t) 2:A`; `ring_mul k w e:A`]
    NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[NF_PMULT_0; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Solutions of (a,b,c) give solutions of (a',b',c') when                    *)
(* a' t1^2 = l a, b' t2^2 = l b and c' t3^2 = l c.                           *)
let SCO_LOCSOLV_TRANSFORM = prove
 (`!k:A ring P a b c a' b' c' t1 t2 t3 l.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        a' IN ring_carrier k /\ b' IN ring_carrier k /\
        c' IN ring_carrier k /\
        t1 IN ring_carrier k /\ ~(t1 = ring_0 k) /\
        t2 IN ring_carrier k /\ ~(t2 = ring_0 k) /\
        t3 IN ring_carrier k /\ ~(t3 = ring_0 k) /\
        l IN ring_carrier k /\ ~(l = ring_0 k) /\
        ring_mul k a' (ring_pow k t1 2) = ring_mul k l a /\
        ring_mul k b' (ring_pow k t2 2) = ring_mul k l b /\
        ring_mul k c' (ring_pow k t3 2) = ring_mul k l c /\
        nf_conic_locsolv k P (a,b,c)
        ==> nf_conic_locsolv k P (a',b',c')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_conic_locsolv] THEN STRIP_TAC THEN
  X_GEN_TAC `N:num` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!t:A. t IN ring_carrier k /\ ~(t = ring_0 k)
          ==> ring_mul k l (ring_inv k (ring_pow k t 2)) IN ring_carrier k /\
              ~(ring_mul k l (ring_inv k (ring_pow k t 2)) = ring_0 k) /\
              ring_inv k (ring_pow k t 2) IN ring_carrier k /\
              ring_mul k (ring_pow k t 2) (ring_inv k (ring_pow k t 2)) =
              ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; FIELD_MUL_RINV;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_INV_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k l (ring_inv k (ring_pow k t1 2)):A`; `N:num`]
    SCO_PMULT_SHIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M1:num`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k l (ring_inv k (ring_pow k t2 2)):A`; `N:num`]
    SCO_PMULT_SHIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M2:num`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k l (ring_inv k (ring_pow k t3 2)):A`; `N:num`]
    SCO_PMULT_SHIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M3:num`)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M1 + M2 + M3:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN STRIP_TAC THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P N
     (ring_mul k (ring_mul k l (ring_inv k (ring_pow k t1 2)))
       (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_mul k b (ring_pow k y 2)))
                    (ring_mul k c (ring_pow k z 2)))) /\
    nf_pmult k P N
     (ring_mul k (ring_mul k l (ring_inv k (ring_pow k t2 2)))
       (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_mul k b (ring_pow k y 2)))
                    (ring_mul k c (ring_pow k z 2)))) /\
    nf_pmult k P N
     (ring_mul k (ring_mul k l (ring_inv k (ring_pow k t3 2)))
       (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_mul k b (ring_pow k y 2)))
                    (ring_mul k c (ring_pow k z 2)):A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `M1 + M2 + M3:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k t1 x:A`;
                 `ring_mul k t2 y:A`; `ring_mul k t3 z:A`] SCO_RESCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(nf_pmult k P 1 (x:A) /\ nf_pmult k P 1 (y:A) /\
                   nf_pmult k P 1 (z:A))` THEN
    ASM_REWRITE_TAC[NF_PMULT_ZERO];
    DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k m (ring_mul k t1 x):A`; `ring_mul k m (ring_mul k t2 y):A`;
    `ring_mul k m (ring_mul k t3 z):A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~nf_pmult k P 1 (x:A) \/ ~nf_pmult k P 1 (y:A) \/
                ~nf_pmult k P 1 (z:A)`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `a':A`; `b':A`;
                   `c':A`; `t1:A`; `t2:A`; `t3:A`; `l:A`; `m:A`; `x:A`;
                   `y:A`; `z:A`; `t1:A`; `ring_inv k (ring_pow k t1 2):A`]
      SCO_TRANSFORM_ID) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SCO_TRANSFORM_CASE THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `a':A`; `b':A`;
                   `c':A`; `t1:A`; `t2:A`; `t3:A`; `l:A`; `m:A`; `x:A`;
                   `y:A`; `z:A`; `t2:A`; `ring_inv k (ring_pow k t2 2):A`]
      SCO_TRANSFORM_ID) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SCO_TRANSFORM_CASE THEN EXISTS_TAC `y:A` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `a':A`; `b':A`;
                   `c':A`; `t1:A`; `t2:A`; `t3:A`; `l:A`; `m:A`; `x:A`;
                   `y:A`; `z:A`; `t3:A`; `ring_inv k (ring_pow k t3 2):A`]
      SCO_TRANSFORM_ID) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SCO_TRANSFORM_CASE THEN EXISTS_TAC `z:A` THEN
    ASM_REWRITE_TAC[]]);;

let SCO_INV_TRANSFORM_ID = prove
 (`!r:A ring a a' t l i j.
        a IN ring_carrier r /\ a' IN ring_carrier r /\
        t IN ring_carrier r /\ l IN ring_carrier r /\
        i IN ring_carrier r /\ j IN ring_carrier r /\
        ring_mul r a' (ring_pow r t 2) = ring_mul r l a /\
        ring_mul r t i = ring_1 r /\ ring_mul r l j = ring_1 r
        ==> ring_mul r a (ring_pow r i 2) = ring_mul r j a'`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SCO_LOCSOLV_TRANSFORM_EQ = prove
 (`!k:A ring P a b c a' b' c' t1 t2 t3 l.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        a' IN ring_carrier k /\ b' IN ring_carrier k /\
        c' IN ring_carrier k /\
        t1 IN ring_carrier k /\ ~(t1 = ring_0 k) /\
        t2 IN ring_carrier k /\ ~(t2 = ring_0 k) /\
        t3 IN ring_carrier k /\ ~(t3 = ring_0 k) /\
        l IN ring_carrier k /\ ~(l = ring_0 k) /\
        ring_mul k a' (ring_pow k t1 2) = ring_mul k l a /\
        ring_mul k b' (ring_pow k t2 2) = ring_mul k l b /\
        ring_mul k c' (ring_pow k t3 2) = ring_mul k l c
        ==> (nf_conic_locsolv k P (a,b,c) <=>
             nf_conic_locsolv k P (a',b',c'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SCO_LOCSOLV_TRANSFORM THENL
   [MAP_EVERY EXISTS_TAC
     [`a:A`; `b:A`; `c:A`; `t1:A`; `t2:A`; `t3:A`; `l:A`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC
     [`a':A`; `b':A`; `c':A`; `ring_inv k t1:A`; `ring_inv k t2:A`;
      `ring_inv k t3:A`; `ring_inv k l:A`] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC SCO_INV_TRANSFORM_ID THENL
     [MAP_EVERY EXISTS_TAC [`t1:A`; `l:A`];
      MAP_EVERY EXISTS_TAC [`t2:A`; `l:A`];
      MAP_EVERY EXISTS_TAC [`t3:A`; `l:A`]] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]]);;

let NF_CONIC_LOCSOLV_SCALE = prove
 (`!k:A ring P a b c s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        s IN ring_carrier k /\ ~(s = ring_0 k)
        ==> (nf_conic_locsolv k P (ring_mul k a (ring_pow k s 2),b,c) <=>
             nf_conic_locsolv k P (a,b,c)) /\
            (nf_conic_locsolv k P (a,ring_mul k b (ring_pow k s 2),c) <=>
             nf_conic_locsolv k P (a,b,c)) /\
            (nf_conic_locsolv k P (a,b,ring_mul k c (ring_pow k s 2)) <=>
             nf_conic_locsolv k P (a,b,c)) /\
            (nf_conic_locsolv k P (ring_mul k s a,ring_mul k s b,
                                   ring_mul k s c) <=>
             nf_conic_locsolv k P (a,b,c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SCO_LOCSOLV_TRANSFORM_EQ THENL
   [MAP_EVERY EXISTS_TAC [`s:A`; `ring_1 k:A`; `ring_1 k:A`; `ring_1 k:A`];
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `s:A`; `ring_1 k:A`; `ring_1 k:A`];
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `ring_1 k:A`; `s:A`; `ring_1 k:A`];
    MAP_EVERY EXISTS_TAC [`s:A`; `s:A`; `s:A`; `s:A`]] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_1] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Conics over a finite field: a x^2 + b y^2 = c has a solution.             *)
(* ------------------------------------------------------------------------- *)

(* A map whose fibres are contained in sets {y, h y}, with one               *)
(* singleton fibre, has an image of more than half the size.                 *)
let SCO_CARD_FIBRES = prove
 (`!s (g:A->B) (h:A->A) z.
        FINITE s /\ z IN s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y \/ x = h y) /\
        (!x. x IN s /\ g x = g z ==> x = z)
        ==> CARD s + 1 <= 2 * CARD(IMAGE g s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = \u:B. @x:A. x IN s /\ g x = u` THEN
  SUBGOAL_THEN `!u:B. u IN IMAGE (g:A->B) s ==> r u IN s /\ g(r u) = u`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s SUBSET IMAGE (r:B->A) (IMAGE (g:A->B) s) UNION
             IMAGE ((h:A->A) o r) (IMAGE g s DELETE g z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_DELETE; o_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r:B->A)(g(x:A)) IN s /\ g(r(g x)) = g x`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x:A = (r:B->A)(g x) \/ x = (h:A->A)(r((g:A->B) x))`
    MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(g:A->B) x = g z` THENL
     [SUBGOAL_THEN `x:A = z /\ (r:B->A)(g x) = z` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN DISCH_TAC THEN DISJ1_TAC THEN
      EXISTS_TAC `(g:A->B) x` THEN ASM_SMT_TAC[];
      STRIP_TAC THENL
       [DISJ1_TAC THEN EXISTS_TAC `(g:A->B) x` THEN ASM_MESON_TAC[];
        DISJ2_TAC THEN EXISTS_TAC `(g:A->B) x` THEN ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) || is_eq(concl th)))) THEN
  SUBGOAL_THEN `(g:A->B) z IN IMAGE g s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (g:A->B) s)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(g:A->B) z`; `IMAGE (g:A->B) s`] CARD_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(CARD(IMAGE (g:A->B) s) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (r:B->A) (IMAGE (g:A->B) s)`;
                 `IMAGE ((h:A->A) o r) (IMAGE (g:A->B) s DELETE g z)`]
    CARD_UNION_LE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE] THEN
  MP_TAC(ISPECL [`r:B->A`; `IMAGE (g:A->B) s`] CARD_IMAGE_LE) THEN
  MP_TAC(ISPECL [`(h:A->A) o (r:B->A)`; `IMAGE (g:A->B) s DELETE g z`]
    CARD_IMAGE_LE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE] THEN
  MP_TAC(ISPECL [`s:A->bool`;
                 `IMAGE (r:B->A) (IMAGE (g:A->B) s) UNION
                  IMAGE ((h:A->A) o r) (IMAGE g s DELETE g z)`]
    CARD_SUBSET) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; FINITE_UNION] THEN
  UNDISCH_TAC `~(CARD(IMAGE (g:A->B) s) = 0)` THEN ARITH_TAC);;

let SCO_SQ_FIBRE = INTEGRAL_DOMAIN_RULE
 `!f a b x y:A.
        integral_domain f /\ ~(a = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> (ring_add f (ring_mul f a (ring_pow f x 2)) b =
             ring_add f (ring_mul f a (ring_pow f y 2)) b <=>
             x = y \/ x = ring_neg f y)`;;

let SCO_FIELD_QUAD_IMAGE = prove
 (`!f:A ring a b.
        field f /\ FINITE(ring_carrier f) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\ b IN ring_carrier f
        ==> CARD(ring_carrier f) + 1 <=
            2 * CARD(IMAGE (\x. ring_add f (ring_mul f a (ring_pow f x 2)) b)
                           (ring_carrier f))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SCO_CARD_FIBRES THEN
  EXISTS_TAC `ring_neg (f:A ring)` THEN EXISTS_TAC `ring_0 (f:A ring)` THEN
  ASM_REWRITE_TAC[RING_0] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `x:A`; `y:A`] SCO_SQ_FIBRE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `x:A`; `ring_0 (f:A ring)`]
      SCO_SQ_FIBRE) THEN
    ASM_SIMP_TAC[RING_0; RING_NEG_0]]);;

let SCO_FIELD_CONIC = prove
 (`!f:A ring a b c.
        field f /\ FINITE(ring_carrier f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f)
        ==> ?x y. x IN ring_carrier f /\ y IN ring_carrier f /\
                  ring_add f (ring_mul f a (ring_pow f x 2))
                             (ring_mul f b (ring_pow f y 2)) = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `ring_0 (f:A ring)`]
    SCO_FIELD_QUAD_IMAGE) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_neg f (b:A)`; `c:A`]
    SCO_FIELD_QUAD_IMAGE) THEN
  ASM_SIMP_TAC[RING_NEG; RING_0; RING_NEG_EQ_0] THEN
  ABBREV_TAC `A = IMAGE (\x. ring_add f (ring_mul f a (ring_pow f x 2))
                                    (ring_0 f))
                        (ring_carrier (f:A ring))` THEN
  ABBREV_TAC `B = IMAGE (\x. ring_add f (ring_mul f (ring_neg f b)
                                                  (ring_pow f x 2)) c)
                        (ring_carrier (f:A ring))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(A:A->bool) /\ FINITE(B:A->bool) /\
                A SUBSET ring_carrier f /\ B SUBSET ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((A:A->bool) INTER B = {})` MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`A:A->bool`; `B:A->bool`] CARD_UNION) THEN
    MP_TAC(ISPECL [`(A:A->bool) UNION B`; `ring_carrier (f:A ring)`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN
    UNDISCH_TAC `CARD(ring_carrier (f:A ring)) + 1 <= 2 * CARD(A:A->bool)` THEN
    UNDISCH_TAC `CARD(ring_carrier (f:A ring)) + 1 <= 2 * CARD(B:A->bool)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `t:A = ring_add f (ring_mul f (ring_neg f b) (ring_pow f y 2)) c` THEN
  UNDISCH_TAC
   `t:A = ring_add f (ring_mul f a (ring_pow f x 2)) (ring_0 f)` THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(x:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(y:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(a:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(b:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(c:A) IN ring_carrier f` THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Local solutions from squares at P: NF_CONIC_LOCSOLV_UNITS.                *)
(* ------------------------------------------------------------------------- *)

let SCO_PSQUARE_APPROX = prove
 (`!k:A ring P u N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P u /\ nf_psquare k P u
        ==> ?z. nf_pint k P z /\
                nf_pmult k P N (ring_sub k (ring_pow k z 2) u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_psquare] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  EXISTS_TAC `z:A` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P N (ring_sub k (ring_pow k z 2) u:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `N:num`; `ring_pow k z 2:A`;
                   `u:A`] NFR_PMULT_SUB_SYM) THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC NFF_PINT_SQUARE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `nf_pint k P (ring_sub k u (ring_pow k z 2):A)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k z 2 = ring_sub k u (ring_sub k u (ring_pow k z 2)):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(z:A) IN ring_carrier k` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Solutions (w,y,z) from w^2 close to a square u at P.                      *)
let SCO_LOCSOLV_FROM_SQUARE = prove
 (`!k:A ring P a b c u y z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        nf_pint k P u /\ nf_psquare k P u /\
        nf_pint k P y /\ nf_pint k P z /\
        ~(nf_pmult k P 1 y /\ nf_pmult k P 1 z) /\
        ring_mul k a u =
        ring_sub k (ring_mul k c (ring_pow k z 2))
                   (ring_mul k b (ring_pow k y 2))
        ==> nf_conic_locsolv k P (a,b,c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_conic_locsolv] THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `N:num`]
    SCO_PSQUARE_APPROX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`w:A`; `y:A`; `z:A`] THEN ASM_REWRITE_TAC[] THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_mul k a (ring_pow k w 2))
                           (ring_mul k b (ring_pow k y 2)))
               (ring_mul k c (ring_pow k z 2)) =
    ring_mul k a (ring_sub k (ring_pow k w 2) u):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_mul k a u =
      ring_sub k (ring_mul k c (ring_pow k z 2))
                 (ring_mul k b (ring_pow k y 2)):A` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `N:num`; `a:A`;
                 `ring_sub k (ring_pow k w 2) u:A`] NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[NF_PMULT_0; ADD_CLAUSES] THEN
  DISCH_THEN MATCH_ACCEPT_TAC);;

let SCO_LOCSOLV_SYM = prove
 (`!k:A ring P a b c.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> (nf_conic_locsolv k P (a,b,c) <=> nf_conic_locsolv k P (b,a,c))`,
  SUBGOAL_THEN
   `!k:A ring P a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        nf_conic_locsolv k P (a,b,c)
        ==> nf_conic_locsolv k P (b,a,c)`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_conic_locsolv] THEN
  STRIP_TAC THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
    (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) o SPEC `N:num`) THEN
  MAP_EVERY EXISTS_TAC [`y:A`; `x:A`; `z:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k a (ring_pow k x 2):A`;
                 `ring_mul k b (ring_pow k y 2):A`] RING_ADD_SYM) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* A congruence modulo P with a unit coordinate x lifts.                     *)
let SCO_UNITS_CORE = prove
 (`!k:A ring P a b c x y u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\ nf_pint k P b /\
        nf_pint k P c /\ nf_pint k P x /\ ~nf_pmult k P 1 x /\
        nf_pint k P y /\ u IN ring_carrier k /\
        ring_mul k a u = ring_sub k c (ring_mul k b (ring_pow k y 2)) /\
        nf_pmult k P 1
          (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                  (ring_mul k b (ring_pow k y 2))) c)
        ==> nf_conic_locsolv k P (a,b,c)`,
  REPEAT STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `nf_pint k P (u:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `a:A`; `u:A`]
      NF_PMULT_UNIT_MUL) THEN
    ASM_REWRITE_TAC[NF_PMULT_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    NFR_PINT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_sub k u (ring_pow k x 2):A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`;
                   `ring_sub k u (ring_pow k x 2):A`] NF_PMULT_UNIT_MUL) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_mul k a (ring_sub k u (ring_pow k x 2)) =
      ring_neg k (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                         (ring_mul k b (ring_pow k y 2))) c):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_mul k a u = ring_sub k c (ring_mul k b (ring_pow k y 2)):A` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      DISCH_TAC THEN RING_TAC;
      MATCH_MP_TAC NF_PMULT_NEG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~nf_pmult k P 1 (u:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~nf_pmult k P 1 (x:A)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `2`; `1`; `1`]
      NTA_PMULT_POW_REV) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `ring_pow k x 2 = ring_sub k u (ring_sub k u (ring_pow k x 2)):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
      UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
      MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_psquare k P (u:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PSQUARE_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `nf_residue k P (x:A)` THEN
    ASM_SIMP_TAC[NF_RESIDUE; GSYM NF_RESIDUE_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k x 2:A`; `u:A`]
      NF_RESIDUE_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NFR_PINT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `ring_pow k x 2:A`; `u:A`]
      NFR_PMULT_SUB_SYM) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC SCO_LOCSOLV_FROM_SQUARE THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `y:A`; `ring_1 k:A`] THEN
  ASM_SIMP_TAC[NFF_PMULT_NOT_ONE; RING_POW_ONE; RING_MUL_RID] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_SIMP_TAC[]);;

let SCO_FIELD_INV_CANCEL = prove
 (`!k:A ring b t.
        field k /\ b IN ring_carrier k /\ ~(b = ring_0 k) /\
        t IN ring_carrier k
        ==> ring_mul k b (ring_mul k (ring_inv k b) t) = t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_LID]);;

let NF_CONIC_LOCSOLV_UNITS = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        nf_pint k P b /\ ~nf_pmult k P 1 b /\
        nf_pint k P c /\ ~nf_pmult k P 1 c
        ==> nf_conic_locsolv k P (a,b,c)`,
  REPEAT STRIP_TAC THEN NFR_CARRIER_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field k P:(A->bool)ring`;
                 `nf_residue k P a:A->bool`; `nf_residue k P b:A->bool`;
                 `nf_residue k P c:A->bool`] SCO_FIELD_CONIC) THEN
  ASM_SIMP_TAC[NF_RESIDUE; NF_RESIDUE_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A->bool`
   (X_CHOOSE_THEN `y0:A->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x0:A->bool`]
    NF_RESIDUE_SURJECTIVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y0:A->bool`]
    NF_RESIDUE_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `nf_pint k P (x:A) /\ nf_pint k P (y:A)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_PINT_INTEGER]; ALL_TAC] THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
      (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                              (ring_mul k b (ring_pow k y 2))) c:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                              (ring_mul k b (ring_pow k y 2))) c:A`]
      NF_RESIDUE_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NFR_PINT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    NFR_RESIDUE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[NF_RESIDUE];
    ALL_TAC] THEN
  ASM_CASES_TAC `nf_pmult k P 1 (x:A)` THENL
   [SUBGOAL_THEN `~nf_pmult k P 1 (y:A)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~nf_pmult k P 1 (c:A)` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `c = ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                   (ring_mul k b (ring_pow k y 2)))
             (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                     (ring_mul k b (ring_pow k y 2))) c):A`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(b:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(c:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(y:A) IN ring_carrier k` THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
        NFR_PMULT_TAC `1`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
      SCO_LOCSOLV_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SCO_UNITS_CORE THEN
    MAP_EVERY EXISTS_TAC
     [`y:A`; `x:A`;
      `ring_mul k (ring_inv k b)
         (ring_sub k c (ring_mul k a (ring_pow k x 2))):A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SCO_FIELD_INV_CANCEL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[NF_PMULT_ZERO];
        RING_CARRIER_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul k a (ring_pow k x 2):A`;
                   `ring_mul k b (ring_pow k y 2):A`] RING_ADD_SYM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SCO_UNITS_CORE THEN
    MAP_EVERY EXISTS_TAC
     [`x:A`; `y:A`;
      `ring_mul k (ring_inv k a)
         (ring_sub k c (ring_mul k b (ring_pow k y 2))):A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SCO_FIELD_INV_CANCEL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[NF_PMULT_ZERO];
      RING_CARRIER_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A coefficient of valuation 1: NF_CONIC_LOCSOLV_ONE.                       *)
(* ------------------------------------------------------------------------- *)

let SCO_RATIO_ID = prove
 (`!r:A ring a b x y i j.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        i IN ring_carrier r /\ j IN ring_carrier r /\
        ring_mul r a i = ring_1 r /\ ring_mul r y j = ring_1 r /\
        ring_add r (ring_mul r a (ring_pow r x 2))
                   (ring_mul r b (ring_pow r y 2)) = ring_0 r
        ==> ring_pow r (ring_mul r x j) 2 = ring_neg r (ring_mul r b i)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SCO_FIELD_RATIO = prove
 (`!f:A ring a b x y.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(x = ring_0 f /\ y = ring_0 f) /\
        ring_add f (ring_mul f a (ring_pow f x 2))
                   (ring_mul f b (ring_pow f y 2)) = ring_0 f
        ==> ?s. s IN ring_carrier f /\
                ring_pow f s 2 = ring_neg f (ring_mul f b (ring_inv f a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(y:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_add f (ring_mul f a (ring_pow f x 2))
                 (ring_mul f b (ring_pow f (ring_0 f) 2)) = ring_0 f:A` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul f x (ring_inv f y):A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  MATCH_MP_TAC SCO_RATIO_ID THEN MAP_EVERY EXISTS_TAC [`a:A`; `y:A`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;

let SCO_UNIT_MUL = prove
 (`!k:A ring P u v.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\
        nf_pint k P v /\ ~nf_pmult k P 1 v
        ==> nf_pint k P (ring_mul k u v) /\ ~nf_pmult k P 1 (ring_mul k u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[NF_PMULT_UNIT_MUL]);;

let SCO_UNIT_NEG = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u
        ==> nf_pint k P (ring_neg k u) /\ ~nf_pmult k P 1 (ring_neg k u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  ASM_SIMP_TAC[RING_NEG_NEG]);;

let NF_CONIC_LOCSOLV_ONE = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        nf_pint k P b /\ ~nf_pmult k P 1 b /\
        nf_pmult k P 1 c /\ ~nf_pmult k P 2 c
        ==> (nf_conic_locsolv k P (a,b,c) <=>
             nf_psquare k P (ring_neg k (ring_div k b a)))`,
  REPEAT STRIP_TAC THEN NFR_CARRIER_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `nf_pint k P (c:A)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`; `ring_inv k a:A`]
    SCO_UNIT_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k b (ring_inv k a):A`]
    SCO_UNIT_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_div] THEN EQ_TAC THENL
   [REWRITE_TAC[nf_conic_locsolv] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
      (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) o SPEC `2`) THEN
    NFR_CARRIER_TAC THEN
    SUBGOAL_THEN `~(nf_pmult k P 1 (x:A) /\ nf_pmult k P 1 (y:A))`
    ASSUME_TAC THENL
     [STRIP_TAC THEN
      UNDISCH_TAC `~(nf_pmult k P 1 (x:A) /\ nf_pmult k P 1 (y:A) /\
                     nf_pmult k P 1 (z:A))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `z:A`; `2`; `1`; `1`]
        NTA_PMULT_POW_REV) THEN
      ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `c:A`;
                     `ring_pow k z 2:A`] NTC_PMULT_UNIT_CANCEL) THEN
      ASM_SIMP_TAC[RING_POW; ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `ring_mul k c (ring_pow k z 2) =
        ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                               (ring_mul k b (ring_pow k y 2)))
          (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                  (ring_mul k b (ring_pow k y 2)))
                      (ring_mul k c (ring_pow k z 2))):A`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(b:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(c:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(y:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(z:A) IN ring_carrier k` THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
        NFR_PMULT_TAC `1`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_neg k (ring_mul k b (ring_inv k a)):A`]
      NF_PSQUARE_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    NFR_RESIDUE_TAC[] THEN ASM_SIMP_TAC[NF_RESIDUE_INV] THEN
    MATCH_MP_TAC SCO_FIELD_RATIO THEN
    MAP_EVERY EXISTS_TAC [`nf_residue k P x:A->bool`;
                          `nf_residue k P y:A->bool`] THEN
    ASM_SIMP_TAC[NF_RESIDUE; NF_RESIDUE_EQ_0] THEN
    SUBGOAL_THEN
     `nf_residue k P
        (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_mul k b (ring_pow k y 2)))
                    (ring_mul k c (ring_pow k z 2)):A) =
      ring_0(nf_residue_field k P)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
        `ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_mul k b (ring_pow k y 2)))
                    (ring_mul k c (ring_pow k z 2)):A`] NF_RESIDUE_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN NFR_PINT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN NFR_RESIDUE_TAC[] THEN
    SUBGOAL_THEN `nf_residue k P c = ring_0(nf_residue_field k P):A->bool`
    SUBST1_TAC THENL [ASM_SIMP_TAC[NF_RESIDUE_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; NF_RESIDUE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_RZERO THEN
    REPEAT((MATCH_MP_TAC RING_ADD THEN CONJ_TAC) ORELSE
           (MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE
           MATCH_MP_TAC RING_POW) THEN
    ASM_SIMP_TAC[NF_RESIDUE];
    DISCH_TAC THEN MATCH_MP_TAC SCO_LOCSOLV_FROM_SQUARE THEN
    MAP_EVERY EXISTS_TAC [`ring_neg k (ring_mul k b (ring_inv k a)):A`;
                          `ring_1 k:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[NFF_PMULT_NOT_ONE] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(ring_inv k a:A) IN ring_carrier k /\
                  ring_mul k a (ring_inv k a) = ring_1 k`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
    UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(b:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(c:A) IN ring_carrier k` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* From the 2-coverings to the conics: NF_FULL2_LOCSOLV_CONIC.               *)
(* ------------------------------------------------------------------------- *)

let SCO_UNIT_SQUARE_LEVEL = prove
 (`!k:A ring P u z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ z IN ring_carrier k /\
        nf_pmult k P 1 (ring_mul k u (ring_pow k z 2))
        ==> nf_pmult k P 1 z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `z:A`; `2`; `1`; `1`]
    NTA_PMULT_POW_REV) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `u:A`; `ring_pow k z 2:A`]
    NF_PMULT_UNIT_MUL) THEN
  ASM_SIMP_TAC[RING_POW]);;

let NF_FULL2_LOCSOLV_CONIC = prove
 (`!k:A ring P e1 e2 e3 d1 d2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        nf_pint k P (ring_sub k e2 e1) /\ nf_pint k P (ring_sub k e3 e1) /\
        nf_pint k P d1 /\ ~nf_pmult k P 1 d1 /\
        nf_pint k P d2 /\ ~nf_pmult k P 1 d2 /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_conic_locsolv k P (d1,ring_neg k d2,ring_sub k e2 e1) /\
            nf_conic_locsolv k P
              (d1,ring_neg k (ring_mul k d1 d2),ring_sub k e3 e1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_full2_locsolv; nf_conic_locsolv] THEN
  STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d1:A`; `d2:A`] SCO_UNIT_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(N:num) + 1`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`z1:A`; `z2:A`; `z3:A`; `w:A`] THEN
  STRIP_TAC THEN NFR_CARRIER_TAC THEN
  (SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_sub k
       (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                   (ring_mul k d2 (ring_pow k z2 2)))
       (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
    nf_pmult k P 1
     (ring_sub k
       (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                   (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
       (ring_mul k (ring_sub k e3 e1) (ring_pow k (w:A) 2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(N:num) + 1` THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= (N:num) + 1`];
    ALL_TAC]) THENL
   [MAP_EVERY EXISTS_TAC [`z1:A`; `z2:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `nf_pmult k P 1 (z3:A)` (fun th -> ASM_SMT_TAC[th]) THEN
      MATCH_MP_TAC SCO_UNIT_SQUARE_LEVEL THEN
      EXISTS_TAC `ring_mul k d1 d2:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2) =
        ring_sub k (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                     (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)))
          (ring_sub k
            (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                        (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
            (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2))):A`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(d1:A) IN ring_carrier k`; `(d2:A) IN ring_carrier k`;
          `(e1:A) IN ring_carrier k`; `(e3:A) IN ring_carrier k`;
          `(z1:A) IN ring_carrier k`; `(z3:A) IN ring_carrier k`;
          `(w:A) IN ring_carrier k`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
        NFF_PMULT_ASM_TAC `1`];
      MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(N:num) + 1` THEN
      REWRITE_TAC[ARITH_RULE `(N:num) <= N + 1`] THEN
      SUBGOAL_THEN
       `ring_sub k
         (ring_add k (ring_mul k d1 (ring_pow k z1 2))
                     (ring_mul k (ring_neg k d2) (ring_pow k z2 2)))
         (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)) =
        ring_sub k
         (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                     (ring_mul k d2 (ring_pow k z2 2)))
         (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)):A`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(d1:A) IN ring_carrier k`; `(d2:A) IN ring_carrier k`;
          `(e1:A) IN ring_carrier k`; `(e2:A) IN ring_carrier k`;
          `(z1:A) IN ring_carrier k`; `(z2:A) IN ring_carrier k`;
          `(w:A) IN ring_carrier k`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
        ASM_REWRITE_TAC[]]];
    MAP_EVERY EXISTS_TAC [`z1:A`; `z3:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `nf_pmult k P 1 (z2:A)` (fun th -> ASM_SMT_TAC[th]) THEN
      MATCH_MP_TAC SCO_UNIT_SQUARE_LEVEL THEN
      EXISTS_TAC `d2:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul k d2 (ring_pow k z2 2) =
        ring_sub k (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                     (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)))
          (ring_sub k
            (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                        (ring_mul k d2 (ring_pow k z2 2)))
            (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))):A`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(d1:A) IN ring_carrier k`; `(d2:A) IN ring_carrier k`;
          `(e1:A) IN ring_carrier k`; `(e2:A) IN ring_carrier k`;
          `(z1:A) IN ring_carrier k`; `(z2:A) IN ring_carrier k`;
          `(w:A) IN ring_carrier k`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
        NFF_PMULT_ASM_TAC `1`];
      MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(N:num) + 1` THEN
      REWRITE_TAC[ARITH_RULE `(N:num) <= N + 1`] THEN
      SUBGOAL_THEN
       `ring_sub k
         (ring_add k (ring_mul k d1 (ring_pow k z1 2))
                     (ring_mul k (ring_neg k (ring_mul k d1 d2))
                                 (ring_pow k z3 2)))
         (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)) =
        ring_sub k
         (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                     (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
         (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)):A`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(d1:A) IN ring_carrier k`; `(d2:A) IN ring_carrier k`;
          `(e1:A) IN ring_carrier k`; `(e3:A) IN ring_carrier k`;
          `(z1:A) IN ring_carrier k`; `(z3:A) IN ring_carrier k`;
          `(w:A) IN ring_carrier k`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
        ASM_REWRITE_TAC[]]]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfselmer_iface;;
type_invention_error := ellport_nfselmer_tie;;
