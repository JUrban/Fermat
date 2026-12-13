(* ========================================================================= *)
(* Multiplicative primes: the torsion of the nodal cubic as roots of unity,  *)
(* the sign character of the decomposition group, 2-torsion near the node    *)
(* and the cases l = 2, and inertia moving the p-th roots of unity.          *)
(*                                                                           *)
(*   y^2 = x^3 + c x^2: (x,y) |-> (y - d x)/(y + d x) restricts to an        *)
(*   isomorphism E[n] -> mu_n, compatible with the automorphisms over K      *)
(*   fixing d and inverting for those negating it                            *)
(*   (EC_NODE_TORSION_ROOTS_OF_UNITY_TWIST, EC_NODE_TORSION_ROOTS_OF_UNITY)  *)
(*   inertia at a place over an odd p moves the p-th roots of unity          *)
(*   (EC_INERTIA_CYCLOTOMIC_NONTRIVIAL)                                      *)
(*   at a multiplicative prime the decomposition group fixes or swaps the    *)
(*   tangent slopes at the node: a character psi, trivial on inertia, with   *)
(*   g R - psi(g) R in E_0 on E[l], l odd (EC_DECOMPOSITION_SIGN_CHARACTER)  *)
(*   2-torsion near the node: X^2/F0 is a unit                               *)
(*   (EC_TWO_TORSION_NODE_VALUATION), so if 2 | v_q(Delta) inertia fixes     *)
(*   E[2] (EC_INERTIA_TWO_TORSION_FIXED_OF_DVD), and the unramified          *)
(*   criterion holds for every l <> q (EC_INERTIA_TORSION_FIXED_OF_DVD_ALL,  *)
(*   EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE_ALL)                                *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultvelu.ml";;
needs "Elliptic/ecfrey2.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecmultsign_iface = !the_interface;;
let ellport_ecmultsign_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The torsion of the nodal cubic as roots of unity.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Torsion through an isomorphism onto the unit group of a field.            *)
(* ------------------------------------------------------------------------- *)

let NRU_UNITS_TORSION = prove
 (`!G (k:B ring) (mu:A->B) n.
        field k /\ group_isomorphism(G,unit_group k) mu /\ ~(n = 0)
        ==> (!R. R IN group_carrier G /\ group_pow G R n = group_id G
                 ==> mu R IN ring_carrier k /\
                     ring_pow k (mu R) n = ring_1 k) /\
            (!u. u IN ring_carrier k /\ ring_pow k u n = ring_1 k
                 ==> ?!R. R IN group_carrier G /\
                          group_pow G R n = group_id G /\ mu R = u) /\
            (!R R'. R IN group_carrier G /\ R' IN group_carrier G
                    ==> mu(group_mul G R R') =
                        ring_mul k (mu R) (mu R'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `R:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `k:B ring`; `mu:A->B`; `R:A`; `n:num`]
      ZCB_MONO_UNITS_POW) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `u:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:B) IN group_carrier(unit_group k)` MP_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
      DISCH_TAC THEN UNDISCH_TAC `ring_pow k u n = ring_1 (k:B ring)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    UNDISCH_TAC `IMAGE (mu:A->B) (group_carrier G) =
                 group_carrier(unit_group k)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:A` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`G:A group`; `k:B ring`; `mu:A->B`; `R:A`; `n:num`]
      ZCB_MONO_UNITS_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN EXISTS_TAC `R:A` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `R':A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`R:A`; `R':A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[UNIT_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action on the nodal cubic, and the field identities.           *)
(* ------------------------------------------------------------------------- *)

let NRU_EC_MAP_HOM = prove
 (`!(k:A ring) K c g.
        field k /\ K subfield_of k /\ c IN K /\
        g IN group_carrier(galois_group(subfield_generated k K,k) I)
        ==> (!R. R IN group_carrier
                       (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                 ==> ec_map g R IN
                     group_carrier
                      (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))) /\
            (!R n. R IN group_carrier
                         (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                   ==> group_pow
                        (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                        (ec_map g R) n =
                       ec_map g
                        (group_pow
                          (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                          R n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) c = c /\ g(ring_0 k) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `K:A->bool`; `g:A->A`]
        IN_GALOIS_GROUP_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `ring_0 k:A`; `c:A`;
                 `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
    ZCB_EC_MAP_MONO) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[]]);;

let NRU_HOM_RATIO = prove
 (`!(k:A ring) (g:A->A) d x y.
        field k /\ ring_homomorphism(k,k) g /\
        d IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> g(ring_div k (ring_sub k y (ring_mul k d x))
                         (ring_add k y (ring_mul k d x))) =
            ring_div k (ring_sub k (g y) (ring_mul k (g d) (g x)))
                       (ring_add k (g y) (ring_mul k (g d) (g x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL]);;

let NRU_TWIST_ID = prove
 (`!(f:A ring) d x y.
        field f /\ d IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\
        ~(ring_sub f y (ring_mul f d x) = ring_0 f) /\
        ~(ring_add f y (ring_mul f d x) = ring_0 f)
        ==> ring_mul f
             (ring_div f (ring_sub f y (ring_mul f d x))
                         (ring_add f y (ring_mul f d x)))
             (ring_div f (ring_sub f y (ring_mul f (ring_neg f d) x))
                         (ring_add f y (ring_mul f (ring_neg f d) x))) =
            ring_1 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub f y (ring_mul f (ring_neg f d) x) =
    ring_add f y (ring_mul f d x) /\
    ring_add f y (ring_mul f (ring_neg f d) x) =
    ring_sub f y (ring_mul f d (x:A))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f y (ring_mul f d x) IN ring_carrier f /\
    ring_add f y (ring_mul f d x) IN ring_carrier (f:A ring)`
  MP_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(ring_add f y (ring_mul f d x) = ring_0 (f:A ring))` THEN
  UNDISCH_TAC `~(ring_sub f y (ring_mul f d x) = ring_0 (f:A ring))` THEN
  SPEC_TAC(`ring_sub f y (ring_mul f d x):A`,`u:A`) THEN
  SPEC_TAC(`ring_add f y (ring_mul f d x):A`,`v:A`) THEN
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let NRU_TWIST_POINT = prove
 (`!(k:A ring) (g:A->A) dl x y.
        field k /\ ring_homomorphism(k,k) g /\ dl IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        g x IN ring_carrier k /\ g y IN ring_carrier k /\
        ~(ring_sub k (g y) (ring_mul k dl (g x)) = ring_0 k) /\
        ~(ring_add k (g y) (ring_mul k dl (g x)) = ring_0 k)
        ==> (g dl = dl
             ==> ring_div k (ring_sub k (g y) (ring_mul k dl (g x)))
                            (ring_add k (g y) (ring_mul k dl (g x))) =
                 g(ring_div k (ring_sub k y (ring_mul k dl x))
                              (ring_add k y (ring_mul k dl x)))) /\
            (g dl = ring_neg k dl
             ==> ring_mul k
                  (ring_div k (ring_sub k (g y) (ring_mul k dl (g x)))
                              (ring_add k (g y) (ring_mul k dl (g x))))
                  (g(ring_div k (ring_sub k y (ring_mul k dl x))
                                (ring_add k y (ring_mul k dl x)))) =
                 ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->A`; `dl:A`; `x:A`; `y:A`]
    NRU_HOM_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NRU_TWIST_ID THEN ASM_REWRITE_TAC[]);;

let NRU_DIV_UNIT = prove
 (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_unit k (ring_div k a b)
        ==> ~(a = ring_0 k) /\ ~(b = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_unit k (ring_div k a (b:A))` THEN
  ASM_SIMP_TAC[FIELD_UNIT; FIELD_DIV_EQ_0] THEN CONV_TAC TAUT);;

let NRU_POINT_CARRIER = prove
 (`!(k:A ring) c x y.
        field k /\ c IN ring_carrier k /\
        SOME(x,y) IN
        group_carrier(ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
        ==> x IN ring_carrier k /\ y IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `SOME(x:A,y:A) IN
    group_carrier(ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))` THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE o REWRITE_RULE[IN]) THEN
  SIMP_TAC[ec_curve]);;

(* ------------------------------------------------------------------------- *)
(* The torsion of the nodal cubic as roots of unity.                         *)
(* ------------------------------------------------------------------------- *)

let NRU_TWIST_CORE = prove
 (`!(k:A ring) K c dl (et:(A#A)option->A) n.
        field k /\ K subfield_of k /\ c IN K /\ dl IN ring_carrier k /\
        ~(n = 0) /\
        group_isomorphism
         (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k),unit_group k) et /\
        et NONE = ring_1 k /\
        (!x y. et(SOME(x,y)) =
               ring_div k (ring_sub k y (ring_mul k dl x))
                          (ring_add k y (ring_mul k dl x)))
        ==> (!R. R IN group_carrier
                       (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) /\
                 group_pow
                  (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) R n =
                 NONE
                 ==> et R IN ring_carrier k /\
                     ring_pow k (et R) n = ring_1 k) /\
            (!u. u IN ring_carrier k /\ ring_pow k u n = ring_1 k
                 ==> ?!R. R IN group_carrier
                                (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                          ring_0 k)) /\
                          group_pow
                           (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                     ring_0 k)) R n = NONE /\
                          et R = u) /\
            (!R R'. R IN group_carrier
                          (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                    ring_0 k)) /\
                    group_pow
                     (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                     R n = NONE /\
                    R' IN group_carrier
                           (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                     ring_0 k)) /\
                    group_pow
                     (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                     R' n = NONE
                    ==> et(ec_add(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)
                             R R') =
                        ring_mul k (et R) (et R')) /\
            (!g R. g IN group_carrier
                         (galois_group(subfield_generated k K,k) I) /\
                   R IN group_carrier
                         (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                   ring_0 k)) /\
                   group_pow
                    (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                    R n = NONE
                   ==> ec_map g R IN
                       group_carrier
                        (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                  ring_0 k)) /\
                       group_pow
                        (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                        (ec_map g R) n = NONE /\
                       (g dl = dl ==> et(ec_map g R) = g(et R)) /\
                       (g dl = ring_neg k dl
                        ==> ring_mul k (et(ec_map g R)) (g(et R)) =
                            ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)`;
                 `k:A ring`; `et:(A#A)option->A`; `n:num`]
    NRU_UNITS_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_id(ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) = NONE /\
    group_mul(ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) =
    ec_add(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 (k:A ring))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[EC_GROUP; RING_0]; ALL_TAC] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `K:A->bool`; `c:A`; `g:A->A`]
    NRU_EC_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map (g:A->A) R IN
    group_carrier(ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[ec_map]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k),unit_group k)
     (et:(A#A)option->A)`
  MP_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `ec_map (g:A->A) R`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ec_map (g:A->A) R IN
    group_carrier(ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))` THEN
  UNDISCH_TAC
   `(R:(A#A)option) IN
    group_carrier(ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))` THEN
  SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN CONJ_TAC THENL
   [REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `x:A`; `y:A`] NRU_POINT_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `(g:A->A) x`; `(g:A->A) y`]
    NRU_POINT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_sub k ((g:A->A) y) (ring_mul k dl (g x))`;
                 `ring_add k ((g:A->A) y) (ring_mul k dl (g x))`]
    NRU_DIV_UNIT) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `ring_unit k ((et:(A#A)option->A) (SOME((g:A->A) x,(g:A->A) y)))` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NRU_TWIST_POINT THEN
  ASM_REWRITE_TAC[]);;
let EC_NODE_TORSION_ROOTS_OF_UNITY_TWIST = prove
 (`!(k:A ring) K c n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        K subfield_of k /\ c IN K /\ ~(c = ring_0 k) /\ ~(n = 0)
        ==> ?dl et.
              dl IN ring_carrier k /\ ring_mul k dl dl = c /\
              (!R. R IN group_carrier
                         (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) /\
                   group_pow
                    (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) R n =
                   NONE
                   ==> et R IN ring_carrier k /\
                       ring_pow k (et R) n = ring_1 k) /\
              (!u. u IN ring_carrier k /\ ring_pow k u n = ring_1 k
                   ==> ?!R. R IN group_carrier
                                  (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                            ring_0 k)) /\
                            group_pow
                             (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                       ring_0 k)) R n = NONE /\
                            et R = u) /\
              (!R R'. R IN group_carrier
                            (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                      ring_0 k)) /\
                      group_pow
                       (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                       R n = NONE /\
                      R' IN group_carrier
                             (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                       ring_0 k)) /\
                      group_pow
                       (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                       R' n = NONE
                      ==> et(ec_add(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)
                               R R') =
                          ring_mul k (et R) (et R')) /\
              (!g R. g IN group_carrier
                           (galois_group(subfield_generated k K,k) I) /\
                     R IN group_carrier
                           (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                     ring_0 k)) /\
                     group_pow
                      (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                      R n = NONE
                     ==> ec_map g R IN
                         group_carrier
                          (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                    ring_0 k)) /\
                         group_pow
                          (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                          (ec_map g R) n = NONE /\
                         (g dl = dl ==> et(ec_map g R) = g(et R)) /\
                         (g dl = ring_neg k dl
                          ==> ring_mul k (et(ec_map g R)) (g(et R)) =
                              ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `c:A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_mul k dl dl = (c:A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW_2; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(dl = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(c = ring_0 (k:A ring))` THEN
    UNDISCH_TAC `ring_mul k dl dl = (c:A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?et:(A#A)option->A.
        group_isomorphism
         (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k),unit_group k) et /\
        et NONE = ring_1 k /\
        (!x y. et(SOME(x,y)) =
               ring_div k (ring_sub k y (ring_mul k dl x))
                          (ring_add k y (ring_mul k dl x)))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\p. if p = NONE then ring_1 k
          else ring_div k
                (ring_sub k (SND(ec_coords p))
                            (ring_mul k (dl:A) (FST(ec_coords p))))
                (ring_add k (SND(ec_coords p))
                            (ring_mul k dl (FST(ec_coords p))))` THEN
    REWRITE_TAC[option_DISTINCT; ec_coords] THEN
    MP_TAC(ISPECL [`k:A ring`; `dl:A`] EC_NODE_UNITS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`dl:A`; `et:(A#A)option->A`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NRU_TWIST_CORE THEN ASM_REWRITE_TAC[]);;
let EC_NODE_TORSION_ROOTS_OF_UNITY = prove
 (`!(k:A ring) K c d n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        K subfield_of k /\ c IN K /\ ~(c = ring_0 k) /\ d IN K /\
        ring_mul k d d = c /\ ~(n = 0)
        ==> ?et.
              (!R. R IN group_carrier
                         (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) /\
                   group_pow
                    (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)) R n =
                   NONE
                   ==> et R IN ring_carrier k /\
                       ring_pow k (et R) n = ring_1 k) /\
              (!u. u IN ring_carrier k /\ ring_pow k u n = ring_1 k
                   ==> ?!R. R IN group_carrier
                                  (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                            ring_0 k)) /\
                            group_pow
                             (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                       ring_0 k)) R n = NONE /\
                            et R = u) /\
              (!R R'. R IN group_carrier
                            (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                      ring_0 k)) /\
                      group_pow
                       (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                       R n = NONE /\
                      R' IN group_carrier
                             (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                       ring_0 k)) /\
                      group_pow
                       (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                       R' n = NONE
                      ==> et(ec_add(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k)
                               R R') =
                          ring_mul k (et R) (et R')) /\
              (!g R. g IN group_carrier
                           (galois_group(subfield_generated k K,k) I) /\
                     R IN group_carrier
                           (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                     ring_0 k)) /\
                     group_pow
                      (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                      R n = NONE
                     ==> ec_map g R IN
                         group_carrier
                          (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,
                                    ring_0 k)) /\
                         group_pow
                          (ec_group(k,ring_0 k,c,ring_0 k,ring_0 k,ring_0 k))
                          (ec_map g R) n = NONE /\
                         et(ec_map g R) = g(et R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `K:A->bool`; `c:A`; `n:num`]
    EC_NODE_TORSION_ROOTS_OF_UNITY_TWIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:A` (X_CHOOSE_THEN `et:(A#A)option->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gal")))))))) THEN
  EXISTS_TAC `et:(A#A)option->A` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A->A) dl = dl` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `K:A->bool`; `g:A->A`]
      IN_GALOIS_GROUP_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `dl:A`; `d:A`] INTEGRAL_DOMAIN_SQUARE_EQ) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW_2] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[IN_SUBRING_NEG; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  REMOVE_THEN "gal" (MP_TAC o SPECL [`g:A->A`; `R:(A#A)option`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inertia moves the p-th roots of unity.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A pure ring identity for the case s >= 1 below.                           *)
(* ------------------------------------------------------------------------- *)

let CYP_RING_ID = prove
 (`!(k:A ring) x c u b s d.
        x IN ring_carrier k /\ c IN ring_carrier k /\
        u IN ring_carrier k /\ b IN ring_carrier k /\
        ring_mul k (ring_pow k x (SUC s)) u = c /\
        ring_mul k (ring_pow k c (d + 2)) b = x
        ==> ring_mul k x
             (ring_mul k (ring_mul k (ring_pow k x s) u)
                (ring_mul k c (ring_mul k (ring_pow k c d) b))) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul k (ring_pow k c (d + 2)) b = (x:A)`;
    `ring_mul k (ring_pow k x (SUC s)) u = (c:A)`] THEN
  ASM_SIMP_TAC[CONJUNCT2 ring_pow; RING_POW_ADD; RING_POW_2] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* If c = x^s u with u a unit of v, c^e = x a and x = c^e b (a, b in v),     *)
(* with x in m nonzero and e >= 2, we have a contradiction: for s = 0 the    *)
(* unit c^e would lie in m, and for s >= 1 the cancellation of x would put 1 *)
(* in m.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CYP_UNIT_CONTRA = prove
 (`!(k:A ring) v m x c u a b s e.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN m /\ ~(x = ring_0 k) /\ 2 <= e /\
        ring_unit (subring_generated k v) u /\
        ring_mul k (ring_pow k x s) u = c /\
        a IN v /\ b IN v /\
        ring_pow k c e = ring_mul k x a /\
        ring_mul k (ring_pow k c e) b = x
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
  ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u':A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier k /\ u IN ring_carrier k /\
    u' IN ring_carrier k /\ a IN ring_carrier k /\ b IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `?d. (e:num) = d + 2` (X_CHOOSE_THEN `d:num` SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `(e:num) - 2` THEN UNDISCH_TAC `2 <= (e:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `s':num` SUBST_ALL_TAC)
   (SPEC `s:num` num_CASES) THENL
   [UNDISCH_TAC `ring_mul k (ring_pow k x 0) u = (c:A)` THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_1 k =
      ring_mul k (ring_mul k x a) (ring_pow k u' (d + 2)):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_pow k u (d + 2) = ring_mul k x (a:A)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `u:A`; `u':A`; `d + 2`] RING_MUL_POW) THEN
      ASM_REWRITE_TAC[RING_POW_ONE] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_pow k c (d + 2) = ring_mul k x (a:A)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `ring_regular k (x:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_pow k x s') u)
      (ring_mul k c (ring_mul k (ring_pow k c d) b)) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 k =
    ring_mul k (ring_mul k (ring_pow k x s') u)
      (ring_mul k c (ring_mul k (ring_pow k c d) b)):A`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `ring_1 k:A`;
      `ring_mul k (ring_mul k (ring_pow k x s') u)
         (ring_mul k c (ring_mul k (ring_pow k c d) b)):A`]
      RING_MUL_LCANCEL_EQ) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CYP_RING_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN m` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k (ring_pow k x (SUC s')) u = (c:A)` THEN
    ASM_SIMP_TAC[CONJUNCT2 ring_pow] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_mul k (ring_mul k x (ring_pow k x s')) u =
      ring_mul k x (ring_mul k (ring_pow k x s') u):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW]; ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN v` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]);;

(* ------------------------------------------------------------------------- *)
(* For z of prime order p in a subring v of a field, (1 - z)^(p - 1) and p   *)
(* are associates in v (RING_ASSOCIATES_PRIME_POWER_ORDER, a = 1).           *)
(* ------------------------------------------------------------------------- *)

let CYP_ASSOC = prove
 (`!(k:A ring) v z p.
        field k /\ v subring_of k /\ z IN v /\ prime p /\ ring_order k z = p
        ==> ?a b. a IN v /\ b IN v /\
                  ring_pow k (ring_sub k (ring_1 k) z) (p - 1) =
                  ring_mul k (ring_of_num k p) a /\
                  ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) (p - 1)) b =
                  ring_of_num k p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `z:A`; `p:num`; `1`]
    RING_ASSOCIATES_PRIME_POWER_ORDER) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN;
               CARRIER_SUBRING_GENERATED_SUBRING; RING_ORDER_SUBRING_GENERATED;
               EXP_1; PHI_PRIME; ARITH_EQ] THEN
  REWRITE_TAC[ring_associates; ring_divides; RING_POW_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inertia at a place over an odd prime p moves the p-th roots of unity. If  *)
(* n g = 1 mod p on the whole inertia group, inertia fixes a primitive z and *)
(* c = 1 - z, so c = p^s u with u a unit of v                                *)
(* (QBAR_INERTIA_GROUP_FIXED_UNIT); but c^(p-1) and p are associates in v    *)
(* (CYP_ASSOC), impossible for p - 1 >= 2.                                   *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_CYCLOTOMIC_NONTRIVIAL = prove
 (`!(k:A ring) p v m (n:(A->A)->num).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        (!g z. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               z IN ring_carrier k /\ ring_pow k z p = ring_1 k
               ==> g z = ring_pow k z (n g))
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
                ~((n g) MOD p = 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "chi"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_1 (k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_ORDER_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow k z p = ring_1 (k:A ring)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      VALUATION_SUBRING_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!P Q. ~(!g:A->A. P g ==> Q g) ==> ?g. P g /\ ~Q g`) THEN
  DISCH_THEN(LABEL_TAC "one") THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ring_homomorphism(k,k) g /\ g z = (z:A)`
  (LABEL_TAC "fixz") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_DECOMPOSITION_V) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "one" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REMOVE_THEN "chi" (MP_TAC o SPECL [`g:A->A`; `z:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `n(g:A->A):num`; `1`] RING_POW_EQ) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_POW_1; CONG] THEN
    DISCH_THEN(K ALL_TAC) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "chi" (K ALL_TAC) THEN REMOVE_THEN "one" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_sub k (ring_1 k) z IN v /\
    ring_sub k (ring_1 k) z IN ring_carrier k /\
    ~(ring_sub k (ring_1 k) (z:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_1; RING_SUB; RING_1;
                 RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `ring_sub k (ring_1 k) (z:A)`]
    QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "fixz" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1]);
    DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `u:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `z:A`; `p:num`] CYP_ASSOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_of_num k p:A`; `ring_sub k (ring_1 k) z:A`; `u:A`; `a:A`; `b:A`;
    `s:num`; `(p:num) - 1`] CYP_UNIT_CONTRA) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_REWRITE_TAC[INT_DIVIDES_REFL];
    UNDISCH_TAC `~(p = 2)` THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sign character of the decomposition group.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Two elements c, d with c + d = a + b and c d = a b are a, b in some       *)
(* order (integral domain).                                                  *)
(* ------------------------------------------------------------------------- *)

let SGN_SWAP_ALG = prove
 (`!(k:A ring) a b c d.
        integral_domain k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        ring_add k c d = ring_add k a b /\ ring_mul k c d = ring_mul k a b
        ==> c = a /\ d = b \/ c = b /\ d = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k (ring_sub k c a) (ring_sub k c b) = ring_0 k:A`
  MP_TAC THENL
   [UNDISCH_TAC `ring_add k c d = ring_add k a (b:A)` THEN
    UNDISCH_TAC `ring_mul k c d = ring_mul k a (b:A)` THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d = ring_sub k (ring_add k a b) c:A` SUBST1_TAC THENL
   [UNDISCH_TAC `ring_add k c d = ring_add k a (b:A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(c:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(d:A) IN ring_carrier k` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[] THENL
   [DISJ1_TAC; DISJ2_TAC] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* An element of the decomposition group fixes or swaps the tangent slopes   *)
(* a, b at the node: it fixes x0 (EC_CRITICAL_CENTRE_DECOMPOSITION) and the  *)
(* integers, hence a + b = -a1 and a b = -(a2 + 3 x0).                       *)
(* ------------------------------------------------------------------------- *)

let SGN_PERM = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 a b g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        a IN v /\ b IN v /\
        ring_add k a b = ring_neg k (ring_of_int k A1) /\
        ring_mul k a b =
        ring_neg k (ring_add k (ring_of_int k A2)
                               (ring_mul k (ring_of_num k 3) x0)) /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m)
        ==> g a = a /\ g b = b \/ g a = b /\ g b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `g:A->A`] EC_CRITICAL_CENTRE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->A)(ring_add k a b) = ring_add k a b /\
    (g:A->A)(ring_mul k a b) = ring_mul k a b`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_NEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM; RING_MUL; RING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SGN_SWAP_ALG THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* A slope s with s^2 + a1 s - c in m is near a or b, since that is          *)
(* (s - a)(s - b). If g fixes a and b then g s - s is in m; if g swaps them  *)
(* then g s - (-s - a1) is in m.                                             *)
(* ------------------------------------------------------------------------- *)

let SGN_SLOPE = prove
 (`!(k:A ring) v m g a1 c a b s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_homomorphism(k,k) g /\ (!z. g z IN m <=> z IN m) /\
        a1 IN ring_carrier k /\ c IN ring_carrier k /\
        a IN v /\ b IN v /\ s IN v /\
        ring_add k a b = ring_neg k a1 /\ ring_mul k a b = ring_neg k c /\
        ring_sub k (ring_add k (ring_pow k s 2) (ring_mul k a1 s)) c IN m
        ==> (g a = a /\ g b = b ==> ring_sub k (g s) s IN m) /\
            (g a = b /\ g b = a
             ==> ring_sub k (g s) (ring_sub k (ring_neg k s) a1) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (s:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k s a IN m \/ ring_sub k s b IN (m:A->bool)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_sub k s a:A`; `ring_sub k s b:A`] ZCC_VAL_PRIME) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k s a) (ring_sub k s b) =
      ring_sub k (ring_add k (ring_pow k s 2) (ring_mul k a1 s)) (c:A)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `ring_add k a b = ring_neg k (a1:A)` THEN
    UNDISCH_TAC `ring_mul k a b = ring_neg k (c:A)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier k
        ==> (g:A->A)(ring_sub k s r) = ring_sub k (g s) (g r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) s IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k ((g:A->A) s) s =
      ring_sub k (g(ring_sub k s a)) (ring_sub k s a)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(g:A->A) s IN ring_carrier k` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      DISCH_TAC THEN RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub k ((g:A->A) s) (ring_sub k (ring_neg k s) a1) =
      ring_add k (g(ring_sub k s a)) (ring_sub k s a)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `ring_add k a b = ring_neg k (a1:A)` THEN
      UNDISCH_TAC `(g:A->A) s IN ring_carrier k` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REPEAT DISCH_TAC THEN RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub k ((g:A->A) s) s =
      ring_sub k (g(ring_sub k s b)) (ring_sub k s b)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(g:A->A) s IN ring_carrier k` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      DISCH_TAC THEN RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub k ((g:A->A) s) (ring_sub k (ring_neg k s) a1) =
      ring_add k (g(ring_sub k s b)) (ring_sub k s b)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `ring_add k a b = ring_neg k (a1:A)` THEN
      UNDISCH_TAC `(g:A->A) s IN ring_carrier k` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REPEAT DISCH_TAC THEN RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* l-torsion outside E_0: R = (x,y) is shallow (EC_MULT_TORSION_LEVEL), g R  *)
(* has the same level (EC_DECOMPOSITION_RATIO_UNIT) and slope g s; with      *)
(* SGN_SLOPE, g R and R (if g fixes a, b) or g R and -R (if g swaps them,    *)
(* MRC_NEG_SLOPE) have the same branch, and EC_ZERO_COMPONENT_SUB_BRANCH_EQ  *)
(* puts g R - R, resp. g R + R, in E_0.                                      *)
(* ------------------------------------------------------------------------- *)

let SGN_OFF_ZERO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 a b g l x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        a IN v /\ b IN v /\
        ring_add k a b = ring_neg k (ring_of_int k A1) /\
        ring_mul k a b =
        ring_neg k (ring_add k (ring_of_int k A2)
                               (ring_mul k (ring_of_num k 3) x0)) /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m) /\
        prime l /\ ~(l = 2) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) l /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y))
        ==> (g a = a /\ g b = b
             ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map g (SOME(x,y)))
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) (SOME(x,y))))) /\
            (g a = b /\ g b = a
             ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map g (SOME(x,y))) (SOME(x,y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `g:A->A`] EC_CRITICAL_CENTRE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) l` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] MRC_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `l:num`; `x:A`; `y:A`] EC_MULT_TORSION_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
               (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRC_VAL_DIV_UNIT THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `u:A`] THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB] THEN
    UNDISCH_TAC
     `ring_div k (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                 (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hpow") THEN
  DISCH_THEN(LABEL_TAC "hsub") THEN DISCH_THEN(LABEL_TAC "hdiv") THEN
  SUBGOAL_THEN
   `(g:A->A)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
    ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A->A`; `A1:int`; `A2:int`; `A3:int`;
                   `A4:int`; `A6:int`; `x0:A`; `y0:A`]
      FRC_CENTRE_VALUE_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 IN m` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 = g(ring_sub k x x0)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                 `ring_sub k x x0:A`] EC_DECOMPOSITION_RATIO_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
               (ring_pow k (ring_sub k ((g:A->A) x) x0) 2) IN m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                 (ring_pow k (ring_sub k ((g:A->A) x) x0) 2) =
      g(ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                   (ring_pow k (ring_sub k x x0) 2))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k ((g:A->A) y) y0) (ring_sub k (g x) x0) =
    g(ring_div k (ring_sub k y y0) (ring_sub k x x0))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`; `ring_of_int k A1:A`;
    `ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0):A`;
    `a:A`; `b:A`; `ring_div k (ring_sub k y y0) (ring_sub k x x0):A`]
   SGN_SLOPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fix") (LABEL_TAC "swap")) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME((g:A->A) x,g y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_map; MATCH_MP
      RING_HOMOMORPHISM_RING_OF_INT
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
    ALL_TAC] THEN
  REWRITE_TAC[ec_map] THEN CONJ_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`;
      `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`; `(g:A->A) x`; `(g:A->A) y`;
      `x:A`; `y:A`] EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REMOVE_THEN "fix" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
     (SOME(x:A,ring_neg k
                (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                          (ring_of_int k A3)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`;
    `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`; `(g:A->A) x`; `(g:A->A) y`;
    `x:A`;
    `ring_neg k (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                          (ring_of_int k A3))):A`]
   EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x:A`;
                   `y:A`] MRC_NEG_SLOPE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)` THEN
      SIMP_TAC[ec_critical_centre];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "swap" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The centre and the tangent slopes, distinct and fixed by inertia.         *)
(* ------------------------------------------------------------------------- *)

let SGN_CENTRE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> ?x0 y0 a b.
              ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
              a IN v /\ b IN v /\
              ring_add k a b = ring_neg k (ring_of_int k A1) /\
              ring_mul k a b =
              ring_neg k (ring_add k (ring_of_int k A2)
                                     (ring_mul k (ring_of_num k 3) x0)) /\
              ~(a = b) /\
              !g. g IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m)
                  ==> g a = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix0")))))))))) THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_TANGENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fixab")))))))) THEN
  MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`; `a:A`; `b:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_sub k b b IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[RING_SUB_REFL]];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REMOVE_THEN "fix0" (MP_TAC o SPEC `g:A->A`) THEN
    REMOVE_THEN "fixab" (MP_TAC o SPEC `g:A->A`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Points of E_0: g R is in E_0, so g R - R and g R + R are.                 *)
(* ------------------------------------------------------------------------- *)

let SGN_IN_ZERO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (ec_map g R)
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) R)) /\
            ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (ec_map g R) R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
     (ec_map (g:A->A) R)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `ring_of_int k A1:A`;
                   `ring_of_int k A2:A`; `ring_of_int k A3:A`;
                   `ring_of_int k A4:A`; `ring_of_int k A6:A`;
                   `R:(A#A)option`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INT; MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (ec_map (g:A->A) R)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_ZERO_COMPONENT_DECOMPOSITION THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `ec_map (g:A->A) R`; `R:(A#A)option`]
      MRE_ZERO_COMPONENT_ADD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_DECOMPOSITION_SIGN_CHARACTER = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> ?psi:(A->A)->int.
              (!g. g IN group_carrier
                         (decomposition_group(subfield_generated k {},
                                              k) I m)
                   ==> psi g = &1 \/ psi g = -- &1) /\
              (!g h. g IN group_carrier
                           (decomposition_group(subfield_generated k
                                                 {},k) I m) /\
                     h IN group_carrier
                           (decomposition_group(subfield_generated k {},k) I m)
                     ==> psi(g o h) = psi g * psi h) /\
              (!g. g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                   ==> psi g = &1) /\
              (!g l R.
                  g IN group_carrier
                        (decomposition_group(subfield_generated k {},
                                             k) I m) /\
                  prime l /\ ~(l = 2) /\
                  R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) l
                  ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                       (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                         (ec_map g R)
                         (if psi g = &1
                          then ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) R
                          else R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`] SGN_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A`
    (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (LABEL_TAC "inert"))))))))))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m)
        ==> (g:A->A) a = a /\ g b = b \/ g a = b /\ g b = a`
  (LABEL_TAC "perm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SGN_PERM THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b:A = a) /\ ~(-- &1 = &1:int)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_ARITH `~(-- &1 = &1:int)`]; ALL_TAC] THEN
  EXISTS_TAC `\g:A->A. if g a = a then &1 else -- &1:int` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "perm" (MP_TAC o SPEC `g:A->A`) THEN
    USE_THEN "perm" (MP_TAC o SPEC `h:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REPEAT STRIP_TAC THEN USE_THEN "inert" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `l:num`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(R:(A#A)option) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) l` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                   `R:(A#A)option`] SGN_IN_ZERO) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. (R:(A#A)option) = SOME(x,y)`
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
    SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_INJ;
                option_DISTINCT; PAIR_EQ] THEN
    REWRITE_TAC[ec_zero_component] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `a:A`; `b:A`; `g:A->A`; `l:num`; `x:A`; `y:A`]
    SGN_OFF_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "perm" (MP_TAC o SPEC `g:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(g:A->A) a = a` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2-torsion near the node.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* At a critical centre (x0,y0) over an odd prime q, a 2-torsion point (x,y) *)
(* with x near x0 has X = x - x0 with X^2 / F0 a unit, and a second one x'   *)
(* near x0 has x' - x of the size of X.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* With X = x - x0, Y = y - y0 and the critical equations F_x = F_y = 0 at   *)
(* (x0,y0), a 2-torsion point (2Y + a1 X = 0) on the curve has               *)
(* 4 F0 = X^2 (4 X + b2 + 12 x0), over any ring.                             *)
(* ------------------------------------------------------------------------- *)

let TWV_ALG = prove
 (`!r a1 a2 a3 a4 a6 x0 y0 x y:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x0 IN ring_carrier r /\ y0 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                               (ring_mul r a1 x0)) a3 = ring_0 r /\
        ring_mul r a1 y0 =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))) a4 /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
                      (ring_add r (ring_mul r a4 x) a6)) /\
        ring_add r y (ring_add r y (ring_add r (ring_mul r a1 x) a3)) =
        ring_0 r
        ==> ring_mul r (ring_of_num r 4)
             (ring_sub r
               (ring_add r
                 (ring_add r (ring_pow r y0 2)
                             (ring_mul r a1 (ring_mul r x0 y0)))
                 (ring_mul r a3 y0))
               (ring_add r
                 (ring_add r
                   (ring_add r (ring_pow r x0 3)
                               (ring_mul r a2 (ring_pow r x0 2)))
                   (ring_mul r a4 x0))
                 a6)) =
            ring_mul r (ring_pow r (ring_sub r x x0) 2)
             (ring_add r (ring_mul r (ring_of_num r 4) (ring_sub r x x0))
               (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                           (ring_mul r (ring_of_num r 12) x0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_b2] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_add r
     (ring_mul r (ring_pow r (ring_sub r x x0) 2)
       (ring_add r (ring_mul r (ring_of_num r 4) (ring_sub r x x0))
         (ring_add r (ring_add r (ring_pow r a1 2)
                                 (ring_mul r (ring_of_num r 4) a2))
                     (ring_mul r (ring_of_num r 12) x0))))
     (ring_sub r
       (ring_mul r (ring_of_num r 4)
         (ring_sub r
           (ring_sub r
             (ring_add r (ring_pow r y 2)
               (ring_add r (ring_mul r a1 (ring_mul r x y))
                           (ring_mul r a3 y)))
             (ring_add r (ring_pow r x 3)
               (ring_add r (ring_mul r a2 (ring_pow r x 2))
                           (ring_add r (ring_mul r a4 x) a6))))
           (ring_add r
             (ring_mul r
               (ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                                       (ring_mul r a1 x0)) a3)
               (ring_sub r y y0))
             (ring_mul r
               (ring_sub r (ring_mul r a1 y0)
                 (ring_add r
                   (ring_add r (ring_mul r (ring_of_num r 3)
                                           (ring_pow r x0 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))) a4))
               (ring_sub r x x0)))))
       (ring_pow r
         (ring_sub r
           (ring_add r y (ring_add r y (ring_add r (ring_mul r a1 x) a3)))
           (ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                                   (ring_mul r a1 x0)) a3)) 2)):A` THEN
  CONJ_TAC THENL
   [ZCC_PURE_RING_TAC; ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same for the integral model at a critical centre.                     *)
(* ------------------------------------------------------------------------- *)

let TWV_POINT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 v m x0 y0 x y.
        field k /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 2
        ==> x IN ring_carrier k /\
            ring_mul k (ring_of_num k 4)
             (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
            ring_mul k (ring_pow k (ring_sub k x x0) 2)
             (ring_add k (ring_mul k (ring_of_num k 4) (ring_sub k x x0))
               (ring_add k
                 (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                 (ring_mul k (ring_of_num k 12) x0)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_critical_centre; ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6)) (SOME(x:A,y:A)) 2 =
    NONE` THEN
  ASM_SIMP_TAC[FPC_EC_GROUP_POW_2; RING_OF_INT; EC_ADD_EQ_NONE] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x:A,y:A))` THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_centre_value;
              GSYM(CONJUNCT1(SPEC_ALL ZCC_INT_INVARIANTS))] THEN
  MATCH_MP_TAC TWV_ALG THEN EXISTS_TAC `y:A` THEN
  ASM_REWRITE_TAC[RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Valuations: an element of v outside m has valuation 0; if                 *)
(* 4 c = X^2 (4 X + b) with c nonzero, X in m and b a unit (q odd), then     *)
(* X^2 / c is a unit.                                                        *)
(* ------------------------------------------------------------------------- *)

let TWV_W_UNIT = prove
 (`!(k:A ring) v m (w:A->real) x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        x IN v /\ ~(x IN m)
        ==> w x = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ ~(x = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "v" (MP_TAC o SPEC `x:A`) THEN
  REMOVE_THEN "m" (MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let TWV_VAL_SELF = prove
 (`!(k:A ring) v m (w:A->real) b c X.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ~(ring_of_num k 2 IN m) /\ b IN v /\ ~(b IN m) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ X IN m /\
        ring_mul k (ring_pow k X 2)
         (ring_add k (ring_mul k (ring_of_num k 4) X) b) =
        ring_mul k (ring_of_num k 4) c
        ==> ~(X = ring_0 k) /\ w(ring_pow k X 2) = w c /\
            ring_div k (ring_pow k X 2) c IN v /\
            ~(ring_div k (ring_pow k X 2) c IN m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "v")
   (CONJUNCTS_THEN2 (LABEL_TAC "m") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k 4 IN (v:A->bool)` ASSUME_TAC THENL
   [MRA_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 4 IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_of_num k 2:A`; `ring_of_num k 2:A`]
      ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add k (ring_mul k (ring_of_num k 4) X) b IN (m:A->bool))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((b:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `b = ring_sub k (ring_add k (ring_mul k (ring_of_num k 4) X) b)
                     (ring_mul k (ring_of_num k 4) (X:A))`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRA_MEM_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_add k (ring_mul k (ring_of_num k 4) X) (b:A)` THEN
  SUBGOAL_THEN `(u:A) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MRA_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ ~(u = ring_0 k) /\
    ring_of_num k 4 IN ring_carrier k /\ ~(ring_of_num k 4 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(X = ring_0 k:A)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul k (ring_pow k (ring_0 k) 2) (u:A) =
      ring_mul k (ring_of_num k 4) c` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k X 2 IN ring_carrier k /\ ~(ring_pow k X 2 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real)(ring_pow k X 2) = w c` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
                   `ring_of_num k 4:A`] TWV_W_UNIT) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
                   `u:A`] TWV_W_UNIT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`ring_of_num k 4:A`; `c:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`ring_pow k X 2:A`; `u:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "divv" (MP_TAC o SPECL [`ring_pow k X 2:A`; `c:A`]) THEN
  REMOVE_THEN "divm" (MP_TAC o SPECL [`ring_pow k X 2:A`; `c:A`]) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LT_REFL] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two such X and X' = X + s X <> X with s in m: subtracting the two         *)
(* equations, X^2 s (2 b + s b + 4 X (3 (1 + s) + s^2)) = 0, so 2 b would    *)
(* be in m.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TWV_PAIR_CORE = prove
 (`!(k:A ring) v m b c X s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ b IN v /\ ~(b IN m) /\
        c IN ring_carrier k /\ X IN m /\ ~(X = ring_0 k) /\ s IN m /\
        ~(ring_add k X (ring_mul k s X) = X) /\
        ring_mul k (ring_pow k X 2)
         (ring_add k (ring_mul k (ring_of_num k 4) X) b) =
        ring_mul k (ring_of_num k 4) c /\
        ring_mul k (ring_pow k (ring_add k X (ring_mul k s X)) 2)
         (ring_add k (ring_mul k (ring_of_num k 4)
                                 (ring_add k X (ring_mul k s X))) b) =
        ring_mul k (ring_of_num k 4) c
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(X:A) IN ring_carrier k /\ (s:A) IN ring_carrier k /\
    (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(s = ring_0 k:A)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_add k X (ring_mul k (ring_0 k) X) = X:A)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = ring_add k (ring_mul k b s)
         (ring_mul k (ring_mul k (ring_of_num k 4) X)
           (ring_add k (ring_mul k (ring_of_num k 3) (ring_add k (ring_1 k) s))
                       (ring_pow k s 2))):A` THEN
  SUBGOAL_THEN `(K:A) IN m` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MRA_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(K:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_pow k X 2) s)
     (ring_add k (ring_mul k (ring_of_num k 2) b) K) = ring_0 k:A`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sub k
       (ring_mul k (ring_pow k (ring_add k X (ring_mul k s X)) 2)
         (ring_add k (ring_mul k (ring_of_num k 4)
                                 (ring_add k X (ring_mul k s X))) b))
       (ring_mul k (ring_pow k X 2)
         (ring_add k (ring_mul k (ring_of_num k 4) X) b)):A` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "K" THEN ZCC_PURE_RING_TAC;
      ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_MUL; RING_POW; RING_ADD; RING_OF_NUM;
               INTEGRAL_DOMAIN_POW_EQ_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_num k 2:A`; `b:A`] ZCC_VAL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 2) b =
    ring_sub k (ring_add k (ring_mul k (ring_of_num k 2) b) K) K:A`
  SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ASM_REWRITE_TAC[]] THEN
  MRA_MEM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence (X' - X) / X is a unit: X' / X is in v since X and X' have the      *)
(* same valuation.                                                           *)
(* ------------------------------------------------------------------------- *)

let TWV_VAL_PAIR = prove
 (`!(k:A ring) v m (w:A->real) b c X X'.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ~(ring_of_num k 2 IN m) /\ b IN v /\ ~(b IN m) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ X IN m /\ X' IN m /\
        ring_mul k (ring_pow k X 2)
         (ring_add k (ring_mul k (ring_of_num k 4) X) b) =
        ring_mul k (ring_of_num k 4) c /\
        ring_mul k (ring_pow k X' 2)
         (ring_add k (ring_mul k (ring_of_num k 4) X') b) =
        ring_mul k (ring_of_num k 4) c /\
        ~(X' = X)
        ==> ring_div k (ring_sub k X' X) X IN v /\
            ~(ring_div k (ring_sub k X' X) X IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier k /\ (X':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
                 `b:A`; `c:A`; `X:A`] TWV_VAL_SELF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
                 `b:A`; `c:A`; `X':A`] TWV_VAL_SELF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `(w:A->real) X = w X'` ASSUME_TAC THENL
   [USE_THEN "pow" (MP_TAC o SPECL [`X:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "pow" (MP_TAC o SPECL [`X':A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k X IN ring_carrier k /\ ring_mul k (ring_inv k X) X = ring_1 k:A`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ring_sub k X' X) X =
      ring_sub k (ring_div k X' X) (ring_1 k):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      UNDISCH_TAC `ring_mul k (ring_inv k X) X = ring_1 k:A` THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_div k X' X IN (v:A->bool)` ASSUME_TAC THENL
     [REMOVE_THEN "divv" (MP_TAC o SPECL [`X':A`; `X:A`]) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      MRA_MEM_TAC];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `b:A`; `c:A`;
                   `X:A`; `ring_div k (ring_sub k X' X) X:A`]
      TWV_PAIR_CORE) THEN
    SUBGOAL_THEN
     `ring_add k X (ring_mul k (ring_div k (ring_sub k X' X) X) X) = X':A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      UNDISCH_TAC `ring_mul k (ring_inv k X) X = ring_1 k:A` THEN
      ZCC_PURE_RING_TAC;
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_TWO_TORSION_NODE_VALUATION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ ~(q = 2) /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 2 /\
        ring_sub k x x0 IN m
        ==> ~(x = x0) /\
            ring_div k (ring_pow k (ring_sub k x x0) 2)
              (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
            ~(ring_div k (ring_pow k (ring_sub k x x0) 2)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m) /\
            (!x' y'. SOME(x',y') IN ec_tors (k,ring_of_int k A1,
                                             ring_of_int k A2,
                                             ring_of_int k A3,
                                             ring_of_int k A4,
                                             ring_of_int k A6) 2 /\
                     ring_sub k x' x0 IN m /\ ~(x' = x)
                     ==> ring_div k (ring_sub k x' x) (ring_sub k x x0) IN v /\
                         ~(ring_div k (ring_sub k x' x) (ring_sub k x x0)
                           IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_of_num k 2 IN (m:A->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
               (ring_mul k (ring_of_num k 12) x0) IN (v:A->bool) /\
    ~(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                 (ring_mul k (ring_of_num k 12) x0) IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MRA_MEM_TAC;
      UNDISCH_TAC
       `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)` THEN
      SIMP_TAC[ec_critical_centre]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] TWV_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
    `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                (ring_mul k (ring_of_num k 12) (x0:A))`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
    `ring_sub k x x0:A`] TWV_VAL_SELF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = x0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_sub k x x0 = ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`x':A`; `y':A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x':A`; `y':A`] TWV_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `~(ring_sub k x' x0 = ring_sub k x x0:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x':A = x)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_sub k x' x0 = ring_sub k x x0:A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x' x = ring_sub k (ring_sub k x' x0) (ring_sub k x x0):A`
  SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
    `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                (ring_mul k (ring_of_num k 12) (x0:A))`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
    `ring_sub k x x0:A`; `ring_sub k x' x0:A`] TWV_VAL_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The cases l = 2.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Two points of E[2] with the same x-coordinate are equal.                  *)
(* ------------------------------------------------------------------------- *)

let L2C_TWO_TORS_SAME_X = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 x y y'.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 2 /\
        SOME(x,y') IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) 2
        ==> y' = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `SOME(x:A,y:A)`] VLB_IN_TWO_TORS) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` (X_CHOOSE_THEN `s:A`
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `e:A`; `s:A`; `y':A`]
    VLB_TWO_TORS_SAME_X) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism g that fixes x0 and Q, with g a - a in m on v, moves x    *)
(* by less than X = x - x0 when w(X) = w(Q).                                 *)
(* ------------------------------------------------------------------------- *)

let L2C_GX_SMALL = prove
 (`!(k:A ring) v m (w:A->real) g Q x x0.
        field k /\ ring_homomorphism(k,k) g /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        (!a. a IN v ==> ring_sub k (g a) a IN m) /\
        Q IN ring_carrier k /\ ~(Q = ring_0 k) /\ g Q = Q /\
        x IN ring_carrier k /\ x0 IN ring_carrier k /\ g x0 = x0 /\
        ~(x = x0) /\ w(ring_sub k x x0) = w Q /\ ~(g x = x)
        ==> ring_div k (ring_sub k (g x) x) (ring_sub k x x0) IN m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "v")
   (CONJUNCTS_THEN2 (LABEL_TAC "m") (CONJUNCTS_THEN2 (LABEL_TAC "gv")
    STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv")
    (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k x x0) Q IN ring_carrier k /\
    ring_mul k Q (ring_div k (ring_sub k x x0) Q) = ring_sub k x (x0:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_DIV_LMUL; RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k (ring_sub k x x0) (Q:A) IN v` ASSUME_TAC THENL
   [USE_THEN "divv" (MP_TAC o SPECL [`ring_sub k x x0:A`; `Q:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `Y = ring_div k (ring_sub k x x0) (Q:A)` THEN
  SUBGOAL_THEN
   `(g:A->A) x IN ring_carrier k /\ g Y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k Q ((g:A->A) Y) = ring_sub k (g x) x0`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM `g:A->A` (ASSUME
     `ring_mul k Q Y = ring_sub k x (x0:A)`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`);
      MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x = ring_mul k Q (ring_sub k (g Y) Y)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k Q ((g:A->A) Y) = ring_sub k (g x) x0` THEN
    UNDISCH_TAC `ring_mul k Q Y = ring_sub k x (x0:A)` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) Y) Y IN m /\
    ring_sub k ((g:A->A) Y) Y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "gv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k ((g:A->A) Y) Y = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((g:A->A) x = x)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `(g:A->A) x`; `x:A`] RING_SUB_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (w:A->real)(ring_sub k ((g:A->A) Y) Y)` ASSUME_TAC THENL
   [USE_THEN "m" (MP_TAC o SPEC `ring_sub k ((g:A->A) Y) Y`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x IN ring_carrier k /\
    ~(ring_sub k ((g:A->A) x) x = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  USE_THEN "divm" (MP_TAC o SPECL
   [`ring_sub k ((g:A->A) x) x`; `ring_sub k x (x0:A)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBST1_TAC(ASSUME
   `ring_sub k ((g:A->A) x) x = ring_mul k Q (ring_sub k (g Y) Y)`) THEN
  USE_THEN "mul" (MP_TAC o SPECL [`Q:A`; `ring_sub k ((g:A->A) Y) Y`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC `&0 < (w:A->real)(ring_sub k ((g:A->A) Y) Y)` THEN
  UNDISCH_TAC `(w:A->real)(ring_sub k x x0) = w Q` THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* l = 2 (q odd): if 2 divides v_q(Delta), inertia fixes E[2]. On E_0 by     *)
(* EC_ZERO_COMPONENT_TORSION_INERTIA. Outside E_0, R = (x,y) with X = x - x0 *)
(* in m and w(X^2) = w(F0) = w(Delta) = 2 n0                                 *)
(* (EC_TWO_TORSION_NODE_VALUATION), so X/q^n0 is a unit and g x - x = q^n0   *)
(* (g(X/q^n0) - X/q^n0) is smaller than X; the second part of                *)
(* EC_TWO_TORSION_NODE_VALUATION then forces g x = x, and g y = y as R is    *)
(* 2-torsion.                                                                *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_TWO_TORSION_FIXED_OF_DVD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ ~(q = 2) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        2 divides index q
         (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))) /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) 2
        ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `2:num`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`; `R:(A#A)option`]
      EC_ZERO_COMPONENT_TORSION_INERTIA) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A) /\
      (g:A->A) x0 = x0`
    STRIP_ASSUME_TAC THENL
     [STRIP_ASSUME_TAC th THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value];
        FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x y. R = SOME(x:A,y:A)`
  (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (R:(A#A)option)` THEN
    SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_zero_component] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 2` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_TWO_TORSION_NODE_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "twv2")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (LABEL_TAC "div") (CONJUNCTS_THEN2 (LABEL_TAC "divv")
    (LABEL_TAC "divm")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D"))) o last o CONJUNCTS) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(u:A) IN v`; `~((u:A) IN m)`; `ring_0 (k:A ring) IN m`;
      `(v:A->bool) SUBSET ring_carrier k`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) u = &0` ASSUME_TAC THENL
   [USE_THEN "v" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "m" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A->real)(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
    w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  ASSUME_TAC THENL
   [USE_THEN "D" SUBST1_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`; `u:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REMOVE_THEN "D" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `w:A->real`;
                 `ec_disc(integer_ring,A1,A2,A3,A4,A6)`] MRE_VAL_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(2:num) divides index q
     (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))))` THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
  SUBGOAL_THEN
   `(w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) = &2 * &n0`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real)(ring_sub k x x0) = &n0` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_div k (ring_pow k (ring_sub k x x0) 2)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool)` THEN
    UNDISCH_TAC
     `~(ring_div k (ring_pow k (ring_sub k x x0) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (m:A->bool))` THEN
    SUBGOAL_THEN
     `ring_pow k (ring_sub k x x0) 2 IN ring_carrier k /\
      ~(ring_pow k (ring_sub k x x0) 2 = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      ALL_TAC] THEN
    USE_THEN "divv" (MP_TAC o SPECL
     [`ring_pow k (ring_sub k x x0) 2:A`;
      `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "divm" (MP_TAC o SPECL
     [`ring_pow k (ring_sub k x x0) 2:A`;
      `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBST1_TAC(ASSUME
     `(w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
      &2 * &n0`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Q = ring_pow k (ring_of_num k q) n0:A` THEN
  SUBGOAL_THEN
   `ring_of_num k q IN ring_carrier k /\
    ~(ring_of_num k q = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:A) IN ring_carrier k /\ ~(Q = ring_0 k) /\ (w:A->real) Q = &n0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gv")) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "gm" o last o CONJUNCTS))) THEN
  SUBGOAL_THEN `(g:A->A) Q = Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`2:num`; `SOME(x:A,y:A)`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 IN m` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 = g(ring_sub k x x0)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
      USE_THEN "gm" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) x = x` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "twv2" (MP_TAC o SPECL [`(g:A->A) x`; `(g:A->A) y`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC L2C_GX_SMALL THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `w:A->real`; `Q:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) y = y` ASSUME_TAC THENL
   [MATCH_MP_TAC L2C_TWO_TORS_SAME_X THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `A1:int`; `A2:int`; `A3:int`;
                          `A4:int`; `A6:int`; `x:A`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `SOME((g:A->A) x,g y) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) 2` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* EC_INERTIA_TORSION_FIXED_OF_DVD and EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE   *)
(* for every prime l <> q, l = 2 included.                                   *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_TORSION_FIXED_OF_DVD_ALL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\ ~(l = q) /\
        l divides index q
         (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))) /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) l /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(l:num) = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                   `R:(A#A)option`] EC_INERTIA_TWO_TORSION_FIXED_OF_DVD);
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`; `R:(A#A)option`]
      EC_INERTIA_TORSION_FIXED_OF_DVD)] THEN
  ASM_REWRITE_TAC[]);;

let EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE_ALL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        prime l /\ ~(l = q) /\
        l divides index q
         (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))))
        ==> ec_galois_unramified_at (subfield_generated k {},k) I
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) l q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_galois_unramified_at] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `g:A->A`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`; `R:(A#A)option`]
      EC_ZERO_COMPONENT_TORSION_INERTIA) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`; `R:(A#A)option`]
      EC_INERTIA_TORSION_FIXED_OF_DVD_ALL) THEN
    ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecmultsign_iface;;
type_invention_error := ellport_ecmultsign_tie;;
