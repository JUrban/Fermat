(* ========================================================================= *)
(* Places of the field of modular functions of level N over the complex      *)
(* numbers: from the points of the upper half plane and from the cusp at     *)
(* infinity.                                                                 *)
(*                                                                           *)
(* A ring monomorphism g of the ring of level N into the Laurent series      *)
(* over the complex numbers that is the identity on the constants extends    *)
(* to the field kn of fractions (fraction_field_map), and when some element  *)
(* has positive order the elements of nonnegative order form a place         *)
(* (laurent_valuation_set, LEVEL_N_EMBEDDING_PLACE, from LAURENT_EMBEDDING_  *)
(* PLACE_INDEX of FLT/modcurve_j1728places.ml): the order of the series is   *)
(* a positive multiple of the order at the place. An automorphism that       *)
(* keeps the orders of the series of the elements of the ring keeps the      *)
(* place (LAURENT_ORD_FRACTION_INVARIANT, LAURENT_VALUATION_SET_IMAGE).      *)
(*                                                                           *)
(* At a point t0 the monomorphism is the Taylor expansion (complex_taylor_   *)
(* laurent of FLT/modcurve_j0places.ml; LEVEL_N_TAYLOR_MONOMORPHISM): the    *)
(* place of t0 (LEVEL_N_TAYLOR_PLACE) measures the order of vanishing at t0, *)
(* and it is kept by the automorphisms of the elements of SL2(Z) that fix    *)
(* t0, since a Moebius map that fixes t0 keeps the order of vanishing there  *)
(* (LEVEL_N_TRANSLATE_ANALYTIC_ORDER). At infinity the monomorphism is the   *)
(* q-expansion at width N (FLT/mg_cpx_qexp.ml): the place has -N <= ord j    *)
(* < 0 and is kept by the automorphism of z |-> z - 1, which multiplies the  *)
(* coefficients by roots of unity. The order of j - j(t0) at t0 is 1, 2 or   *)
(* 3 (JINV_SUB_ORDER_CASES, after FLT/modcurve_jorderstab.ml).               *)
(*                                                                           *)
(* The theorems are LEVEL_N_EXISTS_PLACE_ANALYTIC_ORDER_EQ_MUL_ORD (the      *)
(* analytic order is analytic_order of FLT/complexorders.ml),                *)
(* LEVEL_N_EXISTS_PLACE_ORD_SUB_POS_FORALL_SMUL_EQ,                          *)
(* LEVEL_N_EXISTS_PLACE_ORD_NEG_FORALL_SMUL_EQ and                           *)
(* LEVEL_N_EXISTS_PLACE_ORD_JGEN_LE_TWO_THREE_LEVEL.                         *)
(* ========================================================================= *)

let mg_cpx_places_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cpx_qexp.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_j0places.ml";;
needs "FLT/mf_gamma0funfield.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/modcurve_j1728places.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/complexaux.ml";;
needs "FLT/zerologderiv.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "FLT/modcurve_jorderstab.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_esinj.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
prioritize_num();; prioritize_int();;
prioritize_complex();; prioritize_real();;
needs "Library/agm.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
needs "FLT/cohperiodlattice.ml";;
prioritize_num();; prioritize_int();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_periodalong.ml";;
needs "FLT/modcurve_periodparabolic.ml";;

let mg_cpx_places_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Places from embeddings into Laurent series over the complex numbers.      *)
(* ------------------------------------------------------------------------- *)

let laurent_valuation_set = new_definition
 `laurent_valuation_set (l:B ring)
    (emb:B->((1->num)->complex)#((1->num)->complex)->bool) =
        {y | y IN ring_carrier l /\
             (y = ring_0 l \/ &0 <= laurent_ord complex_ring (emb y))}`;;

let LAURENT_VALUATION_SET_PLACE = prove
 (`!(l:B ring) h emb x.
        field_extension (complex_ring,l) h /\
        ring_homomorphism (l,laurent_field complex_ring) emb /\
        (!c. emb (h c) = laurent_const complex_ring c) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        &0 < laurent_ord complex_ring (emb x)
        ==> ?e. 0 < e /\
                curve_place (complex_ring,l) h
                 (laurent_valuation_set l emb) /\
                !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                    ==> laurent_ord complex_ring (emb y) =
                        &e * curve_ord l (laurent_valuation_set l emb) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_valuation_set] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `l:B ring`; `h:complex->B`;
    `emb:B->((1->num)->complex)#((1->num)->complex)->bool`; `x:B`]
   LAURENT_EMBEDDING_PLACE_INDEX) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let LAURENT_VALUATION_SET_IMAGE = prove
 (`!(l:B ring) emb ph.
        ring_automorphism l ph /\
        (!y. y IN ring_carrier l /\ ~(y = ring_0 l)
             ==> laurent_ord complex_ring (emb (ph y)) =
                 laurent_ord complex_ring (emb y))
        ==> IMAGE ph (laurent_valuation_set l emb) =
            laurent_valuation_set l emb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> ((ph:B->B) y = ring_0 l <=> y = ring_0 l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> (ph:B->B) y IN ring_carrier l`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l
        ==> ((ph:B->B) y IN laurent_valuation_set l emb <=>
             y IN laurent_valuation_set l emb)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[laurent_valuation_set; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `y:B = ring_0 l` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN laurent_valuation_set l emb ==> (y:B) IN ring_carrier l`
  ASSUME_TAC THENL
   [SIMP_TAC[laurent_valuation_set; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `w:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    SUBGOAL_THEN `?y. y IN ring_carrier l /\ (ph:B->B) y = w`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `y:B` THEN ASM_MESON_TAC[]]);;

let LAURENT_ORD_EMB_FACTOR = prove
 (`!(l:B ring) emb u v w.
        field l /\ ring_monomorphism (l,laurent_field complex_ring) emb /\
        v IN ring_carrier l /\ w IN ring_carrier l /\
        ~(v = ring_0 l) /\ ~(w = ring_0 l) /\ ring_mul l v w = u
        ==> laurent_ord complex_ring (emb w) =
            laurent_ord complex_ring (emb u) -
            laurent_ord complex_ring (emb v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT_EQ]) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(emb:B->((1->num)->complex)#((1->num)->complex)->bool) v`;
    `(emb:B->((1->num)->complex)#((1->num)->complex)->bool) w`]
   LAURENT_ORD_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      ((emb:B->((1->num)->complex)#((1->num)->complex)->bool) v) (emb w) =
    emb (u:B)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; INT_ARITH_TAC]);;

let LAURENT_ORD_FRACTION_INVARIANT = prove
 (`!(r:A ring) (l:B ring) f emb ph.
        field_of_fractions (r,l) f /\
        ring_monomorphism (l,laurent_field complex_ring) emb /\
        ring_automorphism l ph /\
        (!a. a IN ring_carrier r /\ ~(a = ring_0 r)
             ==> laurent_ord complex_ring (emb (ph (f a))) =
                 laurent_ord complex_ring (emb (f a)))
        ==> !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                ==> laurent_ord complex_ring (emb (ph y)) =
                    laurent_ord complex_ring (emb y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
    is_forall(concl th) &&
    is_imp(snd(dest_forall(concl th))) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_homomorphism (r,l) (f:A->B) /\
    (!x. x IN ring_carrier r ==> (f x = ring_0 l <=> x = ring_0 r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_ALT_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (ph:B->B) /\
    (!x. x IN ring_carrier l ==> (ph x = ring_0 l <=> x = ring_0 l))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_ALT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B) a IN ring_carrier l /\ f b IN ring_carrier l /\
    ~(f b = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[integral_domain; FIELD_IMP_INTEGRAL_DOMAIN;
                  RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `emb:B->((1->num)->complex)#((1->num)->complex)->bool`;
    `(f:A->B) a`; `(f:A->B) b`; `y:B`] LAURENT_ORD_EMB_FACTOR) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `emb:B->((1->num)->complex)#((1->num)->complex)->bool`;
    `(ph:B->B) ((f:A->B) a)`; `(ph:B->B) ((f:A->B) b)`; `(ph:B->B) y`]
   LAURENT_ORD_EMB_FACTOR) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The place of a monomorphism of the ring of level N into Laurent series.   *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_EMBEDDING_PLACE = prove
 (`!N (kn:B ring) f gq y0.
        field_of_fractions (level_n_ring N,kn) f /\
        ring_monomorphism (level_n_ring N,laurent_field complex_ring) gq /\
        (!c. gq (level_n_const c) = laurent_const complex_ring c) /\
        y0 IN ring_carrier kn /\ ~(y0 = ring_0 kn) /\
        &0 < laurent_ord complex_ring
              (fraction_field_map (level_n_ring N,kn) f
                 (laurent_field complex_ring) gq y0)
        ==> ?e. 0 < e /\
                curve_place (complex_ring,kn) (f o level_n_const)
                 (laurent_valuation_set kn
                   (fraction_field_map (level_n_ring N,kn) f
                      (laurent_field complex_ring) gq)) /\
                !y. y IN ring_carrier kn /\ ~(y = ring_0 kn)
                    ==> laurent_ord complex_ring
                         (fraction_field_map (level_n_ring N,kn) f
                            (laurent_field complex_ring) gq y) =
                        &e * curve_ord kn
                              (laurent_valuation_set kn
                                (fraction_field_map (level_n_ring N,kn) f
                                   (laurent_field complex_ring) gq)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`level_n_ring N`; `kn:B ring`; `f:(complex->complex)->B`;
    `laurent_field complex_ring`;
    `gq:(complex->complex)->((1->num)->complex)#((1->num)->complex)->bool`]
   FRACTION_FIELD_MAP) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING] THEN
  UNDISCH_TAC
   `&0 < laurent_ord complex_ring
          (fraction_field_map (level_n_ring N,kn:B ring) f
             (laurent_field complex_ring) gq y0)` THEN
  SPEC_TAC
   (`fraction_field_map (level_n_ring N,kn:B ring) f
       (laurent_field complex_ring) gq`,
    `emb:B->((1->num)->complex)#((1->num)->complex)->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_VALUATION_SET_PLACE THEN
  EXISTS_TAC `y0:B` THEN
  ASM_SIMP_TAC[o_THM; LEVEL_N_CONST_IN_RING;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_MESON_TAC[LEVEL_N_CONST_FIELD_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The Taylor expansion at a point of the upper half plane.                  *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_TAYLOR_FACTS = prove
 (`!N t0 x.
        t0 IN upper_halfplane /\ x IN ring_carrier(level_n_ring N)
        ==> x analytic_on {t0} /\
            (~(x = ring_0 (level_n_ring N))
             ==> ~(eventually (\w. x w = Cx(&0)) (at t0)) /\
                 ~(complex_taylor_laurent x t0 =
                   ring_0(laurent_field complex_ring)) /\
                 laurent_ord complex_ring (complex_taylor_laurent x t0) =
                 &(analytic_order x t0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:complex->complex) holomorphic_on
      upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[LEVEL_N_RING_HOLOMORPHIC]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[LEVEL_N_RING_EQ_0] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
           [`x:complex->complex`; `upper_halfplane`; `a:complex`; `t0:complex`]
      HOLOMORPHIC_NOT_EVENTUALLY_ZERO) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE];
    DISCH_TAC THEN MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_ORD THEN
    ASM_REWRITE_TAC[]]);;

let COMPLEX_TAYLOR_LAURENT_RESTRICTION = prove
 (`!u t0. t0 IN upper_halfplane /\ u holomorphic_on upper_halfplane
          ==> complex_taylor_laurent (RESTRICTION upper_halfplane u) t0 =
              complex_taylor_laurent u t0`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_EQ THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; RESTRICTION]);;

let LEVEL_N_TAYLOR_MONOMORPHISM = prove
 (`!N t0. t0 IN upper_halfplane
          ==> ring_monomorphism (level_n_ring N,laurent_field complex_ring)
                                (\x. complex_taylor_laurent x t0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                COMPLEX_TAYLOR_LAURENT; LEVEL_N_RING_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[level_n_const] THEN
      ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT_RESTRICTION; HOLOMORPHIC_ON_CONST;
                   COMPLEX_TAYLOR_LAURENT_CONST] THEN
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `x holomorphic_on upper_halfplane /\
          y holomorphic_on upper_halfplane`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[LEVEL_N_RING_HOLOMORPHIC]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT_RESTRICTION;
                   HOLOMORPHIC_ON_ADD] THEN
      MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_ADD THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `x holomorphic_on upper_halfplane /\
          y holomorphic_on upper_halfplane`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[LEVEL_N_RING_HOLOMORPHIC]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT_RESTRICTION;
                   HOLOMORPHIC_ON_MUL] THEN
      MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_MUL THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE]];
    X_GEN_TAC `x:complex->complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `t0:complex`; `x:complex->complex`]
      LEVEL_N_TAYLOR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);;

let level_n_taylor_emb = new_definition
 `level_n_taylor_emb (N:num) (kn:B ring) (f:(complex->complex)->B)
                     (t0:complex) =
        fraction_field_map (level_n_ring N,kn) f
          (laurent_field complex_ring) (\x. complex_taylor_laurent x t0)`;;

let LEVEL_N_TAYLOR_EMB = prove
 (`!N (kn:B ring) f t0.
        field_of_fractions (level_n_ring N,kn) f /\ t0 IN upper_halfplane
        ==> ring_monomorphism (kn,laurent_field complex_ring)
                              (level_n_taylor_emb N kn f t0) /\
            (!a. a IN ring_carrier(level_n_ring N)
                 ==> level_n_taylor_emb N kn f t0 (f a) =
                     complex_taylor_laurent a t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[level_n_taylor_emb] THEN
  MP_TAC(ISPECL
   [`level_n_ring N`; `kn:B ring`; `f:(complex->complex)->B`;
    `laurent_field complex_ring`;
    `\x:complex->complex. complex_taylor_laurent x t0`]
   FRACTION_FIELD_MAP) THEN
  ASM_SIMP_TAC[LEVEL_N_TAYLOR_MONOMORPHISM; LAURENT_FIELD;
               FIELD_COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The place of a point t0 of the upper half plane.                          *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_JSUB = prove
 (`!N c. RESTRICTION upper_halfplane (\t. klein_j t - c) IN
  ring_carrier(level_n_ring N) /\
         ring_sub (level_n_ring N) level_n_jgen (level_n_const c) =
         RESTRICTION upper_halfplane (\t. klein_j t - c) /\
         ~(RESTRICTION upper_halfplane (\t. klein_j t - c) =
           ring_0 (level_n_ring N))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ring_sub (level_n_ring N) level_n_jgen (level_n_const c) =
    RESTRICTION upper_halfplane (\t. klein_j t - c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_sub; LEVEL_N_RING_CLAUSES; level_n_jgen; level_n_const;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[RING_SUB; LEVEL_N_JGEN_IN_RING; LEVEL_N_CONST_IN_RING];
    DISCH_TAC THEN ASM_SIMP_TAC[LEVEL_N_RING_EQ_0] THEN
    DISCH_THEN(fun th ->
      X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC
       (SPEC `c + Cx(&1)` KLEIN_J_SURJECTIVE) THEN
      MP_TAC(SPEC `z:complex` th)) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC COMPLEX_RING]);;

let LEVEL_N_TAYLOR_PLACE = prove
 (`!N (kn:B ring) f t0.
        field_of_fractions (level_n_ring N,kn) f /\ t0 IN upper_halfplane
        ==> ?e. 0 < e /\
                curve_place (complex_ring,kn) (f o level_n_const)
                 (laurent_valuation_set kn (level_n_taylor_emb N kn f t0)) /\
                !y. y IN ring_carrier kn /\ ~(y = ring_0 kn)
                    ==> laurent_ord complex_ring
                         (level_n_taylor_emb N kn f t0 y) =
                        &e * curve_ord kn
                              (laurent_valuation_set kn
                                (level_n_taylor_emb N kn f t0)) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[level_n_taylor_emb] THEN
  MATCH_MP_TAC LEVEL_N_EMBEDDING_PLACE THEN
  EXISTS_TAC
   `(f:(complex->complex)->B)
    (RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0))` THEN
  ASM_SIMP_TAC[LEVEL_N_TAYLOR_MONOMORPHISM] THEN
  MP_TAC(SPECL [`N:num`; `klein_j t0`] LEVEL_N_JSUB) THEN
  ABBREV_TAC `x0 =
      RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_EMB) THEN
  ASM_REWRITE_TAC[level_n_taylor_emb] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `t0:complex`; `x0:complex->complex`]
    LEVEL_N_TAYLOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[level_n_const] THEN
    ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT_RESTRICTION; HOLOMORPHIC_ON_CONST;
                 COMPLEX_TAYLOR_LAURENT_CONST];
    ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_ALT_EQ];
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN MATCH_MP_TAC ANALYTIC_ORDER_POS THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0) =
        x0`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL]]);;

let LEVEL_N_EXISTS_PLACE_ANALYTIC_ORDER_EQ_MUL_ORD = prove
 (`!N (kn:B ring) (f:(complex->complex)->B) t0.
     ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
         t0 IN upper_halfplane
     ==> ?w e. curve_place (complex_ring,kn) (f o level_n_const) w /\
               0 < e /\
               !fn. fn IN ring_carrier(level_n_ring N) /\
                    ~(fn = ring_0 (level_n_ring N))
                    ==> ~(eventually (\z. fn z = Cx(&0)) (at t0)) /\
                        &(analytic_order fn t0) =
                        &e * curve_ord kn w (f fn)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_valuation_set kn (level_n_taylor_emb N (kn:B ring) f t0)`;
    `e:num`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `fn:complex->complex` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `t0:complex`; `fn:complex->complex`]
    LEVEL_N_TAYLOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_EMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) fn IN ring_carrier kn /\
    ~(f fn = ring_0 kn)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_ALT_EQ;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(f:(complex->complex)->B) fn`) THEN
  ASM_SIMP_TAC[]);;

let INT_DIVISOR_BOUNDS = prove
 (`!e (c:int) n. 0 < e /\ 0 < n /\ &e * c = &n ==> &0 < c /\ c <= &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&e:int`; `c:int`] INT_MUL_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < (&n:int) /\ &0 < (&e:int)` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT]; INT_ARITH_TAC];
    DISCH_TAC THEN
    MP_TAC(SPECL [`&e - &1:int`; `c:int`] INT_LE_MUL) THEN ANTS_TAC THENL
     [UNDISCH_TAC `0 < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      UNDISCH_TAC `&0 < c:int` THEN INT_ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN INT_ARITH_TAC]]);;

let LEVEL_N_TAYLOR_PLACE_JSUB = prove
 (`!N (kn:B ring) f t0.
        field_of_fractions (level_n_ring N,kn) f /\ t0 IN upper_halfplane
        ==> ?e. 0 < e /\
                curve_place (complex_ring,kn) (f o level_n_const)
                 (laurent_valuation_set kn (level_n_taylor_emb N kn f t0)) /\
                (!y. y IN ring_carrier kn /\ ~(y = ring_0 kn)
                     ==> laurent_ord complex_ring
                          (level_n_taylor_emb N kn f t0 y) =
                         &e * curve_ord kn
                               (laurent_valuation_set kn
                                 (level_n_taylor_emb N kn f t0)) y) /\
                0 < analytic_order
                     (RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0))
                         t0 /\
                &e * curve_ord kn
                      (laurent_valuation_set kn
                        (level_n_taylor_emb N kn f t0))
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (klein_j t0)))) =
                &(analytic_order
                   (RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0))
                       t0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_PLACE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_EMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `klein_j t0`] LEVEL_N_JSUB) THEN
  ABBREV_TAC `x0 =
      RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0)` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `t0:complex`; `x0:complex->complex`]
    LEVEL_N_TAYLOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (level_n_ring N,kn) (f:(complex->complex)->B) /\
    (!x. x IN ring_carrier(level_n_ring N)
         ==> (f x = ring_0 kn <=> x = ring_0 (level_n_ring N)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_ALT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kn ((f:(complex->complex)->B) level_n_jgen)
                (f (level_n_const (klein_j t0))) = f x0`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; LEVEL_N_JGEN_IN_RING;
                  LEVEL_N_CONST_IN_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ORDER_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0) =
        x0`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL];
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:(complex->complex)->B) x0`) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]]);;

let LEVEL_N_TRANSLATE_ANALYTIC_ORDER = prove
 (`!N gm a t0.
        gm IN group_carrier modular_group /\ t0 IN upper_halfplane /\
            fractional_linear gm t0 = t0 /\
        a IN ring_carrier(level_n_ring N) /\
        ~(a = ring_0 (level_n_ring N)) /\
        level_n_translate gm a IN ring_carrier(level_n_ring N) /\
        ~(level_n_translate gm a = ring_0 (level_n_ring N))
        ==> analytic_order (level_n_translate gm a) t0 =
            analytic_order a t0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `t0:complex`; `a:complex->complex`]
    LEVEL_N_TAYLOR_FACTS) THEN
  MP_TAC(SPECL [`N:num`; `t0:complex`; `level_n_translate gm a`]
    LEVEL_N_TAYLOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`level_n_translate gm a`; `t0:complex`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
  EXISTS_TAC `(a:complex->complex) o fractional_linear gm` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_COMPOSE THEN
    ASM_SIMP_TAC[MOEBIUS_SL2Z_ANALYTIC_DERIVATIVE_NZ] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\w:complex. w IN upper_halfplane` THEN
    ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_UPPER_HALFPLANE; o_THM;
                 LEVEL_N_TRANSLATE_APPLY]]);;

let LEVEL_N_EXISTS_PLACE_ORD_SUB_POS_FORALL_SMUL_EQ = prove
 (`!N (kn:B ring) (f:(complex->complex)->B) t0.
     ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
         t0 IN upper_halfplane
     ==> ?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
             &0 < curve_ord kn w
                   (ring_sub kn (f level_n_jgen)
                               (f (level_n_const (klein_j t0)))) /\
             !gm ph.
                gm IN group_carrier modular_group /\
                    fractional_linear gm t0 = t0 /\
                (!fn. fn IN ring_carrier(level_n_ring N)
                     ==> level_n_translate (mat2_adj gm) fn IN
                         ring_carrier(level_n_ring N)) /\
                ph IN group_carrier
                       (galois_group (complex_ring,kn) (f o level_n_const)) /\
                (!fn. fn IN ring_carrier(level_n_ring N)
                     ==> ph (f fn) = f (level_n_translate (mat2_adj gm) fn))
                ==> IMAGE ph w = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_PLACE_JSUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_EMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `laurent_valuation_set kn (level_n_taylor_emb N (kn:B ring) f t0)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL
     [`e:num`;
      `curve_ord kn
        (laurent_valuation_set kn (level_n_taylor_emb N (kn:B ring) f t0))
        (ring_sub kn ((f:(complex->complex)->B) level_n_jgen)
                     (f (level_n_const (klein_j t0))))`;
      `analytic_order
          (RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0)) t0`]
     INT_DIVISOR_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`gm:mat2`; `ph:B->B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (level_n_ring N,kn) (f:(complex->complex)->B) /\
    (!x. x IN ring_carrier(level_n_ring N)
         ==> (f x = ring_0 kn <=> x = ring_0 (level_n_ring N)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_ALT_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_VALUATION_SET_IMAGE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`level_n_ring N`; `kn:B ring`; `f:(complex->complex)->B`;
    `level_n_taylor_emb N (kn:B ring) f t0`; `ph:B->B`]
   LAURENT_ORD_FRACTION_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:complex->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `level_n_translate (mat2_adj gm) a IN ring_carrier(level_n_ring N)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(level_n_translate (mat2_adj gm) a = ring_0 (level_n_ring N))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(ph:B->B) ((f:(complex->complex)->B) a) = ring_0 kn`
    MP_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_ALT_EQ; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `t0:complex`; `a:complex->complex`]
    LEVEL_N_TAYLOR_FACTS) THEN
  MP_TAC(SPECL [`N:num`; `t0:complex`; `level_n_translate (mat2_adj gm) a`]
    LEVEL_N_TAYLOR_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC LEVEL_N_TRANSLATE_ANALYTIC_ORDER THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
  MP_TAC(SPECL [`mat2_adj gm`; `gm:mat2`; `t0:complex`] MOEBIUS_MUL_SL2Z) THEN
  ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring (mat2_adj gm) gm =
      ring_matrix_1 integer_ring` SUBST1_TAC THENL
   [MATCH_MP_TAC MAT2_MUL_ADJ_LEFT THEN
    UNDISCH_TAC `gm IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    REWRITE_TAC[FRACTIONAL_LINEAR_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The order of j - j(t0) at t0 is 1, 2 or 3.                                *)
(* ------------------------------------------------------------------------- *)

let EISNORM_4_6_ORDER_POS = prove
 (`!t. t IN upper_halfplane
       ==>
       (eisenstein_e 4 t = Cx(&0) <=> 0 < analytic_order (eisenstein_e 4) t) /\
           (eisenstein_e 6 t = Cx(&0)
            <=> 0 < analytic_order (eisenstein_e 6) t)`,
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:complex` EISNORM_4_6_HAS_MEROMORPHIC_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = analytic_order (eisenstein_e 4) t` THEN
  ABBREV_TAC `b = analytic_order (eisenstein_e 6) t` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `eisenstein_e 4 analytic_on {t} /\
      eisenstein_e 6 analytic_on {t}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET] THEN
    MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THENL
     [MAP_EVERY EXISTS_TAC [`4`; `group_carrier modular_group`];
      MAP_EVERY EXISTS_TAC [`6`; `group_carrier modular_group`]] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> q) /\ (~p ==> ~q) ==> (p <=> q)`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`eisenstein_e 4`; `t:complex`; `&a:int`]
      HAS_MEROMORPHIC_ORDER_POS) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `eisenstein_e 4` THEN ASM_REWRITE_TAC[EVENTUALLY_TRUE];
    MP_TAC(ISPECL [`eisenstein_e 4`; `t:complex`] ANALYTIC_ORDER_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LT_REFL];
    MP_TAC(ISPECL [`eisenstein_e 6`; `t:complex`; `&b:int`]
      HAS_MEROMORPHIC_ORDER_POS) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `eisenstein_e 6` THEN ASM_REWRITE_TAC[EVENTUALLY_TRUE];
    MP_TAC(ISPECL [`eisenstein_e 6`; `t:complex`] ANALYTIC_ORDER_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LT_REFL]]);;

let JINV_SUB_ORDER_FACTS = prove
 (`!t. t IN upper_halfplane
       ==> (eisenstein_e 4 t = Cx(&0)
            ==> (2 * analytic_order (eisenstein_e 4) t +
                 analytic_order (eisenstein_e 6) t) + 1 =
                3 * analytic_order (eisenstein_e 4) t) /\
           (eisenstein_e 6 t = Cx(&0)
            ==> (2 * analytic_order (eisenstein_e 4) t +
                 analytic_order (eisenstein_e 6) t) + 1 =
                2 * analytic_order (eisenstein_e 6) t)`,
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `has_meromorphic_order (\w. inv(modular_discriminant w)) t (&0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `modular_discriminant analytic_on {t}` ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`modular_discriminant`; `t:complex`]
      HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
    ASM_SIMP_TAC[ANALYTIC_ORDER_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
    REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_INV) THEN
    REWRITE_TAC[INT_NEG_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `t:complex` JINV_SUB_HAS_MEROMORPHIC_ORDER) THEN
  MP_TAC(SPEC `t:complex` EISNORM_4_6_HAS_MEROMORPHIC_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = analytic_order (eisenstein_e 4) t` THEN
  ABBREV_TAC `b = analytic_order (eisenstein_e 6) t` THEN
  STRIP_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `klein_j t = Cx(&0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[klein_j; COMPLEX_POW_ZERO; ARITH_EQ; complex_div;
                      COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `has_meromorphic_order (\z. klein_j z - klein_j t) t (&3 * &a + &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`eisenstein_e 4`; `t:complex`; `&a:int`; `3`]
        HAS_MEROMORPHIC_ORDER_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
             [`\w. eisenstein_e 4 w pow 3`; `\w. inv(modular_discriminant w)`;
                     `t:complex`; `&3 * &a:int`; `&0:int`]
        HAS_MEROMORPHIC_ORDER_MUL) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:complex` THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
      REWRITE_TAC[klein_j; complex_div];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\z. klein_j z - klein_j t`; `t:complex`;
                   `&((2 * a + b) + 1):int`; `&3 * &a + &0:int`]
      HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ;
                    ADD_CLAUSES] THEN
    ARITH_TAC;
    SUBGOAL_THEN `klein_j t = Cx(&1728)` ASSUME_TAC THENL
     [MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
      MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
      ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `has_meromorphic_order (\z. klein_j z - klein_j t) t (&2 * &b + &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`eisenstein_e 6`; `t:complex`; `&b:int`; `2`]
        HAS_MEROMORPHIC_ORDER_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
             [`\w. eisenstein_e 6 w pow 2`; `\w. inv(modular_discriminant w)`;
                     `t:complex`; `&2 * &b:int`; `&0:int`]
        HAS_MEROMORPHIC_ORDER_MUL) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
      EXISTS_TAC `\w. eisenstein_e 6 w pow 2 *
          inv(modular_discriminant w)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EVENTUALLY_MONO THEN
      EXISTS_TAC `\w:complex. w IN upper_halfplane` THEN
      ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_UPPER_HALFPLANE] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `w:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
      MP_TAC(SPEC `w:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
      ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\z. klein_j z - klein_j t`; `t:complex`;
                   `&((2 * a + b) + 1):int`; `&2 * &b + &0:int`]
      HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ;
                    ADD_CLAUSES] THEN
    ARITH_TAC]);;

let JINV_SUB_ORDER_CASES = prove
 (`!t. t IN upper_halfplane
       ==> ?n. has_meromorphic_order (\z. klein_j z - klein_j t) t (&n) /\
               1 <= n /\ n <= 3 /\
               (klein_j t = Cx(&1728) ==> n = 2) /\
               (klein_j t = Cx(&0) ==> n = 3) /\
               (~(klein_j t = Cx(&0)) /\ ~(klein_j t = Cx(&1728)) ==> n = 1)`,
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(klein_j t = Cx(&0) <=> eisenstein_e 4 t = Cx(&0)) /\
    (klein_j t = Cx(&1728) <=> eisenstein_e 6 t = Cx(&0))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
    MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC
   `(2 * analytic_order (eisenstein_e 4) t + analytic_order (eisenstein_e 6) t)
       + 1` THEN
  ASM_SIMP_TAC[JINV_SUB_HAS_MEROMORPHIC_ORDER] THEN
  MP_TAC(SPEC `t:complex` JINV_SUB_ORDER_FACTS) THEN
  MP_TAC(SPEC `t:complex` EISNORM_4_6_ORDER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SPEC_TAC(`analytic_order (eisenstein_e 6) t`,`b:num`) THEN
  SPEC_TAC(`analytic_order (eisenstein_e 4) t`,`a:num`) THEN ARITH_TAC);;

let LEVEL_N_JSUB_ANALYTIC_ORDER = prove
 (`!t0. t0 IN upper_halfplane
        ==> ?n. analytic_order
            (RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0)) t0 =
                n /\
                1 <= n /\ n <= 3 /\
                (klein_j t0 = Cx(&1728) ==> n = 2) /\
                (klein_j t0 = Cx(&0) ==> n = 3) /\
                (~(klein_j t0 = Cx(&0)) /\ ~(klein_j t0 = Cx(&1728))
                 ==> n = 1)`,
  X_GEN_TAC `t0:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JINV_SUB_ORDER_CASES) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`1`; `klein_j t0`] LEVEL_N_JSUB) THEN
  ABBREV_TAC `x0 =
      RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0)` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `t0:complex`; `x0:complex->complex`]
    LEVEL_N_TAYLOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`x0:complex->complex`; `t0:complex`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
  EXISTS_TAC `\z. klein_j z - klein_j t0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC `\w:complex. w IN upper_halfplane` THEN
  ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_UPPER_HALFPLANE] THEN
  UNDISCH_THEN `RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0) = x0`
   (SUBST1_TAC o SYM) THEN
  SIMP_TAC[RESTRICTION]);;

let LEVEL_N_POINT_PLACE_ORD = prove
 (`!N (kn:B ring) f t0.
        field_of_fractions (level_n_ring N,kn) f /\ t0 IN upper_halfplane
        ==> ?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
                &0 < curve_ord kn w
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (klein_j t0)))) /\
                curve_ord kn w
                 (ring_sub kn (f level_n_jgen)
                              (f (level_n_const (klein_j t0)))) <= &3 /\
                (klein_j t0 = Cx(&1728)
                 ==> curve_ord kn w
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (klein_j t0)))) <= &2) /\
                (~(klein_j t0 = Cx(&0)) /\ ~(klein_j t0 = Cx(&1728))
                 ==> curve_ord kn w
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (klein_j t0)))) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`] LEVEL_N_TAYLOR_PLACE_JSUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `laurent_valuation_set kn (level_n_taylor_emb N (kn:B ring) f t0)` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c = curve_ord kn
         (laurent_valuation_set kn (level_n_taylor_emb N (kn:B ring) f t0))
         (ring_sub kn ((f:(complex->complex)->B) level_n_jgen)
                      (f (level_n_const (klein_j t0))))` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEVEL_N_JSUB_ANALYTIC_ORDER) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`e:num`; `c:int`; `n:num`] INT_DIVISOR_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&n:int` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LE];
    DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST_ALL_TAC o C MP th)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST_ALL_TAC o C MP th)) THEN
    UNDISCH_TAC `c <= (&1:int)` THEN UNDISCH_TAC `&0 < (c:int)` THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The place of the cusp at infinity.                                        *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_QEMB_JGEN = prove
 (`!N (kn:B ring) f.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f
        ==> f level_n_jgen IN ring_carrier kn /\
            ~(f level_n_jgen = ring_0 kn) /\
            laurent_ord complex_ring (level_n_qemb N kn f (f level_n_jgen)) =
            -- &N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (level_n_ring N,kn) (f:(complex->complex)->B) /\
    (!x. x IN ring_carrier(level_n_ring N)
         ==> (f x = ring_0 kn <=> x = ring_0 (level_n_ring N)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_ALT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(level_n_jgen = ring_0 (level_n_ring N))` ASSUME_TAC THENL
   [SIMP_TAC[LEVEL_N_RING_EQ_0; LEVEL_N_JGEN_IN_RING] THEN
    DISCH_THEN(fun th ->
      X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC
       (SPEC `Cx(&1)` KLEIN_J_SURJECTIVE) THEN
      MP_TAC(SPEC `z:complex` th)) THEN
    ASM_REWRITE_TAC[level_n_jgen; RESTRICTION] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LEVEL_N_JGEN_IN_RING] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; LEVEL_N_JGEN_IN_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LEVEL_N_JGEN_IN_RING; LEVEL_N_QEXP_JGEN] THEN
  MP_TAC(ISPEC `complex_ring` LAURENT_ORD_MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `N:num`; `modular_jq complex_ring`]
    LAURENT_ORD_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN ANTS_TAC THENL
   [MP_TAC MODULAR_JQ_QSUMS THEN SIMP_TAC[laurent_qsums];
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let LEVEL_N_INFINITY_PLACE = prove
 (`!N (kn:B ring) f.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f
        ==> ?e. 0 < e /\
                curve_place (complex_ring,kn) (f o level_n_const)
                 (laurent_valuation_set kn (level_n_qemb N kn f)) /\
                !y. y IN ring_carrier kn /\ ~(y = ring_0 kn)
                    ==> laurent_ord complex_ring (level_n_qemb N kn f y) =
                        &e * curve_ord kn
                              (laurent_valuation_set kn
                                (level_n_qemb N kn f)) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB_JGEN) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `level_n_qemb N (kn:B ring) f`;
    `(f:(complex->complex)->B) level_n_jgen`]
   LAURENT_ORD_MONOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[level_n_qemb] THEN
  MATCH_MP_TAC LEVEL_N_EMBEDDING_PLACE THEN
  EXISTS_TAC `ring_inv kn ((f:(complex->complex)->B) level_n_jgen)` THEN
  ASM_SIMP_TAC[LEVEL_N_QEXP_MONOMORPHISM; LEVEL_N_QEXP_CONST; RING_INV;
               GSYM level_n_qemb] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FIELD_INV_EQ_0; field_of_fractions]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MP_TAC(SPEC `N:num` INT_POS) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The places over j = 1728, j = 0 and j = infinity.                         *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_CONST_OF_NUM = prove
 (`!N (kn:B ring) f n.
        field_of_fractions (level_n_ring N,kn) f
        ==> f (level_n_const (Cx(&n))) = ring_of_num kn n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[COMPLEX_RING_OF_NUM; o_THM]);;

let LEVEL_N_EXISTS_PLACE_ORD_JGEN_LE_TWO_THREE_LEVEL = prove
 (`!N (kn:B ring) (f:(complex->complex)->B).
     ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f
     ==> (?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
              &0 < curve_ord kn w
                    (ring_sub kn (f level_n_jgen) (ring_of_num kn 1728)) /\
              curve_ord kn w
               (ring_sub kn (f level_n_jgen) (ring_of_num kn 1728)) <= &2) /\
         (?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
              &0 < curve_ord kn w (f level_n_jgen) /\
              curve_ord kn w (f level_n_jgen) <= &3) /\
         (?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
              curve_ord kn w (f level_n_jgen) < &0 /\
              -- &N <= curve_ord kn w (f level_n_jgen))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB_JGEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(f:(complex->complex)->B) (level_n_const (Cx(&1728))) =
      ring_of_num kn 1728`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LEVEL_N_CONST_OF_NUM THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`; `ii`]
      LEVEL_N_POINT_PLACE_ORD) THEN
    ASM_REWRITE_TAC[MOEBIUS_S_I; JINV_I_1728] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    SUBGOAL_THEN
     `ring_sub kn ((f:(complex->complex)->B) level_n_jgen)
                  (f (level_n_const (Cx(&0)))) = f level_n_jgen`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(f:(complex->complex)->B) (level_n_const (Cx(&0))) = ring_0 kn`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM RING_OF_NUM_0] THEN
        MATCH_MP_TAC LEVEL_N_CONST_OF_NUM THEN EXISTS_TAC `N:num` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_SUB_RZERO THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)`]
      LEVEL_N_POINT_PLACE_ORD) THEN
    ASM_REWRITE_TAC[MOEBIUS_ST_RHO; JINV_RHO_ZERO] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
      LEVEL_N_INFINITY_PLACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `laurent_valuation_set kn (level_n_qemb N (kn:B ring) f)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:(complex->complex)->B) level_n_jgen`) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC
     (`curve_ord kn (laurent_valuation_set kn (level_n_qemb N (kn:B ring) f))
                 ((f:(complex->complex)->B) level_n_jgen)`,`c:int`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`e:num`; `--c:int`; `N:num`] INT_DIVISOR_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LT_NZ] THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The place at infinity is kept by the translation z |-> z - 1.             *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_ADJ_T = prove
 (`!z. fractional_linear (mat2_adj sl2_t) z = z + Cx(-- &1)`,
  GEN_TAC THEN
  SUBGOAL_THEN `mat2_adj sl2_t =
      (ring_mat2 (&1) (-- &1) (&0) (&1):mat2)` SUBST1_TAC THENL
   [REWRITE_TAC[sl2_t; mat2_adj; INT_NEG_0]; ALL_TAC] THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_neg_th; int_of_num_th]);;

let LEVEL_N_QEXP_TRANSLATE_T_ORD = prove
 (`!N a. ~(N = 0) /\ a IN ring_carrier(level_n_ring N) /\
         ~(a = ring_0 (level_n_ring N)) /\
         level_n_translate (mat2_adj sl2_t) a IN ring_carrier(level_n_ring N)
         ==> laurent_ord complex_ring
              (level_n_qexp N (level_n_translate (mat2_adj sl2_t) a)) =
             laurent_ord complex_ring (level_n_qexp N a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `a:complex->complex`] LEVEL_N_QEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(level_n_qexp N a = ring_0(laurent_field complex_ring))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `N:num` LEVEL_N_QEXP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s = level_n_qexp N a` THEN
  SUBGOAL_THEN `s IN ring_carrier(laurent_field complex_ring)` ASSUME_TAC
  THENL [ASM_MESON_TAC[laurent_qsums]; ALL_TAC] THEN
  SUBGOAL_THEN
   `level_n_qexp N (level_n_translate (mat2_adj sl2_t) a) =
    laurent_of complex_ring
     (\m. laurent_coeff complex_ring m s *
          nome (&N) (Cx(real_of_int m) * Cx(-- &1)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LEVEL_N_QEXP_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
    EXISTS_TAC `\z. (a:complex->complex) (z + Cx(-- &1))` THEN CONJ_TAC THENL
     [SIMP_TAC[LEVEL_N_TRANSLATE_APPLY; MOEBIUS_ADJ_T];
      MATCH_MP_TAC LAURENT_QSUMS_TRANSLATE THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`s:((1->num)->complex)#((1->num)->complex)->bool`;
      `\m:int. nome (&N) (Cx(real_of_int m) * Cx(-- &1))`]
     LAURENT_ORD_TWIST) THEN
    ASM_REWRITE_TAC[NOME_NZ]]);;

let LEVEL_N_EXISTS_PLACE_ORD_NEG_FORALL_SMUL_EQ = prove
 (`!N (kn:B ring) (f:(complex->complex)->B).
     ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
     (!fn. fn IN ring_carrier(level_n_ring N)
          ==> level_n_translate (mat2_adj sl2_t) fn IN
              ring_carrier(level_n_ring N))
     ==> ?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
             curve_ord kn w (f level_n_jgen) < &0 /\
             !ph. ph IN group_carrier
                         (galois_group (complex_ring,kn)
                                       (f o level_n_const)) /\
                  (!fn. fn IN ring_carrier(level_n_ring N)
                       ==> ph (f fn) =
                           f (level_n_translate (mat2_adj sl2_t) fn))
                  ==> IMAGE ph w = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB_JGEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_INFINITY_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `laurent_valuation_set kn (level_n_qemb N (kn:B ring) f)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(f:(complex->complex)->B) level_n_jgen`) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC
     (`curve_ord kn (laurent_valuation_set kn (level_n_qemb N (kn:B ring) f))
                 ((f:(complex->complex)->B) level_n_jgen)`,`c:int`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`e:num`; `--c:int`; `N:num`] INT_DIVISOR_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LT_NZ] THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      INT_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `ph:B->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  MATCH_MP_TAC LAURENT_VALUATION_SET_IMAGE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`level_n_ring N`; `kn:B ring`; `f:(complex->complex)->B`;
    `level_n_qemb N (kn:B ring) f`; `ph:B->B`]
   LAURENT_ORD_FRACTION_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:complex->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `level_n_translate (mat2_adj sl2_t) a IN ring_carrier(level_n_ring N)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `level_n_qemb N kn (f:(complex->complex)->B) (ph (f a)) =
    level_n_qexp N (level_n_translate (mat2_adj sl2_t) a) /\
    level_n_qemb N kn f (f a) = level_n_qexp N a`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LEVEL_N_QEXP_TRANSLATE_T_ORD THEN ASM_REWRITE_TAC[]);;

(* The theorem on the analytic order in terms of the meromorphic order.      *)

let LEVEL_N_EXISTS_PLACE_ANALYTIC_ORDER_AT_EQ_MUL_ORD = prove
 (`!N (kn:B ring) (f:(complex->complex)->B) t0.
     ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
         t0 IN upper_halfplane
     ==> ?w e. curve_place (complex_ring,kn) (f o level_n_const) w /\
               0 < e /\
               !fn. fn IN ring_carrier(level_n_ring N) /\
                    ~(fn = ring_0 (level_n_ring N))
                    ==> has_meromorphic_order fn t0
                         (&e * curve_ord kn w (f fn))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`]
    LEVEL_N_EXISTS_PLACE_ANALYTIC_ORDER_EQ_MUL_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `fn:complex->complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fn:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LEVEL_N_TAYLOR_FACTS]);;

the_interface := mg_cpx_places_saved_interface;;
type_invention_error := mg_cpx_places_saved_tie;;
