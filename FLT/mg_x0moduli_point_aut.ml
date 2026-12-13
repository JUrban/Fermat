(* ========================================================================= *)
(* THE PLACE OF A PAIR: THE VALUES OF j AND j(q^M), AND THE AUTOMORPHISMS OF *)
(* THE CONSTANTS, in every model of the function field of X_0(M) inside an   *)
(* algebraically closed field l that is algebraic over k(t).                 *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0moduli_point_trans.ml: k and l            *)
(* algebraically closed, h : k -> l, t in l transcendental over k, l         *)
(* algebraic over k(t), ps an embedding of the function field of X_0(M)      *)
(* over k with ps j = t, D a cyclic subgroup of order M of ec_ofj l t with   *)
(* ps (j(q^M)) the invariant of the quotient by D. A valuation ring v of l   *)
(* over k with residue isomorphism e onto k and a model of ec_ofj l t with   *)
(* coefficients in v and unit discriminant give the reduced pair: the        *)
(* reduced curve E0 and the reduction H of D.                                *)
(*                                                                           *)
(*  - X0_MODEL_PLACE_OF_PAIR_VALUES: the elements y of the function field    *)
(*    with ps y in v form a place, at which j - j(E0) and j(q^M) minus the   *)
(*    invariant of the quotient of E0 by H have positive order.              *)
(*  - X0_MODEL_PLACE_OF_PAIR_AUTOMORPHISM: with the degree dedekind_psi M,   *)
(*    an automorphism f of k whose action f* on the coefficients is an       *)
(*    automorphism of the function field, and which maps E0 to itself and H  *)
(*    onto itself, maps that place onto itself.                              *)
(*  - X0_MODEL_PLACE_OF_FIXED_PAIR: so a pair (E0,H) that is fixed by a set  *)
(*    of such automorphisms has a place that all of them map onto itself,    *)
(*    with the two values there (the place exists by                         *)
(*    X0_MODEL_PLACE_OF_PAIR_EXISTS).                                        *)
(*                                                                           *)
(* The proof of the second: an automorphism G of l with G o ps = ps o f*     *)
(* (uniqueness of the algebraic closure) fixes t, induces f on k and maps D  *)
(* onto itself (the invariant of the quotient determines the subgroup:       *)
(* X0_MODEL_JINV_INJECTIVE); the valuation ring G v cuts out the image of    *)
(* the place under f*, and its reduced pair is the image of (E0,H) under f   *)
(* (X0_MODEL_GOOD_MODEL_TRANSPORT), so the two places are equal by           *)
(* X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE.                                    *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_x0moduli_point_aut_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_point_trans.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_phikronecker.ml";;
type_invention_error := false;;
needs "FLT/velu_reduction.ml";;

let mg_x0moduli_point_aut_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (ANT/valuation_ring.ml) A homomorphism ph of fields into a field with a   *)
(* valuation ring w': if ph y lies in the maximal ideal and y is not 0, the  *)
(* image of the inverse of y is not in w'.                                   *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_HOMOMORPHISM_INV_NOT_IN = prove
 (`!(l:B ring) (l':C ring) ph w' m' y.
        field l /\ field l' /\ ring_homomorphism (l,l') ph /\
        valuation_subring l' w' /\
        maximal_ideal (subring_generated l' w') m' /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\ ph y IN m'
        ==> ~(ph (ring_inv l y) IN w')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism (l:B ring,l':C ring) ph` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((ph:B->C) y = ring_0 l')` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `ph:B->C`; `y:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `ph:B->C`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l':C ring`; `w':C->bool`; `m':C->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC `(ph:B->C) y IN m'` THEN SUBST1_TAC th) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* (FLT/curveplace.ml) At the place of a function field l cut out by a       *)
(* valuation ring w' of a field l' along a homomorphism ph : l -> l', an     *)
(* element y other than 0 with ph y in the maximal ideal of w' has positive  *)
(* order.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_PREIMAGE_ORD_POS = prove
 (`!(k:A ring) (l:B ring) (l':C ring) h ph w' m' y.
        field l /\ field l' /\ ring_homomorphism (l,l') ph /\
        valuation_subring l' w' /\
        maximal_ideal (subring_generated l' w') m' /\
        curve_place (k,l) h {x | x IN ring_carrier l /\ ph x IN w'} /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\ ph y IN m'
        ==> &0 < curve_ord l {x | x IN ring_carrier l /\ ph x IN w'} y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `l':C ring`; `ph:B->C`; `w':C->bool`; `m':C->bool`; `y:B`]
   VALUATION_SUBRING_HOMOMORPHISM_INV_NOT_IN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`l':C ring`; `w':C->bool`; `m':C->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `wl = {x:B | x IN ring_carrier l /\ (ph:B->C) x IN w'}` THEN
  SUBGOAL_THEN `(y:B) IN wl /\ ~(ring_inv l y IN wl)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "wl" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `(m':C->bool) SUBSET w'` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `wl:B->bool`;
    `{z:B | z IN wl /\ (z = ring_0 l \/ ~(ring_inv l z IN wl))}`; `y:B`]
   CURVE_PLACE_IDEAL_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `wl:B->bool`;
      `{z:B | z IN wl /\ (z = ring_0 l \/ ~(ring_inv l z IN wl))}`]
     CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ========================================================================= *)
(* THE VALUES AT THE PLACE OF A PAIR.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The invariant of the quotient reduces to the invariant of the quotient:   *)
(* for a model of ec_ofj l t with good reduction at a valuation ring v of l  *)
(* over k and a cyclic subgroup D of order M of ec_ofj l t, M not 0 in k,    *)
(* the invariant of the quotient by D lies in v, and its residue is the      *)
(* invariant of the quotient of the reduced curve by the reduction of D      *)
(* (VELU_JINV_VREDUCE, for the model).                                       *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_GOOD_MODEL_QUOTIENT_JINV = prove
 (`!(k:A ring) (l:B ring) h t M D v m e b1 b2 b3 b4 b6 u r s w.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        ~(ring_char k divides M) /\
        D subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
        D HAS_SIZE M /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        (u,r,s,w) IN ec_covs l /\
        ec_cov (ec_ofj l t) (u,r,s,w) = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
        ==> ec_jinv (ec_velu (ec_ofj l t) D) IN v /\
            ec_jinv
             (ec_velu
               (k,e (ring_coset (subring_generated l v) m b1),
                  e (ring_coset (subring_generated l v) m b2),
                  e (ring_coset (subring_generated l v) m b3),
                  e (ring_coset (subring_generated l v) m b4),
                  e (ring_coset (subring_generated l v) m b6))
               (IMAGE (\P. ec_map e
                            (ec_vreduce l v m (ec_cov_point l (u,r,s,w) P)))
                      D)) IN ring_carrier k /\
            ring_sub l (ec_jinv (ec_velu (ec_ofj l t) D))
             (h (ec_jinv
                  (ec_velu
                    (k,e (ring_coset (subring_generated l v) m b1),
                       e (ring_coset (subring_generated l v) m b2),
                       e (ring_coset (subring_generated l v) m b3),
                       e (ring_coset (subring_generated l v) m b4),
                       e (ring_coset (subring_generated l v) m b6))
                    (IMAGE (\P. ec_map e
                                 (ec_vreduce l v m
                                   (ec_cov_point l (u,r,s,w) P))) D)))) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier l /\ ~(t = ring_0 l) /\
    ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `transcendental_over (k:A ring,l:B ring) h t` THEN
      SIMP_TAC[transcendental_over];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
      TRANSCENDENTAL_OVER_NOT_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1728` th)) THEN
    REWRITE_TAC[ring_of_num] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `I:B->B`; `t:B`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_I]; ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `c2:B` (X_CHOOSE_THEN `c3:B`
   (X_CHOOSE_THEN `c4:B` (X_CHOOSE_THEN `c6:B` STRIP_ASSUME_TAC))))) THEN
  UNDISCH_THEN `ec_ofj (l:B ring) t = (l,c1,c2,c3,c4,c6)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num (l:B ring) M IN m)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
      `e:(B->bool)->A`; `ring_of_num (k:A ring) M`]
     VALUATION_RESIDUE_CONSTANT_NOT_IN_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (k:A ring,l:B ring) h`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (l:B ring) M = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num (l:B ring) M IN m)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier l /\ ~(u = ring_0 l) /\ r IN ring_carrier l /\
    s IN ring_carrier l /\ w IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:B,r:B,s:B,w:B) IN ec_covs l` THEN
    REWRITE_TAC[IN_EC_COVS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                 `u:B`; `r:B`; `s:B`; `w:B`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[group_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\P. ec_map (e:(B->bool)->A)
                (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P))) D =
    IMAGE (ec_map e)
     (IMAGE (ec_vreduce l v m) (IMAGE (ec_cov_point l (u,r,s,w)) D))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
  ABBREV_TAC
   `H' = IMAGE (ec_cov_point (l:B ring) (u,r,s,w))
               (D:(B#B)option->bool)` THEN
  MP_TAC(ISPECL
   [`ec_group (l:B ring,c1,c2,c3,c4,c6)`;
    `ec_group (l:B ring,b1,b2,b3,b4,b6)`;
    `ec_cov_point (l:B ring) (u,r,s,w)`; `D:(B#B)option->bool`; `M:num`]
   CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `qj = ec_jinv (ec_velu (l:B ring,c1,c2,c3,c4,c6) D)` THEN
  SUBGOAL_THEN
   `ec_jinv (ec_velu (l:B ring,b1,b2,b3,b4,b6) H') = qj`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `u:B`; `r:B`; `s:B`; `w:B`; `D:(B#B)option->bool`; `M:num`]
     VELU_JINV_COV_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (H':(B#B)option->bool) /\ CARD H' = M`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM HAS_SIZE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
    `b6:B`; `H':(B#B)option->bool`] VELU_JINV_VREDUCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
    `e:(B->bool)->A`;
    `ring_coset (subring_generated (l:B ring) v) m b1`;
    `ring_coset (subring_generated (l:B ring) v) m b2`;
    `ring_coset (subring_generated (l:B ring) v) m b3`;
    `ring_coset (subring_generated (l:B ring) v) m b4`;
    `ring_coset (subring_generated (l:B ring) v) m b6`;
    `IMAGE (ec_vreduce (l:B ring) v m) H'`]
   VELU_JINV_MONOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
      `b6:B`] EC_VREDUCE_VALUATION_HOM) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(SET_RULE
     `(s:A->bool) SUBSET t
      ==> IMAGE (f:A->B) t SUBSET u ==> IMAGE f s SUBSET u`) THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `qj:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The place cut out by v and its two values: the elements y of the function *)
(* field with ps y in v form a place; j minus the invariant of the reduced   *)
(* curve and j(q^M) minus the invariant of the quotient of the reduced curve *)
(* by the reduction of D have positive order there.                          *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_OF_PAIR_VALUES = prove
 (`!(k:A ring) (l:B ring) h t M ps D v m e b1 b2 b3 b4 b6 u r s w.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        ~(M = 0) /\ ~(ring_char k divides M) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        D subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
        D HAS_SIZE M /\
        ps (laurent_qexpand k M (modular_jq k)) =
        ec_jinv (ec_velu (ec_ofj l t) D) /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        (u,r,s,w) IN ec_covs l /\
        ec_cov (ec_ofj l t) (u,r,s,w) = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
        ==> curve_place (k,x0_function_field k M) (laurent_const k)
             {y | y IN ring_carrier (x0_function_field k M) /\ ps y IN v} /\
            &0 < curve_ord (x0_function_field k M)
                  {y | y IN ring_carrier (x0_function_field k M) /\
                       ps y IN v}
                  (ring_sub (x0_function_field k M) (modular_jq k)
                    (laurent_const k
                      (ec_jinv
                        (k,e (ring_coset (subring_generated l v) m b1),
                           e (ring_coset (subring_generated l v) m b2),
                           e (ring_coset (subring_generated l v) m b3),
                           e (ring_coset (subring_generated l v) m b4),
                           e (ring_coset (subring_generated l v) m b6))))) /\
            &0 < curve_ord (x0_function_field k M)
                  {y | y IN ring_carrier (x0_function_field k M) /\
                       ps y IN v}
                  (ring_sub (x0_function_field k M)
                    (laurent_qexpand k M (modular_jq k))
                    (laurent_const k
                      (ec_jinv
                        (ec_velu
                          (k,e (ring_coset (subring_generated l v) m b1),
                             e (ring_coset (subring_generated l v) m b2),
                             e (ring_coset (subring_generated l v) m b3),
                             e (ring_coset (subring_generated l v) m b4),
                             e (ring_coset (subring_generated l v) m b6))
                          (IMAGE (\P. ec_map e
                                       (ec_vreduce l v m
                                         (ec_cov_point l (u,r,s,w) P)))
                                 D)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `(u:B,r:B,s:B,w:B)`] X0_MODEL_GOOD_MODEL_JINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`; `D:(B#B)option->bool`;
    `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `w:B`]
   X0_MODEL_GOOD_MODEL_QUOTIENT_JINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `j0 = ec_jinv
          (k:A ring,
           (e:(B->bool)->A) (ring_coset (subring_generated l v) m b1),
           e (ring_coset (subring_generated l v) m b2),
           e (ring_coset (subring_generated l v) m b3),
           e (ring_coset (subring_generated l v) m b4),
           e (ring_coset (subring_generated l v) m b6))` THEN
  ABBREV_TAC
   `q0 = ec_jinv
          (ec_velu
            (k:A ring,
             (e:(B->bool)->A) (ring_coset (subring_generated l v) m b1),
             e (ring_coset (subring_generated l v) m b2),
             e (ring_coset (subring_generated l v) m b3),
             e (ring_coset (subring_generated l v) m b4),
             e (ring_coset (subring_generated l v) m b6))
            (IMAGE (\P. ec_map e
                         (ec_vreduce l v m
                           (ec_cov_point (l:B ring) (u,r,s,w) P)))
                   (D:(B#B)option->bool)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (x0_function_field (k:A ring) M)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `field_extension (k:A ring,x0_function_field k M) (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier (x0_function_field k M) /\
    laurent_qexpand k M (modular_jq k) IN
    ring_carrier (x0_function_field k M) /\
    (!c. c IN ring_carrier k
         ==> laurent_const k c IN ring_carrier (x0_function_field k M)) /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN v)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `field_extension (k:A ring,x0_function_field k M)
                        (laurent_const k)` THEN
      REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                  SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq (k:A ring) = laurent_const k j0) /\
    ~(laurent_qexpand k M (modular_jq k) = laurent_const k q0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `algebraic_over (k:A ring,x0_function_field k M) (laurent_const k)
                       (laurent_const k j0)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `M:num`]
        X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
      ASM_REWRITE_TAC[transcendental_over];
      SUBGOAL_THEN
       `algebraic_over (k:A ring,laurent_field k) (laurent_const k)
                       (laurent_const k q0)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC FIELD_HOMOMORPHISM_IMP_EXTENSION THEN
        ASM_SIMP_TAC[LAURENT_FIELD; LAURENT_CONST];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `M:num`]
        LAURENT_QEXPAND_MODULAR_JQ_TRANSCENDENTAL_FIELD) THEN
      ASM_REWRITE_TAC[transcendental_over]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ps:(((1->num)->A)#((1->num)->A)->bool)->B)
     (ring_sub (x0_function_field k M) (modular_jq k) (laurent_const k j0)) =
    ring_sub l t (h j0) /\
    ps (ring_sub (x0_function_field k M)
         (laurent_qexpand k M (modular_jq k)) (laurent_const k q0)) =
    ring_sub l (ec_jinv (ec_velu (ec_ofj l t) D)) ((h:A->B) q0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`x0_function_field (k:A ring) M`; `l:B ring`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`]
     RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `wv = {y | y IN ring_carrier (x0_function_field (k:A ring) M) /\
              (ps:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v}` THEN
  SUBGOAL_THEN
   `curve_place (k:A ring,x0_function_field k M) (laurent_const k) wv`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) M`; `l:B ring`;
      `laurent_const (k:A ring)`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `modular_jq (k:A ring)`;
      `v:B->bool`] CURVE_PLACE_PREIMAGE) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FINITE_OVER_JQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC
     `ring_inv (x0_function_field (k:A ring) M)
       (ring_sub (x0_function_field k M) (modular_jq k)
                 (laurent_const k j0))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`x0_function_field (k:A ring) M`; `l:B ring`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `v:B->bool`; `m:B->bool`;
      `ring_sub (x0_function_field (k:A ring) M) (modular_jq k)
                (laurent_const k j0)`]
     VALUATION_SUBRING_HOMOMORPHISM_INV_NOT_IN) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) M`; `l:B ring`;
      `laurent_const (k:A ring)`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `v:B->bool`; `m:B->bool`;
      `ring_sub (x0_function_field (k:A ring) M) (modular_jq k)
                (laurent_const k j0)`] CURVE_PLACE_PREIMAGE_ORD_POS) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) M`; `l:B ring`;
      `laurent_const (k:A ring)`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `v:B->bool`; `m:B->bool`;
      `ring_sub (x0_function_field (k:A ring) M)
                (laurent_qexpand k M (modular_jq k)) (laurent_const k q0)`]
     CURVE_PLACE_PREIMAGE_ORD_POS) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]]);;

(* ========================================================================= *)
(* THE AUTOMORPHISMS OF THE CONSTANTS.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The place of a pair under an automorphism of the constants: in the model, *)
(* with the degree dedekind_psi M, let f be an automorphism of k whose       *)
(* action on the coefficients of the Laurent series is an automorphism of    *)
(* the function field; let v cut out a place with the reduced pair (E0,H),   *)
(* and let f fix the coefficients of E0 and map H onto itself. Then the      *)
(* action of f on the coefficients maps that place onto itself.              *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_OF_PAIR_AUTOMORPHISM = prove
 (`!(k:A ring) (l:B ring) h t M ps D f v m e b1 b2 b3 b4 b6 u r s w.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\ ~(ring_char k divides M) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        D subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
        D HAS_SIZE M /\
        ps (laurent_qexpand k M (modular_jq k)) =
        ec_jinv (ec_velu (ec_ofj l t) D) /\
        extension_degree (x0_function_field k 1,x0_function_field k M) I =
        dedekind_psi M /\
        ring_automorphism k f /\
        ring_automorphism (x0_function_field k M)
                          (laurent_coeffmap (k,k) f) /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        (u,r,s,w) IN ec_covs l /\
        ec_cov (ec_ofj l t) (u,r,s,w) = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6)) /\
        f (e (ring_coset (subring_generated l v) m b1)) =
        e (ring_coset (subring_generated l v) m b1) /\
        f (e (ring_coset (subring_generated l v) m b2)) =
        e (ring_coset (subring_generated l v) m b2) /\
        f (e (ring_coset (subring_generated l v) m b3)) =
        e (ring_coset (subring_generated l v) m b3) /\
        f (e (ring_coset (subring_generated l v) m b4)) =
        e (ring_coset (subring_generated l v) m b4) /\
        f (e (ring_coset (subring_generated l v) m b6)) =
        e (ring_coset (subring_generated l v) m b6) /\
        IMAGE (ec_map f)
         (IMAGE (\P. ec_map e
                      (ec_vreduce l v m (ec_cov_point l (u,r,s,w) P))) D) =
        IMAGE (\P. ec_map e
                    (ec_vreduce l v m (ec_cov_point l (u,r,s,w) P))) D
        ==> IMAGE (laurent_coeffmap (k,k) f)
              {y | y IN ring_carrier (x0_function_field k M) /\ ps y IN v} =
            {y | y IN ring_carrier (x0_function_field k M) /\ ps y IN v}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) M = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier l /\ ~(t = ring_0 l) /\
    ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `transcendental_over (k:A ring,l:B ring) h t` THEN
      SIMP_TAC[transcendental_over];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
      TRANSCENDENTAL_OVER_NOT_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1728` th)) THEN
    REWRITE_TAC[ring_of_num] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `I:B->B`; `t:B`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_I]; ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `c2:B` (X_CHOOSE_THEN `c3:B`
   (X_CHOOSE_THEN `c4:B` (X_CHOOSE_THEN `c6:B` STRIP_ASSUME_TAC))))) THEN
  UNDISCH_THEN `ec_ofj (l:B ring) t = (l,c1,c2,c3,c4,c6)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `~(ec_disc (l:B ring,c1,c2,c3,c4,c6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `t:B`] EC_OFJ_DISC_UNIT) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group
                  (subfield_generated l
                    (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I) /\
         IMAGE (ec_map sg) (D:(B#B)option->bool) = D
         ==> !x. x IN ring_carrier (x0_function_field (k:A ring) M)
                 ==> sg ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) =
                     ps x`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
      `sg:B->B`] X0_FUNCTION_FIELD_TORSION_MODEL_STABILIZER_OF_DEGREE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,k) (f:A->A) /\
    ?f'. ring_isomorphisms (k:A ring,k) (f,f')`
  (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f':A->A` ASSUME_TAC)) THENL
   [UNDISCH_TAC `ring_automorphism (k:A ring) f` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k ==> (f:A->A) c IN ring_carrier k) /\
    (!c. c IN ring_carrier k ==> (f':A->A) c IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `fs = laurent_coeffmap (k:A ring,k) (f:A->A)` THEN
  SUBGOAL_THEN
   `?fs'. ring_isomorphisms
           (x0_function_field (k:A ring) M,x0_function_field k M) (fs,fs')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (x0_function_field (k:A ring) M) fs` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> fs (laurent_const k c) = laurent_const k ((f:A->A) c)) /\
    fs (modular_jq (k:A ring)) = modular_jq k /\
    fs (laurent_qexpand k M (modular_jq k)) =
    laurent_qexpand k M (modular_jq k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fs" THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; MODULAR_JQ_COEFFMAP;
                 MODULAR_JQ_COEFFMAP_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (x0_function_field (k:A ring) M)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `field_extension (k:A ring,x0_function_field k M) (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier (x0_function_field k M) /\
    laurent_qexpand k M (modular_jq k) IN
    ring_carrier (x0_function_field k M) /\
    (!c. c IN ring_carrier k
         ==> laurent_const k c IN ring_carrier (x0_function_field k M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD] THEN
    UNDISCH_TAC
     `field_extension (k:A ring,x0_function_field k M) (laurent_const k)` THEN
    REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field (k:A ring) M,l:B ring)
     ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) o fs) /\
    ring_monomorphism (x0_function_field k M,l) ps /\
    ring_monomorphism (x0_function_field k M,l)
     ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) o fs)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x0_function_field (k:A ring) M`; `l:B ring`; `l:B ring`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) o
     (fs:(((1->num)->A)#((1->num)->A)->bool)->
         ((1->num)->A)#((1->num)->A)->bool)`]
   ALGEBRAIC_CLOSURE_UNIQUE_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN CONJ_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_GENERATED_IN_IMAGE THEN
    EXISTS_TAC `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
    ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [ALL_TAC;
       UNDISCH_TAC
        `algebraic_extension
          (subfield_generated l
            ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),l) I` THEN
       REWRITE_TAC[algebraic_extension] THEN
       DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[]]) THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    (CONJ_TAC THENL
      [EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[o_THM];
       X_GEN_TAC `c:A` THEN DISCH_TAC]) THENL
     [EXISTS_TAC `laurent_const (k:A ring) c` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `laurent_const (k:A ring) ((f':A->A) c)` THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Gps" o REWRITE_RULE[o_THM]))) THEN
  SUBGOAL_THEN
   `ring_automorphism (l:B ring) G /\ ring_monomorphism (l,l) G /\
    ring_homomorphism (l,l) G`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_automorphism] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G:B->B) t = t /\
    (!c. c IN ring_carrier k ==> G ((h:A->B) c) = h ((f:A->A) c)) /\
    G (ec_jinv (ec_velu (l:B ring,c1,c2,c3,c4,c6) D)) =
    ec_jinv (ec_velu (l,c1,c2,c3,c4,c6) D)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REMOVE_THEN "Gps" (MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      REMOVE_THEN "Gps" (MP_TAC o SPEC `laurent_const (k:A ring) c`) THEN
      ASM_SIMP_TAC[];
      REMOVE_THEN "Gps" (MP_TAC o
        SPEC `laurent_qexpand (k:A ring) M (modular_jq k)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `G:B->B`; `t:B`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(G:B->B) c1 = c1 /\ G c2 = c2 /\ G c3 = c3 /\ G c4 = c4 /\ G c6 = c6`
    STRIP_ASSUME_TAC THENL [MP_TAC th THEN SMT_TAC[]; ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `l:B ring`; `G:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`]
   EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. p IN group_carrier (ec_group (l:B ring,c1,c2,c3,c4,c6)) /\
          q IN group_carrier (ec_group (l,c1,c2,c3,c4,c6)) /\
          ec_map (G:B->B) p = ec_map G q
          ==> p = q`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:(B#B)option`; `q:(B#B)option`] THEN
    ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `l:B ring`; `G:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`; `p:(B#B)option`; `q:(B#B)option`]
     EC_MAP_MONOMORPHISM_INJECTIVE) THEN
    ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ec_map (G:B->B)) (D:(B#B)option->bool) = D`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
      `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] X0_MODEL_JINV_INJECTIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p /\ q /\ r) /\ s ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `ec_group (l:B ring,c1,c2,c3,c4,c6)` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`l:B ring`; `l:B ring`; `G:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
        `c6:B`; `D:(B#B)option->bool`]
       VELU_JINV_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `(u:B,r:B,s:B,w:B)`] X0_MODEL_GOOD_MODEL_JINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`a1 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `a2 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `a3 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `a4 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `a6 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`] THEN
  ABBREV_TAC `j0 = ec_jinv (k:A ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN
   `!P. P IN D
        ==> P IN group_carrier (ec_group (l:B ring,c1,c2,c3,c4,c6)) /\
            ec_map (e:(B->bool)->A)
             (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P)) IN
            ec_points (k:A ring,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(D:(B#B)option->bool) subgroup_of ec_group (l,c1,c2,c3,c4,c6)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                   `u:B`; `r:B`; `s:B`; `w:B`] EC_COV_GROUP_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(u:B,r:B,s:B,w:B) IN ec_covs l` THEN
      ASM_REWRITE_TAC[IN_EC_COVS] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `P:(B#B)option` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
     EC_GOOD_MODEL_REDUCTION_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o
      SPEC `ec_cov_point (l:B ring) (u,r,s,w) (P:(B#B)option)` o
      CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `G:B->B`; `f:A->A`;
    `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`; `j0:A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `w:B`]
   X0_MODEL_GOOD_MODEL_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\P. ec_cov_point k (ring_1 k,ring_0 k,ring_0 k,ring_0 k)
                (ec_map (e:(B->bool)->A)
                  (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P))))
          (D:(B#B)option->bool) =
    IMAGE (\P. ec_map (e':(B->bool)->A)
                (ec_vreduce l (IMAGE (G:B->B) v) (IMAGE G m)
                  (ec_cov_point l (G u,G r,G s,G w) P))) D`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `IMAGE (\P. ec_map (e:(B->bool)->A)
                  (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P)))
            (D:(B#B)option->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `P:(B#B)option` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC EC_COV_POINT_ONE THEN
      MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
       [SYM(ASSUME
         `IMAGE (ec_map (G:B->B)) (D:(B#B)option->bool) = D`)] THEN
      REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
      X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `v:B->bool`; `m:B->bool`; `IMAGE (G:B->B) v`; `IMAGE (G:B->B) m`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `(u:B,r:B,s:B,w:B)`;
    `(G:B->B) b1`; `(G:B->B) b2`; `(G:B->B) b3`; `(G:B->B) b4`;
    `(G:B->B) b6`; `((G:B->B) u,G r,G s,G w)`;
    `e:(B->bool)->A`; `e':(B->bool)->A`;
    `(ring_1 (k:A ring),ring_0 k,ring_0 k,ring_0 k)`]
   X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE; IN_EC_COVS; RING_0; RING_1; FIELD_NONTRIVIAL;
                 EC_COV_ID];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC
       `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) z` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "Gps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `(fs':(((1->num)->A)#((1->num)->A)->bool)->
           ((1->num)->A)#((1->num)->A)->bool)
      (y:((1->num)->A)#((1->num)->A)->bool)` THEN
    SUBGOAL_THEN
     `(fs':(((1->num)->A)#((1->num)->A)->bool)->
           ((1->num)->A)#((1->num)->A)->bool) y IN
      ring_carrier (x0_function_field (k:A ring) M)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(ps:(((1->num)->A)#((1->num)->A)->bool)->B)
       (fs' (y:((1->num)->A)#((1->num)->A)->bool)) = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `ring_monomorphism (l:B ring,l) (G:B->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "Gps" (MP_TAC o
        SPEC `(fs':(((1->num)->A)#((1->num)->A)->bool)->
                   ((1->num)->A)#((1->num)->A)->bool) y`) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* THE PLACE OF A PAIR FIXED BY A SET OF AUTOMORPHISMS: in the model, with   *)
(* the degree dedekind_psi M, let (a1,..,a6) be a Weierstrass curve over k   *)
(* with discriminant not 0, H a cyclic subgroup of order M of it, and auts   *)
(* a set of automorphisms of k that fix a1,..,a6, map H onto itself and act  *)
(* on the function field through the coefficients. Then there is a place     *)
(* of the function field, mapped onto itself by every element of auts, at    *)
(* which j has the value j(a1,..,a6) and j(q^M) the invariant of the         *)
(* quotient by H.                                                            *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_OF_FIXED_PAIR = prove
 (`!(k:A ring) (l:B ring) h t M ps D a1 a2 a3 a4 a6 H auts.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\ ~(ring_char k divides M) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        D subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
        D HAS_SIZE M /\
        ps (laurent_qexpand k M (modular_jq k)) =
        ec_jinv (ec_velu (ec_ofj l t) D) /\
        extension_degree (x0_function_field k 1,x0_function_field k M) I =
        dedekind_psi M /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
        H subgroup_of ec_group (k,a1,a2,a3,a4,a6) /\
        cyclic_group (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6)) H) /\
        H HAS_SIZE M /\
        (!f. f IN auts
             ==> ring_automorphism k f /\
                 ring_automorphism (x0_function_field k M)
                                   (laurent_coeffmap (k,k) f) /\
                 f a1 = a1 /\ f a2 = a2 /\ f a3 = a3 /\ f a4 = a4 /\
                 f a6 = a6 /\
                 IMAGE (ec_map f) H = H)
        ==> ?x. curve_place (k,x0_function_field k M) (laurent_const k) x /\
                (!f. f IN auts ==> IMAGE (laurent_coeffmap (k,k) f) x = x) /\
                &0 < curve_ord (x0_function_field k M) x
                      (ring_sub (x0_function_field k M) (modular_jq k)
                        (laurent_const k (ec_jinv (k,a1,a2,a3,a4,a6)))) /\
                &0 < curve_ord (x0_function_field k M) x
                      (ring_sub (x0_function_field k M)
                        (laurent_qexpand k M (modular_jq k))
                        (laurent_const k
                          (ec_jinv (ec_velu (k,a1,a2,a3,a4,a6) H))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `H:(A#A)option->bool`]
   X0_MODEL_PLACE_OF_PAIR_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`v:B->bool`; `m:B->bool`; `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`;
    `b4:B`; `b6:B`; `kap:B#B#B#B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?u r s w:B. (kap:B#B#B#B) = (u,r,s,w)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  EXISTS_TAC
   `{y | y IN ring_carrier (x0_function_field (k:A ring) M) /\
         (ps:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v}` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `w:B`]
   X0_MODEL_PLACE_OF_PAIR_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:A->A` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:A->A`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `f:A->A`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `w:B`]
   X0_MODEL_PLACE_OF_PAIR_AUTOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_x0moduli_point_aut_saved_interface;;
type_invention_error := mg_x0moduli_point_aut_saved_tie;;
