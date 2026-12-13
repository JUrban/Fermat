(* ========================================================================= *)
(* Hopf orders over the ring of inertia of a place: the model over Z_(p).    *)
(*                                                                           *)
(* HOPF_ORDER_INERTIA_PLACE_MODEL: k an algebraic closure of the rationals   *)
(* (through h), (v,m) a place of k over a prime p, M a finite abelian group  *)
(* on which the Galois group of k over the rationals acts by homomorphisms   *)
(* at finite level, pm a predicate on M. If Od is a Hopf order of M over the *)
(* ring of inertia v INTER fixed_field k (the inertia group of the place),   *)
(* for the action of the inertia group, which the decomposition group keeps  *)
(* (x |-> sg (f (sg^-1 x)) is in Od for f in Od), and f x - f 1 lies in m    *)
(* for every f in Od and every x of M with pm x, then M is the group of      *)
(* points in k of a finite flat cocommutative Hopf algebra over Z_(p)        *)
(* (inside k, on the type num->A), the Galois group acting on its points as  *)
(* on M, and the points q with pm (f q) are congruent to the counit modulo   *)
(* m. (The instance in view: M the p^n-torsion of J_0(N), which is such a    *)
(* group by JZERO_TORSION_GALOIS_MODULE of FLT/                              *)
(* mg_jzero_torsion_module.ml, and pm the kernel of a reduction map at the   *)
(* place.)                                                                   *)
(*                                                                           *)
(* The proof:                                                                *)
(*  - k has characteristic 0 and is Galois over its prime subfield, and the  *)
(*    Galois groups over the rationals, over the prime subfield and over     *)
(*    Z_(p) are one group; with it the decomposition and the inertia group   *)
(*    of the place are those over the prime subfield, and the decomposition  *)
(*    group at m is the one at m INTER (the ring of integers of k)           *)
(*    (QBAR_DECOMPOSITION_GROUP_FORMS);                                      *)
(*  - the ring of inertia is the ring d of QBAR_INERTIA_DVR_DATUM_FIXED: a   *)
(*    discrete valuation ring with prime element p whose Galois group is the *)
(*    inertia group, with Galois descent, holding the roots of unity of      *)
(*    order prime to p;                                                      *)
(*  - the unramified descent HOPF_ORDER_INERTIA_DESCENT_CLOSED: an order B   *)
(*    inside Od over the valuation ring of the decomposition field, with the *)
(*    same congruences;                                                      *)
(*  - HOPF_ORDER_OF_PLACE_MODEL: a finite flat cocommutative Hopf algebra    *)
(*    over Z_(p) on the ring of a suborder of B, the whole Galois group      *)
(*    acting on its points, with the congruence clause;                      *)
(*  - HOPF_MODEL_ANY_TYPE_CONGRUENT: a copy of it on the type num->A.        *)
(* The order is kept on the whole way: no model is rebuilt from a bare       *)
(* flat_galois_module, which would lose the congruence clause (the two Hopf  *)
(* orders of a group of order two over Z_(2) have the same                   *)
(* flat_galois_module statement).                                            *)
(*                                                                           *)
(* The text is read with num on top; the interface and type_invention_error  *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_hopf_order_inertia_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/raynaud.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_unramified_descent.ml";;
type_invention_error := false;;
needs "FLT/mg_hopf_order_model.ml";;
type_invention_error := false;;
needs "FLT/mg_loc_groups.ml";;
type_invention_error := mg_hopf_order_inertia_saved_tie;;

let mg_hopf_order_inertia_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A finite flat cocommutative Hopf algebra s of any type whose points in w  *)
(* form the group M with the action mact, and in which the points q with pm  *)
(* (f q) are congruent to the counit modulo a set mm, has a copy on the type *)
(* num->A with the same properties (the proof follows that of                *)
(* FLAT_GALOIS_MODULE_ANY_TYPE of FLT/finflat.ml).                           *)
(* ------------------------------------------------------------------------- *)

let HOPF_MODEL_ANY_TYPE_CONGRUENT = prove
 (`!r w (u:A->D) (M:V group) mact (s:B ring) h d e i f
    (pm:V->bool) (mm:D->bool).
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        finite_algebra (r,s) h /\ flat_algebra (r,s) h /\
        ring_homomorphism(r,w) u /\
        group_isomorphism (hopf_point_group (r,s,w) (h,u) (d,e,i),M) f /\
        (!sg p. sg IN group_carrier(galois_group(r,w) u) /\
                p IN hopf_points (r,s,w) (h,u)
                ==> f(hopf_point_action s sg p) = mact sg (f p)) /\
        (!q. q IN hopf_points (r,s,w) (h,u) /\ pm (f q)
             ==> !x. x IN ring_carrier s
                     ==> ring_sub w (q x) (u (e x)) IN mm)
        ==> ?(s':(num->A) ring) h' d' e' i' f'.
              hopf_algebra (r,s') h' (d',e',i') /\
              hopf_cocommutative (r,s') h' d' /\
              finite_algebra (r,s') h' /\ flat_algebra (r,s') h' /\
              group_isomorphism
               (hopf_point_group (r,s',w) (h',u) (d',e',i'),M) f' /\
              (!sg p. sg IN group_carrier(galois_group(r,w) u) /\
                      p IN hopf_points (r,s',w) (h',u)
                      ==> f'(hopf_point_action s' sg p) = mact sg (f' p)) /\
              (!q. q IN hopf_points (r,s',w) (h',u) /\ pm (f' q)
                   ==> !x. x IN ring_carrier s'
                           ==> ring_sub w (q x) (u (e' x)) IN mm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] FINITE_ALGEBRA_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_SUBCOPY_OF_RING) THEN
  REWRITE_TAC[isomorphic_ring; ring_isomorphism; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s':(num->A) ring`; `c:B->num->A`; `c':(num->A)->B`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`s':(num->A) ring`; `(c:B->num->A) o (h:A->B)`;
    `tensor_ring_map (r,s,s,s',s') (h,h,(c:B->num->A) o h,c o h) (c,c) o
     (d:B->(B#B->A)->bool) o (c':(num->A)->B)`;
    `(e:B->A) o (c':(num->A)->B)`;
    `(c:B->num->A) o (i:B->B) o (c':(num->A)->B)`;
    `(f:(B->D)->V) o
     (\p. RESTRICTION (ring_carrier s) (p o (c:B->num->A)))`] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':(num->A) ring`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `c:B->num->A`; `c':(num->A)->B`]
    HOPF_ALGEBRA_TRANSPORT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':(num->A) ring`; `w:D ring`;
                 `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`; `e:B->A`;
                 `i:B->B`; `c:B->num->A`; `c':(num->A)->B`]
    HOPF_POINT_GROUP_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,s') ((c:B->num->A) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isomorphic_algebra (r,s,s') (h:A->B,(c:B->num->A) o h) /\
    IMAGE (c:B->num->A) (ring_carrier s) = ring_carrier s'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[isomorphic_algebra; algebra_isomorphism; o_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `c:B->num->A` THEN REWRITE_TAC[ring_isomorphism] THEN
      EXISTS_TAC `c':(num->A)->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
        EXISTS_TAC `(c':(num->A)->B) y` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s':(num->A) ring` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN hopf_points (r,s',w) ((c:B->num->A) o (h:A->B),u:A->D)
        ==> RESTRICTION (ring_carrier s) (p o c) IN
            hopf_points (r,s,w) (h,u)`
  (LABEL_TAC "pt") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
    STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s':(num->A) ring`; `(c:B->num->A) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[algebra_homomorphism; o_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOPF_COCOMMUTATIVE_EPIMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                          `e:B->A`; `i:B->B`; `c:B->num->A`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_ALGEBRA_ISOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FLAT_ALGEBRA_ISOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `hopf_point_group (r,s,w) (h:A->B,u:A->D) (d,e,i)` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN
    MAP_EVERY X_GEN_TAC [`sg:D->D`; `p:(num->A)->D`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier s)
        (hopf_point_action s' sg p o (c:B->num->A)) =
      hopf_point_action s (sg:D->D)
        (RESTRICTION (ring_carrier s) ((p:(num->A)->D) o c))`
    SUBST1_TAC THENL
     [REWRITE_TAC[hopf_point_action; FUN_EQ_THM; RESTRICTION; o_THM] THEN
      X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(c:B->num->A) x IN ring_carrier s'`
       (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN
    X_GEN_TAC `q:(num->A)->D` THEN STRIP_TAC THEN
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c':(num->A)->B) x IN ring_carrier s` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s':(num->A) ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `RESTRICTION (ring_carrier s)
              ((q:(num->A)->D) o (c:B->num->A))` o
      check (fun th -> free_in `pm:V->bool` (concl th) &&
                       is_forall(concl th))) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(c':(num->A)->B) x`) THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The model. k an algebraic closure of the rationals through h,             *)
(* (v,m) a place of k over p, M a finite abelian group on which the Galois   *)
(* group of k over the rationals acts by homomorphisms at finite level. If   *)
(* Od is a Hopf order of M over the ring of inertia of the place (for the    *)
(* inertia group) that the decomposition group keeps, and f x - f 1 lies in  *)
(* m for every f in Od and every x of M with pm x, then M is the group of    *)
(* points in k of a finite flat cocommutative Hopf algebra over Z_(p) on the *)
(* type num->A, the Galois group acting on the points as on M, in which the  *)
(* points q with pm (f q) are congruent to the counit modulo m.              *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_INERTIA_PLACE_MODEL = prove
 (`!(k:A ring) (h:real->A) p v m (M:V group) (act:(A->A)->V->V) Od
    (pm:V->bool).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        prime p /\ valuation_lies_over k (v,m) p /\
        abelian_group M /\ FINITE(group_carrier M) /\
        group_action (galois_group(rational_field,k) h)
                     (group_carrier M) act /\
        (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
              ==> group_homomorphism(M,M) (act sg)) /\
        (?t. FINITE t /\ t SUBSET ring_carrier k /\
             !sg. sg IN group_carrier(galois_group(rational_field,k) h) /\
                  (!x. x IN t ==> sg x = x)
                  ==> !y. y IN group_carrier M ==> act sg y = y) /\
        hopf_order
         (subring_generated k
           (v INTER
            fixed_field k
             (group_carrier
               (inertia_group(rational_field,k) h
                  (subring_generated k v) m))),k)
         (\x. x) M act Od /\
        (!sg f. sg IN group_carrier
                       (decomposition_group(rational_field,k) h m) /\
                f IN Od
                ==> RESTRICTION (group_carrier M)
                      (\x. sg(f(act (inverse sg) x))) IN Od) /\
        (!f x. f IN Od /\ x IN group_carrier M /\ pm x
               ==> ring_sub k (f x) (f(group_id M)) IN m)
        ==> ?(s:(num->A) ring) hs d e i f.
              hopf_algebra
               (subring_generated k (rat_localized_at k p),s) hs (d,e,i) /\
              hopf_cocommutative
               (subring_generated k (rat_localized_at k p),s) hs d /\
              finite_algebra
               (subring_generated k (rat_localized_at k p),s) hs /\
              flat_algebra
               (subring_generated k (rat_localized_at k p),s) hs /\
              group_isomorphism
               (hopf_point_group
                 (subring_generated k (rat_localized_at k p),s,k)
                 (hs,(\x. x)) (d,e,i),M) f /\
              (!sg q. sg IN group_carrier
                             (galois_group
                               (subring_generated k (rat_localized_at k p),k)
                               (\x. x)) /\
                      q IN hopf_points
                            (subring_generated k (rat_localized_at k p),s,k)
                            (hs,(\x. x))
                      ==> f(hopf_point_action s sg q) = act sg (f q)) /\
              (!q. q IN hopf_points
                         (subring_generated k (rat_localized_at k p),s,k)
                         (hs,(\x. x)) /\
                   pm (f q)
                   ==> !x. x IN ring_carrier s
                           ==> ring_sub k (q x) (e x) IN m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rest"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  (* the base: characteristic 0, Galois over the prime subfield, one group *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `qbar_setting(k:A ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC]; ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [qbar_setting]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(rational_field,k) (h:real->A) =
    galois_group(subfield_generated k {},k) I`
  (LABEL_TAC "gg") THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN REWRITE_TAC[IMAGE_I] THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_RATIONAL_FIELD_EMPTY;
                FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k) (h:real->A)` THEN
    SIMP_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q. decomposition_group(rational_field,k) (h:real->A) q =
         decomposition_group(subfield_generated k {},k) I q) /\
    (!b q. inertia_group(rational_field,k) (h:real->A) b q =
           inertia_group(subfield_generated k {},k) I b q)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dd") (LABEL_TAC "ii")) THENL
   [REWRITE_TAC[decomposition_group; inertia_group] THEN
    USE_THEN "gg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "gg" (fun gg -> USE_THEN "dd" (fun dd -> USE_THEN "ii" (fun ii ->
    REMOVE_THEN "rest" (fun th ->
      MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
       (zip ["ab"; "fin"; "actn"; "homs"; "lev"; "ord"; "stab"; "cls"]
            (CONJUNCTS(PURE_REWRITE_RULE[gg; dd; ii] th))))))) THEN
  (* the place: its valuation ring, its ideal, the two forms of the groups *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    QBAR_DECOMPOSITION_GROUP_FORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dform" o CONJUNCT1) THEN
  (* the ring of inertia with the clauses of the datum *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_DVR_DATUM_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dI:A->bool`
   (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) STRIP_ASSUME_TAC)) THEN
  (* the decomposition group: its action, by homomorphisms, at finite level *)
  SUBGOAL_THEN
   `group_action
     (decomposition_group(subfield_generated k {},k) I
        (m INTER ring_carrier(ring_of_integers k)))
     (group_carrier(M:V group)) (act:(A->A)->V->V)`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
    USE_THEN "actn" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A->A.
        a IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> a IN group_carrier(galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "dsub") THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A->A.
        a IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> group_homomorphism(M:V group,M) ((act:(A->A)->V->V) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    USE_THEN "homs" MATCH_MP_TAC THEN
    USE_THEN "dsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. FINITE t /\ t SUBSET ring_carrier k /\
        !a:A->A.
            a IN group_carrier
                  (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))) /\
            (!x. x IN t ==> a x = x)
            ==> !y:V. y IN group_carrier M
                      ==> (act:(A->A)->V->V) a y = y`
  ASSUME_TAC THENL
   [USE_THEN "lev" (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A->bool` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `a:A->A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  (* the order is kept by the decomposition group at m INTER O_k; the clause *)
  SUBGOAL_THEN
   `!a f. a IN group_carrier
                (decomposition_group(subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k))) /\
          f IN Od
          ==> RESTRICTION (group_carrier(M:V group))
                (\x. a(f((act:(A->A)->V->V) (inverse a) x))) IN Od`
  ASSUME_TAC THENL
   [USE_THEN "dform" (fun th -> PURE_REWRITE_TAC[SYM th]) THEN
    USE_THEN "stab" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x:V. f IN Od /\ x IN {x | x IN group_carrier M /\ pm x}
            ==> ring_sub k (f x) (f(group_id M)) IN (m:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "cls" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  (* the unramified descent: an order inside Od over the valuation ring of *)
  (* the decomposition field, with the same congruences                    *)
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `dI:A->bool`;
    `M:V group`; `act:(A->A)->V->V`; `Od:(V->A)->bool`;
    `{x:V | x IN group_carrier M /\ pm x}`]
    HOPF_ORDER_INERTIA_DESCENT_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bd:(V->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]))))) THEN
  (* from the place to Z_(p): the model on the ring of a suborder *)
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `M:V group`;
    `act:(A->A)->V->V`; `Bd:(V->A)->bool`; `pm:V->bool`; `m:A->bool`]
    HOPF_ORDER_OF_PLACE_MODEL) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`sa:(V->A) ring`; `ha:A->V->A`;
    `da:(V->A)->((V->A)#(V->A)->A)->bool`; `ea:(V->A)->A`;
    `ia:(V->A)->V->A`; `fa:((V->A)->A)->V`] THEN
  STRIP_TAC THEN
  (* the copy on the type num->A *)
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated k (rat_localized_at k p),k)
                     (\x:A. x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated k (rat_localized_at (k:A ring) p)`; `k:A ring`;
    `\x:A. x`; `M:V group`; `act:(A->A)->V->V`; `sa:(V->A) ring`;
    `ha:A->V->A`; `da:(V->A)->((V->A)#(V->A)->A)->bool`; `ea:(V->A)->A`;
    `ia:(V->A)->V->A`; `fa:((V->A)->A)->V`; `pm:V->bool`; `m:A->bool`]
    HOPF_MODEL_ANY_TYPE_CONGRUENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_hopf_order_inertia_saved_interface;;
type_invention_error := mg_hopf_order_inertia_saved_tie;;
