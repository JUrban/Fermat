(* ========================================================================= *)
(* The place of a pair is unique: the reduction of a curve of invariant t    *)
(* with a cyclic subgroup at a valuation ring of the algebraically closed    *)
(* field l determines the place of the function field of X_0(N) that the     *)
(* ring cuts out.                                                            *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0moduli_base.ml: k and l                   *)
(* algebraically closed, h : k -> l, t in l transcendental over k, l         *)
(* algebraic over K0 = k(t), a model ps of the function field of X_0(N)      *)
(* in l with ps j = t and a subgroup C of order N of the curve ec_ofj l t.   *)
(*                                                                           *)
(* General lemmas (first part): the residue isomorphism of a valuation       *)
(* ring that splits h is determined by h (VALUATION_RESIDUE_SECTION); a      *)
(* good model has a nonsingular reduction whose invariant is the residue     *)
(* of the invariant (EC_GOOD_MODEL_RESIDUE); reduction commutes with an      *)
(* integral change of variables (EC_COV_POINT_VREDUCE), so two good models   *)
(* at one valuation ring have reductions that differ by a change of          *)
(* variables (EC_GOOD_MODELS_VREDUCE); reduction commutes with a             *)
(* homomorphism of fields that carries one valuation ring into the other     *)
(* (EC_VREDUCE_FIELD_HOMOMORPHISM).                                          *)
(*                                                                           *)
(* The main theorem X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE: two valuation     *)
(* rings v, v' of l over k at which the curve has good models whose          *)
(* reductions, with the reduced subgroup, are isomorphic pairs over k, cut   *)
(* out the same place of the function field, provided the automorphisms of   *)
(* l over K0 that keep C fix the image of the function field. The proof:     *)
(* v and v' cut out places W, W' of a finite Galois subfield L that holds    *)
(* the N-torsion and the image of the model (CURVE_PLACE_PREIMAGE); they     *)
(* lie over one place of K0, so W' = tau W for an element tau of the group   *)
(* (CURVE_GALOIS_ORBIT_FIBRE); the reduction at v, and the reduction at v'   *)
(* after tau, are the equivariant reduction theta at W up to a change of     *)
(* variables over k (X0_MODEL_REDUCTION_AT_PLACE); so                        *)
(* theta (tau^-1 C) is the image of theta C under an automorphism of the     *)
(* reduced curve, which is induced by an element g of the decomposition      *)
(* group of W up to sign; theta is one to one on the torsion, so tau g       *)
(* keeps C, hence fixes the image of the function field, and W' = tau g W.   *)
(*                                                                           *)
(* Numeral priorities: num, real, int from the top, pinned after the needs   *)
(* line; the interface is restored at the end.                               *)
(* ========================================================================= *)

let mg_x0moduli_red_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_base.ml";;
needs "Elliptic/veluquot.ml";;
needs "FLT/velu_reduction.ml";;

let mg_x0moduli_red_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A residue isomorphism e of a valuation ring v onto k that splits h : k    *)
(* -> v is determined by h: the value of e at the class of x is the c with   *)
(* x - h c in the maximal ideal.                                             *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_SECTION = prove
 (`!(k:A ring) (l:B ring) h v m e.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c)
        ==> (!x. x IN v
                 ==> e (ring_coset (subring_generated l v) m x) IN
                     ring_carrier k /\
                     ring_sub l x
                      (h (e (ring_coset (subring_generated l v) m x))) IN
                     m) /\
            (!x c. x IN v /\ c IN ring_carrier k /\ ring_sub l x (h c) IN m
                   ==> e (ring_coset (subring_generated l v) m x) = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj"))) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN v
        ==> (e:(B->bool)->A) (ring_coset (subring_generated l v) m x) IN
            ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_homomorphism (quotient_ring (subring_generated l v) m,k)
       (e:(B->bool)->A)` THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ABBREV_TAC
     `c = (e:(B->bool)->A) (ring_coset (subring_generated l v) m x)` THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset (subring_generated l v) m (x:B) =
      ring_coset (subring_generated l v) m ((h:A->B) c)`
    MP_TAC THENL
     [REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:B`; `c:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_coset (subring_generated l v) m (x:B) =
      ring_coset (subring_generated l v) m ((h:A->B) c)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A model with coefficients in a valuation ring and unit discriminant has   *)
(* a nonsingular reduction, over the residue ring and over a field k         *)
(* isomorphic to it by e, and the invariant of the reduction is the residue  *)
(* of the invariant.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODEL_RESIDUE = prove
 (`!(k:A ring) (l:B ring) v m e b1 b2 b3 b4 b6.
        field k /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
        ==> (e (ring_coset (subring_generated l v) m b1) IN ring_carrier k /\
             e (ring_coset (subring_generated l v) m b2) IN ring_carrier k /\
             e (ring_coset (subring_generated l v) m b3) IN ring_carrier k /\
             e (ring_coset (subring_generated l v) m b4) IN ring_carrier k /\
             e (ring_coset (subring_generated l v) m b6) IN ring_carrier k) /\
            ~(ec_disc (quotient_ring (subring_generated l v) m,
                       ring_coset (subring_generated l v) m b1,
                       ring_coset (subring_generated l v) m b2,
                       ring_coset (subring_generated l v) m b3,
                       ring_coset (subring_generated l v) m b4,
                       ring_coset (subring_generated l v) m b6) =
              ring_0 (quotient_ring (subring_generated l v) m)) /\
            ~(ec_disc (k,e (ring_coset (subring_generated l v) m b1),
                         e (ring_coset (subring_generated l v) m b2),
                         e (ring_coset (subring_generated l v) m b3),
                         e (ring_coset (subring_generated l v) m b4),
                         e (ring_coset (subring_generated l v) m b6)) =
              ring_0 k) /\
            ec_jinv (l,b1,b2,b3,b4,b6) IN v /\
            e (ring_coset (subring_generated l v) m
                (ec_jinv (l,b1,b2,b3,b4,b6))) =
            ec_jinv (k,e (ring_coset (subring_generated l v) m b1),
                       e (ring_coset (subring_generated l v) m b2),
                       e (ring_coset (subring_generated l v) m b3),
                       e (ring_coset (subring_generated l v) m b4),
                       e (ring_coset (subring_generated l v) m b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN v
        ==> (e:(B->bool)->A) (ring_coset (subring_generated l v) m x) IN
            ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated (l:B ring) v`; `b1:B`; `b2:B`; `b3:B`;
                 `b4:B`; `b6:B`] FKV_DC_CARR) THEN
  ASM_REWRITE_TAC[FKV_DC_SUB] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc (quotient_ring (subring_generated (l:B ring) v) m,
             ring_coset (subring_generated l v) m b1,
             ring_coset (subring_generated l v) m b2,
             ring_coset (subring_generated l v) m b3,
             ring_coset (subring_generated l v) m b4,
             ring_coset (subring_generated l v) m b6) =
    ring_coset (subring_generated l v) m (ec_disc (l,b1,b2,b3,b4,b6))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (l:B ring) v`;
      `quotient_ring (subring_generated (l:B ring) v) m`;
      `ring_coset (subring_generated (l:B ring) v) m`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[FKV_DC_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc (k:A ring,e (ring_coset (subring_generated (l:B ring) v) m b1),
             e (ring_coset (subring_generated l v) m b2),
             e (ring_coset (subring_generated l v) m b3),
             e (ring_coset (subring_generated l v) m b4),
             e (ring_coset (subring_generated l v) m b6)) =
    e (ring_coset (subring_generated l v) m (ec_disc (l,b1,b2,b3,b4,b6)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
      `e:(B->bool)->A`;
      `ring_coset (subring_generated (l:B ring) v) m b1`;
      `ring_coset (subring_generated (l:B ring) v) m b2`;
      `ring_coset (subring_generated (l:B ring) v) m b3`;
      `ring_coset (subring_generated (l:B ring) v) m b4`;
      `ring_coset (subring_generated (l:B ring) v) m b6`] EC_DISC_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated (l:B ring) v`;
      `quotient_ring (subring_generated (l:B ring) v) m`;
      `ring_coset (subring_generated (l:B ring) v) m`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[FKV_DC_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (quotient_ring (subring_generated (l:B ring) v) m)
     (ring_coset (subring_generated l v) m (ec_disc (l,b1,b2,b3,b4,b6)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `subring_generated (l:B ring) v` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (k:A ring)
     (e (ring_coset (subring_generated (l:B ring) v) m
          (ec_disc (l,b1,b2,b3,b4,b6))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `quotient_ring (subring_generated (l:B ring) v) m` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_unit (quotient_ring (subring_generated (l:B ring) v) m)
       (ring_coset (subring_generated l v) m
         (ec_disc (l,b1,b2,b3,b4,b6)))` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    UNDISCH_TAC
     `ring_unit (k:A ring)
       (e (ring_coset (subring_generated (l:B ring) v) m
            (ec_disc (l,b1,b2,b3,b4,b6))))` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    SUBGOAL_THEN
     `ec_jinv (subring_generated (l:B ring) v,b1,b2,b3,b4,b6) IN
      ring_carrier (subring_generated l v)`
    MP_TAC THENL
     [REWRITE_TAC[ec_jinv] THEN MATCH_MP_TAC RING_DIV THEN
      ASM_SIMP_TAC[FKV_DC_SUB; RING_POW];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[ec_jinv; ring_div; FKV_DC_SUB; CONJUNCT2 SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
      ASM_SIMP_TAC[RING_INV_SUBRING_GENERATED_GEN]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
    `e:(B->bool)->A`;
    `ring_coset (subring_generated (l:B ring) v) m b1`;
    `ring_coset (subring_generated (l:B ring) v) m b2`;
    `ring_coset (subring_generated (l:B ring) v) m b3`;
    `ring_coset (subring_generated (l:B ring) v) m b4`;
    `ring_coset (subring_generated (l:B ring) v) m b6`] EC_JINV_MAP_FIELD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (l:B ring) v`;
    `quotient_ring (subring_generated (l:B ring) v) m`;
    `ring_coset (subring_generated (l:B ring) v) m`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_JINV_MAP) THEN
  ASM_REWRITE_TAC[FKV_DC_SUB] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ec_jinv; ring_div; FKV_DC_SUB; CONJUNCT2 SUBRING_GENERATED;
              RING_POW_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[RING_INV_SUBRING_GENERATED_GEN]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with a change of variables between two models with     *)
(* coefficients in a valuation ring and unit discriminants: the change is    *)
(* integral, and its residue carries the reduction of a point to the         *)
(* reduction of its image.                                                   *)
(* (EC_COV_VREDUCE of the same file, stated for ec_cov_point.)               *)
(* ------------------------------------------------------------------------- *)

let EC_COV_POINT_VREDUCE = prove
 (`!(l:B ring) v m a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated l v) (ec_disc (l,a1,a2,a3,a4,a6)) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6)) /\
        (u,r,s,t) IN ec_covs l /\
        ec_cov (l,a1,a2,a3,a4,a6) (u,r,s,t) = (l,b1,b2,b3,b4,b6)
        ==> (ring_coset (subring_generated l v) m u,
             ring_coset (subring_generated l v) m r,
             ring_coset (subring_generated l v) m s,
             ring_coset (subring_generated l v) m t) IN
            ec_covs (quotient_ring (subring_generated l v) m) /\
            ec_cov (quotient_ring (subring_generated l v) m,
                    ring_coset (subring_generated l v) m a1,
                    ring_coset (subring_generated l v) m a2,
                    ring_coset (subring_generated l v) m a3,
                    ring_coset (subring_generated l v) m a4,
                    ring_coset (subring_generated l v) m a6)
                   (ring_coset (subring_generated l v) m u,
                    ring_coset (subring_generated l v) m r,
                    ring_coset (subring_generated l v) m s,
                    ring_coset (subring_generated l v) m t) =
            (quotient_ring (subring_generated l v) m,
             ring_coset (subring_generated l v) m b1,
             ring_coset (subring_generated l v) m b2,
             ring_coset (subring_generated l v) m b3,
             ring_coset (subring_generated l v) m b4,
             ring_coset (subring_generated l v) m b6) /\
            !P. P IN ec_points (l,a1,a2,a3,a4,a6)
                ==> ec_vreduce l v m (ec_cov_point l (u,r,s,t) P) =
                    ec_cov_point (quotient_ring (subring_generated l v) m)
                     (ring_coset (subring_generated l v) m u,
                      ring_coset (subring_generated l v) m r,
                      ring_coset (subring_generated l v) m s,
                      ring_coset (subring_generated l v) m t)
                     (ec_vreduce l v m P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN v ==> z IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `l:B ring`;
    `v:B->bool`; `m:B->bool`; `I:(B->bool)->(B->bool)`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_ISOMORPHISM_I]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `l:B ring`;
    `v:B->bool`; `m:B->bool`; `I:(B->bool)->(B->bool)`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_ISOMORPHISM_I]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`;
    `t:B`] EC_COV_VREDUCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cl) THEN LABEL_TAC "red" (last cl)) THEN
  SUBGOAL_THEN
   `~(ring_coset (subring_generated l v) m (u:B) =
      ring_0 (quotient_ring (subring_generated l v) m))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!Q. ec_cov_point (quotient_ring (subring_generated l v) m)
         (ring_coset (subring_generated l v) m u,
          ring_coset (subring_generated l v) m r,
          ring_coset (subring_generated l v) m s,
          ring_coset (subring_generated l v) m t)
         (ec_uncov_point (quotient_ring (subring_generated l v) m)
           (ring_coset (subring_generated l v) m u,
            ring_coset (subring_generated l v) m r,
            ring_coset (subring_generated l v) m s,
            ring_coset (subring_generated l v) m t)
           (ec_vreduce l v m Q)) =
        ec_vreduce (l:B ring) v m Q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM; ec_vreduce; ec_uncov_point; ec_cov_point] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN COND_CASES_TAC THENL
     [MP_TAC(ISPECL
       [`quotient_ring (subring_generated (l:B ring) v) m`;
        `ring_coset (subring_generated (l:B ring) v) m u`;
        `ring_coset (subring_generated (l:B ring) v) m r`;
        `ring_coset (subring_generated (l:B ring) v) m s`;
        `ring_coset (subring_generated (l:B ring) v) m t`;
        `ring_coset (subring_generated (l:B ring) v) m x`;
        `ring_coset (subring_generated (l:B ring) v) m y`] EC_COV_UNCOV) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[ec_uncov_point; ec_cov_point]];
    ALL_TAC] THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_cov_point; ec_vreduce]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ y IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SOME(x:B,y:B) IN ec_points (l,a1,a2,a3,a4,a6)` THEN
    SIMP_TAC[IN; ec_points; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov_point l (u,r,s,t) (SOME(x:B,y)) IN ec_points (l,b1,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                   `u:B`; `r:B`; `s:B`; `t:B`] EC_COV_GROUP_ISOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `SOME(x:B,y:B)` o CONJUNCT1) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  REMOVE_THEN "red"
   (MP_TAC o SPEC `ec_cov_point l (u,r,s,t) (SOME(x:B,y))`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `u:B`; `r:B`; `s:B`; `t:B`; `x:B`; `y:B`]
    EC_COV_UNCOV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two models of one curve with coefficients in a valuation ring and unit    *)
(* discriminants: the reductions of a point in the two models differ by a    *)
(* change of variables over the residue ring that carries one reduced        *)
(* curve to the other.                                                       *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODELS_VREDUCE = prove
 (`!(l:B ring) v m c1 c2 c3 c4 c6 a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 ka kb.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        c1 IN ring_carrier l /\ c2 IN ring_carrier l /\
        c3 IN ring_carrier l /\ c4 IN ring_carrier l /\
        c6 IN ring_carrier l /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ka IN ec_covs l /\
        ec_cov (l,c1,c2,c3,c4,c6) ka = (l,a1,a2,a3,a4,a6) /\
        ring_unit (subring_generated l v) (ec_disc (l,a1,a2,a3,a4,a6)) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        kb IN ec_covs l /\
        ec_cov (l,c1,c2,c3,c4,c6) kb = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
        ==> ?g. g IN ec_covs (quotient_ring (subring_generated l v) m) /\
                ec_cov (quotient_ring (subring_generated l v) m,
                        ring_coset (subring_generated l v) m a1,
                        ring_coset (subring_generated l v) m a2,
                        ring_coset (subring_generated l v) m a3,
                        ring_coset (subring_generated l v) m a4,
                        ring_coset (subring_generated l v) m a6) g =
                (quotient_ring (subring_generated l v) m,
                 ring_coset (subring_generated l v) m b1,
                 ring_coset (subring_generated l v) m b2,
                 ring_coset (subring_generated l v) m b3,
                 ring_coset (subring_generated l v) m b4,
                 ring_coset (subring_generated l v) m b6) /\
                !P. P IN ec_points (l,c1,c2,c3,c4,c6)
                    ==> ec_vreduce l v m (ec_cov_point l kb P) =
                        ec_cov_point (quotient_ring (subring_generated l v) m)
                         g (ec_vreduce l v m (ec_cov_point l ka P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN v ==> z IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `?u1 r1 s1 t1:B. (ka:B#B#B#B) = (u1,r1,s1,t1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(ka:B#B#B#B)`; `FST(SND(ka:B#B#B#B))`;
      `FST(SND(SND(ka:B#B#B#B)))`; `SND(SND(SND(ka:B#B#B#B)))`] THEN
    REWRITE_TAC[PAIR];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  ABBREV_TAC
   `w:B#B#B#B = ec_cov_mul l (ec_cov_inv l (u1,r1,s1,t1)) kb` THEN
  SUBGOAL_THEN `ec_cov_inv l (u1:B,r1:B,s1:B,t1:B) IN ec_covs l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_COVS_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:B#B#B#B) IN ec_covs l` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC EC_COVS_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov (l:B ring,a1,a2,a3,a4,a6) w = (l,b1,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                   `ec_cov_inv l (u1:B,r1:B,s1:B,t1:B)`; `kb:B#B#B#B`]
      EC_COV_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                   `(u1:B,r1:B,s1:B,t1:B)`] EC_COV_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (l:B ring,c1,c2,c3,c4,c6)
        ==> ec_cov_point l (u1,r1,s1,t1) P IN
            ec_points (l,a1,a2,a3,a4,a6) /\
            ec_cov_point l w (ec_cov_point l (u1,r1,s1,t1) P) =
            ec_cov_point l kb P`
  (LABEL_TAC "pts") THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                     `u1:B`; `r1:B`; `s1:B`; `t1:B`]
        EC_COV_GROUP_ISOMORPHISM) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `(u1:B,r1:B,s1:B,t1:B) IN ec_covs l` THEN
        REWRITE_TAC[IN_EC_COVS] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `P:(B#B)option` o CONJUNCT1) THEN
      ASM_SIMP_TAC[EC_GROUP];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                   `ec_cov_inv l (u1:B,r1:B,s1:B,t1:B)`; `kb:B#B#B#B`;
                   `ec_cov_point l (u1:B,r1:B,s1:B,t1:B) P`]
      EC_COV_POINT_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                   `(u1:B,r1:B,s1:B,t1:B)`;
                   `ec_cov_inv l (u1:B,r1:B,s1:B,t1:B)`; `P:(B#B)option`]
      EC_COV_POINT_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ec_cov_group (l:B ring)`; `(u1:B,r1:B,s1:B,t1:B)`]
      GROUP_MUL_RINV) THEN
    ASM_SIMP_TAC[EC_COV_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_COV_POINT_ONE THEN
    MAP_EVERY EXISTS_TAC [`c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?u r s t:B. (w:B#B#B#B) = (u,r,s,t)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(w:B#B#B#B)`; `FST(SND(w:B#B#B#B))`;
      `FST(SND(SND(w:B#B#B#B)))`; `SND(SND(SND(w:B#B#B#B)))`] THEN
    REWRITE_TAC[PAIR];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`;
    `t:B`] EC_COV_POINT_VREDUCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vr"))) THEN
  EXISTS_TAC
   `(ring_coset (subring_generated l v) m (u:B),
     ring_coset (subring_generated l v) m (r:B),
     ring_coset (subring_generated l v) m (s:B),
     ring_coset (subring_generated l v) m (t:B))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
  REMOVE_THEN "pts" (MP_TAC o SPEC `P:(B#B)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "vr"
   (MP_TAC o SPEC `ec_cov_point l (u1:B,r1:B,s1:B,t1:B) P`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with a homomorphism of fields sg : L -> l that         *)
(* carries a valuation ring w of L into a valuation ring v of l (x in w      *)
(* exactly when sg x in v, the maximal ideal into the maximal ideal), when   *)
(* both residue rings are identified with one field k by isomorphisms that   *)
(* split the constants. For sg the inclusion of a subfield this is the       *)
(* restriction of v to the subfield; for an automorphism it is the           *)
(* transport of the reduction.                                               *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_FIELD_HOMOMORPHISM = prove
 (`!(k:A ring) (L:C ring) (l:B ring) h h' sg w n v m e e'.
        valuation_subring L w /\ maximal_ideal (subring_generated L w) n /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET w /\
        IMAGE h' (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated L w) n,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated L w) n (h c)) = c) /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e' /\
        (!c. c IN ring_carrier k
             ==> e' (ring_coset (subring_generated l v) m (h' c)) = c) /\
        ring_homomorphism (L,l) sg /\
        (!c. c IN ring_carrier k ==> sg (h c) = h' c) /\
        (!x. x IN ring_carrier L ==> (sg x IN v <=> x IN w)) /\
        (!x. x IN n ==> sg x IN m)
        ==> (!x. x IN w
                 ==> e' (ring_coset (subring_generated l v) m (sg x)) =
                     e (ring_coset (subring_generated L w) n x)) /\
            (!a1 a2 a3 a4 a6 P.
                 ec_curve (L,a1,a2,a3,a4,a6) P
                 ==> ec_map e' (ec_vreduce l v m (ec_map sg P)) =
                     ec_map e (ec_vreduce L w n P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `w:C->bool`; `n:C->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:C. z IN w ==> z IN ring_carrier L` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:C->bool) SUBSET ring_carrier L` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->C) c IN w` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->C) (ring_carrier k) SUBSET w` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:C ring`; `h:A->C`; `w:C->bool`; `n:C->bool`;
    `e:(C->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sw" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h':A->B`; `v:B->bool`; `m:B->bool`;
    `e':(B->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sv" o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    REMOVE_THEN "sw" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REMOVE_THEN "sv" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l ((sg:C->B) x)
       (h' ((e:(C->bool)->A) (ring_coset (subring_generated L w) n x))) =
      sg (ring_sub L x (h (e (ring_coset (subring_generated L w) n x))))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]);
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  REPLICATE_TAC 5 GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ec_map; ec_vreduce; FORALL_PAIR_THM; ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[ec_map]);;

(* ------------------------------------------------------------------------- *)
(* The place of the torsion field under a valuation ring of l: for a finite  *)
(* Galois subfield s of l over K0, a valuation ring v of l over k in whose   *)
(* maximal ideal t - h j0 lies cuts out a place of L = subfield_generated l  *)
(* s at which t - h j0 has positive order (CURVE_PLACE_PREIMAGE: a           *)
(* valuation ring of l that does not hold all of L restricts to a place).    *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_VALUATION_PLACE = prove
 (`!(k:A ring) (l:B ring) h t s v m j0.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        s IN finite_galois_subfields
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        j0 IN ring_carrier k /\ ring_sub l t (h j0) IN m
        ==> curve_place (k,subfield_generated l s) h
             {y | y IN s /\ y IN v} /\
            maximal_ideal
             (subring_generated (subfield_generated l s)
               {y | y IN s /\ y IN v})
             {y | y IN s /\ y IN m} /\
            &0 < curve_ord (subfield_generated l s) {y | y IN s /\ y IN v}
                  (ring_sub (subfield_generated l s) t (h j0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN s` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET s` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
  ABBREV_TAC `z:B = ring_sub l t (h(j0:A))` THEN
  SUBGOAL_THEN `(z:B) IN s /\ z IN v /\ z IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "z" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(m:B->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(s:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXPAND_TAC "z" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:B = ring_0 l)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) t` THEN
    REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) j0 IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) (h(j0:A))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv l (z:B) IN v)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(z:B) IN m` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated (l:B ring) s`; `l:B ring`; `v:B->bool`;
    `m:B->bool`] VALUATION_SUBRING_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[field_extension; RING_MONOMORPHISM_SUBFIELD_INCLUSION];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `l:B ring`; `h:A->B`;
    `I:B->B`; `t:B`; `v:B->bool`] CURVE_PLACE_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_inv l (z:B)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `z:B`]
      RING_INV_SUBFIELD_GENERATED_FIELD) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `h:A->B`;
    `{y:B | y IN s /\ y IN v}`; `{y:B | y IN s /\ y IN m}`;
    `ring_sub (subfield_generated l s) t ((h:A->B) j0)`]
   CURVE_PLACE_IDEAL_ORD) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; IN_ELIM_THM;
                  CONJUNCT2 SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* A curve over L with a good model at a valuation ring w of L, and a        *)
(* good model of its image under sg : L -> l at a valuation ring v of l      *)
(* that sg carries w into: the reduction at v of the image of a point is     *)
(* the reduction at w of the point, up to a change of variables over k       *)
(* between the reduced curves.                                               *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODELS_VREDUCE_FIELD_HOMOMORPHISM = prove
 (`!(k:A ring) (L:C ring) (l:B ring) h h' sg w n v m e e'
    c1 c2 c3 c4 c6 a1 a2 a3 a4 a6 ka b1 b2 b3 b4 b6 kb.
        field k /\
        valuation_subring L w /\ maximal_ideal (subring_generated L w) n /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET w /\
        IMAGE h' (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated L w) n,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated L w) n (h c)) = c) /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e' /\
        (!c. c IN ring_carrier k
             ==> e' (ring_coset (subring_generated l v) m (h' c)) = c) /\
        ring_homomorphism (L,l) sg /\
        (!c. c IN ring_carrier k ==> sg (h c) = h' c) /\
        (!x. x IN ring_carrier L ==> (sg x IN v <=> x IN w)) /\
        (!x. x IN n ==> sg x IN m) /\
        c1 IN ring_carrier L /\ c2 IN ring_carrier L /\
        c3 IN ring_carrier L /\ c4 IN ring_carrier L /\
        c6 IN ring_carrier L /\
        a1 IN w /\ a2 IN w /\ a3 IN w /\ a4 IN w /\ a6 IN w /\
        ka IN ec_covs L /\
        ec_cov (L,c1,c2,c3,c4,c6) ka = (L,a1,a2,a3,a4,a6) /\
        ring_unit (subring_generated L w) (ec_disc (L,a1,a2,a3,a4,a6)) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        kb IN ec_covs l /\
        ec_cov (l,sg c1,sg c2,sg c3,sg c4,sg c6) kb = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
        ==> ?g. g IN ec_covs k /\
                ec_cov (k,e (ring_coset (subring_generated L w) n a1),
                          e (ring_coset (subring_generated L w) n a2),
                          e (ring_coset (subring_generated L w) n a3),
                          e (ring_coset (subring_generated L w) n a4),
                          e (ring_coset (subring_generated L w) n a6)) g =
                (k,e' (ring_coset (subring_generated l v) m b1),
                   e' (ring_coset (subring_generated l v) m b2),
                   e' (ring_coset (subring_generated l v) m b3),
                   e' (ring_coset (subring_generated l v) m b4),
                   e' (ring_coset (subring_generated l v) m b6)) /\
                !P. P IN ec_points (L,c1,c2,c3,c4,c6)
                    ==> ec_map e'
                         (ec_vreduce l v m (ec_cov_point l kb (ec_map sg P))) =
                        ec_cov_point k g
                         (ec_map e
                           (ec_vreduce L w n (ec_cov_point L ka P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `w:C->bool`; `n:C->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:C. z IN w ==> z IN ring_carrier L` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:C->bool) SUBSET ring_carrier L` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN v ==> z IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN ring_carrier L ==> (sg:C->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (L,l) (sg:C->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (L,l) (sg:C->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (quotient_ring (subring_generated l v) m,k)
     (e':(B->bool)->A) /\
    ring_monomorphism (quotient_ring (subring_generated l v) m,k) e'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                 RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ring_carrier (quotient_ring (subring_generated l v) m)
        ==> (e':(B->bool)->A) X IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (quotient_ring (subring_generated l v) m,k)
       (e':(B->bool)->A)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:C ring`; `l:B ring`; `h:A->C`; `h':A->B`; `sg:C->B`;
    `w:C->bool`; `n:C->bool`; `v:B->bool`; `m:B->bool`; `e:(C->bool)->A`;
    `e':(B->bool)->A`] EC_VREDUCE_FIELD_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "res") (LABEL_TAC "red")) THEN
  SUBGOAL_THEN `?u1 r1 s1 t1:C. (ka:C#C#C#C) = (u1,r1,s1,t1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(ka:C#C#C#C)`; `FST(SND(ka:C#C#C#C))`;
      `FST(SND(SND(ka:C#C#C#C)))`; `SND(SND(SND(ka:C#C#C#C)))`] THEN
    REWRITE_TAC[PAIR];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  UNDISCH_TAC `(u1:C,r1:C,s1:C,t1:C) IN ec_covs L` THEN
  REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(sg:C->B) a1 IN v /\ sg a2 IN v /\ sg a3 IN v /\ sg a4 IN v /\
    sg a6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov (l,(sg:C->B) c1,sg c2,sg c3,sg c4,sg c6)
           (sg u1,sg r1,sg s1,sg t1) =
    (l,sg a1,sg a2,sg a3,sg a4,sg a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:C ring`; `l:B ring`; `sg:C->B`; `c1:C`; `c2:C`; `c3:C`; `c4:C`;
      `c6:C`; `u1:C`; `r1:C`; `s1:C`; `t1:C`; `a1:C`; `a2:C`; `a3:C`;
      `a4:C`; `a6:C`] WVF_COV_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((sg:C->B) u1,sg r1,sg s1,sg t1) IN ec_covs l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_EC_COVS] THEN
    MP_TAC(ISPECL [`L:C ring`; `l:B ring`; `sg:C->B`; `u1:C`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated l v)
     (ec_disc (l,(sg:C->B) a1,sg a2,sg a3,sg a4,sg a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:C ring`; `l:B ring`; `sg:C->B`; `a1:C`; `a2:C`;
                   `a3:C`; `a4:C`; `a6:C`] EC_DISC_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_unit (subring_generated L w)
       (ec_disc (L:C ring,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `L:C ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`L:C ring`; `l:B ring`; `sg:C->B`]
        RING_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `ec_disc (L:C ring,a1,a2,a3,a4,a6)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:B->bool`; `m:B->bool`;
    `(sg:C->B) c1`; `(sg:C->B) c2`; `(sg:C->B) c3`; `(sg:C->B) c4`;
    `(sg:C->B) c6`;
    `(sg:C->B) a1`; `(sg:C->B) a2`; `(sg:C->B) a3`; `(sg:C->B) a4`;
    `(sg:C->B) a6`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `((sg:C->B) u1,(sg:C->B) r1,(sg:C->B) s1,(sg:C->B) t1)`;
    `kb:B#B#B#B`] EC_GOOD_MODELS_VREDUCE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':(B->bool)#(B->bool)#(B->bool)#(B->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "two")))) THEN
  SUBGOAL_THEN
   `?gu gr gs gt:B->bool.
        (g':(B->bool)#(B->bool)#(B->bool)#(B->bool)) = (gu,gr,gs,gt)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(g':(B->bool)#(B->bool)#(B->bool)#(B->bool))`;
      `FST(SND(g':(B->bool)#(B->bool)#(B->bool)#(B->bool)))`;
      `FST(SND(SND(g':(B->bool)#(B->bool)#(B->bool)#(B->bool))))`;
      `SND(SND(SND(g':(B->bool)#(B->bool)#(B->bool)#(B->bool))))`] THEN
    REWRITE_TAC[PAIR];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  UNDISCH_TAC
   `(gu:B->bool,gr:B->bool,gs:B->bool,gt:B->bool) IN
    ec_covs (quotient_ring (subring_generated l v) m)` THEN
  REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  EXISTS_TAC
   `((e':(B->bool)->A) gu,(e':(B->bool)->A) gr,(e':(B->bool)->A) gs,
     (e':(B->bool)->A) gt)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_EC_COVS] THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
      `e':(B->bool)->A`; `gu:B->bool`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
      `e':(B->bool)->A`;
      `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a1)`;
      `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a2)`;
      `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a3)`;
      `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a4)`;
      `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a6)`;
      `gu:B->bool`; `gr:B->bool`; `gs:B->bool`; `gt:B->bool`;
      `ring_coset (subring_generated (l:B ring) v) m b1`;
      `ring_coset (subring_generated (l:B ring) v) m b2`;
      `ring_coset (subring_generated (l:B ring) v) m b3`;
      `ring_coset (subring_generated (l:B ring) v) m b4`;
      `ring_coset (subring_generated (l:B ring) v) m b6`] WVF_COV_HOM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:(C#C)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:C ring`; `l:B ring`; `sg:C->B`; `c1:C`; `c2:C`; `c3:C`; `c4:C`;
    `c6:C`; `u1:C`; `r1:C`; `s1:C`; `t1:C`; `P:(C#C)option`]
   EC_MAP_COV_POINT) THEN
  ASM_SIMP_TAC[IN_EC_COVS; EC_GROUP] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_cov_point L (u1,r1,s1,t1) (P:(C#C)option) IN
    ec_points (L,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:C ring`; `c1:C`; `c2:C`; `c3:C`; `c4:C`; `c6:C`;
                   `u1:C`; `r1:C`; `s1:C`; `t1:C`]
      EC_COV_GROUP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `P:(C#C)option` o CONJUNCT1) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (sg:C->B) P IN ec_points (l,sg c1,sg c2,sg c3,sg c4,sg c6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:C ring`; `l:B ring`; `sg:C->B`; `c1:C`; `c2:C`;
                   `c3:C`; `c4:C`; `c6:C`] EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `P:(C#C)option` o CONJUNCT1) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov_point l ((sg:C->B) u1,sg r1,sg s1,sg t1) (ec_map sg P) IN
    ec_points (l,sg a1,sg a2,sg a3,sg a4,sg a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:C ring`; `l:B ring`; `sg:C->B`; `a1:C`; `a2:C`;
                   `a3:C`; `a4:C`; `a6:C`] EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o
      SPEC `ec_cov_point L (u1,r1,s1,t1) (P:(C#C)option)` o CONJUNCT1) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_vreduce l v m
     (ec_cov_point l ((sg:C->B) u1,sg r1,sg s1,sg t1) (ec_map sg P)) IN
    group_carrier
     (ec_group (quotient_ring (subring_generated l v) m,
                ring_coset (subring_generated l v) m (sg a1),
                ring_coset (subring_generated l v) m (sg a2),
                ring_coset (subring_generated l v) m (sg a3),
                ring_coset (subring_generated l v) m (sg a4),
                ring_coset (subring_generated l v) m (sg a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `v:B->bool`; `m:B->bool`;
      `(sg:C->B) a1`; `(sg:C->B) a2`; `(sg:C->B) a3`; `(sg:C->B) a4`;
      `(sg:C->B) a6`] EC_VREDUCE_VALUATION_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [group_homomorphism] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (L:C ring,a1,a2,a3,a4,a6) (ec_cov_point L (u1,r1,s1,t1) P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    UNDISCH_TAC
     `ec_cov_point L (u1,r1,s1,t1) (P:(C#C)option) IN
      ec_points (L,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN];
    ALL_TAC] THEN
  REMOVE_THEN "two" (MP_TAC o SPEC `ec_map (sg:C->B) P`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (l:B ring) v) m`; `k:A ring`;
    `e':(B->bool)->A`;
    `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a1)`;
    `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a2)`;
    `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a3)`;
    `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a4)`;
    `ring_coset (subring_generated (l:B ring) v) m ((sg:C->B) a6)`;
    `gu:B->bool`; `gr:B->bool`; `gs:B->bool`; `gt:B->bool`;
    `ec_vreduce l v m
      (ec_cov_point l ((sg:C->B) u1,sg r1,sg s1,sg t1) (ec_map sg P))`]
   EC_MAP_COV_POINT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_EC_COVS]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  REMOVE_THEN "red" (MP_TAC o SPECL
   [`a1:C`; `a2:C`; `a3:C`; `a4:C`; `a6:C`;
    `ec_cov_point L (u1,r1,s1,t1) (P:(C#C)option)`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The point map of a change of variables carries the points of a curve to   *)
(* the points of its image, the inverse change undoes it, and the            *)
(* invariant is the same.                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_COV_POINT_IN_POINTS = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 g P.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        g IN ec_covs f /\
        ec_cov (f,a1,a2,a3,a4,a6) g = (f,b1,b2,b3,b4,b6) /\
        P IN ec_points (f,a1,a2,a3,a4,a6)
        ==> ec_cov_point f g P IN ec_points (f,b1,b2,b3,b4,b6)`,
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `P:(A#A)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(b1:A) IN ring_carrier f /\ b2 IN ring_carrier f /\
    b3 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
    ASM_REWRITE_TAC[IN_EC_COVS; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`]
    EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `P:(A#A)option` o CONJUNCT1) THEN
  ASM_SIMP_TAC[EC_GROUP]);;

let EC_COV_POINT_INV = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 g P.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        g IN ec_covs f /\ P IN ec_points (f,a1,a2,a3,a4,a6)
        ==> ec_cov_point f (ec_cov_inv f g) (ec_cov_point f g P) = P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:A#A#A#A`; `ec_cov_inv f (g:A#A#A#A)`; `P:(A#A)option`]
    EC_COV_POINT_MUL) THEN
  ASM_SIMP_TAC[EC_COVS_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`ec_cov_group (f:A ring)`; `g:A#A#A#A`]
    GROUP_MUL_RINV) THEN
  ASM_SIMP_TAC[EC_COV_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EC_COV_POINT_ONE THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_REWRITE_TAC[]);;

let EC_COV_JINV_GEN = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        g IN ec_covs f
        ==> ec_jinv (ec_cov (f,a1,a2,a3,a4,a6) g) =
            ec_jinv (f,a1,a2,a3,a4,a6)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EC_COV_JINV_ALL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same with the reduction at w carried to a given curve over k by a     *)
(* change of variables gm (the form of the equivariant reduction theta): the *)
(* reduction at v of the image of a point is the image of theta P under a    *)
(* change of variables over k.                                               *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODELS_VREDUCE_FIELD_HOMOMORPHISM_COV = prove
 (`!(k:A ring) (L:C ring) (l:B ring) h h' sg w n v m e e'
    c1 c2 c3 c4 c6 a1 a2 a3 a4 a6 ka b1 b2 b3 b4 b6 kb
    p1 p2 p3 p4 p6 gm.
        field k /\
        valuation_subring L w /\ maximal_ideal (subring_generated L w) n /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET w /\
        IMAGE h' (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated L w) n,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated L w) n (h c)) = c) /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e' /\
        (!c. c IN ring_carrier k
             ==> e' (ring_coset (subring_generated l v) m (h' c)) = c) /\
        ring_homomorphism (L,l) sg /\
        (!c. c IN ring_carrier k ==> sg (h c) = h' c) /\
        (!x. x IN ring_carrier L ==> (sg x IN v <=> x IN w)) /\
        (!x. x IN n ==> sg x IN m) /\
        c1 IN ring_carrier L /\ c2 IN ring_carrier L /\
        c3 IN ring_carrier L /\ c4 IN ring_carrier L /\
        c6 IN ring_carrier L /\
        a1 IN w /\ a2 IN w /\ a3 IN w /\ a4 IN w /\ a6 IN w /\
        ka IN ec_covs L /\
        ec_cov (L,c1,c2,c3,c4,c6) ka = (L,a1,a2,a3,a4,a6) /\
        ring_unit (subring_generated L w) (ec_disc (L,a1,a2,a3,a4,a6)) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        kb IN ec_covs l /\
        ec_cov (l,sg c1,sg c2,sg c3,sg c4,sg c6) kb = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6)) /\
        p1 IN ring_carrier k /\ p2 IN ring_carrier k /\
        p3 IN ring_carrier k /\ p4 IN ring_carrier k /\
        p6 IN ring_carrier k /\
        gm IN ec_covs k /\
        ec_cov (k,e (ring_coset (subring_generated L w) n a1),
                  e (ring_coset (subring_generated L w) n a2),
                  e (ring_coset (subring_generated L w) n a3),
                  e (ring_coset (subring_generated L w) n a4),
                  e (ring_coset (subring_generated L w) n a6)) gm =
        (k,p1,p2,p3,p4,p6)
        ==> ?g. g IN ec_covs k /\
                ec_cov (k,p1,p2,p3,p4,p6) g =
                (k,e' (ring_coset (subring_generated l v) m b1),
                   e' (ring_coset (subring_generated l v) m b2),
                   e' (ring_coset (subring_generated l v) m b3),
                   e' (ring_coset (subring_generated l v) m b4),
                   e' (ring_coset (subring_generated l v) m b6)) /\
                !P. P IN ec_points (L,c1,c2,c3,c4,c6)
                    ==> ec_map e'
                         (ec_vreduce l v m (ec_cov_point l kb (ec_map sg P))) =
                        ec_cov_point k g
                         (ec_cov_point k gm
                           (ec_map e
                             (ec_vreduce L w n (ec_cov_point L ka P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `w:C->bool`; `n:C->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `w:C->bool`; `n:C->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:C. z IN w ==> z IN ring_carrier L` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:C->bool) SUBSET ring_carrier L` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:C ring`; `w:C->bool`; `n:C->bool`; `e:(C->bool)->A`;
    `a1:C`; `a2:C`; `a3:C`; `a4:C`; `a6:C`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:C ring`; `l:B ring`; `h:A->C`; `h':A->B`; `sg:C->B`;
    `w:C->bool`; `n:C->bool`; `v:B->bool`; `m:B->bool`; `e:(C->bool)->A`;
    `e':(B->bool)->A`; `c1:C`; `c2:C`; `c3:C`; `c4:C`; `c6:C`;
    `a1:C`; `a2:C`; `a3:C`; `a4:C`; `a6:C`; `ka:C#C#C#C`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `kb:B#B#B#B`]
   EC_GOOD_MODELS_VREDUCE_FIELD_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A#A#A#A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt")))) THEN
  SUBGOAL_THEN `ec_cov_inv k (gm:A#A#A#A) IN ec_covs k` ASSUME_TAC THENL
   [MATCH_MP_TAC EC_COVS_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ec_cov_mul k (ec_cov_inv k gm) (g0:A#A#A#A)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_COVS_MUL THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `p1:A`; `p2:A`; `p3:A`; `p4:A`; `p6:A`;
                   `ec_cov_inv k (gm:A#A#A#A)`; `g0:A#A#A#A`] EC_COV_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a1)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a2)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a3)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a4)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a6)`;
      `gm:A#A#A#A`] EC_COV_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:(C#C)option` THEN DISCH_TAC THEN
  REMOVE_THEN "pt" (MP_TAC o SPEC `P:(C#C)option`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `zp = ec_map (e:(C->bool)->A)
         (ec_vreduce L w n (ec_cov_point L (ka:C#C#C#C) P))` THEN
  SUBGOAL_THEN
   `(zp:(A#A)option) IN
    ec_points (k,(e:(C->bool)->A) (ring_coset (subring_generated L w) n a1),
                 e (ring_coset (subring_generated L w) n a2),
                 e (ring_coset (subring_generated L w) n a3),
                 e (ring_coset (subring_generated L w) n a4),
                 e (ring_coset (subring_generated L w) n a6))`
  ASSUME_TAC THENL
   [EXPAND_TAC "zp" THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated (L:C ring) w) n`; `k:A ring`;
      `e:(C->bool)->A`;
      `ring_coset (subring_generated (L:C ring) w) n a1`;
      `ring_coset (subring_generated (L:C ring) w) n a2`;
      `ring_coset (subring_generated (L:C ring) w) n a3`;
      `ring_coset (subring_generated (L:C ring) w) n a4`;
      `ring_coset (subring_generated (L:C ring) w) n a6`]
     EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ec_vreduce L w n (ec_cov_point L (ka:C#C#C#C) P)` o CONJUNCT1) THEN
    ASM_SIMP_TAC[EC_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`L:C ring`; `w:C->bool`; `n:C->bool`; `a1:C`; `a2:C`; `a3:C`; `a4:C`;
      `a6:C`] EC_VREDUCE_VALUATION_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `ec_cov_point L (ka:C#C#C#C) P` o CONJUNCT1) THEN
    ASM_SIMP_TAC[EC_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC EC_COV_POINT_IN_POINTS THEN
    MAP_EVERY EXISTS_TAC [`c1:C`; `c2:C`; `c3:C`; `c4:C`; `c6:C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p1:A`; `p2:A`; `p3:A`; `p4:A`; `p6:A`;
                 `ec_cov_inv k (gm:A#A#A#A)`; `g0:A#A#A#A`;
                 `ec_cov_point k (gm:A#A#A#A) zp`] EC_COV_POINT_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_COV_POINT_IN_POINTS THEN
    MAP_EVERY EXISTS_TAC
     [`(e:(C->bool)->A) (ring_coset (subring_generated L w) n a1)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a2)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a3)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a4)`;
      `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a6)`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_COV_POINT_INV THEN
  MAP_EVERY EXISTS_TAC
   [`(e:(C->bool)->A) (ring_coset (subring_generated L w) n a1)`;
    `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a2)`;
    `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a3)`;
    `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a4)`;
    `(e:(C->bool)->A) (ring_coset (subring_generated L w) n a6)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE PLACE OF A PAIR IS UNIQUE, for every model: two valuation rings v,    *)
(* v' of l over k at which the curve of invariant t has good models whose    *)
(* reductions, with the reduced subgroup, are isomorphic pairs over k (e,    *)
(* e' the residue isomorphisms, gma the change of variables), cut out the    *)
(* same place of the function field. The antecedent on the automorphisms sg  *)
(* is one direction of the stabilizer property of the model.                 *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE = prove
 (`!(k:A ring) (l:B ring) h t N ps C v m v' m'
    b1 b2 b3 b4 b6 kap d1 d2 d3 d4 d6 kap' e e' gma.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(N = 0) /\ ~(ring_char k divides N) /\
        ring_homomorphism (x0_function_field k N,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        C subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) C) /\
        C HAS_SIZE N /\
        (!sg. sg IN group_carrier
                     (galois_group
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k)),l) I) /\
              IMAGE (ec_map sg) C = C
              ==> !x. x IN ring_carrier (x0_function_field k N)
                      ==> sg (ps x) = ps x) /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        valuation_subring l v' /\
        maximal_ideal (subring_generated l v') m' /\
        IMAGE h (ring_carrier k) SUBSET v' /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        kap IN ec_covs l /\ ec_cov (ec_ofj l t) kap = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6)) /\
        d1 IN v' /\ d2 IN v' /\ d3 IN v' /\ d4 IN v' /\ d6 IN v' /\
        kap' IN ec_covs l /\ ec_cov (ec_ofj l t) kap' = (l,d1,d2,d3,d4,d6) /\
        ring_unit (subring_generated l v') (ec_disc (l,d1,d2,d3,d4,d6)) /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        ring_isomorphism (quotient_ring (subring_generated l v') m',k) e' /\
        (!c. c IN ring_carrier k
             ==> e' (ring_coset (subring_generated l v') m' (h c)) = c) /\
        gma IN ec_covs k /\
        ec_cov
         (k,e (ring_coset (subring_generated l v) m b1),
            e (ring_coset (subring_generated l v) m b2),
            e (ring_coset (subring_generated l v) m b3),
            e (ring_coset (subring_generated l v) m b4),
            e (ring_coset (subring_generated l v) m b6)) gma =
        (k,e' (ring_coset (subring_generated l v') m' d1),
           e' (ring_coset (subring_generated l v') m' d2),
           e' (ring_coset (subring_generated l v') m' d3),
           e' (ring_coset (subring_generated l v') m' d4),
           e' (ring_coset (subring_generated l v') m' d6)) /\
        IMAGE (\P. ec_cov_point k gma
                    (ec_map e (ec_vreduce l v m (ec_cov_point l kap P)))) C =
        IMAGE (\P. ec_map e' (ec_vreduce l v' m' (ec_cov_point l kap' P))) C
        ==> {x | x IN ring_carrier (x0_function_field k N) /\ ps x IN v} =
            {x | x IN ring_carrier (x0_function_field k N) /\ ps x IN v'}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `N:num`]
    EXISTS_EQUIVARIANT_TORSION_REDUCTION_OFJ_FORALL_PLACE_REDUCEHOM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `N:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `C:(B#B)option->bool`;
    `s:B->bool`] X0_MODEL_IMAGE_IN_TORSION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:B->bool) SUBSET ring_carrier l` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `t:B`] EC_OFJ_JINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_jinv (l:B ring,b1,b2,b3,b4,b6) = t /\
    ec_jinv (l:B ring,d1,d2,d3,d4,d6) = t`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                     `kap:B#B#B#B`] EC_COV_JINV_GEN);
      MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                     `kap':B#B#B#B`] EC_COV_JINV_GEN)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `j0 = ec_jinv
          (k:A ring,
           (e:(B->bool)->A) (ring_coset (subring_generated l v) m b1),
           e (ring_coset (subring_generated l v) m b2),
           e (ring_coset (subring_generated l v) m b3),
           e (ring_coset (subring_generated l v) m b4),
           e (ring_coset (subring_generated l v) m b6))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
    `gma:A#A#A#A`] EC_COV_JINV_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v':B->bool`; `m':B->bool`; `e':(B->bool)->A`;
    `d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v':B->bool`; `m':B->bool`;
    `e':(B->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`; `v:B->bool`;
    `m:B->bool`; `j0:A`] X0_MODEL_VALUATION_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `W = {y:B | y IN s /\ y IN v}` THEN
  ABBREV_TAC `n = {y:B | y IN s /\ y IN m}` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`; `v':B->bool`;
    `m':B->bool`; `j0:A`] X0_MODEL_VALUATION_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `W' = {y:B | y IN s /\ y IN v'}` THEN
  ABBREV_TAC `n' = {y:B | y IN s /\ y IN m'}` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN s ==> (x IN v <=> x IN W)) /\
    (!x:B. x IN n ==> x IN m) /\
    (!x:B. x IN s ==> (x IN v' <=> x IN W'))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["W"; "n"; "W'"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `h:A->B`; `t:B`; `j0:A`;
    `W:B->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `h:A->B`; `t:B`; `j0:A`;
    `W':B->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `h:A->B`; `t:B`; `j0:A`;
    `{y:B | y IN ring_carrier
                  (subfield_generated l
                    (t INSERT IMAGE (h:A->B) (ring_carrier k))) /\
            y IN W}`;
    `{y:B | y IN ring_carrier
                  (subfield_generated l
                    (t INSERT IMAGE (h:A->B) (ring_carrier k))) /\
            y IN W'}`] CURVE_SUBFIELD_ZERO_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?tu. tu IN group_carrier
                  (galois_group
                    (subfield_generated l
                      ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
                     subfield_generated l s) I) /\
          W':B->bool = IMAGE tu W`
  (X_CHOOSE_THEN `tu:B->B` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated (l:B ring) s`; `h:A->B`; `I:B->B`;
      `{y:B | y IN ring_carrier
                    (subfield_generated l
                      (t INSERT IMAGE (h:A->B) (ring_carrier k))) /\
              y IN W}`;
      `W:B->bool`] CURVE_GALOIS_ORBIT_FIBRE) THEN
    ASM_SIMP_TAC[I_O_ID; I_THM; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `W':B->bool` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `{y:B | y IN ring_carrier
                     (subfield_generated l
                       (t INSERT IMAGE (h:A->B) (ring_carrier k))) /\
               y IN W'} =
        {y | y IN ring_carrier
                   (subfield_generated l
                     (t INSERT IMAGE h (ring_carrier k))) /\
             y IN W}` THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated (l:B ring) s`; `tu:B->B`]
   GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
      subfield_generated l s) (I:B->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated (l:B ring) s`; `l:B ring`; `tu:B->B`]
   GALOIS_GROUP_EXTEND_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `ts:B->B`] GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (subfield_generated l s,l) (ts:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (l:B ring) s`; `l:B ring`; `l:B ring`; `I:B->B`;
      `ts:B->B`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (ts:B->B) ((h:A->B) c) = h c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `IMAGE (h:A->B) (ring_carrier k) SUBSET
      ring_carrier
       (subfield_generated l (t INSERT IMAGE h (ring_carrier k)))` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> (tu:B->B) x IN s` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tu:B->B`; `s:B->bool`; `x:B`] PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> ((ts:B->B) x IN v' <=> x IN W)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ts:B->B) x = tu x` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tu:B->B) x IN v' <=> tu x IN W'` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN EXPAND_TAC "W'" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[IN_IMAGE; UNWIND_THM1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN n ==> (ts:B->B) x IN m'` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN EXPAND_TAC "n" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `(x:B) IN m` THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MP_TAC(ISPECL [`l:B ring`; `v':B->bool`; `m':B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `(x:B) IN W` ASSUME_TAC THENL
     [EXPAND_TAC "W" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(ts:B->B) x IN v'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ring_inv l ((ts:B->B) x) = ts (ring_inv l x)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `ts:B->B`]
          FIELD_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `x:B`]
        RING_INV_SUBFIELD_GENERATED_FIELD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      CONV_TAC TAUT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (l:B ring) s`; `h:A->B`;
                 `W:B->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET W` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  REMOVE_THEN "R" (MP_TAC o SPECL
   [`j0:A`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
    `W:B->bool`; `n:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`q1:B`; `q2:B`; `q3:B`; `q4:B`; `q6:B`; `kappa:B#B#B#B`;
    `eR:(B->bool)->A`; `gmaR:A#A#A#A`;
    `theta:(B#B)option->(A#A)option`; `rho:(B->B)->A#A#A#A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `l:B ring`; `h:A->B`;
    `h:A->B`; `I:B->B`; `W:B->bool`; `n:B->bool`; `v:B->bool`; `m:B->bool`;
    `eR:(B->bool)->A`; `e:(B->bool)->A`;
    `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
    `q1:B`; `q2:B`; `q3:B`; `q4:B`; `q6:B`; `kappa:B#B#B#B`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `kap:B#B#B#B`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
    `gmaR:A#A#A#A`] EC_GOOD_MODELS_VREDUCE_FIELD_HOMOMORPHISM_COV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  REWRITE_TAC[EC_MAP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:A#A#A#A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rv")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `l:B ring`; `h:A->B`;
    `h:A->B`; `ts:B->B`; `W:B->bool`; `n:B->bool`; `v':B->bool`;
    `m':B->bool`; `eR:(B->bool)->A`; `e':(B->bool)->A`;
    `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
    `q1:B`; `q2:B`; `q3:B`; `q4:B`; `q6:B`; `kappa:B#B#B#B`;
    `d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`; `kap':B#B#B#B`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
    `gmaR:A#A#A#A`] EC_GOOD_MODELS_VREDUCE_FIELD_HOMOMORPHISM_COV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:A#A#A#A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rv'")))) THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (subfield_generated l s,c1:B,c2,c3,c4,c6)
        ==> ec_map (e:(B->bool)->A)
             (ec_vreduce l v m (ec_cov_point l kap P)) =
            ec_cov_point k (u1:A#A#A#A)
             ((theta:(B#B)option->(A#A)option) P)`
  (LABEL_TAC "tv") THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    REMOVE_THEN "rv" (MP_TAC o SPEC `P:(B#B)option`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (subfield_generated l s,c1:B,c2,c3,c4,c6)
        ==> ec_map (e':(B->bool)->A)
             (ec_vreduce l v' m' (ec_cov_point l kap' (ec_map ts P))) =
            ec_cov_point k (u2:A#A#A#A)
             ((theta:(B#B)option->(A#A)option) P)`
  (LABEL_TAC "tv'") THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    REMOVE_THEN "rv'" (MP_TAC o SPEC `P:(B#B)option`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "rv" (K ALL_TAC) THEN REMOVE_THEN "rv'" (K ALL_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    is_forall c &&
    (let b = snd(strip_forall c) in
     is_imp b && is_eq(rand b) &&
     (let lt = lhs(rand b) in
      is_comb lt && rator lt = `theta:(B#B)option->(A#A)option`)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
    `subfield_generated (l:B ring) s`; `l:B ring`; `c1:B`; `c2:B`; `c3:B`;
    `c4:B`; `c6:B`; `theta:(B#B)option->(A#A)option`;
    `C:(B#B)option->bool`; `N:num`] EC_REDUCTION_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_SUBFIELD_INCLUSION;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN C ==> P IN ec_points(subfield_generated l s,c1,c2,c3,c4,c6:B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(C:(B#B)option->bool) subgroup_of
      ec_group(subfield_generated l s,c1,c2,c3,c4,c6)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ec_points(subfield_generated l s,c1,c2,c3,c4,c6:B)
        ==> (theta:(B#B)option->(A#A)option) X IN
            ec_points
             (k,(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1),
                e (ring_coset (subring_generated l v) m b2),
                e (ring_coset (subring_generated l v) m b3),
                e (ring_coset (subring_generated l v) m b4),
                e (ring_coset (subring_generated l v) m b6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (ec_group (subfield_generated l s,c1:B,c2,c3,c4,c6),
        ec_group
         (k,(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1),
            e (ring_coset (subring_generated l v) m b2),
            e (ring_coset (subring_generated l v) m b3),
            e (ring_coset (subring_generated l v) m b4),
            e (ring_coset (subring_generated l v) m b6)))
       (theta:(B#B)option->(A#A)option)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group
                (subfield_generated l
                  ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
                 subfield_generated l s) I)
        ==> IMAGE (ec_map g) C SUBSET
            ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) N`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->B` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM] o
      MATCH_MP GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (l:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`; `g:B->B`; `N:num`] EC_MAP_FIXING_COEFFS_TORS) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(C:(B#B)option->bool) SUBSET
      ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) N` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated (l:B ring) s`; `inverse (tu:B->B)`]
   GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tu:B->B`; `s:B->bool`] PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN s ==> inverse (tu:B->B) x IN s` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`inverse (tu:B->B)`; `s:B->bool`; `x:B`]
      PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ec_points(subfield_generated l s,c1,c2,c3,c4,c6:B)
        ==> ec_map (inverse (tu:B->B)) P IN
            ec_points(subfield_generated l s,c1,c2,c3,c4,c6) /\
            ec_map (ts:B->B) (ec_map (inverse tu) P) = P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated (l:B ring) s`; `subfield_generated (l:B ring) s`;
        `inverse (tu:B->B)`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`]
       EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `P:(B#B)option` o CONJUNCT1) THEN
      ASM_SIMP_TAC[EC_GROUP];
      UNDISCH_TAC
       `(P:(B#B)option) IN
        ec_points(subfield_generated l s,c1,c2,c3,c4,c6)` THEN
      SPEC_TAC(`P:(B#B)option`,`P:(B#B)option`) THEN
      MATCH_MP_TAC option_INDUCT THEN
      REWRITE_TAC[ec_map; FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE o
        REWRITE_RULE[IN]) THEN
      REWRITE_TAC[ec_curve; option_INJ; PAIR_EQ] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `!x:B. x IN s ==> (ts:B->B) x = tu x`)) THEN
  SUBGOAL_THEN
   `!P. P IN C
        ==> ec_cov_point k gma
             (ec_map (e:(B->bool)->A)
               (ec_vreduce l v m (ec_cov_point l kap (P:(B#B)option)))) =
            ec_cov_point k (ec_cov_mul k u1 gma)
             ((theta:(B#B)option->(A#A)option) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
      `u1:A#A#A#A`; `gma:A#A#A#A`;
      `(theta:(B#B)option->(A#A)option) P`] EC_COV_POINT_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tv" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!P. P IN C
        ==> ec_map (e':(B->bool)->A)
             (ec_vreduce l v' m' (ec_cov_point l kap' (P:(B#B)option))) =
            ec_cov_point k (u2:A#A#A#A)
             ((theta:(B#B)option->(A#A)option)
               (ec_map (inverse (tu:B->B)) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    REMOVE_THEN "tv'"
     (MP_TAC o SPEC `ec_map (inverse (tu:B->B)) (P:(B#B)option)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tv'" (K ALL_TAC) THEN
  ABBREV_TAC
   `nu:A#A#A#A = ec_cov_mul k (ec_cov_mul k u1 gma) (ec_cov_inv k u2)` THEN
  SUBGOAL_THEN
   `ec_cov_mul k u1 (gma:A#A#A#A) IN ec_covs k /\
    ec_cov_inv k (u2:A#A#A#A) IN ec_covs k /\
    (nu:A#A#A#A) IN ec_covs k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN ASM_SIMP_TAC[EC_COVS_MUL; EC_COVS_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nu:A#A#A#A) IN
    ec_aut (k,(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1),
              e (ring_coset (subring_generated l v) m b2),
              e (ring_coset (subring_generated l v) m b3),
              e (ring_coset (subring_generated l v) m b4),
              e (ring_coset (subring_generated l v) m b6))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_EC_AUT_GEN] THEN EXPAND_TAC "nu" THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
      `ec_cov_mul k u1 (gma:A#A#A#A)`; `ec_cov_inv k (u2:A#A#A#A)`]
     EC_COV_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
      `u1:A#A#A#A`; `gma:A#A#A#A`] EC_COV_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
      `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
      `u2:A#A#A#A`] EC_COV_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (theta:(B#B)option->(A#A)option)
          (IMAGE (ec_map (inverse (tu:B->B))) C) =
    IMAGE (ec_cov_point k (nu:A#A#A#A)) (IMAGE theta C)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `IMAGE (ec_cov_point k (ec_cov_inv k (u2:A#A#A#A)))
            (IMAGE (\P. ec_map (e':(B->bool)->A)
                         (ec_vreduce l v' m' (ec_cov_point l kap' P)))
                   (C:(B#B)option->bool))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
      X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
        `u2:A#A#A#A`;
        `(theta:(B#B)option->(A#A)option)
          (ec_map (inverse (tu:B->B)) P)`] EC_COV_POINT_INV) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        let c = concl th in
        is_eq c &&
        (match lhs c with
           Comb(Comb(Const("IMAGE",_),Abs(_,_)),_) -> true
         | _ -> false))) THEN
      REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
      X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      EXPAND_TAC "nu" THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
        `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
        `ec_cov_mul k u1 (gma:A#A#A#A)`; `ec_cov_inv k (u2:A#A#A#A)`;
        `(theta:(B#B)option->(A#A)option) P`] EC_COV_POINT_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN {g | g IN group_carrier
                        (galois_group
                          (subfield_generated l
                            ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
                           subfield_generated l s) I) /\
                   IMAGE g W = W}
        ==> ?c. c IN ec_aut
                      (k,(e:(B->bool)->A)
                           (ring_coset (subring_generated l v) m b1),
                         e (ring_coset (subring_generated l v) m b2),
                         e (ring_coset (subring_generated l v) m b3),
                         e (ring_coset (subring_generated l v) m b4),
                         e (ring_coset (subring_generated l v) m b6)) /\
                !P. P IN ec_points(subfield_generated l s,c1,c2,c3,c4,c6)
                    ==> ec_cov_point k c
                         ((theta:(B#B)option->(A#A)option) P) =
                        theta(ec_map g P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    EXISTS_TAC `(rho:(B->B)->A#A#A#A) g` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `(e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`;
    `subfield_generated (l:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
    `c6:B`;
    `{g | g IN group_carrier
              (galois_group
                (subfield_generated l
                  ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
                 subfield_generated l s) I) /\
          IMAGE g W = W}`;
    `theta:(B#B)option->(A#A)option`; `C:(B#B)option->bool`]
   EC_REDUCTION_ORBIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `IMAGE (ec_cov_point k (nu:A#A#A#A))
                (IMAGE (theta:(B#B)option->(A#A)option) C)` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `nu:A#A#A#A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (g:B->B)) C =
    IMAGE (ec_map (inverse (tu:B->B))) (C:(B#B)option->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `theta:(B#B)option->(A#A)option`
      IMAGE_EQ_IMP_EQ_OF_INJECTIVE_ON) THEN
    EXISTS_TAC `ec_tors(subfield_generated l s,c1,c2,c3,c4,c6:B) N` THEN
    ASM_SIMP_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated (l:B ring) s`; `g:B->B`]
   GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:B->B`; `I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated (l:B ring) s`; `l:B ring`; `g:B->B`]
   GALOIS_GROUP_EXTEND_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(ts:B->B) o (gs:B->B) IN
    group_carrier
     (galois_group
       (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
        l) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group
        (subfield_generated l
          ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),l) (I:B->B)`;
      `ts:B->B`; `gs:B->B`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map ((ts:B->B) o (gs:B->B))) C = (C:(B#B)option->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_EC_MAP_COMPOSE] THEN
    SUBGOAL_THEN
     `IMAGE (ec_map (gs:B->B)) C =
      IMAGE (ec_map (g:B->B)) (C:(B#B)option->bool)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `P:(B#B)option` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`gs:B->B`; `g:B->B`; `subfield_generated (l:B ring) s`; `c1:B`;
        `c2:B`; `c3:B`; `c4:B`; `c6:B`] EC_MAP_EQ_ON_CURVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `(P:(B#B)option) IN
        ec_points(subfield_generated l s,c1,c2,c3,c4,c6)`
      MP_TAC THENL
       [ASM_SIMP_TAC[]; REWRITE_TAC[IN; EC_POINTS_IMP_CURVE]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:(B#B)option. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(ts:B->B) o (gs:B->B)` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:B->B` &&
    can (find_term (fun tm ->
      tm = `ps:(((1->num)->A)#((1->num)->A)->bool)->B`)) (concl th))) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (x0_function_field (k:A ring) N)
        ==> (ps:(((1->num)->A)#((1->num)->A)->bool)->B) x IN s`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (ps:(((1->num)->A)#((1->num)->A)->bool)->B)
            (ring_carrier (x0_function_field k N)) SUBSET s` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (x0_function_field (k:A ring) N)
        ==> (ts:B->B) (g ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x)) =
            ps x`
  (LABEL_TAC "stg") THENL
   [X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:B->B) ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) =
      gs (ps x)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_CASES_TAC `x IN ring_carrier (x0_function_field (k:A ring) N)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) x IN s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:B->B) ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) IN s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`g:B->B`; `s:B->bool`;
      `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) x`]
     PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "stg" (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
     [SYM(MATCH_MP th
       (ASSUME `x IN ring_carrier (x0_function_field (k:A ring) N)`))]) THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_THEN `IMAGE (g:B->B) W = W` (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN ASM_REWRITE_TAC[UNWIND_THM1]);;

the_interface := mg_x0moduli_red_saved_interface;;
type_invention_error := mg_x0moduli_red_saved_tie;;
