(* ========================================================================= *)
(* THE PLACE OF A PAIR EXISTS, in every model of the function field of       *)
(* X_0(M) inside an algebraically closed field l that is algebraic over      *)
(* k(t).                                                                     *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0moduli_base.ml: k and l                   *)
(* algebraically closed, h : k -> l, t in l transcendental over k, l         *)
(* algebraic over k(t), ps an embedding of the function field of X_0(M)      *)
(* over k with ps j = t, and D a cyclic subgroup of order M of the curve     *)
(* ec_ofj l t with ps (j(q^M)) the invariant of the quotient by D; the       *)
(* degree dedekind_psi M of the function field over the field of level 1 is  *)
(* an antecedent, as in FLT/mg_x0moduli_conj.ml.                             *)
(*                                                                           *)
(*  - X0_MODEL_GALOIS_TRANSITIVE: the automorphisms of l over k(t) permute   *)
(*    the cyclic subgroups of order M of ec_ofj l t transitively (the count  *)
(*    of the embeddings of the function field, as in the proof of            *)
(*    X0_MODEL_JINV_INJECTIVE).                                              *)
(*  - X0_MODEL_GOOD_MODEL_TRANSPORT: an automorphism G of l that fixes t     *)
(*    and induces an automorphism f of k carries a valuation ring v of l     *)
(*    with residue field k and a model of ec_ofj l t with good reduction at  *)
(*    v to the valuation ring G v with the image model, and the reduction    *)
(*    of the image of a point is the image under f of its reduction.         *)
(*  - X0_MODEL_PLACE_OF_PAIR_EXISTS: for a Weierstrass curve E0 over k with  *)
(*    discriminant not 0 and a cyclic subgroup H of order M of E0 there are  *)
(*    a valuation ring v of l over k that cuts out a place of the function   *)
(*    field, and a model of ec_ofj l t with good reduction at v, whose       *)
(*    reduction is E0 with H as the reduction of D.                          *)
(* Beside them: EC_GOOD_MODEL_REDUCTION_CYCLIC_SUBGROUPS (reduction is onto  *)
(* the cyclic subgroups of order M of the reduced curve) and                 *)
(* X0_MODEL_GOOD_MODEL_JINV (the residue of t is the invariant of the        *)
(* reduced curve).                                                           *)
(*                                                                           *)
(* The proof of the last: a place where j has the value j(E0) and the model  *)
(* of X0_MODEL_PLACE_GOOD_MODEL at it; the reduction is one to one on the    *)
(* cyclic subgroups of order M, of which both curves have dedekind_psi M,    *)
(* so some D1 reduces to H; D1 is the image of D under an automorphism sg    *)
(* of l over k(t), and the valuation ring is carried back along sg.          *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_x0moduli_point_trans_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_tower.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "Elliptic/veluquot.ml";;

let mg_x0moduli_point_trans_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (Elliptic/ecmorph.ml) The point maps of a map of the coordinates and of   *)
(* a change of variables take only the point at infinity to the point at     *)
(* infinity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_EQ_NONE = prove
 (`!(h:A->B) p. ec_map h p = NONE <=> p = NONE`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
              GSYM option_DISTINCT]);;

let EC_COV_POINT_EQ_NONE = prove
 (`!(f:A ring) u r s t p. ec_cov_point f (u,r,s,t) p = NONE <=> p = NONE`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
              option_DISTINCT; GSYM option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* (FLT/ecfullkvred.ml) Reduction is onto the cyclic subgroups of order      *)
(* M: for a model (b1,..,b6) of a curve (c1,..,c6) over an algebraically     *)
(* closed field l with coefficients in a valuation ring v and unit           *)
(* discriminant, a residue isomorphism e onto an algebraically closed field  *)
(* k, and M not in the maximal ideal, every cyclic subgroup of order M of    *)
(* the reduced curve is the reduction of a cyclic subgroup of order M. (The  *)
(* reduction is a homomorphism without kernel on the points killed by M      *)
(* (EC_VREDUCE_KERNEL_TORSION_TRIVIAL), so it is one to one on the cyclic    *)
(* subgroups of order M (EC_REDUCTION_CYCLIC_SUBGROUP), and both curves      *)
(* have dedekind_psi M of them.)                                             *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODEL_REDUCTION_CYCLIC_SUBGROUPS = prove
 (`!(k:A ring) (l:B ring) v m e c1 c2 c3 c4 c6 b1 b2 b3 b4 b6 u r s w M H.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        c1 IN ring_carrier l /\ c2 IN ring_carrier l /\
        c3 IN ring_carrier l /\ c4 IN ring_carrier l /\
        c6 IN ring_carrier l /\
        ~(ec_disc (l,c1,c2,c3,c4,c6) = ring_0 l) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        (u,r,s,w) IN ec_covs l /\
        ec_cov (l,c1,c2,c3,c4,c6) (u,r,s,w) = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6)) /\
        ~(ring_char k divides M) /\ ~(ring_of_num l M IN m) /\
        H subgroup_of
          ec_group (k,e (ring_coset (subring_generated l v) m b1),
                      e (ring_coset (subring_generated l v) m b2),
                      e (ring_coset (subring_generated l v) m b3),
                      e (ring_coset (subring_generated l v) m b4),
                      e (ring_coset (subring_generated l v) m b6)) /\
        cyclic_group
         (subgroup_generated
           (ec_group (k,e (ring_coset (subring_generated l v) m b1),
                       e (ring_coset (subring_generated l v) m b2),
                       e (ring_coset (subring_generated l v) m b3),
                       e (ring_coset (subring_generated l v) m b4),
                       e (ring_coset (subring_generated l v) m b6))) H) /\
        H HAS_SIZE M
        ==> ?D. D subgroup_of ec_group (l,c1,c2,c3,c4,c6) /\
                cyclic_group
                 (subgroup_generated (ec_group (l,c1,c2,c3,c4,c6)) D) /\
                D HAS_SIZE M /\
                IMAGE (\P. ec_map e
                            (ec_vreduce l v m (ec_cov_point l (u,r,s,w) P)))
                      D = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char (l:B ring) divides M)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num (l:B ring) M IN m)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
   EC_GOOD_MODEL_REDUCTION_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`a1 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `a2 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `a3 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `a4 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `a6 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`] THEN
  ABBREV_TAC
   `red = \P. ec_map (e:(B->bool)->A)
                (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P))` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (l:B ring,c1,c2,c3,c4,c6),ec_group (l,b1,b2,b3,b4,b6))
     (ec_cov_point l (u,r,s,w))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                   `u:B`; `r:B`; `s:B`; `w:B`] EC_COV_GROUP_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(u:B,r:B,s:B,w:B) IN ec_covs l` THEN
      ASM_REWRITE_TAC[IN_EC_COVS] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (l:B ring,c1,c2,c3,c4,c6),ec_group (k:A ring,a1,a2,a3,a4,a6))
     (red:(B#B)option->(A#A)option)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group (l:B ring,c1,c2,c3,c4,c6)`;
      `ec_group (l:B ring,b1,b2,b3,b4,b6)`;
      `ec_group (k:A ring,a1,a2,a3,a4,a6)`;
      `ec_cov_point (l:B ring) (u,r,s,w)`;
      `\P. ec_map (e:(B->bool)->A) (ec_vreduce (l:B ring) v m P)`]
     GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "red" THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ec_tors (l:B ring,c1,c2,c3,c4,c6) M /\
        (red:(B#B)option->(A#A)option) P = NONE
        ==> P = NONE`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN EXPAND_TAC "red" THEN
    REWRITE_TAC[EC_MAP_EQ_NONE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
      `b6:B`; `M:num`; `ec_cov_point (l:B ring) (u,r,s,w) (P:(B#B)option)`]
     EC_VREDUCE_KERNEL_TORSION_TRIVIAL) THEN
    ASM_REWRITE_TAC[EC_COV_POINT_EQ_NONE] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(P:(B#B)option) IN ec_tors (l:B ring,c1,c2,c3,c4,c6) M` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(P:(B#B)option) IN ec_points (l:B ring,c1,c2,c3,c4,c6)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN] THEN
      ASM_SIMP_TAC[EC_POINTS_NONSINGULAR; ec_nonsingular];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:(B#B)option) IN group_carrier (ec_group (l:B ring,c1,c2,c3,c4,c6))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ec_group (l:B ring,c1,c2,c3,c4,c6)`;
      `ec_group (l:B ring,b1,b2,b3,b4,b6)`;
      `ec_cov_point (l:B ring) (u,r,s,w)`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`P:(B#B)option`; `M:num`]) THEN
    ASM_REWRITE_TAC[ec_cov_point] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    MP_TAC(ISPECL
     [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `(u:B,r:B,s:B,w:B)`;
      `P:(B#B)option`] EC_COV_POINT_IN_POINTS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!D. D subgroup_of ec_group (l:B ring,c1,c2,c3,c4,c6) /\ D HAS_SIZE M
        ==> D SUBSET ec_tors (l,c1,c2,c3,c4,c6) M`
  (LABEL_TAC "tors") THENL
   [X_GEN_TAC `D:(B#B)option->bool` THEN REWRITE_TAC[HAS_SIZE] THEN
    STRIP_TAC THEN REWRITE_TAC[SUBSET; ec_tors; IN_ELIM_THM] THEN
    X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:(B#B)option) IN group_carrier (ec_group (l:B ring,c1,c2,c3,c4,c6))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(D:(B#B)option->bool) subgroup_of ec_group (l,c1,c2,c3,c4,c6)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
      UNDISCH_TAC
       `(P:(B#B)option) IN
        group_carrier (ec_group (l:B ring,c1,c2,c3,c4,c6))` THEN
      ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN];
      MP_TAC(ISPECL
       [`subgroup_generated (ec_group (l:B ring,c1,c2,c3,c4,c6)) D`;
        `P:(B#B)option`] GROUP_POW_GROUP_ORDER) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_POW_SUBGROUP_GENERATED;
                   CONJUNCT2 SUBGROUP_GENERATED; EC_GROUP]];
    ALL_TAC] THEN
  ABBREV_TAC
   `cycl = {D:(B#B)option->bool |
            D subgroup_of ec_group (l:B ring,c1,c2,c3,c4,c6) /\
            cyclic_group
             (subgroup_generated (ec_group (l,c1,c2,c3,c4,c6)) D) /\
            D HAS_SIZE M}` THEN
  ABBREV_TAC
   `cyck = {H:(A#A)option->bool |
            H subgroup_of ec_group (k:A ring,a1,a2,a3,a4,a6) /\
            cyclic_group
             (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6)) H) /\
            H HAS_SIZE M}` THEN
  SUBGOAL_THEN
   `FINITE (cycl:((B#B)option->bool)->bool) /\ CARD cycl = dedekind_psi M /\
    FINITE (cyck:((A#A)option->bool)->bool) /\ CARD cyck = dedekind_psi M`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cycl"; "cyck"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EC_FINITE_CYCLIC_SUBGROUPS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_FINITE_CYCLIC_SUBGROUPS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!D. D IN cycl
        ==> IMAGE (red:(B#B)option->(A#A)option) D IN cyck /\
            D SUBSET ec_tors (l:B ring,c1,c2,c3,c4,c6) M /\
            (!x y. x IN ec_tors (l,c1,c2,c3,c4,c6) M /\
                   y IN ec_tors (l,c1,c2,c3,c4,c6) M /\
                   red x = red y
                   ==> x = y)`
  (LABEL_TAC "perD") THENL
   [X_GEN_TAC `D:(B#B)option->bool` THEN
    MAP_EVERY EXPAND_TAC ["cycl"; "cyck"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [REMOVE_THEN "tors" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `l:B ring`;
      `l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `red:(B#B)option->(A#A)option`; `D:(B#B)option->bool`; `M:num`]
     EC_REDUCTION_CYCLIC_SUBGROUP) THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_I] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\D. IMAGE (red:(B#B)option->(A#A)option) D) cycl = cyck`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN
      DISCH_THEN(fun th ->
        USE_THEN "perD" (fun pd -> REWRITE_TAC[MATCH_MP pd th]));
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `CARD (cycl:((B#B)option->bool)->bool)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`D1:(B#B)option->bool`; `D2:(B#B)option->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "perD" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(D1:(B#B)option->bool) IN cycl`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(D2:(B#B)option->bool) IN cycl`))) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`red:(B#B)option->(A#A)option`;
      `ec_tors (l:B ring,c1,c2,c3,c4,c6) M`;
      `D1:(B#B)option->bool`; `D2:(B#B)option->bool`]
     IMAGE_EQ_IMP_EQ_OF_INJECTIVE_ON) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `H:(A#A)option->bool`) THEN
  MAP_EVERY EXPAND_TAC ["cyck"; "cycl"] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(B#B)option->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `D:(B#B)option->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE MODEL.                                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Transitivity: in the model, with the degree dedekind_psi M, every cyclic  *)
(* subgroup of order M of ec_ofj l t is the image of D under an              *)
(* automorphism of l over the field generated by t and the constants. (The   *)
(* dedekind_psi M embeddings of the function field over ps on the field      *)
(* generated by j and the constants have different values at j(q^M), each    *)
(* the invariant modulo a conjugate of D; so D has at least dedekind_psi M   *)
(* conjugates, and there are dedekind_psi M cyclic subgroups of order M.)    *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_GALOIS_TRANSITIVE = prove
 (`!(k:A ring) (l:B ring) h t M ps D a1 a2 a3 a4 a6.
        algebraically_closed_field k /\ ~(ring_of_num k M = ring_0 k) /\
        algebraically_closed_field l /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        a1 IN ring_carrier l /\ a2 IN ring_carrier l /\
        a3 IN ring_carrier l /\ a4 IN ring_carrier l /\
        a6 IN ring_carrier l /\
        ~(ec_disc (l,a1,a2,a3,a4,a6) = ring_0 l) /\
        ec_ofj l t = (l,a1,a2,a3,a4,a6) /\
        D subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
        cyclic_group (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) D) /\
        D HAS_SIZE M /\
        ps (laurent_qexpand k M (modular_jq k)) =
        ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) D) /\
        extension_degree (x0_function_field k 1,x0_function_field k M) I =
        dedekind_psi M
        ==> !H. H subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
                cyclic_group
                 (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) H) /\
                H HAS_SIZE M
                ==> ?sg. sg IN group_carrier
                                (galois_group
                                  (subfield_generated l
                                    (t INSERT IMAGE h (ring_carrier k)),l)
                                  I) /\
                         IMAGE (ec_map sg) D = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k:A ring) 0 = ring_0 k)` THEN
    REWRITE_TAC[ring_of_num];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (l:B ring) divides M)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
      SIMP_TAC[field_extension];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN
    ring_carrier
     (subfield_generated (x0_function_field k M)
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))) /\
    (!c. c IN ring_carrier k
         ==> laurent_const k c IN
             ring_carrier
              (subfield_generated (x0_function_field k M)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD; IN_INSERT; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `G = ec_group (l:B ring,a1:B,a2:B,a3:B,a4:B,a6:B)` THEN
  SUBGOAL_THEN `(D:(B#B)option->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Cyc = {H:(B#B)option->bool |
           H subgroup_of G /\ cyclic_group (subgroup_generated G H) /\
           H HAS_SIZE M}` THEN
  SUBGOAL_THEN
   `FINITE (Cyc:((B#B)option->bool)->bool) /\ CARD Cyc = dedekind_psi M`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Cyc"; "G"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_FINITE_CYCLIC_SUBGROUPS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0_MODEL_EMBEDDINGS_HAS_SIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Emb = ring_homomorphism_extensions
           (subfield_generated (x0_function_field (k:A ring) M)
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
            x0_function_field k M,l:B ring) (I,ps)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE]) THEN
  ABBREV_TAC
   `Orb = IMAGE (\sg:B->B. IMAGE (ec_map sg) (D:(B#B)option->bool))
                (group_carrier
                  (galois_group
                    (subfield_generated l
                      (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I))` THEN
  SUBGOAL_THEN `(Orb:((B#B)option->bool)->bool) SUBSET Cyc` ASSUME_TAC THENL
   [EXPAND_TAC "Orb" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `sg:B->B`; `a1:B`; `a2:B`;
      `a3:B`; `a4:B`; `a6:B`] X0_MODEL_GALOIS_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "Cyc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:((B#B)option)group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Orb:((B#B)option->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `Cyc:((B#B)option->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph. ph IN Emb
         ==> ph (laurent_qexpand (k:A ring) M (modular_jq k)) IN
             IMAGE (\H. ec_jinv (ec_velu (l:B ring,a1,a2,a3,a4,a6) H))
                   Orb`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL X0_MODEL_EMBEDDING_CONJUGATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `sg:B->B`; `a1:B`; `a2:B`;
      `a3:B`; `a4:B`; `a6:B`] X0_MODEL_GALOIS_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `IMAGE (ec_map (sg:B->B)) (D:(B#B)option->bool)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULAR_JQN_IN_X0_FUNCTION_FIELD];
      EXPAND_TAC "Orb" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph1 ph2.
        ph1 IN Emb /\ ph2 IN Emb /\
        ph1 (laurent_qexpand (k:A ring) M (modular_jq k)) =
        (ph2 (laurent_qexpand k M (modular_jq k)):B)
        ==> ph1 = ph2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "Emb" THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; I_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier (x0_function_field (k:A ring) M)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X0_FUNCTION_FIELD_HOM_EXT THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Orb:((B#B)option->bool)->bool) = Cyc` MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= n /\ n <= a ==> a = n`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`Orb:((B#B)option->bool)->bool`; `Cyc:((B#B)option->bool)->bool`]
       CARD_SUBSET) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS
     `CARD (IMAGE (\H. ec_jinv (ec_velu (l:B ring,a1,a2,a3,a4,a6) H))
                  (Orb:((B#B)option->bool)->bool))` THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[]] THEN
    TRANS_TAC LE_TRANS
     `CARD (IMAGE (\ph. (ph (laurent_qexpand (k:A ring) M (modular_jq k)):B))
                  Emb)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `CARD (IMAGE (\ph. (ph (laurent_qexpand (k:A ring) M
                                 (modular_jq k)):B)) Emb) = CARD Emb`
      SUBST1_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[LE_REFL]];
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["Orb"; "Cyc"] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `H:(B#B)option->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `H:(B#B)option->bool`) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Transport of a good model along an automorphism: let G be an automorphism *)
(* of l with G t = t that induces the automorphism f of k (G (h c) =         *)
(* h (f c)), v a valuation ring of l over k with maximal ideal m (t - h j0   *)
(* in m) and residue isomorphism e onto k, and (b1,..,b6) a model of         *)
(* ec_ofj l t (by the change of variables (u,r,s,w)) with coefficients in v  *)
(* and unit discriminant. Then G v is a valuation ring over k with maximal   *)
(* ideal G m, the image model is a model of ec_ofj l t with good reduction   *)
(* at G v, and for a residue isomorphism e' of G v the reduction of G x is   *)
(* f of the reduction of x, on elements of v and on points of the curve.     *)
(* (EC_VREDUCE_FIELD_HOMOMORPHISM of FLT/mg_x0moduli_red.ml for G, the       *)
(* constants of the target embedded by h o f.)                               *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_GOOD_MODEL_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) h t G f v m e j0 b1 b2 b3 b4 b6 u r s w.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ring_automorphism l G /\ ring_automorphism k f /\
        (!c. c IN ring_carrier k ==> G (h c) = h (f c)) /\ G t = t /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        j0 IN ring_carrier k /\ ring_sub l t (h j0) IN m /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        (u,r,s,w) IN ec_covs l /\
        ec_cov (ec_ofj l t) (u,r,s,w) = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
        ==> valuation_subring l (IMAGE G v) /\
            maximal_ideal (subring_generated l (IMAGE G v)) (IMAGE G m) /\
            IMAGE h (ring_carrier k) SUBSET IMAGE G v /\
            ring_sub l t (h (f j0)) IN IMAGE G m /\
            (G u,G r,G s,G w) IN ec_covs l /\
            ec_cov (ec_ofj l t) (G u,G r,G s,G w) =
            (l,G b1,G b2,G b3,G b4,G b6) /\
            ring_unit (subring_generated l (IMAGE G v))
             (ec_disc (l,G b1,G b2,G b3,G b4,G b6)) /\
            ?e'. ring_isomorphism
                  (quotient_ring (subring_generated l (IMAGE G v))
                                 (IMAGE G m),k) e' /\
                 (!c. c IN ring_carrier k
                      ==> e' (ring_coset (subring_generated l (IMAGE G v))
                                         (IMAGE G m) (h c)) = c) /\
                 (!x. x IN v
                      ==> e' (ring_coset (subring_generated l (IMAGE G v))
                                         (IMAGE G m) (G x)) =
                          f (e (ring_coset (subring_generated l v) m x))) /\
                 (!P. P IN group_carrier (ec_group (ec_ofj l t))
                      ==> ec_map e'
                           (ec_vreduce l (IMAGE G v) (IMAGE G m)
                             (ec_cov_point l (G u,G r,G s,G w)
                               (ec_map G P))) =
                          ec_map f
                           (ec_map e
                             (ec_vreduce l v m
                               (ec_cov_point l (u,r,s,w) P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?G' f'. ring_isomorphisms (l:B ring,l) (G:B->B,G') /\
            ring_isomorphisms (k:A ring,k) (f:A->A,f')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (l:B ring) G` THEN
    UNDISCH_TAC `ring_automorphism (k:A ring) f` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (l:B ring,l) (G:B->B) /\
    ring_isomorphism (k:A ring,k) (f:A->A) /\
    ring_isomorphism (k:A ring,k) (f':A->A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM ring_automorphism];
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      MATCH_MP_TAC RING_ISOMORPHISMS_IMP_ISOMORPHISM_ALT THEN
      EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l:B ring,l) (G:B->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ASSUME `ring_isomorphisms (l:B ring,l) (G:B->B,G')`) THEN
  REWRITE_TAC[ring_isomorphisms] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ring_isomorphisms (k:A ring,k) (f:A->A,f')`) THEN
  REWRITE_TAC[ring_isomorphisms] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier l ==> (G:B->B) x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> (G':B->B) x IN ring_carrier l) /\
    (!c. c IN ring_carrier k ==> (f:A->A) c IN ring_carrier k) /\
    (!c. c IN ring_carrier k ==> (f':A->A) c IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `l:B ring`; EXISTS_TAC `l:B ring`;
      EXISTS_TAC `k:A ring`; EXISTS_TAC `k:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,l:B ring) h /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
      SIMP_TAC[field_extension; ring_monomorphism];
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z:B. z IN v ==> z IN ring_carrier l) /\ (!z:B. z IN m ==> z IN v) /\
    (!z:B. z IN m ==> z IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
    UNDISCH_TAC `(m:B->bool) SUBSET v` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (G:B->B) v = {x | x IN ring_carrier l /\ (G':B->B) x IN v} /\
    IMAGE G m = {x | x IN ring_carrier l /\ G' x IN m}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
      STRIP_TAC THEN EXISTS_TAC `(G':B->B) y` THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
      STRIP_TAC THEN EXISTS_TAC `(G':B->B) y` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `v' = {x:B | x IN ring_carrier l /\ (G':B->B) x IN v}` THEN
  ABBREV_TAC `m' = {x:B | x IN ring_carrier l /\ (G':B->B) x IN m}` THEN
  SUBGOAL_THEN `field_extension (l:B ring,l) (G':B->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; ring_monomorphism] THEN
    UNDISCH_TAC `!y. y IN ring_carrier l ==> (G:B->B) (G' y) = y` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':B->B`; `l:B ring`; `l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==> (G':B->B) ((h:A->B) c) = h ((f':A->A) c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c = G (h ((f':A->A) c))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET v'` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
    DISCH_TAC THEN EXPAND_TAC "v'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k:A ring,l:B ring) h t` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G':B->B) t = t` ASSUME_TAC THENL
   [SUBGOAL_THEN `(G':B->B) t = G' ((G:B->B) t)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l t ((h:A->B) ((f:A->A) j0)) IN m'` ASSUME_TAC THENL
   [EXPAND_TAC "m'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(G':B->B) (ring_sub l t (h ((f:A->A) j0))) = ring_sub l t (h j0)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `G':B->B`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`t:B`; `(h:A->B) ((f:A->A) j0)`]) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier l ==> ((G:B->B) x IN v' <=> x IN v)) /\
    (!x. x IN ring_carrier l ==> (G x IN m' <=> x IN m))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["v'"; "m'"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((h:A->B) o (f:A->A)) (ring_carrier k) SUBSET v' /\
    (!x. x IN m ==> (G:B->B) x IN m')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN X_GEN_TAC `c:A` THEN
      DISCH_TAC THEN
      UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v'` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `v':B->bool`; `m':B->bool`;
    `(f:A->A) j0`] X0_MODEL_VALUATION_RESIDUE_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ez:(B->bool)->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `ef = (f':A->A) o (ez:(B->bool)->A)` THEN
  SUBGOAL_THEN
   `ring_isomorphism (quotient_ring (subring_generated l v') m',k:A ring)
                     (ef:(B->bool)->A) /\
    ring_isomorphism (quotient_ring (subring_generated l v') m',k)
                     ((f:A->A) o ef)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "ef" THEN MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> (ef:(B->bool)->A)
             (ring_coset (subring_generated l v') m'
               ((h:A->B) ((f:A->A) c))) = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXPAND_TAC "ef" THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `(h:A->B) o (f:A->A)`;
    `G:B->B`; `v:B->bool`; `m:B->bool`; `v':B->bool`; `m':B->bool`;
    `e:(B->bool)->A`; `ef:(B->bool)->A`] EC_VREDUCE_FIELD_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((t:B) = ring_0 l) /\ ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
      TRANSCENDENTAL_OVER_NOT_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1728` th)) THEN
    REWRITE_TAC[ring_of_num] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `G:B->B`; `t:B`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:B` (X_CHOOSE_THEN `a2:B` (X_CHOOSE_THEN `a3:B`
   (X_CHOOSE_THEN `a4:B` (X_CHOOSE_THEN `a6:B` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `(G:B->B) a1 = a1 /\ G a2 = a2 /\ G a3 = a3 /\ G a4 = a4 /\ G a6 = a6`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_ofj (l:B ring) ((G:B->B) t) = (l,G a1,G a2,G a3,G a4,G a6)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN `ec_ofj (l:B ring) t = (l,a1,a2,a3,a4,a6)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `l:B ring`; `G:B->B`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
    `u:B`; `r:B`; `s:B`; `w:B`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
    EC_COV_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `l:B ring`; `G:B->B`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
      `b6:B`] EC_DISC_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `v':B->bool`; `m':B->bool`;
      `(G:B->B) (ec_disc (l,b1,b2,b3,b4,b6))`] TWS_VAL_UNIT_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `v:B->bool`; `m:B->bool`;
      `ec_disc (l:B ring,b1,b2,b3,b4,b6)`] TWS_VAL_UNIT_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(f:A->A) o (ef:(B->bool)->A)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `(ef:(B->bool)->A)
       (ring_coset (subring_generated l v') m' ((h:A->B) c)) = (f':A->A) c`
    SUBST1_TAC THENL
     [EXPAND_TAC "ef" THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:(B#B)option) IN ec_points (l:B ring,a1,a2,a3,a4,a6)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(P:(B#B)option) IN
        group_carrier (ec_group (l:B ring,a1,a2,a3,a4,a6))` THEN
      ASM_SIMP_TAC[EC_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `l:B ring`; `G:B->B`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
      `a6:B`; `u:B`; `r:B`; `s:B`; `w:B`; `P:(B#B)option`]
     EC_MAP_COV_POINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] THEN
    MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    MP_TAC(ISPECL
     [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `(u:B,r:B,s:B,w:B)`;
      `P:(B#B)option`] EC_COV_POINT_IN_POINTS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN]]);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the reduction: for a model of ec_ofj l t with good       *)
(* reduction at a valuation ring v of l over k, t lies in v and its residue  *)
(* is the invariant of the reduced curve.                                    *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_GOOD_MODEL_JINV = prove
 (`!(k:A ring) (l:B ring) h t v m e b1 b2 b3 b4 b6 kap.
        field k /\ field l /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        kap IN ec_covs l /\
        ec_cov (ec_ofj l t) kap = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6))
        ==> t IN v /\
            ec_jinv (k,e (ring_coset (subring_generated l v) m b1),
                       e (ring_coset (subring_generated l v) m b2),
                       e (ring_coset (subring_generated l v) m b3),
                       e (ring_coset (subring_generated l v) m b4),
                       e (ring_coset (subring_generated l v) m b6)) IN
            ring_carrier k /\
            ring_sub l t
             (h (ec_jinv (k,e (ring_coset (subring_generated l v) m b1),
                           e (ring_coset (subring_generated l v) m b2),
                           e (ring_coset (subring_generated l v) m b3),
                           e (ring_coset (subring_generated l v) m b4),
                           e (ring_coset (subring_generated l v) m b6)))) IN
            m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  SUBGOAL_THEN `ec_jinv (l:B ring,b1,b2,b3,b4,b6) = t` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`; `kap:B#B#B#B`]
     EC_COV_JINV_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `t:B`] EC_OFJ_JINV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE PLACE OF A PAIR EXISTS: in the model, with the degree dedekind_psi M, *)
(* for a Weierstrass curve (a1,..,a6) over k with discriminant not 0 and a   *)
(* cyclic subgroup H of order M of it there are a valuation ring v of l      *)
(* over k with residue isomorphism e onto k and a model of ec_ofj l t with   *)
(* coefficients in v and unit discriminant whose reduction is (a1,..,a6),    *)
(* with H as the reduction of the subgroup D of the model.                   *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_OF_PAIR_EXISTS = prove
 (`!(k:A ring) (l:B ring) h t M ps D a1 a2 a3 a4 a6 H.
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
        H HAS_SIZE M
        ==> ?v m e b1 b2 b3 b4 b6 kap.
              valuation_subring l v /\
              maximal_ideal (subring_generated l v) m /\
              IMAGE h (ring_carrier k) SUBSET v /\
              ring_isomorphism
               (quotient_ring (subring_generated l v) m,k) e /\
              (!c. c IN ring_carrier k
                   ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
              b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
              kap IN ec_covs l /\
              ec_cov (ec_ofj l t) kap = (l,b1,b2,b3,b4,b6) /\
              ring_unit (subring_generated l v)
               (ec_disc (l,b1,b2,b3,b4,b6)) /\
              e (ring_coset (subring_generated l v) m b1) = a1 /\
              e (ring_coset (subring_generated l v) m b2) = a2 /\
              e (ring_coset (subring_generated l v) m b3) = a3 /\
              e (ring_coset (subring_generated l v) m b4) = a4 /\
              e (ring_coset (subring_generated l v) m b6) = a6 /\
              IMAGE (\P. ec_map e
                          (ec_vreduce l v m (ec_cov_point l kap P))) D = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) M = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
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
  SUBGOAL_THEN `~(ec_disc (l:B ring,c1,c2,c3,c4,c6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `t:B`] EC_OFJ_DISC_UNIT) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group
                  (subfield_generated l
                    (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I)
         ==> ((!x. x IN ring_carrier (x0_function_field (k:A ring) M)
                   ==> sg ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) =
                       ps x) <=>
              IMAGE (ec_map sg) (D:(B#B)option->bool) = D)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
      `sg:B->B`] X0_FUNCTION_FIELD_TORSION_MODEL_STABILIZER_OF_DEGREE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `j0 = ec_jinv (k:A ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN `(j0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "j0" THEN
    REWRITE_TAC[ec_jinv; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) M`; `laurent_const (k:A ring)`;
    `modular_jq (k:A ring)`; `j0:A`] CURVE_PLACE_EXISTS_ORD_POS_SUB_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC X0_FUNCTION_FIELD_FINITE_OVER_JQ THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC X0_FUNCTION_FIELD_SEPARABLE_OVER_JQ THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN w0 /\
    curve_eval (k,x0_function_field k M) (laurent_const k) w0
               (modular_jq k) = j0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) M`;
      `laurent_const (k:A ring)`;
      `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `modular_jq (k:A ring)`; `j0:A`] CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED;
                 MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `transcendental_over (k:A ring,x0_function_field k M) (laurent_const k)
                          (modular_jq k)` THEN
    ASM_REWRITE_TAC[transcendental_over] THEN
    MATCH_MP_TAC(TAUT `q ==> ~(p /\ ~q)`) THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] X0_MODEL_PLACE_GOOD_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:B->bool` (X_CHOOSE_THEN `m0:B->bool`
   (X_CHOOSE_THEN `e0:(B->bool)->A` MP_TAC))) THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `kap:B#B#B#B`;
    `H0:(A#A)option->bool`] THEN
  STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  SUBGOAL_THEN `?u r s w:B. (kap:B#B#B#B) = (u,r,s,w)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (l:B ring) M IN m0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v0:B->bool`; `m0:B->bool`;
      `e0:(B->bool)->A`; `ring_of_num (k:A ring) M`]
     VALUATION_RESIDUE_CONSTANT_NOT_IN_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (k:A ring,l:B ring) h`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v0:B->bool`; `m0:B->bool`; `e0:(B->bool)->A`;
    `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `w:B`;
    `M:num`; `H:(A#A)option->bool`]
   EC_GOOD_MODEL_REDUCTION_CYCLIC_SUBGROUPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D1:(B#B)option->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] X0_MODEL_GALOIS_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `D1:(B#B)option->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `inverse (sg:B->B)`] GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `inverse (sg:B->B)`;
    `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] X0_MODEL_GALOIS_CURVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `v0:B->bool`; `m0:B->bool`;
    `e0:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `(u:B,r:B,s:B,w:B)`] X0_MODEL_GOOD_MODEL_JINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `inverse (sg:B->B)`; `I:A->A`;
    `v0:B->bool`; `m0:B->bool`; `e0:(B->bool)->A`; `j0:A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `w:B`]
   X0_MODEL_GOOD_MODEL_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[I_THM; EC_MAP_ID] THEN STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (inverse (sg:B->B)) v0`; `IMAGE (inverse (sg:B->B)) m0`;
    `e':(B->bool)->A`; `inverse (sg:B->B) b1`; `inverse (sg:B->B) b2`;
    `inverse (sg:B->B) b3`; `inverse (sg:B->B) b4`; `inverse (sg:B->B) b6`;
    `(inverse (sg:B->B) u,inverse sg r,inverse sg s,inverse sg w)`] THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  SUBGOAL_THEN
   `D = IMAGE (ec_map (inverse (sg:B->B))) (D1:(B#B)option->bool)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `IMAGE (ec_map (sg:B->B)) (D:(B#B)option->bool) = D1` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IMAGE_EC_MAP_COMPOSE] THEN
    MP_TAC(ISPECL [`sg:B->B`; `ring_carrier (l:B ring)`]
      PERMUTES_INVERSES_o) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; EC_MAP_ID_IMAGE]);
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    fst(dest_var(rhs(concl th))) = "H")) THEN
  MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN FIRST_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC
   `(D1:(B#B)option->bool) subgroup_of ec_group (l:B ring,c1,c2,c3,c4,c6)` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := mg_x0moduli_point_trans_saved_interface;;
type_invention_error := mg_x0moduli_point_trans_saved_tie;;
