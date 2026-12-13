(* ========================================================================= *)
(* The curve with transcendental j over K(j), K algebraically closed and M   *)
(* invertible in K: the embedding of the q-expansion function field of       *)
(* Gamma_H(M) for the trivial H (it is Gamma_1(M)) into an algebraic closure *)
(* of K(j), with the point P0 of exact order M: an automorphism fixes the    *)
(* embedding if and only if it carries P0 to P0 or -P0, and the pullback by  *)
(* gm in Gamma_0(M) of a diamond action on the function field corresponds    *)
(* to an automorphism carrying P0 to a P0, a the upper left entry of gm.     *)
(*                                                                           *)
(* The proof repeats that of FLT/mg_mod_embed.ml for all multiples           *)
(* n P0, n prime to M: for each of them an element of the function field     *)
(* whose image under the embedding is the x-coordinate of n P0, and the      *)
(* pullbacks permute these elements. The count of that file is an equality,  *)
(* so every embedding that sends j to the j-invariant is a conjugate of the  *)
(* chosen one; applied to the embedding composed with a pullback this gives  *)
(* the automorphism, and comparing x-coordinates gives its action on P0 up   *)
(* to a sign, which an automorphism carrying P0 to -P0 repairs.              *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_mod_embed.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateslots.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_field_x0.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_nebentypus.ml";;
type_invention_error := false;;
needs "FLT/mf_gammahhecke.ml";;
type_invention_error := false;;
needs "FLT/mf_eisgn.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma1eisint.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/integralextend.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_hauptmodul.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_levelfraction.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeorbit.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/holomorphic_monicrel.ml";;
type_invention_error := false;;
needs "FLT/uhp_monicrel.ml";;
type_invention_error := false;;
needs "FLT/mf_levelfracstable.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_hextheta.ml";;
type_invention_error := false;;
needs "FLT/mf_hextheta2.ml";;
type_invention_error := false;;
needs "FLT/mf_levelonesmall.ml";;
type_invention_error := false;;
needs "FLT/mf_ratslash.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/algclosedautomorphism.ml";;
type_invention_error := false;;
needs "FLT/mf_twistflat.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_xhqexpratio.ml";;
type_invention_error := false;;
needs "FLT/jonehecke_comm.ml";;
type_invention_error := false;;
needs "FLT/jonediamondaut.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj2.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_frickesum.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_dazlevel.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_dia_sep.ml";;

let mg_mod_embed_h_saved_interface = !the_interface;;
let mg_mod_embed_h_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The count with equality. For two maps p, q on a set s, the image of p     *)
(* inside a finite set u, q constant on the fibres of p and onto a finite    *)
(* set t with CARD u <= CARD t: the image of p is u and p is constant on     *)
(* the fibres of q.                                                          *)
(* ------------------------------------------------------------------------- *)

let CARD_FIBRES_EQ = prove
 (`!(p:A->B) (q:A->C) s t u.
        FINITE u /\ IMAGE p s SUBSET u /\ FINITE t /\ CARD u <= CARD t /\
        (!y. y IN t ==> ?x. x IN s /\ q x = y) /\
        (!x x'. x IN s /\ x' IN s /\ p x = p x' ==> q x = q x')
        ==> IMAGE p s = u /\
            (!x x'. x IN s /\ x' IN s /\ q x = q x' ==> p x = p x')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3]) THEN
    LABEL_TAC "onto" (el 4 l) THEN LABEL_TAC "fac" (el 5 l)) THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (p:A->B) s) /\ CARD(IMAGE p s) <= CARD(u:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; CARD_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:A->C`; `p:A->B`; `s:A->bool`; `IMAGE (p:A->B) s`]
   CARD_IMAGE_FACTOR_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN USE_THEN "fac" ACCEPT_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `CARD(t:C->bool) <= CARD(IMAGE (q:A->C) s)` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "onto" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= b /\ b <= a ==> a:num = b`) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `CARD(t:C->bool)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `CARD(IMAGE (q:A->C) s)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_LE_FIBRES_CONSTANT THEN
    EXISTS_TAC `t:C->bool` THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRANS_TAC LE_TRANS `CARD(u:B->bool)` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A point is on the curve.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_POINTS_IN_IMP_CURVE = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        p IN ec_points(f,a1,a2,a3,a4,a6) ==> ec_curve(f,a1,a2,a3,a4,a6) p`,
  REWRITE_TAC[IN; EC_POINTS_IMP_CURVE]);;

(* ------------------------------------------------------------------------- *)
(* A diamond pullback fixes j: j lies in the function field of SL2(Z).       *)
(* ------------------------------------------------------------------------- *)

let MGEH_DIAMOND_FIXES_JQ = prove
 (`!(k0:A ring) M rho gm.
        field k0 /\ is_diamond_pullback_mod_l k0 M {1} rho /\
        gm IN congruence_subgroup_0 M /\
        rho gm IN group_carrier
          (galois_group (k0,qexp_function_field_c k0 (gammaH M {1}))
                        (laurent_const k0))
        ==> rho gm (modular_jq k0) = modular_jq k0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `{1}:num->bool`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
    `gm:mat2`; `group_carrier modular_group`] DIAMOND_PULLBACK_FIXES_SUBFIELD)
    THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN
    MP_TAC(SPEC `M:num` GAMMA0_SUBSET_SL2Z) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FFK_JQ_IN_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate point and its multiples on any curve V with the j-invariant of   *)
(* the Tate curve, over an algebraically closed field ob receiving the       *)
(* Laurent series by jf: a point pe of order M of V and, for every n prime   *)
(* to M, two elements w1 n, w2 n of the function field that give the         *)
(* x-coordinate of n pe; the diamond pullbacks permute them.                 *)
(* ------------------------------------------------------------------------- *)

let MGEH_TATE_XCOORD = prove
 (`!(k0:A ring) M (ob:D ring)
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) v1 v2 v3 v4 v6.
       algebraically_closed_field k0 /\ 2 <= M /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       algebraically_closed_field ob /\
       ring_homomorphism (laurent_field k0,ob) jf /\
       v1 IN ring_carrier ob /\ v2 IN ring_carrier ob /\
       v3 IN ring_carrier ob /\ v4 IN ring_carrier ob /\
       v6 IN ring_carrier ob /\
       ~(ec_disc (ob,v1,v2,v3,v4,v6) = ring_0 ob) /\
       ec_jinv (ob,v1,v2,v3,v4,v6) = jf (modular_jq k0)
       ==> ?pe w1 w2.
             pe IN ec_points (ob,v1,v2,v3,v4,v6) /\
             group_element_order (ec_group (ob,v1,v2,v3,v4,v6)) pe = M /\
             (!n. coprime(n,M)
                  ==> w1 n IN
                      ring_carrier
                       (qexp_function_field_c k0 (gammaH M {1})) /\
                      w2 n IN
                      ring_carrier
                       (qexp_function_field_c k0 (gammaH M {1})) /\
                      ?xe ye.
                         group_pow (ec_group (ob,v1,v2,v3,v4,v6)) pe n =
                         SOME(xe,ye) /\
                         (~(ring_of_num ob 6 = ring_0 ob)
                          ==> ring_div ob
                               (ring_sub ob
                                 (ring_div ob
                                   (ring_mul ob (jf (w1 n))
                                     (ec_c6 (ob,v1,v2,v3,v4,v6)))
                                   (ec_c4 (ob,v1,v2,v3,v4,v6)))
                                 (ec_b2 (ob,v1,v2,v3,v4,v6)))
                               (ring_of_num ob 12) = xe) /\
                         (ring_of_num ob 6 = ring_0 ob
                          ==> ring_div ob
                               (ring_sub ob
                                 (ring_mul ob (ec_c4 (ob,v1,v2,v3,v4,v6))
                                   (jf (w2 n)))
                                 (ec_b4 (ob,v1,v2,v3,v4,v6)))
                               (ec_b2 (ob,v1,v2,v3,v4,v6)) = xe)) /\
             (!rho. (!gm. gm IN congruence_subgroup_0 M
                          ==> rho gm IN group_carrier
                                (galois_group
                                  (k0,qexp_function_field_c k0 (gammaH M {1}))
                                  (laurent_const k0))) /\
                    (!gm gm'. gm IN congruence_subgroup_0 M /\
                     gm' IN congruence_subgroup_0 M
                              ==> rho (ring_matrix_mul integer_ring gm gm') =
                                  rho gm o rho gm') /\
                    is_diamond_pullback_mod_l k0 M {1} rho
                    ==> !gm n n'.
                          gm IN congruence_subgroup_0 M /\ coprime(n,M) /\
                              coprime(n',M) /\
                          (&n' * gm$2$2 == &n) (mod &M)
                          ==> rho gm (w1 n) = w1 n' /\ rho gm (w2 n) = w2 n')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:A ring) /\ field (ob:D ring) /\ ~(M = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k0:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_monomorphism (laurent_field (k0:A ring),ob:D ring) jf /\
    field_extension (k0,laurent_field k0) (laurent_const k0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  (* a primitive M-th root of unity *)
  MP_TAC(ISPECL [`k0:A ring`; `M:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  (* the Tate curve over the Laurent field and its image over ob *)
  SUBGOAL_THEN
   `laurent_ofint (k0:A ring) modular_tatea4 IN
    ring_carrier (laurent_field k0) /\
    laurent_ofint k0 modular_tatea6 IN ring_carrier (laurent_field k0) /\
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D)
      (ring_1 (laurent_field k0)) = ring_1 ob /\
    jf (ring_0 (laurent_field k0)) = ring_0 ob`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_OFINT_CARRIER] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `w4 = (jf:(((1->num)->A)#((1->num)->A)->bool)->D)
          (laurent_ofint (k0:A ring) modular_tatea4)` THEN
  ABBREV_TAC
   `w6 = (jf:(((1->num)->A)#((1->num)->A)->bool)->D)
          (laurent_ofint (k0:A ring) modular_tatea6)` THEN
  SUBGOAL_THEN `(w4:D) IN ring_carrier ob /\ (w6:D) IN ring_carrier ob`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w4"; "w6"] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:A ring` MODULAR_TATELAURENT_ELLIPTIC) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN REWRITE_TAC[modular_tatelaurent] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k0:A ring` MODULAR_TATELAURENT_JINV) THEN
  ASM_REWRITE_TAC[modular_tatelaurent] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:A ring)`; `ob:D ring`;
    `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
    `ring_1 (laurent_field (k0:A ring))`;
    `ring_0 (laurent_field (k0:A ring))`;
    `ring_0 (laurent_field (k0:A ring))`;
    `laurent_ofint (k0:A ring) modular_tatea4`;
    `laurent_ofint (k0:A ring) modular_tatea6`]
   EC_JINV_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_1; RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:A ring)`; `ob:D ring`;
    `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
    `ring_1 (laurent_field (k0:A ring))`;
    `ring_0 (laurent_field (k0:A ring))`;
    `ring_0 (laurent_field (k0:A ring))`;
    `laurent_ofint (k0:A ring) modular_tatea4`;
    `laurent_ofint (k0:A ring) modular_tatea6`]
   EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_1; RING_0] THEN DISCH_TAC THEN
  (* its j-invariant is not 0 or 1728, so c4 and c6 are not 0 *)
  MP_TAC(ISPEC `k0:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k0:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `~((jf:(((1->num)->A)#((1->num)->A)->bool)->D) (modular_jq (k0:A ring)) =
      ring_0 ob) /\
    ~(jf (modular_jq k0) = ring_of_num ob 1728)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `laurent_field (k0:A ring)`; `laurent_const (k0:A ring)`;
      `modular_jq (k0:A ring)`] TRANSCENDENTAL_OVER_NE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 (k0:A ring)`) THEN
      ASM_MESON_TAC[RING_0; RING_HOMOMORPHISM_0; RING_MONOMORPHISM_EQ_0];
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num (k0:A ring) 1728`) THEN
      ASM_SMT_TAC[RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM;
                    ring_monomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_c4 (ob:D ring,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6) = ring_0 ob) /\
    ~(ec_c6 (ob,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6) = ring_0 ob)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC EC_C4_C6_NONZERO_OF_JINV THEN
    ASM_REWRITE_TAC[RING_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_c4 (ob:D ring,v1,v2,v3,v4,v6) = ring_0 ob)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ob:D ring`; `v1:D`; `v2:D`; `v3:D`; `v4:D`; `v6:D`]
      EC_C4_C6_NONZERO_OF_JINV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the elements of the function field for the multiples of the point *)
  MP_TAC(ISPECL [`k0:A ring`; `M:num`; `zt:A`]
    EXISTS_QEXP_FIELD_GAMMAH_BOT_EQ_TORICPOINT_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[modular_tatelaurent] THEN
  ABBREV_TAC
   `c4t = ec_c4 (laurent_field (k0:A ring),ring_1 (laurent_field k0),
                 ring_0 (laurent_field k0),ring_0 (laurent_field k0),
                 laurent_ofint k0 modular_tatea4,
                 laurent_ofint k0 modular_tatea6)` THEN
  ABBREV_TAC
   `c6t = ec_c6 (laurent_field (k0:A ring),ring_1 (laurent_field k0),
                 ring_0 (laurent_field k0),ring_0 (laurent_field k0),
                 laurent_ofint k0 modular_tatea4,
                 laurent_ofint k0 modular_tatea6)` THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w1:num->((1->num)->A)#((1->num)->A)->bool` (X_CHOOSE_THEN
    `w2:num->((1->num)->A)#((1->num)->A)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "wn") (LABEL_TAC "wrho")))) THEN
  SUBGOAL_THEN
   `(c4t:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier (laurent_field (k0:A ring)) /\
    c6t IN ring_carrier (laurent_field k0) /\
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) c4t =
    ec_c4 (ob,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6) /\
    jf c6t = ec_c6 (ob,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k0:A ring)`; `ob:D ring`;
      `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
      `ring_1 (laurent_field (k0:A ring))`;
      `ring_0 (laurent_field (k0:A ring))`;
      `ring_0 (laurent_field (k0:A ring))`;
      `laurent_ofint (k0:A ring) modular_tatea4`;
      `laurent_ofint (k0:A ring) modular_tatea6`]
     EC_INVARIANTS_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_1; RING_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXPAND_TAC ["c4t"; "c6t"] THEN
    REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  (* the change of variables to V and the invariants of V *)
  MP_TAC(ISPECL
   [`ob:D ring`; `ring_1 (ob:D ring)`; `ring_0 (ob:D ring)`;
    `ring_0 (ob:D ring)`; `w4:D`; `w6:D`; `v1:D`; `v2:D`; `v3:D`; `v4:D`;
    `v6:D`] EC_JINV_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[RING_1; RING_0; ec_isomorphic; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:D`; `r:D`; `s:D`; `t:D`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) (LABEL_TAC "cov")) THEN
  MP_TAC(ISPECL
   [`ob:D ring`; `ring_1 (ob:D ring)`; `ring_0 (ob:D ring)`;
    `ring_0 (ob:D ring)`; `w4:D`; `w6:D`; `u:D`; `r:D`; `s:D`; `t:D`]
   EC_COV_B2_B4) THEN
  MP_TAC(ISPECL
   [`ob:D ring`; `ring_1 (ob:D ring)`; `ring_0 (ob:D ring)`;
    `ring_0 (ob:D ring)`; `w4:D`; `w6:D`; `u:D`; `r:D`; `s:D`; `t:D`]
   EC_COV_INVARIANTS) THEN
  MP_TAC(ISPECL
   [`ob:D ring`; `ring_1 (ob:D ring)`; `ring_0 (ob:D ring)`;
    `ring_0 (ob:D ring)`; `w4:D`; `w6:D`; `u:D`; `r:D`; `s:D`; `t:D`]
   EC_COV_GROUP_ISOMORPHISM) THEN
  MP_TAC(ISPECL [`ob:D ring`; `w4:D`; `w6:D`] EC_B2_B4_A1_ONE) THEN
  ASM_REWRITE_TAC[RING_1; RING_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "iso") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c4v" o SYM)
   (CONJUNCTS_THEN2 (LABEL_TAC "c6v" o SYM) (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b2v" o SYM)
   (LABEL_TAC "b4v" o SYM)) THEN
  MP_TAC(ISPECL
   [`ob:D ring`; `ring_1 (ob:D ring)`; `ring_0 (ob:D ring)`;
    `ring_0 (ob:D ring)`; `w4:D`; `w6:D`] EC_GROUP) THEN
  MP_TAC(ISPECL [`ob:D ring`; `v1:D`; `v2:D`; `v3:D`; `v4:D`; `v6:D`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_1; RING_0] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  (* the point of order M of the Tate curve over ob and its image on V *)
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `zt:A`; `ob:D ring`;
    `jf:(((1->num)->A)#((1->num)->A)->bool)->D`]
   EXISTS_POINT_TATELAURENT_NSMUL_EQ_TORICPOINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pt:(D#D)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ptord")
     (LABEL_TAC "ptlaw")))) THEN
  SUBGOAL_THEN
   `group_element_order
     (ec_group (ob:D ring,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6))
     (pt:(D#D)option) = M`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE]; ALL_TAC] THEN
  USE_THEN "iso"
   (ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  USE_THEN "iso"
   (ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ec_cov_point (ob:D ring) (u:D,r,s,t) pt IN
    ec_points (ob,v1,v2,v3,v4,v6) /\
    group_element_order (ec_group (ob:D ring,v1,v2,v3,v4,v6))
                        (ec_cov_point ob (u,r,s,t) pt) = M`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`ec_cov_point (ob:D ring) (u:D,r,s,t)`;
        `ec_group (ob:D ring,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6)`;
        `ec_group (ob:D ring,v1,v2,v3,v4,v6)`; `pt:(D#D)option`]
       GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4 (ob:D ring,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6) IN
    ring_carrier ob /\
    ec_c6 (ob,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6) IN ring_carrier ob`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_CARRIER_TAC;
      REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6] THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  (* the multiples: x-coordinates from the elements of the function field *)
  SUBGOAL_THEN
   `!n. coprime(n,M)
        ==> ?xe ye.
              group_pow (ec_group (ob:D ring,v1,v2,v3,v4,v6))
                        (ec_cov_point ob (u,r,s,t) pt) n = SOME(xe,ye) /\
              (~(ring_of_num ob 6 = ring_0 ob)
               ==> ring_div ob
                    (ring_sub ob
                      (ring_div ob
                        (ring_mul ob
                          ((jf:(((1->num)->A)#((1->num)->A)->bool)->D)
                             (w1 n))
                          (ec_c6 (ob,v1,v2,v3,v4,v6)))
                        (ec_c4 (ob,v1,v2,v3,v4,v6)))
                      (ec_b2 (ob,v1,v2,v3,v4,v6)))
                    (ring_of_num ob 12) = xe) /\
              (ring_of_num ob 6 = ring_0 ob
               ==> ring_div ob
                    (ring_sub ob
                      (ring_mul ob (ec_c4 (ob,v1,v2,v3,v4,v6))
                        (jf (w2 n)))
                      (ec_b4 (ob,v1,v2,v3,v4,v6)))
                    (ec_b2 (ob,v1,v2,v3,v4,v6)) = xe)`
   (LABEL_TAC "pern") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(M divides n)` ASSUME_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `M divides 1` MP_TAC THENL
       [UNDISCH_TAC `M divides n` THEN UNDISCH_TAC `coprime(n:num,M)` THEN
        CONV_TAC NUMBER_RULE;
        REWRITE_TAC[DIVIDES_ONE] THEN UNDISCH_TAC `2 <= M` THEN ARITH_TAC];
      ALL_TAC] THEN
    USE_THEN "ptlaw" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "wn" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:A ring`; `1`; `ring_pow (k0:A ring) zt n`]
      MODULAR_TORICPOINT_LOW) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    ABBREV_TAC
     `xn = FST (modular_toricpoint (k0:A ring) 1 (ring_pow k0 zt n))` THEN
    ABBREV_TAC
     `yn = SND (modular_toricpoint (k0:A ring) 1 (ring_pow k0 zt n))` THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "w1n" (el 2 l) THEN LABEL_TAC "w2n" (el 3 l)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) (w1 (n:num)) =
      ring_div ob
       (ring_mul ob (ec_c4 (ob,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6))
         (ring_add ob (ring_1 ob)
           (ring_mul ob (ring_of_num ob 12) (jf xn))))
       (ec_c6 (ob,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6)) /\
      jf (w2 n) =
      ring_div ob
       (ring_add ob
         (ring_add ob (jf xn)
           (ring_mul ob (ring_of_num ob 6) (ring_pow ob (jf xn) 2)))
         (ring_mul ob (ring_of_num ob 2) w4))
       (ec_c4 (ob,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6)) /\
      jf xn IN ring_carrier ob`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "w1n" SUBST1_TAC THEN REMOVE_THEN "w2n" SUBST1_TAC THEN
      REPEAT CONJ_TAC THENL
       [W(fun (asl,w) -> MP_TAC(FIELD_HOMOMORPHISM_IMAGE_RULE
          (ASSUME `field (laurent_field (k0:A ring))`)
          (ASSUME `ring_homomorphism (laurent_field (k0:A ring),ob:D ring)
                     (jf:(((1->num)->A)#((1->num)->A)->bool)->D)`)
          (rand(lhand w)))) THEN
        ASM_REWRITE_TAC[];
        W(fun (asl,w) -> MP_TAC(FIELD_HOMOMORPHISM_IMAGE_RULE
          (ASSUME `field (laurent_field (k0:A ring))`)
          (ASSUME `ring_homomorphism (laurent_field (k0:A ring),ob:D ring)
                     (jf:(((1->num)->A)#((1->num)->A)->bool)->D)`)
          (rand(lhand w)))) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `laurent_field (k0:A ring)` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_div (ob:D ring)
        (ring_sub ob
          ((jf:(((1->num)->A)#((1->num)->A)->bool)->D) xn) r)
        (ring_pow ob u 2)`;
      `ring_div (ob:D ring)
        (ring_sub ob
          (ring_sub ob
            ((jf:(((1->num)->A)#((1->num)->A)->bool)->D) yn)
            (ring_mul ob s (ring_sub ob (jf xn) r))) t)
        (ring_pow ob u 3)`] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(SPECL [`pt:(D#D)option`; `n:num`]
        (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
      ASM_REWRITE_TAC[ec_cov_point] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ob:D ring`; `u:D`; `r:D`;
      `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) xn`; `w4:D`;
      `ec_c4 (ob:D ring,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6)`;
      `ec_c6 (ob:D ring,ring_1 ob,ring_0 ob,ring_0 ob,w4,w6)`;
      `ring_div (ob:D ring)
        (ring_sub ob
          ((jf:(((1->num)->A)#((1->num)->A)->bool)->D) xn) r)
        (ring_pow ob u 2)`;
      `ec_b2 (ob:D ring,v1,v2,v3,v4,v6)`; `ec_b4 (ob:D ring,v1,v2,v3,v4,v6)`;
      `ec_c4 (ob:D ring,v1,v2,v3,v4,v6)`; `ec_c6 (ob:D ring,v1,v2,v3,v4,v6)`;
      `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) (w1 (n:num))`;
      `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) (w2 (n:num))`]
     MGEM_XCOORD_SOLVE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN TRY REFL_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [ec_c4] THEN REFL_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ec_cov_point (ob:D ring) (u:D,r,s,t) pt`;
    `w1:num->((1->num)->A)#((1->num)->A)->bool`;
    `w2:num->((1->num)->A)#((1->num)->A)->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "wn" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  USE_THEN "pern" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The point P0 for 2 <= M with its multiples: with the maps em, ee, ka of   *)
(* the embedding lemma, a point P0 of order M of the curve over om and for   *)
(* every n prime to M an element wf n of the function field whose image      *)
(* under em is the x-coordinate of n P0; a diamond pullback by gm carries    *)
(* wf n to wf n' when n' d = n modulo M, d the lower right entry of gm.      *)
(* ------------------------------------------------------------------------- *)

let MGEH_POINT = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (ob:D ring) (i1:A->B) (i2:B->C)
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) em ee (ka:C->D)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ 2 <= M /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ ring_homomorphism (kf,om) i2 /\
       algebraically_closed_field om /\ ~(ring_of_num om M = ring_0 om) /\
       algebraically_closed_field ob /\
       ring_homomorphism (laurent_field k0,ob) jf /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       ring_homomorphism (qexp_function_field_c k0 (gammaH M {1}),om) em /\
       em (modular_jq k0) = i2 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       ring_homomorphism (kf,qexp_function_field_c k0 (gammaH M {1})) ee /\
       (!v. v IN ring_carrier kf ==> em (ee v) = i2 v) /\
       ring_homomorphism (om,ob) ka /\
       (!y. y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
            ==> ka (em y) = jf y) /\
       ring_homomorphism (k0,kf) i1 /\
       (!c. c IN ring_carrier k0 ==> ee (i1 c) = laurent_const k0 c) /\
       ee (ec_jinv (kf,a1,a2,a3,a4,a6)) = modular_jq k0 /\
       ec_jinv (kf,a1,a2,a3,a4,a6) IN ring_carrier kf /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> ?P0 wf.
             P0 IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             group_element_order
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P0 = M /\
             (!n. coprime(n,M)
                  ==> wf n IN
                      ring_carrier
                       (qexp_function_field_c k0 (gammaH M {1})) /\
                      ?x y. group_pow
                             (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                             P0 n = SOME(x,y) /\
                            em (wf n) = x) /\
             (!rho. (!gm. gm IN congruence_subgroup_0 M
                          ==> rho gm IN group_carrier
                                (galois_group
                                  (k0,qexp_function_field_c k0 (gammaH M {1}))
                                  (laurent_const k0))) /\
                    (!gm gm'. gm IN congruence_subgroup_0 M /\
                     gm' IN congruence_subgroup_0 M
                              ==> rho (ring_matrix_mul integer_ring gm gm') =
                                  rho gm o rho gm') /\
                    is_diamond_pullback_mod_l k0 M {1} rho
                    ==> !gm n n'.
                          gm IN congruence_subgroup_0 M /\ coprime(n,M) /\
                              coprime(n',M) /\
                          (&n' * gm$2$2 == &n) (mod &M)
                          ==> rho gm (wf n) = wf n')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) ((0--17) @ [19; 21; 23; 24; 25])) THEN
    LABEL_TAC "emee" (el 18 l) THEN LABEL_TAC "kaem" (el 20 l) THEN
    LABEL_TAC "eec" (el 22 l)) THEN
  SUBGOAL_THEN
   `field (k0:A ring) /\ field (om:C ring) /\ field (ob:D ring) /\ ~(M = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `modular_jq (k0:A ring) IN
    ring_carrier (qexp_function_field_c k0 (gammaH M {1}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FFK_JQ_IN_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z];
    ALL_TAC] THEN
  ABBREV_TAC `ffd = qexp_function_field_c (k0:A ring) (gammaH M {1})` THEN
  SUBGOAL_THEN
   `field (ffd:(((1->num)->A)#((1->num)->A)->bool)ring) /\
    ring_homomorphism (ffd,ob:D ring)
     (jf:(((1->num)->A)#((1->num)->A)->bool)->D)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ffd" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (kf:B ring,om:C ring) i2 /\
    ring_monomorphism (om,ob:D ring) ka`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ka:C->D) ((i2:B->C) a1) IN ring_carrier ob /\
    ka (i2 a2) IN ring_carrier ob /\ ka (i2 a3) IN ring_carrier ob /\
    ka (i2 a4) IN ring_carrier ob /\ ka (i2 a6) IN ring_carrier ob`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) = ring_0 om) /\
    ~(ec_disc (ob,(ka:C->D) (i2 a1),ka (i2 a2),ka (i2 a3),ka (i2 a4),
               ka (i2 a6)) = ring_0 ob)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[EC_DISC_MONOMORPHISM]; ALL_TAC] THEN
  (* the curve over ob has the j-invariant of the Tate curve *)
  SUBGOAL_THEN
   `ec_jinv (ob,(ka:C->D) ((i2:B->C) a1),ka (i2 a2),ka (i2 a3),ka (i2 a4),
             ka (i2 a6)) =
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) (modular_jq (k0:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
     EC_JINV_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
      `a6:B`] EC_JINV_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `(ka:C->D)
       ((em:(((1->num)->A)#((1->num)->A)->bool)->C)
        (modular_jq (k0:A ring)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "kaem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
    `(i2:B->C) a4`; `(i2:B->C) a6`] EC_GROUP) THEN
  MP_TAC(ISPECL
   [`ob:D ring`; `(ka:C->D) ((i2:B->C) a1)`; `(ka:C->D) ((i2:B->C) a2)`;
    `(ka:C->D) ((i2:B->C) a3)`; `(ka:C->D) ((i2:B->C) a4)`;
    `(ka:C->D) ((i2:B->C) a6)`] EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  (* the map on points along ka is a monomorphism *)
  SUBGOAL_THEN
   `group_monomorphism
     (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6),
      ec_group (ob:D ring,(ka:C->D) (i2 a1),ka (i2 a2),ka (i2 a3),
                ka (i2 a4),ka (i2 a6))) (ec_map ka)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
        `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
       EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
        `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`] EC_MAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_monomorphism]) THEN
  (* the point of order M over ob with its multiples, and its lift to om *)
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `ob:D ring`;
    `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
    `(ka:C->D) ((i2:B->C) a1)`; `(ka:C->D) ((i2:B->C) a2)`;
    `(ka:C->D) ((i2:B->C) a3)`; `(ka:C->D) ((i2:B->C) a4)`;
    `(ka:C->D) ((i2:B->C) a6)`] MGEH_TATE_XCOORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:(D#D)option` (X_CHOOSE_THEN
    `w1:num->((1->num)->A)#((1->num)->A)->bool` (X_CHOOSE_THEN
    `w2:num->((1->num)->A)#((1->num)->A)->bool`
     (fun th ->
        let l = CONJUNCTS th in
        ASSUME_TAC (el 0 l) THEN ASSUME_TAC (el 1 l) THEN
        LABEL_TAC "pern" (el 2 l) THEN LABEL_TAC "wrho" (el 3 l))))) THEN
  MP_TAC(ISPECL
   [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
    `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`; `M:num`]
   MGGN_TORSION_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `pe:(D#D)option`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group (ob:D ring,(ka:C->D) ((i2:B->C) a1),ka (i2 a2),ka (i2 a3),
                 ka (i2 a4),ka (i2 a6))`;
      `pe:(D#D)option`; `M:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(C#C)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_element_order
     (ec_group (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6))
     (p0:(C#C)option) = M`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_map (ka:C->D)`;
      `ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)`;
      `ec_group (ob:D ring,(ka:C->D) ((i2:B->C) a1),ka (i2 a2),ka (i2 a3),
                 ka (i2 a4),ka (i2 a6))`;
      `p0:(C#C)option`] GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* the multiples of the lifted point *)
  SUBGOAL_THEN
   `!n. coprime(n,M)
        ==> (w1:num->((1->num)->A)#((1->num)->A)->bool) n IN
            ring_carrier ffd /\
            (w2:num->((1->num)->A)#((1->num)->A)->bool) n IN
            ring_carrier ffd /\
            ?x y xe.
               group_pow (ec_group (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6))
                         (p0:(C#C)option) n = SOME(x,y) /\
               x IN ring_carrier om /\ (ka:C->D) x = xe /\
               (~(ring_of_num ob 6 = ring_0 ob)
                ==> ring_div ob
                     (ring_sub ob
                       (ring_div ob
                         (ring_mul ob
                           ((jf:(((1->num)->A)#((1->num)->A)->bool)->D)
                              (w1 n))
                           (ec_c6 (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),
                                   ka (i2 a4),ka (i2 a6))))
                         (ec_c4 (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),
                                 ka (i2 a4),ka (i2 a6))))
                       (ec_b2 (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),
                               ka (i2 a4),ka (i2 a6))))
                     (ring_of_num ob 12) = xe) /\
               (ring_of_num ob 6 = ring_0 ob
                ==> ring_div ob
                     (ring_sub ob
                       (ring_mul ob
                         (ec_c4 (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),
                                 ka (i2 a4),ka (i2 a6)))
                         (jf (w2 n)))
                       (ec_b4 (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),
                               ka (i2 a4),ka (i2 a6))))
                     (ec_b2 (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),
                             ka (i2 a4),ka (i2 a6))) = xe)`
   (LABEL_TAC "pwr") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "pern" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `xe:D` (X_CHOOSE_THEN `ye:D` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL [`p0:(C#C)option`; `n:num`]
      (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)`;
      `p0:(C#C)option`; `n:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC
     (`group_pow (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6))
                 (p0:(C#C)option) n`,`q:(C#C)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN DISCH_TAC THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:C`; `y:C`; `xe:D`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `SOME(x:C,y:C) IN
      ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
    REWRITE_TAC[IN; ec_points; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the invariants of the curve over ob as images of the function field *)
  MP_TAC(ISPECL
   [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`] EC_INVARIANTS_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL
   [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
    `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
   EC_INVARIANTS_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    STRIP_ASSUME_TAC(REWRITE_RULE[GSYM th2] th1))) THEN
  SUBGOAL_THEN
   `!v. v IN ring_carrier kf
        ==> (ee:B->((1->num)->A)#((1->num)->A)->bool) v IN
            ring_carrier ffd /\
            (jf:(((1->num)->A)#((1->num)->A)->bool)->D) (ee v) =
            (ka:C->D) ((i2:B->C) v)`
   (LABEL_TAC "eev") THENL
   [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
    USE_THEN "kaem" (MP_TAC o SPEC
     `(ee:B->((1->num)->A)#((1->num)->A)->bool) v`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN USE_THEN "emee" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> USE_THEN "eev" (MP_TAC o SPEC t))
   [`ec_c6 (kf:B ring,a1,a2,a3,a4,a6)`; `ec_c4 (kf:B ring,a1,a2,a3,a4,a6)`;
    `ec_b4 (kf:B ring,a1,a2,a3,a4,a6)`;
    `ec_b2 (kf:B ring,a1,a2,a3,a4,a6)`] THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN RING_CARRIER_TAC;
    DISCH_THEN STRIP_ASSUME_TAC]) THEN
  (* the function wf: by w2 when 6 = 0 in ob, by w1 otherwise *)
  let finh (wtm:term) : tactic =
    MAP_EVERY EXISTS_TAC [`p0:(C#C)option`; wtm] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "pwr" (MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:C` (X_CHOOSE_THEN `y:C` (X_CHOOSE_THEN `xe:D`
         STRIP_ASSUME_TAC))))) THEN
      MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [RING_CARRIER_TAC; DISCH_TAC] THEN
      MAP_EVERY EXISTS_TAC [`x:C`; `y:C`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism (om:C ring,ob:D ring) ka` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "kaem" (fun th ->
        W(fun (asl,w) -> MP_TAC(SPEC (rand(rand(lhand w))) th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      W(fun (asl,w) -> SUBST1_TAC(FIELD_HOMOMORPHISM_IMAGE_RULE
        (ASSUME `field (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`)
        (ASSUME `ring_homomorphism
                  (ffd:(((1->num)->A)#((1->num)->A)->bool)ring,ob:D ring)
                  (jf:(((1->num)->A)#((1->num)->A)->bool)->D)`)
        (rand(lhand w)))) THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC
     `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)` THEN
    STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `n:num`; `n':num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) gm IN
      group_carrier (galois_group (k0:A ring,ffd) (laurent_const k0))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (ffd,ffd)
       ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)) gm)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`laurent_const (k0:A ring)`;
        `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
              (((1->num)->A)#((1->num)->A)->bool)) gm`;
        `k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`]
       GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) gm (modular_jq (k0:A ring)) =
      modular_jq k0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MGEH_DIAMOND_FIXES_JQ THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. v IN ring_carrier kf
          ==> (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool)) gm
                ((ee:B->((1->num)->A)#((1->num)->A)->bool) v) = ee v`
     (LABEL_TAC "rfix") THENL
     [MP_TAC(ISPECL
       [`kf:B ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
        `((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) gm) o
         (ee:B->((1->num)->A)#((1->num)->A)->bool)`;
        `ee:B->((1->num)->A)#((1->num)->A)->bool`;
        `ec_jinv (kf:B ring,a1,a2,a3,a4,a6) INSERT
         IMAGE (i1:A->B) (ring_carrier k0)`]
       RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
       [ASM_REWRITE_TAC[];
        USE_THEN "eec" (fun th -> ASM_SIMP_TAC[th]) THEN
        MATCH_MP_TAC(ISPECL
         [`laurent_const (k0:A ring)`;
          `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->A)#((1->num)->A)->bool)) gm`;
          `k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
          `c:A`] GALOIS_GROUP_FIXES) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> USE_THEN "rfix" (MP_TAC o SPEC t))
     [`ec_c6 (kf:B ring,a1,a2,a3,a4,a6)`;
      `ec_c4 (kf:B ring,a1,a2,a3,a4,a6)`;
      `ec_b4 (kf:B ring,a1,a2,a3,a4,a6)`;
      `ec_b2 (kf:B ring,a1,a2,a3,a4,a6)`] THEN
    REPEAT(ANTS_TAC THENL
     [REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN RING_CARRIER_TAC;
      DISCH_TAC]) THEN
    USE_THEN "wrho" (MP_TAC o SPEC
     `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`gm:mat2`; `n:num`; `n':num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pwr" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    W(fun (asl,w) -> SUBST1_TAC(FIELD_HOMOMORPHISM_IMAGE_RULE
      (ASSUME `field (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`)
      (ASSUME `ring_homomorphism
                (ffd:(((1->num)->A)#((1->num)->A)->bool)ring,ffd)
                ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool)) gm)`)
      (rand(lhand w)))) THEN
    ASM_REWRITE_TAC[] in
  ASM_CASES_TAC `ring_of_num (ob:D ring) 6 = ring_0 ob` THENL
   [finh
     `\n:num.
        ring_div (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)
         (ring_sub ffd
           (ring_mul ffd
             ((ee:B->((1->num)->A)#((1->num)->A)->bool)
                (ec_c4 (kf:B ring,a1,a2,a3,a4,a6)))
             (w2 n))
           (ee (ec_b4 (kf,a1,a2,a3,a4,a6))))
         (ee (ec_b2 (kf,a1,a2,a3,a4,a6)))`;
    finh
     `\n:num.
        ring_div (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)
         (ring_sub ffd
           (ring_div ffd
             (ring_mul ffd (w1 n)
               ((ee:B->((1->num)->A)#((1->num)->A)->bool)
                  (ec_c6 (kf:B ring,a1,a2,a3,a4,a6))))
             (ee (ec_c4 (kf,a1,a2,a3,a4,a6))))
           (ee (ec_b2 (kf,a1,a2,a3,a4,a6))))
         (ring_of_num ffd 12)`]);;

(* ------------------------------------------------------------------------- *)
(* The theorem with an algebraically closed field ob receiving the Laurent   *)
(* series given.                                                             *)
(* ------------------------------------------------------------------------- *)

let MGEH_MAIN = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (ob:D ring) (i1:A->B) (i2:B->C)
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       algebraically_closed_field ob /\
       ring_homomorphism (laurent_field k0,ob) jf /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> ?P0 em.
             P0 IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             group_element_order
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P0 = M /\
             ring_homomorphism
              (qexp_function_field_c k0 (gammaH M {1}),om) em /\
             (!c. c IN ring_carrier k0
                  ==> em (laurent_const k0 c) = i2 (i1 c)) /\
             em (modular_jq k0) = i2 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
             (!sg. sg IN group_carrier (galois_group (kf,om) i2)
                   ==> (ec_map sg P0 = P0 \/
                        ec_map sg P0 =
                        group_inv
                         (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P0 <=>
                        !y. y IN ring_carrier
                                  (qexp_function_field_c k0 (gammaH M {1}))
                            ==> sg (em y) = em y)) /\
             (!rho gm.
                  (!gm. gm IN congruence_subgroup_0 M
                        ==> rho gm IN group_carrier
                              (galois_group
                                (k0,qexp_function_field_c k0 (gammaH M {1}))
                                (laurent_const k0))) /\
                  (!gm gm'. gm IN congruence_subgroup_0 M /\
                   gm' IN congruence_subgroup_0 M
                            ==> rho (ring_matrix_mul integer_ring gm gm') =
                                rho gm o rho gm') /\
                  is_diamond_pullback_mod_l k0 M {1} rho /\
                      gm IN congruence_subgroup_0 M
                  ==> ?sg. sg IN group_carrier (galois_group (kf,om) i2) /\
                           ec_map sg P0 =
                           group_zpow
                            (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                            P0 (gm$1$1) /\
                           !y. y IN ring_carrier
                                     (qexp_function_field_c k0 (gammaH M {1}))
                               ==> em (rho gm y) = sg (em y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k0:A ring) /\ ec_jinv (kf:B ring,a1,a2,a3,a4,a6) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kf:B ring) M = ring_0 kf)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `kf:B ring`; `i1:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `M:num`] MGTR_CURVE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gro = ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
  DISCH_THEN(fun t ->
    let l = CONJUNCTS t in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "mono" (last l)) THEN
  SUBGOAL_THEN `~(ring_of_num (om:C ring) M = ring_0 om)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:B ring`; `om:C ring`; `i2:B->C`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gammaH M {1} subgroup_of modular_group /\
    FINITE(group_cosets modular_group (gammaH M {1})) /\
    gammaH M {1} SUBSET group_carrier modular_group /\ sl2_t IN gammaH M {1}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GAMMAH_TRIVIAL] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 GAMMA1_SUBSET_SL2Z] THEN
    REWRITE_TAC[sl2_t; CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k0:A ring) IN
    ring_carrier (qexp_function_field_c k0 (gammaH M {1}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FFK_JQ_IN_QEXP_FUNCTION_FIELD_C THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the embedding *)
  MP_TAC(ISPECL
   [`k0:A ring`; `gammaH M {1}`; `kf:B ring`; `om:C ring`; `ob:D ring`;
    `i1:A->B`; `i2:B->C`; `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
    `ec_jinv (kf:B ring,a1,a2,a3,a4,a6)`] MGEM_EMBED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ffd = qexp_function_field_c (k0:A ring) (gammaH M {1})` THEN
  DISCH_THEN(X_CHOOSE_THEN `em:(((1->num)->A)#((1->num)->A)->bool)->C`
   (X_CHOOSE_THEN `ee:B->((1->num)->A)#((1->num)->A)->bool`
     (X_CHOOSE_THEN `ka:C->D` (fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;2;3;5;8]) THEN
        LABEL_TAC "emc" (el 1 l) THEN LABEL_TAC "emee" (el 4 l) THEN
        LABEL_TAC "kaem" (el 6 l) THEN LABEL_TAC "eec" (el 7 l))))) THEN
  (* the point P0: the class of sg P0 is determined by sg o em, and a      *)
  (* diamond pullback by gm multiplies P0 by the upper left entry of gm up *)
  (* to sign                                                               *)
  SUBGOAL_THEN
   `?P0. P0 IN ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
         group_element_order gro P0 = M /\
         (!sg sg'.
            sg IN group_carrier (galois_group (kf:B ring,om:C ring) i2) /\
            sg' IN group_carrier (galois_group (kf,om) i2) /\
            (!y. y IN ring_carrier ffd
                 ==> sg ((em:(((1->num)->A)#((1->num)->A)->bool)->C) y) =
                     sg' (em y))
            ==> {ec_map sg P0,group_inv gro (ec_map sg P0)} =
                {ec_map sg' P0,group_inv gro (ec_map sg' P0)}) /\
         (!sg1 rho gm.
            sg1 IN group_carrier (galois_group (kf,om) i2) /\
            (!gm. gm IN congruence_subgroup_0 M
                  ==> rho gm IN group_carrier
                        (galois_group (k0:A ring,ffd) (laurent_const k0))) /\
            (!gm gm'. gm IN congruence_subgroup_0 M /\
             gm' IN congruence_subgroup_0 M
                      ==> rho (ring_matrix_mul integer_ring gm gm') =
                          rho gm o rho gm') /\
            is_diamond_pullback_mod_l k0 M {1} rho /\
                gm IN congruence_subgroup_0 M /\
            (!y. y IN ring_carrier ffd ==> em (rho gm y) = sg1 (em y))
            ==> ec_map sg1 P0 = group_zpow gro P0 (gm$1$1) \/
                ec_map sg1 P0 =
                group_inv gro (group_zpow gro P0 (gm$1$1)))`
   (X_CHOOSE_THEN `P0:(C#C)option` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fibres")
       (LABEL_TAC "dia"))))) THENL
   [ASM_CASES_TAC `M = 1` THENL
     [SUBGOAL_THEN `!a. group_zpow gro (NONE:(C#C)option) a = NONE`
       (LABEL_TAC "zid") THENL
       [UNDISCH_TAC `group_id gro = (NONE:(C#C)option)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GROUP_ZPOW_ID];
        ALL_TAC] THEN
      EXISTS_TAC `NONE:(C#C)option` THEN
      USE_THEN "zid" (fun th -> REWRITE_TAC[ec_map; th]) THEN
      CONJ_TAC THENL [REWRITE_TAC[IN; ec_points]; ALL_TAC] THEN
      ASM_SMT_TAC[GROUP_ELEMENT_ORDER_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `ob:D ring`;
      `i1:A->B`; `i2:B->C`; `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
      `em:(((1->num)->A)#((1->num)->A)->bool)->C`;
      `ee:B->((1->num)->A)#((1->num)->A)->bool`; `ka:C->D`;
      `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] MGEH_POINT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(M = 0)` THEN
      UNDISCH_TAC `~(M = 1)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`P0:(C#C)option`; `wf:num->((1->num)->A)#((1->num)->A)->bool`] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      ASSUME_TAC (el 0 l) THEN ASSUME_TAC (el 1 l) THEN
      LABEL_TAC "wfn" (el 2 l) THEN LABEL_TAC "wfrho" (el 3 l)) THEN
    (* P0 = SOME(x0,y0) with x0 the image of wf 1 *)
    USE_THEN "wfn" (MP_TAC o SPEC `1`) THEN
    ANTS_TAC THENL [REWRITE_TAC[COPRIME_1]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow gro (P0:(C#C)option) 1 = P0` SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_POW_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x0:C`
     (X_CHOOSE_THEN `y0:C` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
    EXISTS_TAC `SOME(x0:C,y0:C)` THEN ASM_REWRITE_TAC[ec_map] THEN
    SUBGOAL_THEN
     `!s. s IN group_carrier (galois_group (kf:B ring,om:C ring) i2)
          ==> SOME((s:C->C) x0,s y0) IN
              ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)`
     (LABEL_TAC "pts") THENL
     [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
      USE_THEN "mono" (MP_TAC o SPEC `s:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                      FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `SOME(x0:C,y0:C)` o CONJUNCT1 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[ec_map];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [(* the class of sg P0 from sg o em: the x-coordinates agree *)
      MAP_EVERY X_GEN_TAC [`sg:C->C`; `sg':C->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "sgeq"))) THEN
      USE_THEN "pts" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME
         `(sg':C->C) IN
          group_carrier (galois_group (kf:B ring,om:C ring) i2)`)) THEN
        MP_TAC(MATCH_MP th (ASSUME
         `(sg:C->C) IN
          group_carrier (galois_group (kf:B ring,om:C ring) i2)`))) THEN
      SUBGOAL_THEN `(sg':C->C) x0 = (sg:C->C) x0` SUBST1_TAC THENL
       [REMOVE_THEN "sgeq" (MP_TAC o SPEC
         `(wf:num->((1->num)->A)#((1->num)->A)->bool) 1`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
        `(i2:B->C) a4`; `(i2:B->C) a6`; `(sg:C->C) x0`; `(sg:C->C) y0`;
        `(sg':C->C) y0`] EC_GROUP_SAME_X) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
        MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
       [REFL_TAC;
        SUBGOAL_THEN
         `group_inv gro (group_inv gro (SOME((sg:C->C) x0,sg y0))) =
          SOME(sg x0,sg y0)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_INV_INV THEN ASM_REWRITE_TAC[];
          MATCH_ACCEPT_TAC(SET_RULE `{a:A,b} = {b,a}`)]];
      ALL_TAC] THEN
    (* a pullback by gm: with n' = a modulo M the element wf 1 goes to    *)
    (* wf n', so sg1 x0 is the x-coordinate of n' P0                       *)
    MAP_EVERY X_GEN_TAC
     [`sg1:C->C`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4]) THEN
      LABEL_TAC "comm" (el 5 l)) THEN
    SUBGOAL_THEN
     `?n':num. (&n' * (gm:mat2)$2$2 == &1) (mod &M) /\
               (gm$1$1 == &n') (mod &M) /\ coprime(n',M)`
     (X_CHOOSE_THEN `n':num` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `num_of_int ((gm:mat2)$1$1 rem &M)` THEN
      REWRITE_TAC[num_coprime] THEN
      SUBGOAL_THEN
       `&(num_of_int ((gm:mat2)$1$1 rem &M)) = gm$1$1 rem &M`
      SUBST1_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ];
        ALL_TAC] THEN
      MP_TAC(SPECL [`(gm:mat2)$1$1`; `&M:int`] INT_REM_MOD_SELF) THEN
      SPEC_TAC(`(gm:mat2)$1$1 rem &M`,`r:int`) THEN GEN_TAC THEN
      UNDISCH_TAC `(gm:mat2) IN congruence_subgroup_0 M` THEN
      SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  RING_MAT2_COMPONENT]
      THEN
      REPEAT GEN_TAC THEN SPEC_TAC(`&M:int`,`m:int`) THEN GEN_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    USE_THEN "wfrho" (MP_TAC o SPEC
     `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`gm:mat2`; `1`; `n':num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[COPRIME_1]; DISCH_TAC] THEN
    USE_THEN "wfn" (MP_TAC o SPEC `n':num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `xa:C` (X_CHOOSE_THEN `ya:C` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL
     [`gro:((C#C)option)group`; `SOME(x0:C,y0:C)`; `n':num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "pts" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(sg1:C->C) IN
      group_carrier (galois_group (kf:B ring,om:C ring) i2)`))) THEN
    SUBGOAL_THEN `(sg1:C->C) x0 = xa` SUBST1_TAC THENL
     [REMOVE_THEN "comm" (MP_TAC o SPEC
       `(wf:num->((1->num)->A)#((1->num)->A)->bool) 1`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `group_zpow gro (SOME(x0:C,y0:C)) ((gm:mat2)$1$1) = SOME(xa:C,ya:C)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`gro:((C#C)option)group`; `SOME(x0:C,y0:C)`; `(gm:mat2)$1$1`;
        `&n':int`] GROUP_ZPOW_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[GROUP_NPOW];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`; `xa:C`; `ya:C`; `(sg1:C->C) y0`]
     EC_GROUP_SAME_X) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the classes of the points of order M are at least the index *)
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
   EXISTS_ALGEQUIV_MAP_EQ_SMUL_AND_MAP_EQ_SMUL_ADD_OF_TRANSC_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:(C#C)option` (X_CHOOSE_THEN `P2:(C#C)option`
   (X_CHOOSE_THEN `sg0:C->C` (X_CHOOSE_THEN `eps:int` (fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;3;4;5])))))) THEN
  MP_TAC(ISPECL
   [`gro:((C#C)option)group`; `P1:(C#C)option`; `P2:(C#C)option`; `M:num`]
   MGEM_COSETS_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `t = IMAGE (\x:(C#C)option. {x,group_inv gro x})
              {x | x IN group_carrier gro /\
                   group_element_order gro x = M}` THEN
  STRIP_TAC THEN
  (* the degree of the function field over k0(j) is at most the index *)
  MP_TAC(ISPECL
   [`k0:A ring`; `gammaH M {1}`;
    `{m | m IN congruence_subgroup_1 M \/
      mat2_neg m IN congruence_subgroup_1 M}`]
   FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MGEM_GAMMA1_SIGN_SUBGROUP; SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[GAMMAH_TRIVIAL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `kx = subfield_generated ffd
          (modular_jq (k0:A ring) INSERT
           IMAGE (laurent_const k0) (ring_carrier k0))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  (* the conjugates of em are at most the degree *)
  ABBREV_TAC
   `gal = group_carrier (galois_group (kf:B ring,om:C ring) i2)` THEN
  SUBGOAL_THEN `(I:C->C) IN gal` ASSUME_TAC THENL
   [EXPAND_TAC "gal" THEN REWRITE_TAC[GALOIS_GROUP_I]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `em:(((1->num)->A)#((1->num)->A)->bool)->C`;
    `kx:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`]
   CARD_RING_HOMOMORPHISM_EXTENSIONS_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN EXPAND_TAC "kx" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\sg:C->C. RESTRICTION (ring_carrier ffd)
                      (sg o (em:(((1->num)->A)#((1->num)->A)->bool)->C)))
          gal SUBSET
    ring_homomorphism_extensions (kx,ffd,om:C ring) (I,em)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `sg:C->C` THEN
    EXPAND_TAC "gal" THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism (ffd,om:C ring)
       ((sg:C->C) o (em:(((1->num)->A)#((1->num)->A)->bool)->C)) /\
      (!v. v IN ring_carrier kf ==> sg ((i2:B->C) v) = i2 v)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(ISPECL
         [`i2:B->C`; `sg:C->C`; `kf:B ring`; `om:C ring`]
         GALOIS_GROUP_RING_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `v:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC(ISPECL
         [`i2:B->C`; `sg:C->C`; `kf:B ring`; `om:C ring`; `v:B`]
         GALOIS_GROUP_FIXES) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
    ASM_REWRITE_TAC[I_THM; o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
      `(sg:C->C) o (em:(((1->num)->A)#((1->num)->A)->bool)->C)`;
      `em:(((1->num)->A)#((1->num)->A)->bool)->C`;
      `modular_jq (k0:A ring) INSERT
       IMAGE (laurent_const k0) (ring_carrier k0)`]
     RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "emc" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k0:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_homomorphism_extensions (kx,ffd,om:C ring)
          (I:(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool),
           em:(((1->num)->A)#((1->num)->A)->bool)->C)) <=
    CARD (t:((C#C)option->bool)->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS
     `extension_degree (kx,ffd)
       (I:(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS
     `CARD
         (group_cosets modular_group
          {m | m IN congruence_subgroup_1 M \/
           mat2_neg m IN congruence_subgroup_1 M})` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the count: sg o em is determined by the class of sg P0, and every     *)
  (* extension of the embedding of k0(j) is of the form sg o em            *)
  MP_TAC(ISPECL
   [`\sg:C->C. RESTRICTION (ring_carrier ffd)
                (sg o (em:(((1->num)->A)#((1->num)->A)->bool)->C))`;
    `\sg:C->C. {ec_map sg (P0:(C#C)option),group_inv gro (ec_map sg P0)}`;
    `gal:(C->C)->bool`; `t:((C#C)option->bool)->bool`;
    `ring_homomorphism_extensions (kx,ffd,om:C ring)
      (I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool),
       em:(((1->num)->A)#((1->num)->A)->bool)->C)`]
   CARD_FIBRES_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:(C#C)option->bool` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(C#C)option`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(x:(C#C)option) IN
        ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(x:(C#C)option) IN group_carrier gro` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`;
        `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
       EXISTS_ALGEQUIV_MAP_EQ_OF_ORDER_EQ_OF_TRANSC_J) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`P0:(C#C)option`; `x:(C#C)option`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `sg:C->C`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXISTS_TAC `sg:C->C` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`sg:C->C`; `sg':C->C`] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN STRIP_TAC THEN
      USE_THEN "fibres" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "full") (LABEL_TAC "const"))] THEN
  (* sg P0 = +-P0 gives the class of P0, hence sg o em = em *)
  SUBGOAL_THEN
   `!sg. sg IN gal /\
         (ec_map sg (P0:(C#C)option) = P0 \/
          ec_map sg P0 = group_inv gro P0)
         ==> !y. y IN ring_carrier ffd
                 ==> (sg:C->C)
                       ((em:(((1->num)->A)#((1->num)->A)->bool)->C) y) =
                     em y`
   (LABEL_TAC "fix") THENL
   [X_GEN_TAC `sg:C->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `{group_inv gro (P0:(C#C)option),group_inv gro (group_inv gro P0)} =
        {P0,group_inv gro P0}`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `group_inv gro (group_inv gro (P0:(C#C)option)) = P0`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_INV_INV THEN ASM_REWRITE_TAC[];
          MATCH_ACCEPT_TAC(SET_RULE `{a:A,b} = {b,a}`)];
        ALL_TAC]] THEN
    REMOVE_THEN "const" (MP_TAC o SPECL [`sg:C->C`; `I:C->C`]) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION; o_THM; I_THM; EC_MAP_I] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  (* the end: the stabilizer of P0 up to sign *)
  MAP_EVERY EXISTS_TAC
   [`P0:(C#C)option`; `em:(((1->num)->A)#((1->num)->A)->bool)->C`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `sg:C->C` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      USE_THEN "fibres" (MP_TAC o SPECL [`sg:C->C`; `I:C->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM]; ALL_TAC] THEN
      REWRITE_TAC[EC_MAP_I] THEN
      MATCH_ACCEPT_TAC(SET_RULE `{a:A,b} = {c,d} ==> a = c \/ a = d`)];
    ALL_TAC] THEN
  (* the pullbacks: em o rho gm extends the embedding of k0(j), so it is   *)
  (* sg1 o em for a conjugation sg1                                        *)
  MAP_EVERY X_GEN_TAC
   [`rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)) gm IN
    group_carrier (galois_group (k0:A ring,ffd) (laurent_const k0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (ffd,ffd)
     ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) gm)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`laurent_const (k0:A ring)`;
      `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)) gm`;
      `k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`]
     GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)) gm (modular_jq (k0:A ring)) =
    modular_jq k0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `M:num`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`]
     MGEH_DIAMOND_FIXES_JQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (ffd,om:C ring)
     ((em:(((1->num)->A)#((1->num)->A)->bool)->C) o
      (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) gm)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sg1:C->C.
        sg1 IN gal /\
        !y. y IN ring_carrier ffd
            ==> (em:(((1->num)->A)#((1->num)->A)->bool)->C)
                  ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool)) gm y) =
                sg1 (em y)`
   (X_CHOOSE_THEN `sg1:C->C`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm"))) THENL
   [SUBGOAL_THEN
     `RESTRICTION (ring_carrier ffd)
       ((em:(((1->num)->A)#((1->num)->A)->bool)->C) o
        (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)) gm) IN
      ring_homomorphism_extensions (kx,ffd,om:C ring)
       (I:(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool),em)`
    MP_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
      ASM_REWRITE_TAC[I_THM; o_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
        `(em:(((1->num)->A)#((1->num)->A)->bool)->C) o
         (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
              (((1->num)->A)#((1->num)->A)->bool)) gm`;
        `em:(((1->num)->A)#((1->num)->A)->bool)->C`;
        `modular_jq (k0:A ring) INSERT
         IMAGE (laurent_const k0) (ring_carrier k0)`]
       RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
      X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
       [ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN
        MATCH_MP_TAC(ISPECL
         [`laurent_const (k0:A ring)`;
          `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->A)#((1->num)->A)->bool)) gm`;
          `k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
          `c:A`] GALOIS_GROUP_FIXES) THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "full" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE; RESTRICTION_EXTENSION; o_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* sg1 P0 = +-(a P0); for the sign - compose with a conjugation sgm      *)
  (* with sgm P0 = -P0, which fixes the image of em                        *)
  USE_THEN "dia" (MP_TAC o SPECL
   [`sg1:C->C`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [EXISTS_TAC `sg1:C->C` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv gro (P0:(C#C)option) IN
    ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
    group_element_order gro (group_inv gro P0) = M`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`gro:((C#C)option)group`; `P0:(C#C)option`]
        GROUP_INV) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`gro:((C#C)option)group`; `P0:(C#C)option`]
        GROUP_ELEMENT_ORDER_INV) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`;
    `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
   EXISTS_ALGEQUIV_MAP_EQ_OF_ORDER_EQ_OF_TRANSC_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`P0:(C#C)option`; `group_inv gro (P0:(C#C)option)`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sgm:C->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  EXISTS_TAC `(sg1:C->C) o (sgm:C->C)` THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "gal" THEN MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mono" (MP_TAC o SPEC `sg1:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(MP_TAC o SPEC `P0:(C#C)option` o
      MATCH_MP GROUP_HOMOMORPHISM_INV o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_INV_INV THEN MATCH_MP_TAC GROUP_ZPOW THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "fix" (MP_TAC o SPEC `sgm:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of the function field of Gamma_H(M) for H trivial: the      *)
(* conjugations fixing its image are those carrying P0 to P0 or -P0, and a   *)
(* diamond pullback by gm corresponds to a conjugation multiplying P0 by    *)
(* the upper left entry of gm.                                               *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGHOM_QEXP_FIELD_GAMMAH_BOT_COMP_EQ_IFF_AND_COMP_DIAMOND =
 prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       modular_jq k0 IN
       ring_carrier(qexp_function_field_c k0 (gammaH M {1})) /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> ?P0 em.
             P0 IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             group_element_order
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P0 = M /\
             ring_homomorphism
              (qexp_function_field_c k0 (gammaH M {1}),om) em /\
             (!c. c IN ring_carrier k0
                  ==> em (laurent_const k0 c) = i2 (i1 c)) /\
             em (modular_jq k0) = i2 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
             (!sg. sg IN group_carrier (galois_group (kf,om) i2)
                   ==> (ec_map sg P0 = P0 \/
                        ec_map sg P0 =
                        group_inv
                         (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P0 <=>
                        !y. y IN ring_carrier
                                  (qexp_function_field_c k0 (gammaH M {1}))
                            ==> sg (em y) = em y)) /\
             (!rho gm.
                  (!gm. gm IN congruence_subgroup_0 M
                        ==> rho gm IN group_carrier
                              (galois_group
                                (k0,qexp_function_field_c k0 (gammaH M {1}))
                                (laurent_const k0))) /\
                  (!gm gm'. gm IN congruence_subgroup_0 M /\
                   gm' IN congruence_subgroup_0 M
                            ==> rho (ring_matrix_mul integer_ring gm gm') =
                                rho gm o rho gm') /\
                  is_diamond_pullback_mod_l k0 M {1} rho /\
                      gm IN congruence_subgroup_0 M
                  ==> ?sg. sg IN group_carrier (galois_group (kf,om) i2) /\
                           ec_map sg P0 =
                           group_zpow
                            (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                            P0 (gm$1$1) /\
                           !y. y IN ring_carrier
                                     (qexp_function_field_c k0 (gammaH M {1}))
                               ==> em (rho gm y) = sg (em y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `laurent_field (k0:A ring)` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    REWRITE_TAC[algebraic_closure; LEFT_IMP_EXISTS_THM]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`;
    `c:((((1->num)->A)#((1->num)->A)->bool)#num)ring`; `i1:A->B`; `i2:B->C`;
    `j:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)#num`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] MGEH_MAIN) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[algebraic_extension; field_extension;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_embed_h_saved_interface;;
type_invention_error := mg_mod_embed_h_saved_tie;;
