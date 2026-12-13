(* ========================================================================= *)
(* Coordinates on the kernel of the reduction map of J_0(N) at a prime p     *)
(* that does not divide N: the input of the proof of flatness of the         *)
(* torsion of J_0(N) at p without a relative Jacobian.                       *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, (v,m) a place of k over   *)
(* p, with its decomposition and inertia groups. ACL_X0_INPUT: there are a   *)
(* reduction map red of J_0(N) at the place (the six laws of                 *)
(* jzero_reduction_modl), a finite set s of indices, coordinates x i on the  *)
(* kernel of red and power series La i such that: the kernel is stable under *)
(* the decomposition group; the x i have their values in m and separate the  *)
(* classes of the kernel; x i (sg P) = sg (x i P) for sg in the inertia      *)
(* group, and for sg in the decomposition group some x j has                 *)
(* x j (sg P) = sg (x i P); La i has its coefficients in the ring of         *)
(* inertia v INTER fixed_field k (inertia group), no constant term, and is   *)
(* an expansion of x i (P + Q) in the coordinates of P and Q; and every      *)
(* class of the reduced Jacobian is red of a class fixed by the inertia      *)
(* group. ACL_X0_CONN is the same without the last clause.                   *)
(*                                                                           *)
(* How the proof goes. red is the reduction of q-expansions at the level of  *)
(* all units, whose curve is X_0(N). ACL_QEXP_FRAME (at any level G of       *)
(* finite index, under the reduction inputs and equal genera): the frame of  *)
(* FLT/mg_acl_qexp.ml (g residue places y in general position with the       *)
(* functions j - a y, a y fixed by inertia) gives coordinates on the kernel  *)
(* with a sum given by series over v; the series are fixed by the            *)
(* automorphisms that keep the frame, in particular by the inertia group;    *)
(* and a conjugate tu o xf y o tu^-1 of a coordinate by an element tu of the *)
(* decomposition group depends only on the action of tu on the places y and  *)
(* on the constants a y, which have finite orbits: there are finitely many   *)
(* conjugates. The index set s enumerates the conjugates, with the series    *)
(* carried along.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_acl_x0_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
needs "FLT/mg_j0_decomposition.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_acl_qexp.ml";;
type_invention_error := false;;
needs "FLT/mg_red_galois.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/curveresiduedisc.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
type_invention_error := false;;
needs "FLT/mg_frame_conjugates.ml";;
type_invention_error := false;;
needs "FLT/mg_cred_one_frame.ml";;

let mg_acl_x0_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* ONE FRAME AT LEVEL G. In the setting above there are a finite set u of    *)
(* residue places, coordinates xf y (y in u) on the kernel of the reduction  *)
(* map and series Lf y over the ring of inertia, without constant term, such *)
(* that: the coordinates have their values in m and separate the kernel;     *)
(* they are equivariant under the inertia group; the coordinates of a sum    *)
(* have the expansions Lf y in the coordinates of the summands; and the      *)
(* coordinates have finitely many conjugates under the decomposition group   *)
(* (a conjugate depends only on the action on the places of u and on the     *)
(* constants a y, which have finite orbits).                                 *)
(* ------------------------------------------------------------------------- *)

let ACL_QEXP_FRAME = prove
 (`!(k:B ring) (h:real->B) p v m G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     prime p /\ valuation_lies_over k (v,m) p /\
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     reduction_inputs_qexp_mod_l k h (v,m) G /\
     curve_genus ((quotient_ring (subring_generated k v)
       m),(qexp_function_field_c (quotient_ring (subring_generated k v) m) G))
       (laurent_const (quotient_ring (subring_generated k v) m)) = curve_genus
       (k,(laurent_base_change (rational_field,k) h (qexp_function_field_c
       rational_field G))) (laurent_const k)
     ==> ?(u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool)
       -> bool)) xf Lf.
           FINITE u /\
           (!y P. y IN u /\ P IN (group_carrier(curve_pic0
             (k,(laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G))) (laurent_const k))) /\
             (reduction_qexp_mod_l k h (v,m) G) P = (group_id(curve_pic0
             ((quotient_ring (subring_generated k v) m),(qexp_function_field_c
             (quotient_ring (subring_generated k v) m) G)) (laurent_const
             (quotient_ring (subring_generated k v) m)))) ==> xf y P IN m) /\
           (!P Q.
               P IN (group_carrier(curve_pic0 (k,(laurent_base_change
                 (rational_field,k) h (qexp_function_field_c rational_field
                 G))) (laurent_const k))) /\ (reduction_qexp_mod_l k h (v,m) G)
                 P = (group_id(curve_pic0 ((quotient_ring (subring_generated k
                 v) m),(qexp_function_field_c (quotient_ring (subring_generated
                 k v) m) G)) (laurent_const (quotient_ring (subring_generated k
                 v) m)))) /\ Q IN (group_carrier(curve_pic0
                 (k,(laurent_base_change (rational_field,k) h
                 (qexp_function_field_c rational_field G))) (laurent_const k)))
                 /\ (reduction_qexp_mod_l k h (v,m) G) Q = (group_id(curve_pic0
                 ((quotient_ring (subring_generated k v)
                 m),(qexp_function_field_c (quotient_ring (subring_generated k
                 v) m) G)) (laurent_const (quotient_ring (subring_generated k
                 v) m)))) /\
               (!y. y IN u ==> (xf y P:B) = xf y Q)
               ==> P = Q) /\
           (!sg y P.
               sg IN (group_carrier(inertia_group(rational_field,k) h
                 (subring_generated k v) m)) /\ y IN u /\ P IN
                 (group_carrier(curve_pic0 (k,(laurent_base_change
                 (rational_field,k) h (qexp_function_field_c rational_field
                 G))) (laurent_const k))) /\ (reduction_qexp_mod_l k h (v,m) G)
                 P = (group_id(curve_pic0 ((quotient_ring (subring_generated k
                 v) m),(qexp_function_field_c (quotient_ring (subring_generated
                 k v) m) G)) (laurent_const (quotient_ring (subring_generated k
                 v) m))))
               ==> xf y (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
                 (k,k) sg))) P) = sg (xf y P)) /\
           (!y. y IN u
                ==> Lf y IN
                    ring_carrier
                     (powser_ring
                       (subring_generated k (v INTER fixed_field k
                         (group_carrier(inertia_group(rational_field,k) h
                         (subring_generated k v) m))))
                       {c | FST c < 2 /\ SND c IN u}) /\
                    Lf y monomial_1 = ring_0 k) /\
           (!y P Q.
               y IN u /\ P IN (group_carrier(curve_pic0 (k,(laurent_base_change
                 (rational_field,k) h (qexp_function_field_c rational_field
                 G))) (laurent_const k))) /\ (reduction_qexp_mod_l k h (v,m) G)
                 P = (group_id(curve_pic0 ((quotient_ring (subring_generated k
                 v) m),(qexp_function_field_c (quotient_ring (subring_generated
                 k v) m) G)) (laurent_const (quotient_ring (subring_generated k
                 v) m)))) /\
               Q IN (group_carrier(curve_pic0 (k,(laurent_base_change
                 (rational_field,k) h (qexp_function_field_c rational_field
                 G))) (laurent_const k))) /\ (reduction_qexp_mod_l k h (v,m) G)
                 Q = (group_id(curve_pic0 ((quotient_ring (subring_generated k
                 v) m),(qexp_function_field_c (quotient_ring (subring_generated
                 k v) m) G)) (laurent_const (quotient_ring (subring_generated k
                 v) m))))
               ==> powser_expansion (subring_generated k v)
                    {c | FST c < 2 /\ SND c IN u}
                    {(\c. if FST c = 0 then xf (SND c) P else xf (SND c) Q)}
                    (\t. xf y ((group_mul(curve_pic0 (k,(laurent_base_change
                      (rational_field,k) h (qexp_function_field_c
                      rational_field G))) (laurent_const k))) P Q))
                    (Lf y)) /\
           FINITE
            {f | ?tu y.
                    tu IN (group_carrier(decomposition_group(rational_field,k)
                      h m)) /\ y IN u /\
                    f = (\P. if P IN (group_carrier(curve_pic0
                      (k,(laurent_base_change (rational_field,k) h
                      (qexp_function_field_c rational_field G))) (laurent_const
                      k))) /\ (reduction_qexp_mod_l k h (v,m) G) P =
                      (group_id(curve_pic0 ((quotient_ring (subring_generated k
                      v) m),(qexp_function_field_c (quotient_ring
                      (subring_generated k v) m) G)) (laurent_const
                      (quotient_ring (subring_generated k v) m))))
                             then tu (xf y
                                       (IMAGE (frag_extend
                                         (frag_of o
                                          IMAGE (laurent_coeffmap (k,k)
                                            (inverse tu)))) P))
                             else ring_0 k)}`,
 (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `(G:mat2->bool)`] ACL_QEXP_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fk",0; "vs",1; "ms",2; "nrm",3; "fe",4; "dg1",5; "zc",6; "dg",7;
      "pI",8; "pc",9; "aJ",10; "aI",11; "ac",12; "am",13]) THEN
  SUBGOAL_THEN
   `!sg P. sg IN (group_carrier(decomposition_group(rational_field,k:B ring) h
     m)) /\ P IN (group_carrier(curve_pic0 (k:B ring,(laurent_base_change
     (rational_field,k:B ring) h (qexp_function_field_c rational_field
     (G:mat2->bool)))) (laurent_const (k:B ring)))) /\ (reduction_qexp_mod_l
     (k:B ring) h (v,m) (G:mat2->bool)) P = (group_id(curve_pic0
     ((quotient_ring (subring_generated (k:B ring) v) m),(qexp_function_field_c
     (quotient_ring (subring_generated (k:B ring) v) m) (G:mat2->bool)))
     (laurent_const (quotient_ring (subring_generated (k:B ring) v) m))))
           ==> (reduction_qexp_mod_l (k:B ring) h (v,m) (G:mat2->bool)) (IMAGE
             (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
             P) = (group_id(curve_pic0 ((quotient_ring (subring_generated (k:B
             ring) v) m),(qexp_function_field_c (quotient_ring
             (subring_generated (k:B ring) v) m) (G:mat2->bool)))
             (laurent_const (quotient_ring (subring_generated (k:B ring) v)
             m))))`
  (LABEL_TAC "AK") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REDUCTION_QEXP_MOD_L_KERNEL_DECOMPOSITION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `p:num`; `v:B->bool`; `m:B->bool`;
     `(G:mat2->bool)`]
   ACL_QEXP_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((((1->num)->B) # ((1->num)->B) -> bool) ->
    bool)` (X_CHOOSE_THEN `r:((((1->num)->B) # ((1->num)->B) -> bool) ->
    (((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool))`
   (X_CHOOSE_THEN `u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
     -> bool) -> bool)` (X_CHOOSE_THEN `a:(((((1->num)->(B->bool)) #
     ((1->num)->(B->bool)) -> bool) -> bool) -> B)`
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (CONJUNCTS_THEN2 (LABEL_TAC "kc")
     (CONJUNCTS_THEN2 (LABEL_TAC "afix") (LABEL_TAC "upl")))))))) THEN
  USE_THEN "sf" (MP_TAC o MATCH_MP
   (CONV_RULE(DEPTH_CONV BETA_CONV)
     (ISPECL
       [`k:B ring`; `(laurent_base_change (rational_field,k:B ring) h
         (qexp_function_field_c rational_field (G:mat2->bool)))`;
         `(laurent_const (k:B ring))`; `v:B->bool`; `(qexp_function_field_c
         (quotient_ring (subring_generated (k:B ring) v) m) (G:mat2->bool))`;
         `(laurent_const (quotient_ring (subring_generated (k:B ring) v) m) o
         ring_coset (subring_generated (k:B ring) v) m)`; `w:((((1->num)->B) #
         ((1->num)->B) -> bool) -> bool)`;
        `r:((((1->num)->B) # ((1->num)->B) -> bool) -> (((1->num)->(B->bool)) #
          ((1->num)->(B->bool)) -> bool))`; `(place_reduction_qexp_mod_l (k:B
          ring) h (v,m) (G:mat2->bool))`; `u:(((((1->num)->(B->bool)) #
          ((1->num)->(B->bool)) -> bool) -> bool) -> bool)`;
          `\y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
          bool). (ring_sub (laurent_base_change (rational_field,k:B ring) h
          (qexp_function_field_c rational_field (G:mat2->bool))) (modular_jq
          (k:B ring)) (laurent_const (k:B ring) ((a:(((((1->num)->(B->bool)) #
          ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y)))`]
       CRED_ONE_FRAME))) THEN
  DISCH_THEN(X_CHOOSE_THEN `xf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool))
    -> bool) -> bool) -> (((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag
    -> bool) -> B)` (X_CHOOSE_THEN `Lf:(((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> (num#((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> num) -> B)`
   (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["o1",0; "o2",1; "o3",2; "o4",3; "o5",4]))) THEN
  SUBGOAL_THEN
   `!sg P. sg IN (group_carrier(decomposition_group(rational_field,k:B ring) h
     m)) /\ curve_place (k:B ring,(laurent_base_change (rational_field,k:B
     ring) h (qexp_function_field_c rational_field (G:mat2->bool))))
     (laurent_const (k:B ring)) P
           ==> (place_reduction_qexp_mod_l (k:B ring) h (v,m) (G:mat2->bool))
             (IMAGE (laurent_coeffmap (k:B ring,k) sg) P) =
               IMAGE (laurent_coeffmap ((quotient_ring (subring_generated (k:B
                 ring) v) m),(quotient_ring (subring_generated (k:B ring) v)
                 m)) (IMAGE sg)) ((place_reduction_qexp_mod_l (k:B ring) h
                 (v,m) (G:mat2->bool)) P)`
  (LABEL_TAC "ep") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REDUCTION_QEXP_MOD_L_DECOMPOSITION_PLACES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
 (SUBGOAL_THEN
   `!rho. rho IN (group_carrier(decomposition_group(rational_field,k:B ring) h
     m)) /\
          (!y P. y IN (u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
            bool) -> bool) -> bool)) /\ curve_place (k:B
            ring,(laurent_base_change (rational_field,k:B ring) h
            (qexp_function_field_c rational_field (G:mat2->bool))))
            (laurent_const (k:B ring)) P /\ (place_reduction_qexp_mod_l (k:B
            ring) h (v,m) (G:mat2->bool)) P = y
                 ==> (place_reduction_qexp_mod_l (k:B ring) h (v,m)
                   (G:mat2->bool)) (IMAGE (laurent_coeffmap (k:B ring,k) rho)
                   P) = y) /\
          (!y. y IN u ==> rho ((a:(((((1->num)->(B->bool)) #
            ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y) = a y)
          ==> (!y e. y IN u ==> rho ((Lf:(((((1->num)->(B->bool)) #
            ((1->num)->(B->bool)) -> bool) -> bool) ->
            (num#((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
            bool) -> num) -> B)) y e) = Lf y e) /\
              (!y P. y IN u /\ P IN (group_carrier(curve_pic0 (k:B
                ring,(laurent_base_change (rational_field,k:B ring) h
                (qexp_function_field_c rational_field (G:mat2->bool))))
                (laurent_const (k:B ring)))) /\ (reduction_qexp_mod_l (k:B
                ring) h (v,m) (G:mat2->bool)) P = (group_id(curve_pic0
                ((quotient_ring (subring_generated (k:B ring) v)
                m),(qexp_function_field_c (quotient_ring (subring_generated
                (k:B ring) v) m) (G:mat2->bool))) (laurent_const (quotient_ring
                (subring_generated (k:B ring) v) m))))
                     ==> (xf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool))
                       -> bool) -> bool) -> (((((1->num)->B) # ((1->num)->B) ->
                       bool) -> bool)frag -> bool) -> B)) y
                          (IMAGE (frag_extend (frag_of o IMAGE
                            (laurent_coeffmap (k:B ring,k) rho)))
                                 P) =
                         rho (xf y P))`
  (LABEL_TAC "stab") THENL
   [X_GEN_TAC `rho:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "h3"))) THEN
    USE_THEN "dg" (MP_TAC o SPEC `rho:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
       ["r1",0; "r2",1; "r3",2; "r4",3; "r5",4; "r6",5; "r7",6; "r8",7]) THEN
    USE_THEN "o5" (MP_TAC o SPECL
     [`rho:B->B`; `IMAGE (laurent_coeffmap (k:B ring,k) rho)`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "r1" ACCEPT_TAC;
        USE_THEN "r4" ACCEPT_TAC;
        USE_THEN "r8" ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`y:((((1->num)->(B->bool)) # ((1->num)->(B->bool))
          -> bool) -> bool)`; `P:((((1->num)->B) # ((1->num)->B) -> bool) ->
          bool)`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [USE_THEN "h2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool)
           -> B)) y IN ring_carrier (k:B ring) /\ (rho:B->B) (a y) = a y`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "afix" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
             ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            DISCH_THEN(MP_TAC o CONJUNCT1) THEN
            USE_THEN "vs" (fun th -> MESON_TAC[th; subring_of; SUBSET]);
            USE_THEN "h3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`k:B ring`; `(laurent_base_change (rational_field,k:B ring) h
           (qexp_function_field_c rational_field (G:mat2->bool)))`;
           `(laurent_const (k:B ring))`; `laurent_coeffmap (k:B ring,k) rho`;
           `rho:B->B`; `P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)`;
          `(ring_sub (laurent_base_change (rational_field,k:B ring) h
            (qexp_function_field_c rational_field (G:mat2->bool))) (modular_jq
            (k:B ring)) (laurent_const (k:B ring) ((a:(((((1->num)->(B->bool))
            # ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y)))`]
            CURVE_EVAL_IMAGE) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [USE_THEN "fe" ACCEPT_TAC;
            USE_THEN "r5" ACCEPT_TAC;
            USE_THEN "r1" ACCEPT_TAC;
            USE_THEN "r6" ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "dg1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "zc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        USE_THEN "r7" (MP_TAC o SPEC `(a:(((((1->num)->(B->bool)) #
          ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
        REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_IMAGE THEN
        EXISTS_TAC `rho:B->B` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "aJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "kc" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "aJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "AK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC]) THEN
 (SUBGOAL_THEN
   `!sg. sg IN (group_carrier(inertia_group(rational_field,k:B ring) h
     (subring_generated k v) m))
         ==> (!y e. y IN (u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
           bool) -> bool) -> bool)) ==> sg ((Lf:(((((1->num)->(B->bool)) #
           ((1->num)->(B->bool)) -> bool) -> bool) ->
           (num#((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
           bool) -> num) -> B)) y e) = Lf y e) /\
             (!y P. y IN u /\ P IN (group_carrier(curve_pic0 (k:B
               ring,(laurent_base_change (rational_field,k:B ring) h
               (qexp_function_field_c rational_field (G:mat2->bool))))
               (laurent_const (k:B ring)))) /\ (reduction_qexp_mod_l (k:B ring)
               h (v,m) (G:mat2->bool)) P = (group_id(curve_pic0 ((quotient_ring
               (subring_generated (k:B ring) v) m),(qexp_function_field_c
               (quotient_ring (subring_generated (k:B ring) v) m)
               (G:mat2->bool))) (laurent_const (quotient_ring
               (subring_generated (k:B ring) v) m))))
                    ==> (xf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
                      bool) -> bool) -> (((((1->num)->B) # ((1->num)->B) ->
                      bool) -> bool)frag -> bool) -> B)) y (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg))) P)
                      = sg (xf y P))`
  (LABEL_TAC "ist") THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    USE_THEN "stab" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "nrm" (MP_TAC o MATCH_MP NORMAL_SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`y:((((1->num)->(B->bool)) # ((1->num)->(B->bool))
        -> bool) -> bool)`; `P:((((1->num)->B) # ((1->num)->B) -> bool) ->
        bool)`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `(G:mat2->bool)`;
        `sg:B->B`; `P:((((1->num)->B) # ((1->num)->B) -> bool) -> bool)`]
          REDUCTION_QEXP_MOD_L_INERTIA_PLACES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
        bool)` THEN DISCH_TAC THEN
      USE_THEN "afix" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
        ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
    bool) -> bool) -> bool)`; `xf:(((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> (((((1->num)->B) # ((1->num)->B)
    -> bool) -> bool)frag -> bool) -> B)`; `Lf:(((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> (num#((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> num) -> B)`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sf" (fun th -> REWRITE_TAC[th]);
    REPEAT STRIP_TAC THEN
    USE_THEN "o1" (MP_TAC o SPECL [`y:((((1->num)->(B->bool)) #
      ((1->num)->(B->bool)) -> bool) -> bool)`; `P:(((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag -> bool)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "kc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    REPEAT STRIP_TAC THEN USE_THEN "o2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "kc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`sg:B->B`; `y:((((1->num)->(B->bool)) #
      ((1->num)->(B->bool)) -> bool) -> bool)`; `P:(((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag -> bool)`] THEN STRIP_TAC THEN
    USE_THEN "ist" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool)` THEN DISCH_TAC THEN
    USE_THEN "o3" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
      ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun th -> REWRITE_TAC[th])) THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM;
                CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
    USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `e:num#((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
      -> bool)->num` THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    SUBGOAL_THEN `(Lf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
      -> bool) -> (num#((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
      -> bool) -> num) -> B)) y e IN (v:B->bool)` ASSUME_TAC THENL
     [USE_THEN "c1" (MP_TAC o SPEC `e:num#((((1->num)->(B->bool)) #
       ((1->num)->(B->bool)) -> bool) -> bool)->num`) THEN
      USE_THEN "vs" (fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier (k:B ring)`
    (LABEL_TAC "vk") THENL
     [USE_THEN "vs" (fun th -> SMT_TAC[th; subring_of]); ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE `s SUBSET (t:B->bool) ==> s INTER u SUBSET t`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_INTER; IN_FIXED_FIELD] THEN CONJ_TAC THENL
     [USE_THEN "vk" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    USE_THEN "ist" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
      bool) -> bool)`; `P:(((((1->num)->B) # ((1->num)->B) -> bool) ->
      bool)frag -> bool)`; `Q:(((((1->num)->B) # ((1->num)->B) -> bool) ->
      bool)frag -> bool)`] THEN STRIP_TAC THEN
    USE_THEN "o4" (MP_TAC o SPECL [`y:((((1->num)->(B->bool)) #
      ((1->num)->(B->bool)) -> bool) -> bool)`; `P:(((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag -> bool)`; `Q:(((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)frag -> bool)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "kc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC]) THEN
 (MP_TAC(ISPECL
   [`(group_carrier(decomposition_group(rational_field,k:B ring) h m))`;
     `u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool) ->
     bool)`;
    `\(tu:B->B) (y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool)) (P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag ->
      bool)).
        if P IN (group_carrier(curve_pic0 (k:B ring,(laurent_base_change
          (rational_field,k:B ring) h (qexp_function_field_c rational_field
          (G:mat2->bool)))) (laurent_const (k:B ring)))) /\
          (reduction_qexp_mod_l (k:B ring) h (v,m) (G:mat2->bool)) P =
          (group_id(curve_pic0 ((quotient_ring (subring_generated (k:B ring) v)
          m),(qexp_function_field_c (quotient_ring (subring_generated (k:B
          ring) v) m) (G:mat2->bool))) (laurent_const (quotient_ring
          (subring_generated (k:B ring) v) m))))
        then tu ((xf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
          -> bool) -> (((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag ->
          bool) -> B)) y
                  (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
                    ring,k) (inverse tu))))
                         P))
        else ring_0 k`;
    `\(tu:B->B) (y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool)).
        (IMAGE (laurent_coeffmap ((quotient_ring (subring_generated (k:B ring)
          v) m),(quotient_ring (subring_generated (k:B ring) v) m)) (IMAGE tu))
          y,tu ((a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
          bool) -> B)) y))`]
   FINITE_FAMILY_FINITE_INVARIANT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "sf" (fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place ((quotient_ring (subring_generated (k:B ring) v)
       m),(qexp_function_field_c (quotient_ring (subring_generated (k:B ring)
       v) m) (G:mat2->bool))) (laurent_const (quotient_ring (subring_generated
       (k:B ring) v) m)) (y:((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
       bool) -> bool)) /\
      (a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool) ->
        B)) y IN ring_carrier (k:B ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "upl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "afix" (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
          ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        USE_THEN "vs" (fun th -> SMT_TAC[th; subring_of; SUBSET])];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\sg:B->B. IMAGE (laurent_coeffmap ((quotient_ring
       (subring_generated (k:B ring) v) m),(quotient_ring (subring_generated
       (k:B ring) v) m)) (IMAGE sg)) (y:((((1->num)->(B->bool)) #
       ((1->num)->(B->bool)) -> bool) -> bool)))
       (group_carrier(decomposition_group(rational_field,k:B ring) h m)) CROSS
      IMAGE (\sg:B->B. sg ((a:(((((1->num)->(B->bool)) # ((1->num)->(B->bool))
        -> bool) -> bool) -> B)) y))
        (group_carrier(decomposition_group(rational_field,k:B ring) h m))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_CROSS THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                     `(G:mat2->bool)`] QEXP_RESIDUE_PLACE_ORBIT_FINITE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `(a:(((((1->num)->(B->bool)) #
        ((1->num)->(B->bool)) -> bool) -> bool) -> B)) y`)
                                 (MP_TAC o SPEC `y:((((1->num)->(B->bool)) #
                                   ((1->num)->(B->bool)) -> bool) -> bool)`))
                                   THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
      X_GEN_TAC `tu:B->B` THEN DISCH_TAC THEN CONJ_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `tu:B->B` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
 (MAP_EVERY X_GEN_TAC [`tu:B->B`; `tu':B->B`; `y:((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool)`] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy")))) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:(((((1->num)->B) #
    ((1->num)->B) -> bool) -> bool)frag -> bool)` THEN BETA_TAC THEN
  ASM_CASES_TAC `(P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag ->
    bool)) IN (group_carrier(curve_pic0 (k:B ring,(laurent_base_change
    (rational_field,k:B ring) h (qexp_function_field_c rational_field
    (G:mat2->bool)))) (laurent_const (k:B ring))))` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(reduction_qexp_mod_l (k:B ring) h (v,m) (G:mat2->bool))
    (P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag -> bool)) =
    (group_id(curve_pic0 ((quotient_ring (subring_generated (k:B ring) v)
    m),(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
    m) (G:mat2->bool))) (laurent_const (quotient_ring (subring_generated (k:B
    ring) v) m))))` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `inverse (tu:B->B) IN (group_carrier(decomposition_group(rational_field,k:B
     ring) h m)) /\ inverse (tu':B->B) IN
     (group_carrier(decomposition_group(rational_field,k:B ring) h m)) /\
    (inverse tu' o tu) IN (group_carrier(decomposition_group(rational_field,k:B
      ring) h m)) /\ tu o inverse tu = I /\
    inverse tu' o tu' = I /\ tu' o inverse tu' = I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `decomposition_group(rational_field,k:B ring) h m` GROUP_INV)
     THEN
    MP_TAC(ISPEC `decomposition_group(rational_field,k:B ring) h m` GROUP_MUL)
      THEN
    MP_TAC(ISPEC `decomposition_group(rational_field,k:B ring) h m`
      GROUP_MUL_LINV) THEN
    MP_TAC(ISPEC `decomposition_group(rational_field,k:B ring) h m`
      GROUP_MUL_RINV) THEN
    REWRITE_TAC[CONJUNCT2 DECOMPOSITION_GROUP] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
    ring,k) (inverse (tu:B->B))))) (P:(((((1->num)->B) # ((1->num)->B) -> bool)
    -> bool)frag -> bool))) IN (group_carrier(curve_pic0 (k:B
    ring,(laurent_base_change (rational_field,k:B ring) h
    (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const (k:B
    ring)))) /\ (reduction_qexp_mod_l (k:B ring) h (v,m) (G:mat2->bool)) (IMAGE
    (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) (inverse
    (tu:B->B))))) (P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag ->
    bool))) = (group_id(curve_pic0 ((quotient_ring (subring_generated (k:B
    ring) v) m),(qexp_function_field_c (quotient_ring (subring_generated (k:B
    ring) v) m) (G:mat2->bool))) (laurent_const (quotient_ring
    (subring_generated (k:B ring) v) m))))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "aJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "AK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) (inverse
     (tu':B->B)))))
          (P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag -> bool)) =
    IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) (inverse
      tu' o tu)))) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
      ring,k) (inverse (tu:B->B))))) (P:(((((1->num)->B) # ((1->num)->B) ->
      bool) -> bool)frag -> bool)))`
  SUBST1_TAC THENL
   [USE_THEN "ac" (MP_TAC o SPECL
     [`inverse (tu':B->B)`; `tu:B->B`; `(IMAGE (frag_extend (frag_of o IMAGE
       (laurent_coeffmap (k:B ring,k) (inverse (tu:B->B)))))
       (P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag -> bool)))`])
       THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    USE_THEN "ac" (MP_TAC o SPECL
     [`tu:B->B`; `inverse (tu:B->B)`; `P:(((((1->num)->B) # ((1->num)->B) ->
       bool) -> bool)frag -> bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "aI" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "stab" (MP_TAC o SPEC `inverse (tu':B->B) o (tu:B->B)`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC;
      X_GEN_TAC `y':((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
        bool)` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "hy" (MP_TAC o SPEC `y':((((1->num)->(B->bool)) #
        ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `inverse (tu':B->B) o tu' = I` THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    DISCH_THEN(MP_TAC o SPECL [`y:((((1->num)->(B->bool)) #
      ((1->num)->(B->bool)) -> bool) -> bool)`; `(IMAGE (frag_extend (frag_of o
      IMAGE (laurent_coeffmap (k:B ring,k) (inverse (tu:B->B)))))
      (P:(((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag -> bool)))`] o
      CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM] THEN
    UNDISCH_TAC `(tu':B->B) o inverse tu' = I` THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]) THEN
 (MAP_EVERY X_GEN_TAC [`y':((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
    bool) -> bool)`; `P':((((1->num)->B) # ((1->num)->B) -> bool) -> bool)`]
    THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k:B ring,(laurent_base_change (rational_field,k:B ring) h
     (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const
     (k:B ring)) (IMAGE (laurent_coeffmap (k:B ring,k) (tu:B->B))
     (P':((((1->num)->B) # ((1->num)->B) -> bool) -> bool))) /\
    curve_place (k:B ring,(laurent_base_change (rational_field,k:B ring) h
      (qexp_function_field_c rational_field (G:mat2->bool)))) (laurent_const
      (k:B ring)) (IMAGE (laurent_coeffmap (k:B ring,k) (tu':B->B)) P')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "dg" (MP_TAC o SPEC `tu:B->B`);
      USE_THEN "dg" (MP_TAC o SPEC `tu':B->B`)] THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(MATCH_MP_TAC o el 7 o CONJUNCTS) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_coeffmap ((quotient_ring (subring_generated (k:B ring) v)
     m),(quotient_ring (subring_generated (k:B ring) v) m)) (IMAGE (inverse
     (tu':B->B))))
          (IMAGE (laurent_coeffmap ((quotient_ring (subring_generated (k:B
            ring) v) m),(quotient_ring (subring_generated (k:B ring) v) m))
            (IMAGE tu')) (y':((((1->num)->(B->bool)) # ((1->num)->(B->bool)) ->
            bool) -> bool))) = y'`
  ASSUME_TAC THENL
   [USE_THEN "ep" (MP_TAC o SPECL
     [`inverse (tu':B->B)`; `IMAGE (laurent_coeffmap (k:B ring,k) (tu':B->B))
       (P':((((1->num)->B) # ((1->num)->B) -> bool) -> bool))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ep" (MP_TAC o SPECL [`tu':B->B`; `P':((((1->num)->B) #
      ((1->num)->B) -> bool) -> bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "pc" (MP_TAC o SPECL
     [`inverse (tu':B->B)`; `tu':B->B`; `P':((((1->num)->B) # ((1->num)->B) ->
       bool) -> bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pI" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "pc" (MP_TAC o SPECL
   [`inverse (tu':B->B)`; `tu:B->B`; `P':((((1->num)->B) # ((1->num)->B) ->
     bool) -> bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ep" (MP_TAC o SPECL
   [`inverse (tu':B->B)`; `IMAGE (laurent_coeffmap (k:B ring,k) (tu:B->B))
     (P':((((1->num)->B) # ((1->num)->B) -> bool) -> bool))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ep" (MP_TAC o SPECL [`tu:B->B`; `P':((((1->num)->B) # ((1->num)->B)
    -> bool) -> bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "hy" (MP_TAC o SPEC `y':((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* THE INPUT FOR J_0(N). At the level of all units the curve is X_0(N): its  *)
(* classes of degree 0 are jzero k h N, those of the residue curve are       *)
(* jzero_c of the residue field, the reduction of q-expansions has the six   *)
(* laws, its kernel is stable under the decomposition group, and every       *)
(* class of the residue curve is the reduction of a class fixed by inertia.  *)
(* The frame at this level and the conjugates of its coordinates give the    *)
(* index set, the coordinates and the series.                                *)
(* ------------------------------------------------------------------------- *)

let ACL_X0_INPUT = prove
 (`!(k:B ring) (h:real->B) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p
     ==> ?red (s:num->bool) x La.
      (jzero_reduction_modl k h N p (v,m) red) /\
      (!sg P.
          sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
          P IN group_carrier(jzero k h N) /\
          red P =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
          ==> red (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
              group_id(jzero_c (quotient_ring (subring_generated k v) m) N)) /\
      (FINITE s) /\
      (!i P. i IN s /\
             P IN group_carrier(jzero k h N) /\
             red P =
             group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
             ==> x i P IN m) /\
      (!P Q.
          P IN group_carrier(jzero k h N) /\
          red P =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
          Q IN group_carrier(jzero k h N) /\
          red Q =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
          (!i. i IN s ==> (x i P:B) = x i Q)
          ==> P = Q) /\
      ((!sg i P.
           sg IN group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m) /\
           i IN s /\
           P IN group_carrier(jzero k h N) /\
           red P =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> x i (IMAGE (frag_extend
                     (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
               sg (x i P)) /\
       (!sg i.
          sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
          i IN s
          ==> ?j. j IN s /\
                  !P. P IN group_carrier(jzero k h N) /\
                      red P =
                      group_id
                       (jzero_c (quotient_ring (subring_generated k v) m) N)
                      ==> x j (IMAGE (frag_extend
                                (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg))) P) =
                          sg (x i P))) /\
      ((!i. i IN s
            ==> La i IN
                ring_carrier
                 (powser_ring
                   (subring_generated k
                     (v INTER
                      fixed_field k
                       (group_carrier
                         (inertia_group(rational_field,k) h
                            (subring_generated k v) m))))
                   {w:num#num | FST w < 2 /\ SND w IN s}) /\
                La i monomial_1 = ring_0 k) /\
       (!i P Q.
           i IN s /\
           P IN group_carrier(jzero k h N) /\
           red P =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
           Q IN group_carrier(jzero k h N) /\
           red Q =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> powser_expansion (subring_generated k v)
                {w:num#num | FST w < 2 /\ SND w IN s}
                {(\w. if FST w = 0 then x (SND w) P else x (SND w) Q)}
                (\t. x i (group_mul (jzero k h N) P Q))
                (La i))) /\
      (!y. y IN group_carrier
                 (jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> ?c. c IN group_carrier(jzero k h N) /\
                   red c = y /\
                   !sg. sg IN group_carrier
                               (inertia_group(rational_field,k) h
                                  (subring_generated k v) m)
                        ==> IMAGE (frag_extend
                              (frag_of o
                               IMAGE (laurent_coeffmap (k,k) sg))) c =
                            c)`,
 (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`; `m:B->bool`;
    `(reduction_qexp_mod_l (k:B ring) h (v,m) (gammaH N {n | &n IN {x:int |
      coprime(x,&N)}}))`] REDUCTION_MODL_JZERO_LAWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "laws") THEN
  USE_THEN "laws" (LABEL_TAC "hom" o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
    `m:B->bool`] JZERO_REDUCTION_KERNEL_DECOMPOSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "AK") THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
    `m:B->bool`] JZERO_REDUCTION_INERTIA_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "A8") THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
    `m:B->bool`] JZERO_REDUCTION_QEXP_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["s0",0; "s1",1; "s2",2; "s3",3; "s4",4; "s5",5; "pic",6; "picb",7])
  THEN
  SUBGOAL_THEN
   `curve_genus ((quotient_ring (subring_generated (k:B ring) v)
     m),(qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
     m) (gammaH N {n | &n IN {x:int | coprime(x,&N)}}))) (laurent_const
     (quotient_ring (subring_generated (k:B ring) v) m)) = curve_genus (k:B
     ring,(laurent_base_change (rational_field,k:B ring) h
     (qexp_function_field_c rational_field (gammaH N {n | &n IN {x:int |
     coprime(x,&N)}})))) (laurent_const (k:B ring))`
  (LABEL_TAC "gen") THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `N:num`; `{x:int | coprime(x,&N)}`; `p:num`;
      `(quotient_ring (subring_generated (k:B ring) v) m)`]
        GENUS_XH_FUNCTION_FIELD_C_EQ_GENUS_XH_FUNCTION_FIELD_BAR) THEN
    REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `N:num` CB1_UNITS) THEN SIMP_TAC[];
      MATCH_MP_TAC VALUATION_SUBRING_QUOTIENT_ALGCLOSED THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC VALUATION_LIES_OVER_RESIDUE_CHAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `(gammaH N {n | &n IN
     {x:int | coprime(x,&N)}})`]
   ACL_QEXP_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "pic" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fk",0; "vs",1; "ms",2; "nrm",3; "dg",7; "aJ",10; "aI",11; "ac",12;
      "am",13]) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `p:num`; `v:B->bool`; `m:B->bool`; `(gammaH N {n |
     &n IN {x:int | coprime(x,&N)}})`]
   ACL_QEXP_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "pic" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "picb" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool))
    -> bool) -> bool) -> bool)` (X_CHOOSE_THEN `xf:(((((1->num)->(B->bool)) #
    ((1->num)->(B->bool)) -> bool) -> bool) -> (((((1->num)->B) # ((1->num)->B)
    -> bool) -> bool)frag -> bool) -> B)`
   (X_CHOOSE_THEN `Lf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
     -> bool) -> (num#((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool)
     -> bool) -> num) -> B)` (fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fu",0; "f3",1; "f4",2; "f5",3; "f6c",4; "f6e",5; "ffin",6]))))) THEN
 (SUBGOAL_THEN `!P. P IN {P | P IN (group_carrier(jzero (k:B ring) h N)) /\
    (reduction_qexp_mod_l (k:B ring) h (v,m) (gammaH N {n | &n IN {x:int |
    coprime(x,&N)}})) P = (group_id(jzero_c (quotient_ring (subring_generated
    (k:B ring) v) m) N))} <=> P IN (group_carrier(jzero (k:B ring) h N)) /\
    (reduction_qexp_mod_l (k:B ring) h (v,m) (gammaH N {n | &n IN {x:int |
    coprime(x,&N)}})) P = (group_id(jzero_c (quotient_ring (subring_generated
    (k:B ring) v) m) N))`
  (LABEL_TAC "km") THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `m:B->bool`;
     `decomposition_group(rational_field,k:B ring) h m`;
     `(group_carrier(inertia_group(rational_field,k:B ring) h
     (subring_generated k v) m))`; `{P | P IN (group_carrier(jzero (k:B ring) h
     N)) /\ (reduction_qexp_mod_l (k:B ring) h (v,m) (gammaH N {n | &n IN
     {x:int | coprime(x,&N)}})) P = (group_id(jzero_c (quotient_ring
     (subring_generated (k:B ring) v) m) N))}`;
    `\sg. IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
      sg)))`;
    `group_mul (jzero (k:B ring) h N)`;
    `u:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) -> bool) ->
      bool)`; `xf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool) -> (((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag -> bool)
      -> B)`; `Lf:(((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool) -> (num#((((1->num)->(B->bool)) # ((1->num)->(B->bool)) -> bool) ->
      bool) -> num) -> B)`] FRAME_CONJUGATES) THEN
  USE_THEN "km" (fun th ->
    REWRITE_TAC[th; CONJUNCT2 DECOMPOSITION_GROUP; GSYM CONJ_ASSOC]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fk" ACCEPT_TAC;
      USE_THEN "vs" ACCEPT_TAC;
      USE_THEN "ms" ACCEPT_TAC;
      USE_THEN "nrm" ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "dg" (MP_TAC o SPEC `sg:B->B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "aJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "AK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN USE_THEN "aI" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "ac" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL];
        USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[el 3 (CONJUNCTS th)]) THEN
        SIMP_TAC[GROUP_MUL_LID; GROUP_ID]];
      REPEAT STRIP_TAC THEN USE_THEN "am" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "fu" ACCEPT_TAC;
      USE_THEN "f3" MATCH_ACCEPT_TAC;
      USE_THEN "f4" MATCH_ACCEPT_TAC;
      USE_THEN "f5" MATCH_ACCEPT_TAC;
      USE_THEN "f6c" MATCH_ACCEPT_TAC;
      USE_THEN "f6e" MATCH_ACCEPT_TAC;
      USE_THEN "ffin" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `x:(num ->
    (((((1->num)->B) # ((1->num)->B) -> bool) -> bool)frag -> bool) -> B)`
   (X_CHOOSE_THEN `La:num->(num#num->num)->B` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`(reduction_qexp_mod_l (k:B ring) h (v,m) (gammaH N {n | &n IN {x:int |
     coprime(x,&N)}}))`; `s:num->bool`; `x:(num -> (((((1->num)->B) #
     ((1->num)->B) -> bool) -> bool)frag -> bool) -> B)`;
     `La:num->(num#num->num)->B`] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[jzero_reduction_modl] THEN USE_THEN "laws" ACCEPT_TAC;
    USE_THEN "AK" MATCH_ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    USE_THEN "A8" MATCH_ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_acl_x0_saved_interface;;
type_invention_error := mg_acl_x0_saved_tie;;
