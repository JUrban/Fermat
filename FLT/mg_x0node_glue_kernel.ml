(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the two residues of a  *)
(* node integer at a supersingular place have the same value, given the      *)
(* kernel inclusion.                                                         *)
(*                                                                           *)
(* Let w be a supersingular place of the residue curve X_0(N) over k, and    *)
(* let the prolongation tuple have the order law at fixed places. Suppose    *)
(*   (K) a node integer at w whose first residue is 0 has second residue 0   *)
(*       or vanishing at Frobenius w, and                                    *)
(*   (Z) some node integer at w has first residue 0 and second residue not   *)
(*       0.                                                                  *)
(* Then for every node integer f at w the value a of its first residue at w  *)
(* and the value a' of its second residue at Frobenius w are equal           *)
(* (X0NQ_NODE_RESIDUES_GLUED_OF_KERNEL). Proof: the general theorem          *)
(* CURVE_NODE_TUBE_GLUED at the tube of w (X0NQ_NODE_TUBE_OF_ORDER_LAW),     *)
(* with the function j, whose separation hypothesis is X0NQ_NODE_SEPARATION, *)
(* gives: second residue vanishing at Frobenius w implies first residue      *)
(* vanishing at w; this at f minus a constant of v that reduces to a'.       *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   CURVE_NODE_TUBE_SUB_CONST_RESIDUES  the two residues of f - a for a     *)
(*       constant a of v.                                                    *)
(*                                                                           *)
(* The theorem on X_0(N q) rests on two theorems: the existence of an        *)
(* Atkin-Lehner automorphism of the function field of X_0(N q) over the      *)
(* rationals (EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of         *)
(* FLT/modcurve_atkinlehnerexists.ml) and that the square of the             *)
(* arithmetic Frobenius fixes the supersingular places                       *)
(* (X0_SS_PLACES_FROB_SQ_FIXED of FLT/mg_x0ss_cards.ml).                     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_tube.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_base.ml";;
type_invention_error := false;;
needs "FLT/mg_node_glue.ml";;
type_invention_error := true;;

let mg_x0node_glue_kernel_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The residues of f - a on a tube                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_NODE_TUBE_SUB_CONST_RESIDUES = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f a.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ a IN v
     ==> r1 (ring_sub l f (h a)) = ring_sub fb1 (r1 f) (s1 a) /\
         r2 (ring_sub l f (h a)) = ring_sub fb2 (r2 f) (s2 a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_node_tube] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1) (w1,r1)`;
    UNDISCH_TAC
     `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2) (w2,r2)`] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP REGULAR_PROLONGATION_RESIDUE_HOM th) THEN
    MP_TAC(REWRITE_RULE[regular_prolongation] th)) THEN
  STRIP_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(h:A->B) a IN w1` ASSUME_TAC;
    SUBGOAL_THEN `(h:A->B) a IN w2` ASSUME_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The arguments of a tube, as the general theorems on tubes take them.      *)
let mg_x0ngk_tube_args th =
  match snd(strip_comb(concl th)) with
    [kl; h; v; f1; p1; f2; p2; xx; s] ->
      let k,l = dest_pair kl and fb1,s1 = dest_pair f1
      and w1,r1 = dest_pair p1 and fb2,s2 = dest_pair f2
      and w2,r2 = dest_pair p2 and x1,x2 = dest_pair xx in
      [k; l; h; v; fb1; s1; w1; r1; fb2; s2; w2; r2; x1; x2; s]
  | _ -> failwith "mg_x0ngk_tube_args";;

(* ------------------------------------------------------------------------- *)
(* The gluing from the kernel inclusion                                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_RESIDUES_GLUED_OF_KERNEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w f a a'.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\
     (!a. a IN v
          ==> (res a = ring_0 kr <=>
               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     algebraically_closed_field k /\ ~(q divides N) /\
     IMAGE red v = ring_carrier k /\
     place_spec_reduces_divisors k k0 hq N v red sp /\
     prolong_tuple_order_law_fixed k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
     w IN ss_places q N k /\
     (!y. y IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
          iota(r1 y) = ring_0(x0_function_field k N)
          ==> iota(r2 y) = ring_0(x0_function_field k N) \/
              &0 < curve_ord (x0_function_field k N)
                     (IMAGE (FST(arith_frob_c k q N)) w) (iota(r2 y))) /\
     (?y. y IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
          iota(r1 y) = ring_0(x0_function_field k N) /\
          ~(iota(r2 y) = ring_0(x0_function_field k N))) /\
     f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     a IN ring_carrier k /\ a' IN ring_carrier k /\
     (iota(r1 f) IN w /\
      (iota(r1 f) = laurent_const k a \/
       &0 < curve_ord (x0_function_field k N) w
              (ring_sub (x0_function_field k N) (iota(r1 f))
                 (laurent_const k a)))) /\
     (iota(r2 f) IN IMAGE (FST(arith_frob_c k q N)) w /\
      (iota(r2 f) = laurent_const k a' \/
       &0 < curve_ord (x0_function_field k N)
              (IMAGE (FST(arith_frob_c k q N)) w)
              (ring_sub (x0_function_field k N) (iota(r2 f))
                 (laurent_const k a'))))
     ==> a = a'`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires kres pt " ^
    "ack nd ired rd ol ss hK hZ fn ain ain2 v1 v2") THEN
  (* j(q^N) is separable over k(j): the characteristic q does not divide N *)
  SUBGOAL_THEN
   `separable_element
     (subfield_generated (laurent_field (k:A ring))
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      laurent_field k) I (laurent_qexpand k N (modular_jq k))`
  (LABEL_TAC "sep") THENL
   [MATCH_MP_TAC MODULAR_JQN_SEPARABLE_OF_RING_OF_NUM_NONZERO THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  USE_THEN "ss" (STRIP_ASSUME_TAC o
    REWRITE_RULE[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IS_AFFINE_GEOM_PLACE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (is_var o rand o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_const (k:A ring) c IN
            ring_carrier(x0_function_field k N)`
  (LABEL_TAC "cc") THENL
   [USE_THEN "fe" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "w"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_NODE_TUBE_OF_ORDER_LAW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tube") THEN
  (* The general theorem at the tube, with the function j.                   *)
  USE_THEN "tube" (fun th -> MP_TAC(ISPECL
    (mg_x0ngk_tube_args th @ [`modular_jq (k:A ring)`])
    CURVE_NODE_TUBE_GLUED)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "tube" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[IMAGE_o] THEN
      MP_TAC(ISPECL [`k:A ring`; `N:num`]
        X0_FUNCTION_FIELD_FINITE_SEPARABLE_OVER_JQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    CONJ_TAC THENL
     [USE_THEN "hK" (ACCEPT_TAC o REWRITE_RULE
       [PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM; GSYM CONJ_ASSOC]);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "hZ" (ACCEPT_TAC o REWRITE_RULE
       [PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM; GSYM CONJ_ASSOC]);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`P0:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `xp:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `v:B->bool`; `red:B->A`]
      X0NQ_RESIDUE_CURVE_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    mg_x0node_vars
     ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr";
      "res"; "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "w"; "P0"; "xp"]
     (fun vs -> MP_TAC(ISPECL vs X0NQ_NODE_SEPARATION)) THEN
    ASM_REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM;
                    GSYM CONJ_ASSOC];
    DISCH_THEN(LABEL_TAC "g3")] THEN
  (* The node integer f minus a constant of v that reduces to a'.            *)
  SUBGOAL_THEN `?b. b IN v /\ (red:B->A) b = a'`
  (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THENL
   [USE_THEN "ired" MP_TAC THEN USE_THEN "ain2" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "fn" (STRIP_ASSUME_TAC o
    REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM]) THEN
  mg_x0node_vars ["iota"; "r1"; "r2"; "f"]
   (fun vs ->
      let t1 = mk_comb(el 0 vs,mk_comb(el 1 vs,el 3 vs))
      and t2 = mk_comb(el 0 vs,mk_comb(el 2 vs,el 3 vs)) in
      ABBREV_TAC(mk_eq(mk_var("rf1",type_of t1),t1)) THEN
      ABBREV_TAC(mk_eq(mk_var("rf2",type_of t2),t2))) THEN
  mg_x0node_vars ["f"; "b"]
   (fun vs -> USE_THEN "tube" (fun th ->
      MP_TAC(ISPECL (mg_x0ngk_tube_args th @ vs)
        CURVE_NODE_TUBE_SUB_CONST_RESIDUES) THEN
      MP_TAC(ISPECL (mg_x0ngk_tube_args th @ vs)
        CURVE_NODE_TUBE_SUB_CONST))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (CONJUNCTS_THEN2
   (LABEL_TAC "g2") (LABEL_TAC "gS" o CONJUNCT1))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
  SUBGOAL_THEN
   `rf1 IN ring_carrier(x0_function_field (k:A ring) N) /\
    laurent_const k a IN ring_carrier(x0_function_field k N) /\
    laurent_const k a' IN ring_carrier(x0_function_field k N) /\
    ring_sub k a a' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "v1" (ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  USE_THEN "g3" (MP_TAC o SPEC
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q)) f
      (laurent_const k0 b)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    USE_THEN "v2" (DISJ_CASES_TAC o CONJUNCT2) THENL
     [ASM_SIMP_TAC[RING_SUB_REFL]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN USE_THEN "e1" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "n1") THEN
  SUBGOAL_THEN
   `ring_sub (x0_function_field (k:A ring) N) rf1 (laurent_const k a) =
    ring_0(x0_function_field k N) \/
    &0 < curve_ord (x0_function_field k N) w
           (ring_sub (x0_function_field k N) rf1 (laurent_const k a))`
  (LABEL_TAC "n2") THENL
   [USE_THEN "v1" (DISJ_CASES_TAC o CONJUNCT2) THENL
     [ASM_SIMP_TAC[RING_SUB_REFL]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_PLACE_POS_ORD_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_sub (x0_function_field (k:A ring) N) rf1 (laurent_const k a')`;
    `ring_sub (x0_function_field (k:A ring) N) rf1 (laurent_const k a)`] o
   CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_sub (x0_function_field (k:A ring) N)
     (ring_sub (x0_function_field k N) rf1 (laurent_const k a'))
     (ring_sub (x0_function_field k N) rf1 (laurent_const k a)) =
    laurent_const k (ring_sub k a a')`
  SUBST1_TAC THENL
   [USE_THEN "fe" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `a':A`] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_sub r x z) (ring_sub r x y) = ring_sub r y (z:B)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`; `ring_sub k a (a':A)`]
   CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_LT_REFL] THEN
  USE_THEN "fe" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[field_extension]) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_sub k a (a':A)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_kernel_saved_interface;;
type_invention_error := mg_x0node_glue_kernel_saved_tie;;
