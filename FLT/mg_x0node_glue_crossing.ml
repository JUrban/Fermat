(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the kernel inclusion   *)
(* at a supersingular place from a crossing in the node integers, and the    *)
(* equality of the two values of a node integer from such a crossing.        *)
(*                                                                           *)
(* Let w be a supersingular place of the residue curve X_0(N) over k, let    *)
(* the prolongation tuple have the order law at fixed places, and let        *)
(* x, y, u and 1/u be node integers at w with x y = d u for a constant d of  *)
(* v that is not 0 (a crossing), such that the second residue of x is not 0  *)
(* and vanishes at Frobenius w.                                              *)
(*   X0NQ_NODE_KERNEL_OF_CROSSING  a node integer at w whose first residue   *)
(*       is 0 has second residue 0 or vanishing at Frobenius w (the theorem  *)
(*       CURVE_NODE_TUBE_KERNEL_OF_CROSSING at the tube of w; a power of     *)
(*       every nonunit of v is a multiple of every nonzero element of v, v   *)
(*       being a valuation ring of a field algebraic over the rationals);    *)
(*   X0NQ_NODE_RESIDUES_GLUED_OF_CROSSING  if moreover the first residue of  *)
(*       x is 0, then for every node integer f at w the value of its first   *)
(*       residue at w and the value of its second residue at Frobenius w     *)
(*       are equal (X0NQ_NODE_RESIDUES_GLUED_OF_KERNEL).                     *)
(* The products and inverses are those of the field of Laurent series over   *)
(* k0, in which the function field of level N q lies.                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_crossing_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_kernel.ml";;
type_invention_error := true;;

let mg_x0node_glue_crossing_saved_interface = !the_interface;;
prioritize_num();;

(* The variables of the context of a prolongation tuple at a place w.        *)
let mg_x0ngc_names =
  ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
   "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "w"];;

(* ------------------------------------------------------------------------- *)
(* The kernel inclusion from a crossing in the node integers                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_KERNEL_OF_CROSSING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w x y u d f.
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
     prolong_tuple_order_law_fixed k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
     w IN ss_places q N k /\
     x IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     y IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     u IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     ring_inv (laurent_field k0) u IN
     prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     ~(u = ring_0 (laurent_field k0)) /\
     d IN v /\ ~(d = ring_0 k0) /\
     ring_mul (laurent_field k0) x y =
     ring_mul (laurent_field k0) (laurent_const k0 d) u /\
     ~(iota(r2 x) = ring_0(x0_function_field k N)) /\
     &0 < curve_ord (x0_function_field k N)
            (IMAGE (FST(arith_frob_c k q N)) w) (iota(r2 x)) /\
     f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     iota(r1 f) = ring_0(x0_function_field k N)
     ==> iota(r2 f) = ring_0(x0_function_field k N) \/
         &0 < curve_ord (x0_function_field k N)
                (IMAGE (FST(arith_frob_c k q N)) w) (iota(r2 f))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires kres pt " ^
    "ack nd ol ss xn yn un iun unz dv dnz xy x2nz x2pos fn f1") THEN
  SUBGOAL_THEN `valuation_subring k0 (v:B->bool)` (LABEL_TAC "vs") THENL
   [USE_THEN "vl" MP_TAC THEN SIMP_TAC[valuation_lies_over]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hq") THENL
   [USE_THEN "alg" MP_TAC THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  (* A power of a nonunit of v is a multiple of every nonzero element.       *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
    ALGEBRAIC_EXTENSION_RATIONAL_CHAR_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`]
    ALGEBRAIC_VALUATION_SUBRING_ARCHIMEDEAN_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "arch") THEN
  mg_x0node_vars mg_x0ngc_names
   (fun vs -> MP_TAC(ISPECL vs X0NQ_NODE_TUBE_OF_ORDER_LAW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tube") THEN
  MAP_EVERY (fun l -> USE_THEN l (STRIP_ASSUME_TAC o
      REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM]))
   ["xn"; "yn"; "un"; "iun"; "fn"] THEN
  (* The products, the zero and the inverse of u in the field of level N q   *)
  (* are those of the field of Laurent series.                               *)
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar k0 hq (N * q)) =
    ring_mul (laurent_field (k0:B ring)) /\
    ring_0 (modular_function_field_bar k0 hq (N * q)) =
    ring_0 (laurent_field k0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    u IN ring_carrier(modular_function_field_bar k0 hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
        MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
      USE_THEN "tube" (fun th -> MP_TAC(MATCH_MP
        REGULAR_PROLONGATION_RESIDUE_HOM
        (el 2 (CONJUNCTS (REWRITE_RULE[curve_node_tube] th))))) THEN
      mg_x0node_vars ["u"]
       (fun vs -> DISCH_THEN(MP_TAC o SPECL vs o CONJUNCT1 o CONJUNCT2)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (modular_function_field_bar k0 hq (N * q)) u =
    ring_inv (laurent_field (k0:B ring)) u`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
    REWRITE_TAC[GSYM laurent_base_change;
                GSYM modular_function_field_bar] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mg_x0node_vars ["x"; "y"; "u"; "d"; "f"]
   (fun vs -> USE_THEN "tube" (fun th -> MP_TAC(ISPECL
      (mg_x0ngk_tube_args th @ vs) CURVE_NODE_TUBE_KERNEL_OF_CROSSING))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The two values of a node integer are equal, from a crossing               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_RESIDUES_GLUED_OF_CROSSING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w x y u d f a a'.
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
     x IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     y IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     u IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     ring_inv (laurent_field k0) u IN
     prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     ~(u = ring_0 (laurent_field k0)) /\
     d IN v /\ ~(d = ring_0 k0) /\
     ring_mul (laurent_field k0) x y =
     ring_mul (laurent_field k0) (laurent_const k0 d) u /\
     iota(r1 x) = ring_0(x0_function_field k N) /\
     ~(iota(r2 x) = ring_0(x0_function_field k N)) /\
     &0 < curve_ord (x0_function_field k N)
            (IMAGE (FST(arith_frob_c k q N)) w) (iota(r2 x)) /\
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
    "ack nd ired rd ol ss xn yn un iun unz dv dnz xy x1z x2nz " ^
    "x2pos fn ain ain2 v1 v2") THEN
  mg_x0node_vars
   (mg_x0ngc_names @ ["f"; "a"; "a'"])
   (fun vs -> MP_TAC(ISPECL vs X0NQ_NODE_RESIDUES_GLUED_OF_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    mg_x0node_vars (mg_x0ngc_names @ ["x"; "y"; "u"; "d"; "z"])
     (fun vs -> MP_TAC(ISPECL vs X0NQ_NODE_KERNEL_OF_CROSSING)) THEN
    ASM_REWRITE_TAC[];
    mg_x0node_vars ["x"] (fun vs -> EXISTS_TAC (hd vs)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_crossing_saved_interface;;
type_invention_error := mg_x0node_glue_crossing_saved_tie;;
