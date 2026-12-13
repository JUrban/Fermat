(* ========================================================================= *)
(* The reduction of J_0(N) at a place over a prime p that does not divide N, *)
(* under the decomposition group of the place: equivariance, the kernel,     *)
(* and the lifts fixed by inertia.                                           *)
(*                                                                           *)
(* k an algebraic closure of the rationals (through h), (v,m) a valuation    *)
(* ring of k with its maximal ideal over p, kb the residue field, and red    *)
(* the reduction map of J_0(N) that FLT/mg_j0_reduction.ml names             *)
(* (REDUCTION_MODL_JZERO_LAWS): the reduction of q-expansions at the group   *)
(* Gamma_H(N) of H = all units. For this red:                                *)
(*   an element sg of the decomposition group acts after reduction by the    *)
(*   coefficient map of IMAGE sg (JZERO_REDUCTION_DECOMPOSITION);            *)
(*   the kernel of red is stable under the decomposition group               *)
(*   (JZERO_REDUCTION_KERNEL_DECOMPOSITION);                                 *)
(*   every class of jzero_c kb N is red of a class fixed by the inertia      *)
(*   group (JZERO_REDUCTION_INERTIA_LIFT).                                   *)
(* They are the instances of the theorems of FLT/mg_red_decomposition.ml at  *)
(* that group, through the bridge statements of                              *)
(* FLT/mg_bridge_field.ml, FLT/mg_bridge_hecke.ml and                        *)
(* FLT/mg_bridge_field_l.ml and the reduction inputs of the level            *)
(* (FLT/mg_good_end.ml), as in                                               *)
(* FLT/mg_j0_reduction.ml (JZERO_REDUCTION_QEXP_SETTING collects them).      *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

let mg_j0_decomposition_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_j0_reduction.ml";;
type_invention_error := false;;
needs "FLT/mg_red_decomposition.ml";;

let mg_j0_decomposition_saved_interface = !the_interface;;
prioritize_real();; prioritize_int();; prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The setting at the group of all units: the group has finite index and     *)
(* the translation, the reduction inputs hold, and the classes of degree     *)
(* zero of the two q-expansion fields are J_0(N) and its reduction.          *)
(* ------------------------------------------------------------------------- *)

let JZERO_REDUCTION_QEXP_SETTING = prove
 (`!(k:B ring) (h:real->B) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p
     ==> valuation_subring k v /\
         maximal_ideal (subring_generated k v) m /\
         gammaH N {n | &n IN {x:int | coprime(x,&N)}} subgroup_of
         modular_group /\
         FINITE(group_cosets modular_group
                (gammaH N {n | &n IN {x:int | coprime(x,&N)}})) /\
         sl2_t IN gammaH N {n | &n IN {x:int | coprime(x,&N)}} /\
         reduction_inputs_qexp_mod_l k h (v,m)
           (gammaH N {n | &n IN {x:int | coprime(x,&N)}}) /\
         curve_pic0
          (k,laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field
                 (gammaH N {n | &n IN {x:int | coprime(x,&N)}})))
          (laurent_const k) =
         jzero k h N /\
         curve_pic0
          (quotient_ring (subring_generated k v) m,
           qexp_function_field_c (quotient_ring (subring_generated k v) m)
             (gammaH N {n | &n IN {x:int | coprime(x,&N)}}))
          (laurent_const (quotient_ring (subring_generated k v) m)) =
         jzero_c (quotient_ring (subring_generated k v) m) N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
    THEN SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated (k:B ring) v) m` THEN
  ABBREV_TAC `U = {x:int | coprime(x,&N)}` THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `p:num`]
    VALUATION_LIES_OVER_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_QUOTIENT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (kb:(B->bool) ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kb:(B->bool) ring) N = ring_0 kb)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPEC `N:num` CB1_UNITS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `{n | &n IN (U:int->bool)}`]
    GAMMAH_FINITE_INDEX_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kb:(B->bool) ring`; `N:num`] CB1_XH_UNITS_C) THEN
  ASM_REWRITE_TAC[xh_function_field_c] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP QEXP_FROBENIUS_MOD_L_EQ_OF_FIELD_EQ) THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`] CB1_PIC0_UNITS) THEN
  ASM_REWRITE_TAC[xh_function_field; xh_function_field_c] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `U:int->bool`; `p:num`;
                `v:B->bool`; `m:B->bool`]
    EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_QEXP_MOD_L_GAMMAH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the reduction map of J_0(N) is stable under the             *)
(* decomposition group.                                                      *)
(* ------------------------------------------------------------------------- *)

let JZERO_REDUCTION_KERNEL_DECOMPOSITION = prove
 (`!(k:B ring) (h:real->B) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p
     ==> !sg P.
            sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
            P IN group_carrier(jzero k h N) /\
            reduction_qexp_mod_l k h (v,m)
              (gammaH N {n | &n IN {x:int | coprime(x,&N)}}) P =
            group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
            ==> reduction_qexp_mod_l k h (v,m)
                  (gammaH N {n | &n IN {x:int | coprime(x,&N)}})
                 (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
                group_id
                 (jzero_c (quotient_ring (subring_generated k v) m) N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
                `m:B->bool`] JZERO_REDUCTION_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `gammaH N {n | &n IN {x:int | coprime(x,&N)}}`; `sg:B->B`;
    `P:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   REDUCTION_QEXP_MOD_L_KERNEL_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every class of the reduced Jacobian is the reduction of a class of        *)
(* J_0(N) that the inertia group fixes.                                      *)
(* ------------------------------------------------------------------------- *)

let JZERO_REDUCTION_INERTIA_LIFT = prove
 (`!(k:B ring) (h:real->B) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p
     ==> !y. y IN group_carrier
                   (jzero_c (quotient_ring (subring_generated k v) m) N)
             ==> ?c. c IN group_carrier(jzero k h N) /\
                     reduction_qexp_mod_l k h (v,m)
                       (gammaH N {n | &n IN {x:int | coprime(x,&N)}}) c =
                     y /\
                     !sg. sg IN group_carrier
                                 (inertia_group(rational_field,k) h
                                    (subring_generated k v) m)
                          ==> IMAGE (frag_extend
                                (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg))) c =
                              c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
                `m:B->bool`] JZERO_REDUCTION_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `gammaH N {n | &n IN {x:int | coprime(x,&N)}}`; `p:num`]
   REDUCTION_QEXP_MOD_L_INERTIA_LIFT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_j0_decomposition_saved_interface;;
type_invention_error := mg_j0_decomposition_saved_tie;;
