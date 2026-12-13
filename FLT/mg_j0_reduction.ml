(* ========================================================================= *)
(* The reduction of the Jacobian J_0(N) at a place over a prime l that does  *)
(* not divide N.                                                             *)
(*                                                                           *)
(* k an algebraic closure of the rationals (through h), (v,m) a valuation    *)
(* ring of k with its maximal ideal over l, kb the residue field. There is   *)
(* a homomorphism red from jzero k h N to jzero_c kb N (the classes of       *)
(* degree zero of the function field of X_0(N) over kb) that carries the     *)
(* Hecke operator at l to F_* + F^* (hecke_operator_modl), is not changed by *)
(* the inertia group of the place, carries a Frobenius element to the        *)
(* pushforward F_* along f(q) -> f(q^l), and is injective on the classes of  *)
(* order prime to l (EXISTS_REDUCTION_MODL_JZERO_OF_NOT_DVD); the same map   *)
(* is onto (EXISTS_REDUCTION_MODL_JZERO_SURJECTIVE_OF_NOT_DVD: the six laws  *)
(* for one map; REDUCTION_MODL_JZERO_LAWS names the map).                    *)
(*                                                                           *)
(* The map is the reduction of q-expansions of FLT/mg_g1_defs.ml at the      *)
(* group Gamma_H(N) of H = all units, {x:int | coprime(x,&N)}: its function  *)
(* fields are those of X_0(N) (the bridge statements of                      *)
(* FLT/mg_bridge_field.ml, FLT/mg_bridge_hecke.ml and                        *)
(* FLT/mg_bridge_field_l.ml), so                                             *)
(* the Jacobians, the Hecke operator and the two Frobenius maps are those of *)
(* J_0(N) (QEXP_FROBENIUS_MOD_L_EQ_OF_FIELD_EQ for the maps in               *)
(* characteristic l), and the diamond operators are the identity. The five   *)
(* properties are then the theorems on the reduction at level Gamma_H(M):    *)
(* REDUCTION_QEXP_MOD_L (FLT/mg_red_base.ml),                                *)
(* REDUCTION_QEXP_MOD_L_GAMMAH_HECKE_OPERATOR_H_ALONG (FLT/mg_red_congr.ml)  *)
(* REDUCTION_QEXP_MOD_L_GAMMAH_SMUL_EQ_SELF_OF_MEM_INERTIA and               *)
(* REDUCTION_QEXP_MOD_L_GAMMAH_SMUL_OF_IS_FROBENIUS_AT                       *)
(* (FLT/mg_red_galois.ml), and                                               *)
(* EQ_ZERO_OF_REDUCTION_QEXP_MOD_L_GAMMAH_EQ_ZERO_OF_NSMUL_EQ_ZERO           *)
(* (FLT/mg_red_tors.ml), with the reduction inputs of the level              *)
(* (EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_QEXP_MOD_L_GAMMAH). The map   *)
(* is onto at every group of finite index with the translation               *)
(* (REDUCTION_QEXP_MOD_L_SURJECTIVE of FLT/mg_red_surj.ml).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_j0_reduction_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_tors.ml";;
type_invention_error := false;;
needs "FLT/mg_red_congr.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_inputs_h.ml";;
prioritize_int();; prioritize_complex();; prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/xhoperators.ml";;
type_invention_error := false;;
needs "FLT/jzerofrobmodl.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_field.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_field_l.ml";;
type_invention_error := false;;
needs "FLT/mg_red_surj.ml";;

let mg_j0_reduction_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The six laws of the reduction of J_0(N) at a place over l, for the        *)
(* reduction of q-expansions at the level of all units.                      *)
(* ------------------------------------------------------------------------- *)

let REDUCTION_MODL_JZERO_LAWS = prove
 (`!(k:B ring) (h:real->B) N l v m red.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime l /\ ~(l divides N) /\
     valuation_lies_over k (v,m) l /\
     red = reduction_qexp_mod_l k h (v,m)
             (gammaH N {n | &n IN {x:int | coprime(x,&N)}})
     ==>
    group_homomorphism
     (jzero k h N,
      jzero_c (quotient_ring (subring_generated k v) m) N) red /\
    (!y. y IN group_carrier
               (jzero_c (quotient_ring (subring_generated k v) m) N)
         ==> ?x. x IN group_carrier(jzero k h N) /\ red x = y) /\
    (!sg x. sg IN group_carrier
                   (inertia_group(rational_field,k) h
                      (subring_generated k v) m) /\
            x IN group_carrier(jzero k h N)
            ==> red (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
                red x) /\
    (!sg x. is_frobenius_at (rational_field,k) h (v,m) l sg /\
            x IN group_carrier(jzero k h N)
            ==> red (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
                frobenius_pushforward_modl
                 (quotient_ring (subring_generated k v) m) N l (red x)) /\
    (!x. x IN group_carrier(jzero k h N)
         ==> red (hecke_operator_along k h N l x) =
             hecke_operator_modl
              (quotient_ring (subring_generated k v) m) N l (red x)) /\
    (!n x. ~(l divides n) /\ x IN group_carrier(jzero k h N) /\
           group_pow (jzero k h N) x n = group_id(jzero k h N) /\
           red x =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> x = group_id(jzero k h N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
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
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_QUOTIENT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (kb:(B->bool) ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kb:(B->bool) ring) N = ring_0 kb)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  (* The bridge at H = U. *)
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
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `l:num`]
    CB1_HECKE_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `l:num`]
    CB1_DIAMOND_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `U:int->bool`; `l:num`;
                `v:B->bool`; `m:B->bool`]
    EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_QEXP_MOD_L_GAMMAH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                   `gammaH N {n | &n IN (U:int->bool)}`]
      REDUCTION_QEXP_MOD_L) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                   `gammaH N {n | &n IN (U:int->bool)}`]
      REDUCTION_QEXP_MOD_L_SURJECTIVE) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `U:int->bool`;
                   `v:B->bool`; `m:B->bool`; `sg:B->B`; mg_j0_x]
      REDUCTION_QEXP_MOD_L_GAMMAH_SMUL_EQ_SELF_OF_MEM_INERTIA) THEN
    ASM_REWRITE_TAC[xh_function_field; xh_function_field_c];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `U:int->bool`; `l:num`;
                   `v:B->bool`; `m:B->bool`; `sg:B->B`; mg_j0_x]
      REDUCTION_QEXP_MOD_L_GAMMAH_SMUL_OF_IS_FROBENIUS_AT) THEN
    ASM_REWRITE_TAC[xh_function_field; xh_function_field_c];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hecke_operator_modl] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `U:int->bool`; `l:num`;
                   `v:B->bool`; `m:B->bool`; mg_j0_x]
      REDUCTION_QEXP_MOD_L_GAMMAH_HECKE_OPERATOR_H_ALONG) THEN
    ASM_SIMP_TAC[HECKE_DIAMOND_INPUTS_H_ALL; xh_function_field;
                 xh_function_field_c];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `U:int->bool`; `l:num`;
                   `v:B->bool`; `m:B->bool`; `n:num`; mg_j0_x]
      EQ_ZERO_OF_REDUCTION_QEXP_MOD_L_GAMMAH_EQ_ZERO_OF_NSMUL_EQ_ZERO) THEN
    ASM_REWRITE_TAC[xh_function_field; xh_function_field_c]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of J_0(N) at a place over l: a homomorphism with the five   *)
(* properties of the header.                                                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_REDUCTION_MODL_JZERO_OF_NOT_DVD = prove
 (`!(k:B ring) (h:real->B) (N:num) (l:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(N = 0) /\ prime l /\ ~(l divides N) /\
    valuation_lies_over k (v,m) l
    ==> ?red. group_homomorphism
               (jzero k h N,
                jzero_c (quotient_ring (subring_generated k v) m) N) red /\
              (!z. z IN group_carrier(jzero k h N)
                   ==> red (hecke_operator_along k h N l z) =
                       hecke_operator_modl
                        (quotient_ring (subring_generated k v) m) N l
                        (red z)) /\
              (!sg z. sg IN group_carrier
                             (inertia_group (rational_field,k) h
                               (subring_generated k v) m) /\
                      z IN group_carrier(jzero k h N)
                      ==> red (IMAGE (frag_extend (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg))) z) =
                          red z) /\
              (!sg z. is_frobenius_at (rational_field,k) h (v,m) l sg /\
                      z IN group_carrier(jzero k h N)
                      ==> red (IMAGE (frag_extend (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg))) z) =
                          frobenius_pushforward_modl
                           (quotient_ring (subring_generated k v) m) N l
                           (red z)) /\
              (!n z. ~(l divides n) /\
                     z IN group_carrier(jzero k h N) /\
                     group_pow (jzero k h N) z n = group_id(jzero k h N) /\
                     red z =
                     group_id(jzero_c
                               (quotient_ring (subring_generated k v) m) N)
                     ==> z = group_id(jzero k h N))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
      (gammaH N {n | &n IN {x:int | coprime(x,&N)}})` THEN
  MP_TAC(SPECL
   [`k:B ring`; `h:real->B`; `N:num`; `l:num`; `v:B->bool`; `m:B->bool`;
    `reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
      (gammaH N {n | &n IN {x:int | coprime(x,&N)}})`]
   REDUCTION_MODL_JZERO_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same with the sixth law: the reduction is onto.                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_j0_reduction_saved_interface;;
type_invention_error := mg_j0_reduction_saved_tie;;
