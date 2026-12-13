(* ========================================================================= *)
(* The full model and the flat model of the torsion of J_0(N) at a prime     *)
(* that does not divide N, from a Hopf order over the ring of inertia.       *)
(*                                                                           *)
(* MG_ACL_FULL_MODEL: for an algebraic closure k of the rationals (through   *)
(* h), N not 0, a prime p that does not divide N and a place (v,m) of k over *)
(* p there is a reduction map red with the laws of jzero_reduction_modl such *)
(* that for every n the group J_0(N)[p^n] is the group of points in k of a   *)
(* finite flat cocommutative Hopf algebra over Z_(p) (inside k, on the type  *)
(* num->B), compatibly with the action of the Galois group, and a point that *)
(* red sends to 0 is congruent to the counit modulo m.                       *)
(* MG_ACL_SA_FLAT_MODEL: J_0(N)[l^n] is a flat Galois module over Z_(l) for  *)
(* every prime l that does not divide N (flat_galois_module), from the first *)
(* at a place over l.                                                        *)
(*                                                                           *)
(* The input is JZERO_TORSION_ORDER_INERTIA (FLT/mg_acl_order.ml): a         *)
(* reduction map red and for every n a Hopf order Od of J_0(N)[p^n] over the *)
(* ring of inertia v INTER fixed_field k (the inertia group of the place),   *)
(* for the action of the inertia group, which the decomposition group keeps  *)
(* (x |-> sg (f (sg^-1 x)) is in Od for f in Od) and whose elements f have   *)
(* f x - f 0 in m when red x = 0.                                            *)
(*                                                                           *)
(* The proof. MG_ACL_FULL_MODEL is HOPF_ORDER_INERTIA_PLACE_MODEL (FLT/      *)
(* mg_hopf_order_inertia.ml) at M = J_0(N)[p^n], pm x = (red x = 0), with    *)
(* JZERO_TORSION_GALOIS_MODULE (FLT/mg_jzero_torsion_module.ml): the         *)
(* order is carried to the valuation ring of the decomposition field, then   *)
(* to Z_(p), and its ring is the Hopf algebra; the congruences of the order  *)
(* give the reduction clause.                                                *)
(* No model is rebuilt from a bare flat_galois_module. MG_ACL_SA_FLAT_MODEL  *)
(* forgets the reduction clause at a place over l                            *)
(* (VALUATION_SUBRING_OVER_PRIME).                                           *)
(*                                                                           *)
(* The text is read with num on top; the interface and type_invention_error  *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_acl_joins_saved_tie = !type_invention_error;;
(* The calls of prioritize before the last needs line make the files that    *)
(* it brings start under the numeral priorities of its own fresh load.       *)
type_invention_error := false;;
needs "FLT/mg_acl_order.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_torsion_module.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/hopforders.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_hopf_order_inertia.ml";;
type_invention_error := mg_acl_joins_saved_tie;;

let mg_acl_joins_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* MG_ACL_FULL_MODEL: the full model of the torsion of J_0(N) at a place     *)
(* over a prime p that does not divide N. The reduction map is the one that  *)
(* comes with the orders (JZERO_TORSION_ORDER_INERTIA); for every n the      *)
(* general step at M = J_0(N)[p^n], with pm x = (red x = 0).                 *)
(* ------------------------------------------------------------------------- *)

let MG_ACL_FULL_MODEL = prove
 (`!(k:B ring) (h:real->B) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p
     ==> ?red.
           jzero_reduction_modl k h N p (v,m) red /\
           !n. ?(s:(num->B) ring) hs d e i f.
                 hopf_algebra
                  (subring_generated k (rat_localized_at k p),s) hs
                  (d,e,i) /\
                 hopf_cocommutative
                  (subring_generated k (rat_localized_at k p),s) hs d /\
                 finite_algebra
                  (subring_generated k (rat_localized_at k p),s) hs /\
                 flat_algebra
                  (subring_generated k (rat_localized_at k p),s) hs /\
                 group_isomorphism
                  (hopf_point_group
                    (subring_generated k (rat_localized_at k p),s,k)
                    (hs,(\x. x)) (d,e,i),
                   subgroup_generated (jzero k h N)
                    {z | z IN group_carrier(jzero k h N) /\
                         group_pow (jzero k h N) z (p EXP n) =
                         group_id(jzero k h N)}) f /\
                 (!sg q. sg IN group_carrier
                              (galois_group
                                (subring_generated k (rat_localized_at k p),
                                 k) (\x. x)) /\
                        q IN hopf_points
                              (subring_generated k (rat_localized_at k p),
                               s,k) (hs,(\x. x))
                        ==> f(hopf_point_action s sg q) =
                            IMAGE (frag_extend
                                    (frag_of o
                                     IMAGE (laurent_coeffmap (k,k) sg)))
                                  (f q)) /\
                 (!q. q IN hopf_points
                            (subring_generated k (rat_localized_at k p),
                             s,k) (hs,(\x. x)) /\
                      red (f q) =
                      group_id
                       (jzero_c (quotient_ring (subring_generated k v) m) N)
                      ==> !x. x IN ring_carrier s
                              ==> ring_sub k (q x) (e x) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
                 `m:B->bool`] JZERO_TORSION_ORDER_INERTIA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "redl") (LABEL_TAC "ords"))) THEN
  USE_THEN "redl" (fun th -> EXISTS_TAC (rand(concl th))) THEN
  USE_THEN "redl" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `n:num` THEN
  REMOVE_THEN "ords" (MP_TAC o SPEC `n:num`) THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ho")
   (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "cl")))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p EXP n`]
    JZERO_TORSION_GALOIS_MODULE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
   (filter (not o is_eq o concl) (CONJUNCTS th))) THEN
  USE_THEN "ho" (fun th ->
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `p:num`; `v:B->bool`; `m:B->bool`;
      `subgroup_generated (jzero (k:B ring) (h:real->B) N)
        {z | z IN group_carrier(jzero k h N) /\
             group_pow (jzero k h N) z (p EXP n) = group_id(jzero k h N)}`;
      `\sg:B->B. IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`;
      rand(concl th);
      `\x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool.
          red x =
          group_id
           (jzero_c (quotient_ring (subring_generated (k:B ring) v) m) N)`]
     HOPF_ORDER_INERTIA_PLACE_MODEL)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MG_ACL_SA_FLAT_MODEL: J_0(N)[l^n] is a flat Galois module over Z_(l) for  *)
(* a prime l that does not divide N, from MG_ACL_FULL_MODEL at a place of k  *)
(* over l (VALUATION_SUBRING_OVER_PRIME): the Hopf algebra of the full model *)
(* without its reduction clause.                                             *)
(* ------------------------------------------------------------------------- *)

let MG_ACL_SA_FLAT_MODEL = prove
 (`!(k:B ring) (h:real->B) N l n.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime l /\ ~(l divides N)
     ==> flat_galois_module
          (subring_generated k (rat_localized_at k l),k) (\x. x)
          (subgroup_generated (jzero k h N)
            {z | z IN group_carrier(jzero k h N) /\
                 group_pow (jzero k h N) z (l EXP n) =
                 group_id(jzero k h N)})
          (\sg. IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_monomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE; RING_CHAR_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `l:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `l:num`; `v:B->bool`;
                 `m:B->bool`] MG_ACL_FULL_MODEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN (MP_TAC o SPEC `n:num` o CONJUNCT2)) THEN
  REWRITE_TAC[flat_galois_module] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_acl_joins_saved_interface;;
type_invention_error := mg_acl_joins_saved_tie;;
