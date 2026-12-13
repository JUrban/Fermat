(* ========================================================================= *)
(* The torsion of J_0(N) at a prime p that does not divide N: a Hopf order   *)
(* over the ring of inertia of a place over p.                               *)
(*                                                                           *)
(* Setting: k an algebraically closed field that is algebraic over the       *)
(* rationals by h, N a level, p a prime that does not divide N, (v,m) a      *)
(* valuation subring of k with its maximal ideal over p, J = jzero k h N     *)
(* with the action of the automorphisms of k through the coefficients. The   *)
(* ring of inertia is v INTER the fixed field of the inertia group.          *)
(*                                                                           *)
(* JZERO_TORSION_ORDER_INERTIA: there is a reduction map red of J with its   *)
(* laws such that for every n the group J[p^n] has a Hopf order Od over the  *)
(* ring of inertia, for the inertia group, which the decomposition group     *)
(* keeps (sg * f = (x |-> sg (f (sg^-1 x))) lies in Od for f in Od) and      *)
(* whose elements are congruent to their value at the unit modulo m at the   *)
(* points that red sends to the unit.                                        *)
(*                                                                           *)
(* The proof is the instance G = J[p^n], ph the identity, a constant label,  *)
(* of the order of a finite group over the Jacobian (the fibres of red on G  *)
(* with their indicators, and the coordinates of the kernel of red after a   *)
(* translation by a lift fixed by inertia). What the instance asks of J[p^n] *)
(* (a finite subgroup of the abelian group J on which the decomposition      *)
(* group acts by homomorphisms) is JZERO_TORSION_GALOIS_MODULE and           *)
(* JZERO_TORSION_DECOMPOSITION_ACTION of FLT/mg_jzero_torsion_module.ml.     *)
(* ========================================================================= *)

let mg_acl_order_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_acl_x0.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_jzero_torsion_module.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/hopforders.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
type_invention_error := false;;
needs "FLT/mg_acl_fibre_order.ml";;
type_invention_error := mg_acl_order_saved_tie;;

let mg_acl_order_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The order on J_0(N)[p^n] over the ring of inertia: the instance of the    *)
(* order of a finite group over the Jacobian at the group J_0(N)[p^n] with   *)
(* the identity map and a constant label. The third clause of that theorem   *)
(* at the unit of the group is the congruence to the value at the unit: red  *)
(* is a homomorphism.                                                        *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_ORDER_INERTIA = prove
 (`!(k:B ring) (h:real->B) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p
     ==> ?red.
           jzero_reduction_modl k h N p (v,m) red /\
           !n. ?Od.
                 hopf_order
                  (subring_generated k
                    (v INTER
                     fixed_field k
                      (group_carrier
                        (inertia_group(rational_field,k) h
                           (subring_generated k v) m))),k)
                  (\x. x)
                  (subgroup_generated (jzero k h N)
                    {z | z IN group_carrier(jzero k h N) /\
                         group_pow (jzero k h N) z (p EXP n) =
                         group_id(jzero k h N)})
                  (\sg. IMAGE (frag_extend
                          (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))
                  Od /\
                 (!sg f.
                     sg IN group_carrier
                            (decomposition_group(rational_field,k) h m) /\
                     f IN Od
                     ==> RESTRICTION
                          (group_carrier
                            (subgroup_generated (jzero k h N)
                              {z | z IN group_carrier(jzero k h N) /\
                                   group_pow (jzero k h N) z (p EXP n) =
                                   group_id(jzero k h N)}))
                          (\x. sg (f (IMAGE (frag_extend
                                    (frag_of o
                                     IMAGE (laurent_coeffmap (k,k)
                                             (inverse sg)))) x)))
                         IN Od) /\
                 (!f x.
                     f IN Od /\
                     x IN group_carrier
                           (subgroup_generated (jzero k h N)
                             {z | z IN group_carrier(jzero k h N) /\
                                  group_pow (jzero k h N) z (p EXP n) =
                                  group_id(jzero k h N)}) /\
                     red x =
                     group_id
                      (jzero_c (quotient_ring (subring_generated k v) m) N)
                     ==> ring_sub k (f x)
                          (f (group_id
                               (subgroup_generated (jzero k h N)
                                 {z | z IN group_carrier(jzero k h N) /\
                                      group_pow (jzero k h N) z (p EXP n) =
                                      group_id(jzero k h N)})))
                         IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
                `m:B->bool`] ACL_X0_INPUT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "acl")) THEN
  CONJ_TAC THENL [USE_THEN "acl" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `~(p EXP n = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p EXP n`]
    JZERO_TORSION_GALOIS_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
      (zip ["ab"; "sub"; "car"; "abg"; "fin"; "act"; "hom"; "homg"; "lev"]
           (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p EXP n`; `m:B->bool`]
    JZERO_TORSION_DECOMPOSITION_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "acl" (fun acl ->
    let fv nm = find (fun t -> fst(dest_var t) = nm) (frees(concl acl)) in
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`; `m:B->bool`;
      fv "red"; `s:num->bool`; fv "x"; fv "La";
      `subgroup_generated (jzero (k:B ring) h N)
        {z | z IN group_carrier(jzero k h N) /\
             group_pow (jzero k h N) z (p EXP n) = group_id(jzero k h N)}`;
      `\sg. IMAGE (frag_extend
              (frag_of o IMAGE (laurent_coeffmap ((k:B ring),k) sg)))`;
      `\z:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool. z`;
      `\z:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool. T`]
     ACL_FIBRE_ORDER)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; IN_ELIM_THM; GROUP_ID;
                  GROUP_POW_ID] THEN
  USE_THEN "acl" (MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[jzero_reduction_modl; group_homomorphism] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_acl_order_saved_interface;;
type_invention_error := mg_acl_order_saved_tie;;
