(* ========================================================================= *)
(* Division along a monic relation on the upper half plane: if a, b and      *)
(* c k (k < d) are holomorphic on the upper half plane, b is not identically *)
(* 0 on the upper half plane, and a^d + sum (k < d) c k * b^(d - k) * a^k =  *)
(* 0 on the upper half plane, then a = F * b on the upper half plane for     *)
(* some F holomorphic on the upper half plane (HOLOMORPHIC_DIV_OF_MONIC_REL  *)
(* on the open convex set upper_halfplane)                                   *)
(* (HOLOMORPHIC_DIV_OF_MONIC_REL_UHP).                                       *)
(* ========================================================================= *)

needs "FLT/mf_group.ml";;
needs "FLT/holomorphic_monicrel.ml";;

let HOLOMORPHIC_DIV_OF_MONIC_REL_UHP = prove
 (`!(a:complex->complex) (b:complex->complex) (c:num->complex->complex)
  (d:num).
    a holomorphic_on upper_halfplane /\ b holomorphic_on upper_halfplane /\
    (?z. z IN upper_halfplane /\ ~(b z = Cx(&0))) /\
    (!k. k < d ==> c k holomorphic_on upper_halfplane) /\
    (!z. z IN upper_halfplane
         ==> a z pow d +
             vsum {k | k < d} (\k. c k z * b z pow (d - k) * a z pow k) =
             Cx(&0))
    ==> ?F. F holomorphic_on upper_halfplane /\ !z. z IN upper_halfplane
        ==> F z * b z = a z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`upper_halfplane`; `a:complex->complex`; `b:complex->complex`;
                 `c:num->complex->complex`; `d:num`]
         HOLOMORPHIC_DIV_OF_MONIC_REL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONVEX_CONNECTED THEN
      SUBGOAL_THEN `upper_halfplane = {x:real^2 | x$2 > &0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_UPPER_HALFPLANE; IN_ELIM_THM; IM_DEF;
                    real_gt];
        REWRITE_TAC[CONVEX_HALFSPACE_COMPONENT_GT]];
      ASM_MESON_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[COMPLEX_MUL_SYM]]);;
