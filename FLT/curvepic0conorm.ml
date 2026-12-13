(* ========================================================================= *)
(* The conorm on the torsion of the Picard group of a curve. For a constant  *)
(* field extension l' = k'(l) of curves over algebraically closed fields k   *)
(* and k' with k of characteristic zero, the injective conorm iota from Pic0 *)
(* of l to Pic0 of l' maps the n-torsion of Pic0 of l onto the n-torsion of  *)
(* Pic0 of l' for every n > 0, since both are finite with the same number of *)
(* elements.                                                                 *)
(*                                                                           *)
(* Main theorem:                                                             *)
(*   CURVE_PIC0_CONORM_TORSION_ALGCLOSED                                     *)
(* ========================================================================= *)

needs "FLT/curvecharpoly.ml";;
needs "FLT/curveabelthm.ml";;

(* ------------------------------------------------------------------------- *)
(* A generic lemma: an injective homomorphism onto equinumerous finite       *)
(* torsion.                                                                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_INJECTIVE_HOMOMORPHISM_TORSION_IMAGE_EQ = prove
 (`!G H (f:A->B) n.
        group_homomorphism(G,H) f /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
               ==> x = y) /\
        FINITE {x | x IN group_carrier G /\ group_pow G x n = group_id G} /\
        {x | x IN group_carrier H /\ group_pow H x n = group_id H} =_c
        {x | x IN group_carrier G /\ group_pow G x n = group_id G}
        ==> IMAGE f {x | x IN group_carrier G /\ group_pow G x n = group_id G} =
            {x | x IN group_carrier H /\ group_pow H x n = group_id H}`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`s = {x:A | x IN group_carrier (G:A group) /\
             group_pow G x n = group_id G}`;
    `t = {x:B | x IN group_carrier (H:B group) /\
             group_pow H x n = group_id H}`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(t:B->bool) /\ CARD t = CARD(s:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_FINITE; CARD_EQ_CARD]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (f:A->B) s) = CARD(s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conorm on the n-torsion of Pic0.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_CONORM_TORSION_ALGCLOSED = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h'
        ==> ?iota. group_homomorphism
                    (curve_pic0 (k,l) h,curve_pic0 (k',l') h') iota /\
                   (!x y. x IN group_carrier (curve_pic0 (k,l) h) /\
                          y IN group_carrier (curve_pic0 (k,l) h) /\
                          iota x = iota y
                          ==> x = y) /\
                   (!d d'. d IN group_carrier
                              (free_abelian_group
                                {w | curve_place (k,l) h w}) /\
                           curve_divisor_degree (k,l) h d = &0 /\
                           d' IN group_carrier
                              (free_abelian_group
                                {w | curve_place (k',l') h' w}) /\
                           curve_divisor_degree (k',l') h' d' = &0 /\
                           (!w v. curve_place (k',l') h' w /\
                                  curve_place (k,l) h v /\
                                  {y | y IN ring_carrier l /\ j y IN w} = v
                                  ==> dest_frag d' w = dest_frag d v) /\
                           (!w. curve_place (k',l') h' w /\
                                (!v. curve_place (k,l) h v
                                     ==> ~({y | y IN ring_carrier l /\
                                                j y IN w} = v))
                                ==> dest_frag d' w = &0)
                           ==> iota
                                (right_coset
                                  (free_abelian_group
                                    {w | curve_place (k,l) h w})
                                  (curve_principal_divisors (k,l) h INTER
                                   {e | curve_divisor_degree (k,l) h e = &0})
                                  d) =
                               right_coset
                                (free_abelian_group
                                  {w | curve_place (k',l') h' w})
                                (curve_principal_divisors (k',l') h' INTER
                                 {e | curve_divisor_degree (k',l') h' e = &0})
                                d') /\
                   (!n. ~(n = 0)
                        ==> IMAGE iota
                            {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                            group_pow (curve_pic0 (k,l) h) x n =
                            group_id (curve_pic0 (k,l) h)} =
                            {x | x IN group_carrier (curve_pic0 (k',l') h') /\
                            group_pow (curve_pic0 (k',l') h') x n =
                            group_id (curve_pic0 (k',l') h')})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
         CURVE_PIC0_CONORM_INJECTIVE_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_INJECTIVE_HOMOMORPHISM_TORSION_IMAGE_EQ THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CURVE_PIC0_TORSION_FINITE THEN EXISTS_TAC `x:B` THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC CURVE_BASE_CHANGE_PIC0_TORSION_CARD THEN
    MAP_EVERY EXISTS_TAC [`i:A->C`; `j:B->D`] THEN ASM_SMT_TAC[]]);;

