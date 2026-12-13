(* ========================================================================= *)
(* Local fields: local norms at admissible depth. For the first inequality   *)
(* of global class field theory, a unit u of a complete DVR r with u - 1 in  *)
(* m^(1+(a+1)e), where r/m has characteristic l prime, (l) = m^e and a =     *)
(* index l n, is the n-th power of a unit z (DVR_UNIT_POWER_DEPTH,           *)
(* FLT/localfield_units.ml). So for ring homomorphisms g: r -> k and h': k   *)
(* -> l' with the Galois group of (k,l') h' finite of order d dividing n,    *)
(* h'(g u) is the norm of h'(g z)^(n/d), since every element of the group    *)
(* fixes h'(g z) and the norm of an invariant is its d-th power              *)
(* (DVR_UNIT_NORM_DEPTH). No class field theory and no higher-unit           *)
(* filtration are needed.                                                    *)
(* ========================================================================= *)

needs "FLT/localfield_units.ml";;
needs "Library/galois.ml";;
needs "Library/group_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Norms at admissible depth. The norm is group_module_norm over the Galois  *)
(* group, on the unit group of l' with the zpow module structure and the     *)
(* action by evaluation, \f x. f x, as in FLT/sidele_cohomology.ml.          *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIT_NORM_DEPTH = prove
 (`!(r:A ring) (k:B ring) (l':C ring) (g:A->B) (h':B->C) m l e n u.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\ prime l /\
        ring_char(quotient_ring r m) = l /\
        ideal_generated r {ring_of_num r l} = ideal_pow r m e /\ ~(n = 0) /\
        ring_homomorphism(r,k) g /\ ring_homomorphism(k,l') h' /\
        FINITE(group_carrier(galois_group(k,l') h')) /\
        CARD(group_carrier(galois_group(k,l') h')) divides n /\
        u IN ring_carrier r /\
        ring_sub r u (ring_1 r) IN ideal_pow r m (1 + (index l n + 1) * e)
        ==> ?y. y IN group_carrier(unit_group l') /\
                group_module_norm (galois_group(k,l') h')
                  (unit_group l',\i x. group_zpow (unit_group l') x i)
                  (\f x. f x) y =
                h'(g u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `l:num`; `e:num`; `n:num`; `u:A`]
    DVR_UNIT_POWER_DEPTH) THEN
  ASM_REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `CARD(group_carrier(galois_group(k:B ring,l':C ring) h')) divides n` THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->B) z IN ring_carrier k /\
    (g:A->B)(ring_pow r z c) IN ring_carrier k /\
    ring_unit (l':C ring) ((h':B->C)((g:A->B)(ring_pow r z c)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_UNIT_POW]];
    ALL_TAC] THEN
  EXISTS_TAC `(h':B->C)((g:A->B)(ring_pow r z c))` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[group_module_norm; FST] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (unit_group l') (group_carrier(galois_group(k,l') h'))
      (\f:C->C. (h':B->C)((g:A->B)(ring_pow r z c)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
    X_GEN_TAC `f:C->C` THEN STRIP_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_CONST; ABELIAN_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM;
               UNIT_GROUP_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ring_pow r (z:A) n`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `n:num`)) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
    (ASSUME `ring_homomorphism(r:A ring,k:B ring) g`)) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
    (ASSUME `ring_homomorphism(k:B ring,l':C ring) h'`)) THEN
  ASM_SIMP_TAC[RING_POW]);;
