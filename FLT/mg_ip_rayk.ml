(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE, AT THE LEVEL 2 p: A FLAT         *)
(* SUBGROUP OF THE p-TORSION OF J_0(2 p) LIES IN THE EXTENDING PART.         *)
(*                                                                           *)
(* Setting: p an odd prime, (v,m) a place over p of an algebraic closure k   *)
(* of the rational field; fin n, toric n, finpart n the three parts of the   *)
(* classes of J_0(2 p) killed by n for the chosen instance of the covering   *)
(* (FLT/mg_ip_defs.ml).                                                      *)
(*                                                                           *)
(*  MG_IP_P11   a subgroup W of J_0(2 p) killed by p that is a flat Galois   *)
(*              module over the integers localized at p lies in finpart p    *)
(*              (MG_IP_RAYNAUD_OF_PARTS of FLT/mg_ip_rayk_base.ml: the       *)
(*              inertia group displaces the classes killed by p into fin p,  *)
(*              which lies in toric p, where it acts by the exponent of the  *)
(*              p-th roots of unity).                                        *)
(*                                                                           *)
(* That fin p lies in toric p is MG_IP_P10 of FLT/mg_ip_fintoric.ml;         *)
(* the displacement by the inertia group is MG_IP_P1 of                      *)
(* FLT/mg_ip_cover.ml, the action on the toric part MG_IP_P3 of              *)
(* FLT/mg_ip_dual.ml. The file pins the numeral priorities after its         *)
(* needs lines and restores the interface and the type invention flag at its *)
(* end.                                                                      *)
(* ========================================================================= *)

let mg_ip_rayk_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_fintoric.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_rayk_base.ml";;
type_invention_error := mg_ip_rayk_saved_tie;;

let mg_ip_rayk_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A flat subgroup of the p-torsion of J_0(2 p) lies in the extending part.  *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P11 = prove
 (`!(k:A ring) (h:real->A) (p:num) v m.
    qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
    prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p
    ==> !W. W subgroup_of jzero k h (2 * p) /\
            (!x. x IN W
                 ==> group_pow (jzero k h (2 * p)) x p =
                     group_id (jzero k h (2 * p))) /\
            flat_galois_module
              (subring_generated k (rat_localized_at k p),k) (\x. x)
              (subgroup_generated (jzero k h (2 * p)) W)
              (\sg. IMAGE (frag_extend (frag_of o
                             IMAGE (laurent_coeffmap (k,k) sg))))
            ==> W SUBSET mg_ip_finpart k h 2 p (v,m) p`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hq pp p2 vlo" THEN
  MATCH_MP_TAC MG_IP_RAYNAUD_OF_PARTS THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `algebraically_closed_field (k:A ring) /\
    algebraic_extension (rational_field,k) (h:real->A)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "qb" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MG_IP_ALGEBRAIC_RATIONAL THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MG_IP_P1 THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    MATCH_MP_TAC MG_IP_P10 THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `2`; `p:num`; `v:A->bool`;
                   `m:A->bool`] MG_IP_P3) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(fun th ->
      MATCH_ACCEPT_TAC(SPEC `p:num` (CONJUNCT1 th)))]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_rayk_saved_interface;;
type_invention_error := mg_ip_rayk_saved_tie;;
