(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE STATEMENT (GP) AT THE LEVEL  *)
(* 2 p FOLLOWS FROM THE INSTANCES OF THE COVERING.                           *)
(*                                                                           *)
(*  MG_GP_HYP                                                                *)
(*     at every place (v,m) over an odd prime p of an algebraically          *)
(*     closed field k that is algebraic over the rational field, and at      *)
(*     every level N <> 0 prime to p, there is an instance of the covering   *)
(*     of X_0(N p) (MG_IP_INSTANCE_EXISTS, FLT/mg_ip_exists.ml), so in       *)
(*     the setting qbar_setting k, at the level 2 p, a class killed by p     *)
(*     that is fixed by the elements of the inertia group which fix the p-th *)
(*     roots of unity and p-th roots of finitely many units lies in the      *)
(*     extending part.                                                       *)
(*                                                                           *)
(* The proof: MG_GP_HYP_OF_INSTANCE (FLT/mg_cover_gp_join.ml) asks for       *)
(* an instance at the level 2 and for the genus 0 of X_0(2) over the residue *)
(* field of the place. The instance is the one at N = 2 (an odd prime        *)
(* does not divide 2; a field in the setting qbar_setting is algebraic over  *)
(* the rational field through any homomorphism, MG_IP_ALGEBRAIC_RATIONAL of  *)
(* FLT/mg_ip_joins.ml); the genus is                                         *)
(* X0_FUNCTION_FIELD_TWO_RESIDUE_GENUS_ZERO (FLT/mg_x0two_genus.ml).         *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/mg_cover_gp_join.ml  MG_GP_HYP_OF_INSTANCE                          *)
(*   FLT/mg_ip_joins.ml       MG_IP_ALGEBRAIC_RATIONAL                       *)
(*   FLT/mg_x0two_genus.ml    X0_FUNCTION_FIELD_TWO_RESIDUE_GENUS_ZERO       *)
(*   FLT/mg_ip_exists.ml      MG_IP_INSTANCE_EXISTS                          *)
(* One more line stands for the order only (FLT/                             *)
(* modcurve_phitwoeval.ml), and the numeral priorities are set before it and *)
(* before the line after it, so that every file is read under the priorities *)
(* of a fresh load of the line that brings it. The file pins the numeral     *)
(* priorities after its needs lines and restores the interface and the type  *)
(* invention flag at its end.                                                *)
(* ========================================================================= *)

let mg_ip_gp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_gp_join.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_joins.ml";;
(* for the order: the next line is read under the priorities of a fresh  *)
(* load of the line after it                                             *)
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phitwoeval.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0two_genus.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := mg_ip_gp_saved_tie;;

let mg_ip_gp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

let MG_GP_HYP = prove
 (`!(k:A ring) (h:real->A) (p:num) v m (n:num) (u:num->A) (b:num->A) x.
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
       (!i. i < n ==> ring_unit (subring_generated k v) (u i)) /\
       (!i s. i < n /\
              s IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (ring_of_integers k)
                       (m INTER ring_carrier(ring_of_integers k)))
              ==> s(u i) = u i) /\
       (!i. i < n ==> b i IN ring_carrier k /\ ring_pow k (b i) p = u i) /\
       x IN group_carrier(jzero k h (2 * p)) /\
       group_pow (jzero k h (2 * p)) x p = group_id(jzero k h (2 * p)) /\
       (!s. s IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (ring_of_integers k)
                     (m INTER ring_carrier(ring_of_integers k))) /\
            (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                 ==> s z = z) /\
            (!i. i < n ==> s(b i) = b i)
            ==> IMAGE (frag_extend
                        (frag_of o IMAGE (laurent_coeffmap (k,k) s))) x = x)
       ==> x IN mg_ip_finpart k h 2 p (v,m) p`,
  MP_TAC MG_IP_INSTANCE_EXISTS THEN
  DISCH_THEN(LABEL_TAC "inst") THEN GEN_TAC THEN
  MATCH_MP_TAC MG_GP_HYP_OF_INSTANCE THEN
  MAP_EVERY X_GEN_TAC [`h:real->A`; `p:num`; `v:A->bool`; `m:A->bool`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [USE_THEN "inst" MATCH_MP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MG_IP_ALGEBRAIC_RATIONAL THEN
      ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]];
    MATCH_MP_TAC X0_FUNCTION_FIELD_TWO_RESIDUE_GENUS_ZERO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_gp_saved_interface;;
type_invention_error := mg_ip_gp_saved_tie;;
