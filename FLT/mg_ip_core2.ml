(* ========================================================================= *)
(* The data at p of J_0(2 p), the finite part inside the toric part, from    *)
(* its parts.                                                                *)
(*                                                                           *)
(*   MG_IP_CORE2   the Neron data at p of J_0(2 p), fin p inside toric p     *)
(*                                                                           *)
(* At every place (v,mm) of k over an odd prime p there are three families   *)
(* toric n, fin n, finpart n of subsets of J_0(2 p) with the clauses of      *)
(* mg_core_data (FLT/mg_ribet_jzero.ml) and fin p SUBSET toric p. The        *)
(* theorem gives them as the three parts                                     *)
(* mg_ip_toric, mg_ip_fin, mg_ip_finpart of FLT/mg_ip_defs.ml (the good      *)
(* classes killed by n; those orthogonal to all of them for the Weil         *)
(* pairing; the classes that differ from a class fixed by inertia by a good  *)
(* class), from five theorems on the parts:                                  *)
(*   MG_IP_P2       the finite part is a subgroup, stable under the Hecke    *)
(*                  algebra and under the decomposition group                *)
(*                  (FLT/mg_ip_hecke.ml);                                    *)
(*   MG_IP_P3       inertia acts on the toric part by the cyclotomic         *)
(*                  exponent; at a power of p the toric part is the whole    *)
(*                  orthogonal of the finite part; the toric part is a       *)
(*                  subgroup, stable under the decomposition group           *)
(*                  (FLT/mg_ip_dual.ml);                                     *)
(*   MG_IP_P5       T_l - (l + 1) maps the extending part into the finite    *)
(*                  part, for the primes l outside the level                 *)
(*                  (FLT/mg_ip_hecke.ml);                                    *)
(*   MG_IP_P10      at the level 2 p the finite part of the classes killed   *)
(*                  by p lies in the toric part                              *)
(*                  (FLT/mg_ip_fintoric.ml);                                 *)
(*   MG_IP_P11      at the level 2 p a subgroup of the classes killed by p   *)
(*                  that is a flat Galois module over Z_(p) lies in the      *)
(*                  extending part (FLT/mg_ip_rayk.ml).                      *)
(* The first three are stated at every level N p and used at N = 2. The five *)
(* are in the form with k algebraically closed and algebraic over the        *)
(* rational field through h and the Galois group over (rational_field,k) h;  *)
(* the statement is in the form with qbar_setting k and the prime            *)
(* subfield: the proof passes from one to the other by GALOIS_GROUP_RATIONAL *)
(* (Elliptic/ecgalq.ml) and MG_IP_ALGEBRAIC_RATIONAL (FLT/                   *)
(* mg_ip_joins.ml). What holds by definition (toric n in fin n in finpart n) *)
(* is MG_IP_TORIC_SUBSET_FIN, MG_IP_FIN_SUBSET_FINPART.                      *)
(*                                                                           *)
(* The first needs line is the file of the ordinary line at an odd prime, so *)
(* that the files below are read in the order in which that file reads them. *)
(* ========================================================================= *)

let mg_ip_core2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_g3line.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_rayk.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_gp.ml";;
type_invention_error := mg_ip_core2_saved_tie;;

let mg_ip_core2_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The three parts of the chosen instance at the level 2 p are Neron data at *)
(* p of J_0(2 p), with the finite part of level p inside the toric part.     *)
(* ------------------------------------------------------------------------- *)

let MG_IP_CORE2 = prove
 (`!(k:A ring) (h:real->A) (p:num) v mm.
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       prime p /\ ~(p = 2) /\ valuation_lies_over k (v,mm) p
       ==> ?toric fin finpart.
             mg_core_data k h 2 p (v,mm) (toric,fin,finpart) /\
             fin p SUBSET toric p`,
  MAP_EVERY MP_TAC [MG_IP_P11; MG_IP_P10] THEN
  MAP_EVERY MP_TAC [MG_IP_P5; MG_IP_P3; MG_IP_P2] THEN
  MAP_EVERY (fun s -> DISCH_THEN(LABEL_TAC s))
   ["p2"; "p3"; "p5"; "p10"; "p11"] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`h:real->A`; `p:num`; `v:A->bool`; `mm:A->bool`] THEN
  STRIP_TAC THEN
  (* the setting in the form over the rational field *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `algebraic_extension (rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MG_IP_ALGEBRAIC_RATIONAL THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 = 0) /\ ~(p divides 2)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gg") THEN
  SUBGOAL_THEN
   `inertia_group (rational_field,k) (h:real->A)
      (subring_generated k v) mm =
    inertia_group (subfield_generated k {},k) I (subring_generated k v) mm`
  (LABEL_TAC "ieq") THENL
   [ASM_REWRITE_TAC[inertia_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `mg_jzero_act (k:A ring) =
    \sg. IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`
  (LABEL_TAC "act") THENL
   [REWRITE_TAC[FUN_EQ_THM; mg_jzero_act]; ALL_TAC] THEN
  (* the first two statements at the level 2 p *)
  USE_THEN "p2" (MP_TAC o SPECL
   [`k:A ring`; `h:real->A`; `2`; `p:num`; `v:A->bool`; `mm:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "dec"))) THEN
  USE_THEN "p3" (MP_TAC o SPECL
   [`k:A ring`; `h:real->A`; `2`; `p:num`; `v:A->bool`; `mm:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  DISCH_THEN(LABEL_TAC "ina" o CONJUNCT1) THEN
  (* the three parts *)
  MAP_EVERY EXISTS_TAC
   [`mg_ip_toric (k:A ring) h 2 p (v,mm)`;
    `mg_ip_fin (k:A ring) h 2 p (v,mm)`;
    `mg_ip_finpart (k:A ring) h 2 p (v,mm)`] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "p10" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[mg_core_data] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "sub" MATCH_ACCEPT_TAC;
    GEN_TAC THEN REWRITE_TAC[MG_IP_TORIC_SUBSET_FIN] THEN
    MATCH_MP_TAC MG_IP_FIN_SUBSET_FINPART THEN ASM_REWRITE_TAC[];
    USE_THEN "hk" MATCH_ACCEPT_TAC;
    REWRITE_TAC[mg_jzero_act] THEN
    USE_THEN "ieq" (SUBST1_TAC o SYM) THEN
    USE_THEN "ina" MATCH_ACCEPT_TAC;
    DISCH_TAC THEN USE_THEN "p5" (fun th -> MATCH_MP_TAC(SPECL
     [`k:A ring`; `h:real->A`; `2`; `p:num`; `v:A->bool`; `mm:A->bool`]
     th)) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN USE_THEN "act" SUBST1_TAC THEN
    USE_THEN "p11" (fun th -> MATCH_MP_TAC(SPECL
     [`k:A ring`; `h:real->A`; `p:num`; `v:A->bool`; `mm:A->bool`] th)) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_ip_core2_saved_interface;;
type_invention_error := mg_ip_core2_saved_tie;;
