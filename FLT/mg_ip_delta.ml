(* ========================================================================= *)
(* THE TWO PUSH FORWARDS OF A CLASS OF p-POWER ORDER OF J_0(N p) THAT IS     *)
(* FIXED BY THE SQUARE OF U_p ARE KILLED BY A FIXED POWER OF p.              *)
(*                                                                           *)
(* For a prime p that does not divide N there is e such that for every j a   *)
(* class x of J_0(N p) killed by p^j with U_p (U_p x) = x has                *)
(*                                                                           *)
(*   p^e alpha_* x = 0   and   p^e beta_* x = 0                              *)
(*                                                                           *)
(* in J_0(N) (JZERO_DEGENERACY_PUSHFORWARD_BOUND for the Hecke operator      *)
(* along p, JZERO_DEGENERACY_PUSHFORWARD_BOUND_MODULE for the action of the  *)
(* generator hecke_gen p of the Hecke algebra, where the Hecke operators     *)
(* commute). No constant depends on j.                                       *)
(*                                                                           *)
(* How the proof goes. By the relations between the push forwards and the    *)
(* Hecke operators at p (FLT/mg_ip_degen.ml) the class a = alpha_* x         *)
(* satisfies T_p (T_p a) = (p + 1)^2 a and is killed by p^j: this is the     *)
(* antecedent of the bound on J_0(N) (EXISTS_POW_SMUL_EQ_ZERO_OF_HECKE_      *)
(* OPERATOR_BAR_HECKE_OPERATOR_BAR_EQ_SMUL of FLT/mg_jzero_bound.ml),        *)
(* which gives p^e a = 0.                                                    *)
(* Then (p + 1) b = p T_p a gives (p + 1) p^e b = 0 for b = beta_* x, and    *)
(* p^j b = 0 with p + 1 prime to p gives p^e b = 0 (GROUP_HECKE_DEGENERACY_  *)
(* BOUND of FLT/mg_ip_count_groups.ml).                                      *)
(*                                                                           *)
(* The theorems rest on the bound on J_0(N) and, for the second, on the      *)
(* commutation of the Hecke operators (CB1_J0_COMM of FLT/                   *)
(* mg_bridge_hecke.ml) and on the existence of an Atkin-Lehner automorphism  *)
(* over the rationals (through FLT/mg_ip_degen.ml).                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_delta_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_degen.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_norms.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_bound.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := true;;

let mg_ip_delta_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The bound for the Hecke operator along p.                                 *)
(* ------------------------------------------------------------------------- *)

let JZERO_DEGENERACY_PUSHFORWARD_BOUND = prove
 (`!(k:A ring) (h:real->A) N p.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p divides N)
     ==> ?e. !j x.
           x IN group_carrier (jzero k h (N * p)) /\
           group_pow (jzero k h (N * p)) x (p EXP j) =
           group_id (jzero k h (N * p)) /\
           hecke_operator_along k h (N * p) p
             (hecke_operator_along k h (N * p) p x) = x
           ==> group_pow (jzero k h N)
                 (degeneracy_pushforward_pair k h N p 0 x) (p EXP e) =
               group_id (jzero k h N) /\
               group_pow (jzero k h N)
                 (degeneracy_pushforward_pair k h N p 1 x) (p EXP e) =
               group_id (jzero k h N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ae nz pq nd" THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ ring_homomorphism (rational_field,k) (h:real->A)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ae" MP_TAC THEN
    MESON_TAC[algebraic_extension; field_extension;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    DEGENERACY_PUSHFORWARD_PAIR_HECKE_RELATIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    EXISTS_POW_SMUL_EQ_ZERO_OF_HECKE_OPERATOR_BAR_HECKE_OPERATOR_BAR_EQ_SMUL)
      THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; GROUP_NPOW] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (LABEL_TAC "bd")) THEN
  EXISTS_TAC `e:num` THEN
  MAP_EVERY X_GEN_TAC
   [`j:num`; `x:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) ((N:num) * p)`;
    `jzero (k:A ring) (h:real->A) N`;
    `degeneracy_pushforward_pair (k:A ring) (h:real->A) N p 0`;
    `degeneracy_pushforward_pair (k:A ring) (h:real->A) N p 1`;
    `hecke_operator_along (k:A ring) (h:real->A) ((N:num) * p) p`;
    `hecke_operator_along (k:A ring) (h:real->A) N p`;
    `p:num`; `j:num`; `e:num`;
    `x:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`]
   GROUP_HECKE_DEGENERACY_BOUND) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool` THEN
  STRIP_TAC THEN USE_THEN "bd" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for the action of the generator hecke_gen p of the Hecke         *)
(* algebra: where the Hecke operators commute it acts as the Hecke operator  *)
(* along p (HECKE_MODULE_BAR_HECKE_GEN).                                     *)
(* ------------------------------------------------------------------------- *)

let JZERO_DEGENERACY_PUSHFORWARD_BOUND_MODULE = prove
 (`!(k:A ring) (h:real->A) N p.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p divides N)
     ==> ?e. !j x.
           x IN group_carrier (jzero k h (N * p)) /\
           group_pow (jzero k h (N * p)) x (p EXP j) =
           group_id (jzero k h (N * p)) /\
           hecke_module_bar k h (N * p) (hecke_gen p)
             (hecke_module_bar k h (N * p) (hecke_gen p) x) = x
           ==> group_pow (jzero k h N)
                 (degeneracy_pushforward_pair k h N p 0 x) (p EXP e) =
               group_id (jzero k h N) /\
               group_pow (jzero k h N)
                 (degeneracy_pushforward_pair k h N p 1 x) (p EXP e) =
               group_id (jzero k h N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ae nz pq nd" THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ ring_homomorphism (rational_field,k) (h:real->A)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ae" MP_TAC THEN
    MESON_TAC[algebraic_extension; field_extension;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((N:num) * p = 0)` (LABEL_TAC "nz2") THENL
   [ASM_MESON_TAC[PRIME_0; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:A ring) (h:real->A) (N * p)`
  (LABEL_TAC "comm") THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier (jzero (k:A ring) (h:real->A) (N * p))
        ==> hecke_module_bar k h (N * p) (hecke_gen p) y =
            hecke_operator_along k h (N * p) p y`
  (LABEL_TAC "mu") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_MODULE_BAR_HECKE_GEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier (jzero (k:A ring) (h:real->A) (N * p))
        ==> hecke_operator_along k h (N * p) p y IN
            group_carrier (jzero k h (N * p))`
  (LABEL_TAC "uc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
    EXISTS_TAC `jzero (k:A ring) (h:real->A) ((N:num) * p)` THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_ALONG_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    JZERO_DEGENERACY_PUSHFORWARD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "bd") THEN
  MAP_EVERY X_GEN_TAC
   [`j:num`; `x:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  INTRO_TAC "xc xt xm" THEN
  USE_THEN "bd" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "xm" MP_TAC THEN ASM_SIMP_TAC[]);;

the_interface := mg_ip_delta_saved_interface;;
type_invention_error := mg_ip_delta_saved_tie;;
