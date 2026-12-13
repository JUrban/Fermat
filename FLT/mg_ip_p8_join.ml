(* ========================================================================= *)
(* THE CLASSES OF THE FINITE PART AT p FIXED BY THE SQUARE OF U_p: FROM A    *)
(* COUNT TO THE TORIC PART.                                                  *)
(*                                                                           *)
(* J = J_0(N p), p a prime that does not divide N, at a place (v,m) over p.  *)
(* fin n and toric n are the finite and the toric part of the classes        *)
(* killed by n (mg_ip_fin, mg_ip_toric of FLT/mg_ip_defs.ml), a and b        *)
(* the two push forwards to J_0(N). The statement to be reached is: for      *)
(* some c and all j, a class x of fin (p^j) with U_p (U_p x) = x has p^c x   *)
(* in toric (p^j). MG_IP_P8_OF_COUNT derives it from a count: numbers c, d   *)
(* and, for every j, numbers u, s and a subgroup cs of fin (p^j) such that   *)
(*   - fin (p^j) is a finite subgroup killed by p^j, toric (p^j) a subgroup  *)
(*     of it on which a and b are trivial;                                   *)
(*   - the p^c-th power of a class of fin (p^j) in both kernels lies in cs;  *)
(*   - the images of fin (p^j) under a and b have at most p^u elements, cs   *)
(*     has at most p^s, the classes of J killed by p^c are at most p^d;      *)
(*   - p^(2 u + 2 s) <= CARD (fin (p^j)) * CARD (toric (p^j)).               *)
(* Then c' = e + c + 2 d serves, e the exponent of the bound for the push    *)
(* forwards of a class fixed by the square of U_p (FLT/                      *)
(* mg_ip_delta.ml); no constant depends on j.                                *)
(*                                                                           *)
(* In the intended use cs is the group of the good classes killed by p^j     *)
(* with trivial specialization and trivial push forwards, u = 2 g0 j for     *)
(* the genus g0 of X_0(N), s = (mm - 1) j for the number mm of the crossing  *)
(* points, d = 2 g c for the genus g of X_0(N p), and the last inequality    *)
(* is the count of the orthogonal of fin (p^j) under a pairing of level      *)
(* p^j with g + 1 = 2 g0 + mm.                                               *)
(*                                                                           *)
(* The proof: the bound gives (a x)^(p^e) = 1 = (b x)^(p^e), and the count   *)
(* in abelian groups (ABELIAN_GROUP_KERNEL_COUNT_INDEX_POW of FLT/           *)
(* mg_ip_count_groups.ml) does the rest.                                     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_p8_join_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_delta.ml";;
type_invention_error := true;;

let mg_ip_p8_join_saved_interface = !the_interface;;
prioritize_num();;

let MG_IP_P8_OF_COUNT = prove
 (`!(k:A ring) (h:real->A) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
     (?c d. !j. ?u s cs.
        mg_ip_fin k h N p (v,m) (p EXP j) subgroup_of jzero k h (N * p) /\
        FINITE (mg_ip_fin k h N p (v,m) (p EXP j)) /\
        (!x. x IN mg_ip_fin k h N p (v,m) (p EXP j)
             ==> group_pow (jzero k h (N * p)) x (p EXP j) =
                 group_id (jzero k h (N * p))) /\
        mg_ip_toric k h N p (v,m) (p EXP j) subgroup_of
        jzero k h (N * p) /\
        mg_ip_toric k h N p (v,m) (p EXP j) SUBSET
        mg_ip_fin k h N p (v,m) (p EXP j) /\
        cs subgroup_of jzero k h (N * p) /\
        cs SUBSET mg_ip_fin k h N p (v,m) (p EXP j) /\
        (!x. x IN mg_ip_toric k h N p (v,m) (p EXP j)
             ==> degeneracy_pushforward_pair k h N p 0 x =
                 group_id (jzero k h N) /\
                 degeneracy_pushforward_pair k h N p 1 x =
                 group_id (jzero k h N)) /\
        (!x. x IN mg_ip_fin k h N p (v,m) (p EXP j) /\
             degeneracy_pushforward_pair k h N p 0 x =
             group_id (jzero k h N) /\
             degeneracy_pushforward_pair k h N p 1 x =
             group_id (jzero k h N)
             ==> group_pow (jzero k h (N * p)) x (p EXP c) IN cs) /\
        CARD (IMAGE (degeneracy_pushforward_pair k h N p 0)
                    (mg_ip_fin k h N p (v,m) (p EXP j))) <= p EXP u /\
        CARD (IMAGE (degeneracy_pushforward_pair k h N p 1)
                    (mg_ip_fin k h N p (v,m) (p EXP j))) <= p EXP u /\
        CARD cs <= p EXP s /\
        FINITE {x | x IN group_carrier (jzero k h (N * p)) /\
                    group_pow (jzero k h (N * p)) x (p EXP c) =
                    group_id (jzero k h (N * p))} /\
        CARD {x | x IN group_carrier (jzero k h (N * p)) /\
                  group_pow (jzero k h (N * p)) x (p EXP c) =
                  group_id (jzero k h (N * p))} <= p EXP d /\
        p EXP (2 * u + 2 * s) <=
        CARD (mg_ip_fin k h N p (v,m) (p EXP j)) *
        CARD (mg_ip_toric k h N p (v,m) (p EXP j)))
     ==> ?c. !j x. x IN mg_ip_fin k h N p (v,m) (p EXP j) /\
                   hecke_module_bar k h (N * p) (hecke_gen p)
                     (hecke_module_bar k h (N * p) (hecke_gen p) x) = x
                   ==> group_pow (jzero k h (N * p)) x (p EXP c) IN
                       mg_ip_toric k h N p (v,m) (p EXP j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `d:num`
    (LABEL_TAC "cnt"))) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ ring_homomorphism (rational_field,k) (h:real->A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension (rational_field,k) (h:real->A)` THEN
    SMT_TAC[algebraic_extension; field_extension;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    DEGENERACY_PUSHFORWARD_PAIR_HECKE_RELATIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abelian_group (jzero (k:A ring) (h:real->A) (N * p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `(N:num) * p`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    JZERO_DEGENERACY_PUSHFORWARD_BOUND_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (LABEL_TAC "bd")) THEN
  EXISTS_TAC `e + c + 2 * d` THEN
  MAP_EVERY X_GEN_TAC
   [`j:num`; `x:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  INTRO_TAC "xf xm" THEN
  REMOVE_THEN "cnt" (MP_TAC o SPEC `j:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `s:num`
   (X_CHOOSE_THEN
     `cs:(((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)->bool`
     STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) ((N:num) * p)`;
    `jzero (k:A ring) (h:real->A) N`;
    `p:num`; `j:num`; `c:num`; `u:num`; `s:num`; `d:num`;
    `degeneracy_pushforward_pair (k:A ring) (h:real->A) N p 0`;
    `degeneracy_pushforward_pair (k:A ring) (h:real->A) N p 1`;
    `mg_ip_fin (k:A ring) (h:real->A) N p (v,m) (p EXP j)`;
    `mg_ip_toric (k:A ring) (h:real->A) N p (v,m) (p EXP j)`;
    `cs:(((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)->bool`]
   ABELIAN_GROUP_KERNEL_COUNT_INDEX_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "bd" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    check (fun th -> can (find_term (fun t ->
      is_const t && fst(dest_const t) = "mg_ip_fin")) (concl th))) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "xf" ACCEPT_TAC);;

the_interface := mg_ip_p8_join_saved_interface;;
type_invention_error := mg_ip_p8_join_saved_tie;;
