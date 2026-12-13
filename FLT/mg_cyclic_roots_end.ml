(* ========================================================================= *)
(* THE CYCLIC SUBGROUPS OF AN ELLIPTIC CURVE WITH TRANSCENDENTAL INVARIANT   *)
(* AND THE ROOTS OF THE MODULAR POLYNOMIAL.                                  *)
(*                                                                           *)
(* Let k0 be a field, (c,m) modular polynomial data of level N, kf a field   *)
(* over k0 in which N is not 0, E a Weierstrass curve over kf with           *)
(* discriminant not 0 whose invariant j is transcendental over k0, and om a  *)
(* field over kf over which E has N^2 points killed by N. Then there is a    *)
(* bijection th of the cyclic subgroups of N elements of E over om onto the  *)
(* roots in om of the modular polynomial at j, and th (sg hs) = sg (th hs)   *)
(* for the automorphisms sg of om over kf.                                   *)
(*                                                                           *)
(* EXISTS_EQUIV_CYCLIC_SUBGROUP_ISROOT_MODULAR_POLYNOMIAL: the statement     *)
(* with the two sets given by predicates. It is CYCLIC_ROOTS_DESCENT of      *)
(* FLT/mg_cyclic_roots_transfer.ml (th hs is the element of om whose         *)
(* image in an algebraic closure L of om is the invariant of the quotient    *)
(* of E over L by the image of hs), whose antecedent, the irreducibility     *)
(* of the modular polynomial over the field of rational functions over       *)
(* k0, is MODULAR_POLYNOMIAL_DATA_IRREDUCIBLE_MAP_RATFUNC of                 *)
(* FLT/mg_modpoly_irreducible_ratfunc.ml, used at k0 itself.                 *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_cyclic_roots_end_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cyclic_roots_model.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckecfibre.ml";;
type_invention_error := false;;
needs "FLT/mg_cyclic_roots_transfer.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/curveabelthm.ml";;
needs "FLT/curvepic0finite.ml";;
needs "FLT/curvetaterank.ml";;
needs "FLT/modcurve_cuspinftybar.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_phiirred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := false;;
needs "FLT/mg_modpoly_irreducible_ratfunc.ml";;

let mg_cyclic_roots_end_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The bijection, with th hs the element of om whose image in an             *)
(* algebraic closure of om is the invariant of the quotient by hs            *)
(* (CYCLIC_ROOTS_DESCENT). The irreducibility of the modular polynomial      *)
(* over the field of rational functions over k0 is used at k0 itself.        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_EQUIV_CYCLIC_SUBGROUP_ISROOT_MODULAR_POLYNOMIAL =
 prove
 (`!(k0:A ring) N (c:num->num->int) m (kf:B ring) (om:C ring)
  (i1:A->B) (i2:B->C) a1 a2 a3 a4 a6.
     field k0 /\ ~(N = 0) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
       (laurent_qexpand rational_field N (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field) /\
     field kf /\ field om /\
     ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,om) i2 /\
     ~(ring_of_num kf N = ring_0 kf) /\
     a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
     a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
     a6 IN ring_carrier kf /\
     ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
     transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
     FINITE {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                           P N = NONE} /\
     CARD {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
               group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                         P N = NONE} = N EXP 2
     ==> ?cyc isroot th.
          (!hs. cyc hs <=>
                hs subgroup_of
                  ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                cyclic_group
                 (subgroup_generated
                   (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
                FINITE hs /\ CARD hs = N) /\
          (!y. isroot y <=>
               y IN ring_carrier om /\
               ring_sum om (0..m)
                (\a. ring_mul om
                       (ring_sum om (0..m)
                         (\b. ring_mul om (ring_of_int om (c a b))
                                (ring_pow om
                                   (i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) b)))
                       (ring_pow om y a)) = ring_0 om) /\
          (!hs. cyc hs ==> isroot (th hs)) /\
          (!hs hs'. cyc hs /\ cyc hs' /\ th hs = th hs' ==> hs = hs') /\
          (!y. isroot y ==> ?hs. cyc hs /\ th hs = y) /\
          (!sg hs. sg IN group_carrier(galois_group (kf,om) i2) /\ cyc hs
                   ==> th (IMAGE (ec_map sg) hs) = sg (th hs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num (k0:A ring) N = ring_0 k0)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `i1:A->B`) THEN
    ASM_REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`)];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_IRREDUCIBLE_MAP_RATFUNC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPEC `om:C ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`L:(C#num)ring`; `i3:C->C#num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`; `kf:B ring`;
    `om:C ring`; `L:(C#num)ring`; `i1:A->B`; `i2:B->C`; `i3:C->C#num`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] CYCLIC_ROOTS_DESCENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:((C#C)option->bool)->C` (fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i l))
     ["d0",0; "d1",1; "d2",2; "d3",3; "d4",4])) THEN
  MAP_EVERY EXISTS_TAC
   [`\hs. hs subgroup_of
            ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
          cyclic_group
           (subgroup_generated
             (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
          FINITE hs /\ CARD hs = N`;
    `\y. y IN ring_carrier om /\
         ring_zpoly2 (om:C ring) c m
          ((i2:B->C) (ec_jinv (kf:B ring,a1,a2,a3,a4,a6))) y = ring_0 om`;
    `th:((C#C)option->bool)->C`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[];
    REWRITE_TAC[ring_zpoly2];
    X_GEN_TAC `hs:(C#C)option->bool` THEN REWRITE_TAC[GSYM HAS_SIZE] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "d0" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "d1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[GSYM HAS_SIZE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "d2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM HAS_SIZE] THEN USE_THEN "d3" ACCEPT_TAC;
    REWRITE_TAC[GSYM HAS_SIZE] THEN USE_THEN "d4" ACCEPT_TAC]);;


the_interface := mg_cyclic_roots_end_saved_interface;;
type_invention_error := mg_cyclic_roots_end_saved_tie;;
