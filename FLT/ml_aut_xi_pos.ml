(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE BASE CHANGE OF THE CLASSES  *)
(* OF Gamma_0(L) ALONG AN INJECTIVE HOMOMORPHISM OF RINGS.                   *)
(*                                                                           *)
(* MLXI_COEFF_MAP_MONOMORPHISM: for an injective homomorphism jf of a ring O *)
(* into a ring Fr the coefficient map along jf on Hom(Gamma_0(L), .) is      *)
(* injective, a class is parabolic if and only if its image is, and the map  *)
(* commutes with every Hecke operator T_l (l <> 0: the operators at the      *)
(* primes of L included) and with the raising combination                    *)
(* mlrsq_up = q i_1 - i_q o T_q + i_(q^2) at a prime q that does not divide  *)
(* L. MLXI_COEFF_MAP_FRACTIONS: the case of a domain and a field of          *)
(* fractions (statements over a field, as the count of an old eigenspace,    *)
(* are used on classes over the domain through it).                          *)
(*                                                                           *)
(* How the proofs go: injectivity and the parabolic classes pointwise        *)
(* (MLLIFT_COEFF_MAP_NONZERO, MLCRP_PARABOLIC_COEFF_MAP); T_l by             *)
(* MLLIFT_COEFF_MAP_HECKE_T; the raising combination by MLRSQ_COEFF_MAP_UP   *)
(* for the module Fr over O through jf, whose scalar q is that of Fr.        *)
(*                                                                           *)
(* ML_XI_LEVEL_COEFF_MAP: the coefficient map along any homomorphism of      *)
(* rings commutes with the operator of the central element. The central      *)
(* element is a sum of translates and an integer multiple, so it commutes    *)
(* with the additive map fn |-> jf o fn on the functions on the torus set    *)
(* (MLXB_AFFINE_SUM_ADDITIVE, MLXB_ELTS_COEFF); a crossed homomorphism f     *)
(* gives the crossed homomorphism g |-> jf o f g, whose restriction is the   *)
(* coefficient image of the restriction of f (MLXB_OP_COEFF_MAP).            *)
(* ========================================================================= *)

let ml_aut_xi_pos_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_xi.ml";;

let ml_aut_xi_pos_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE BASE CHANGE. For an injective homomorphism jf of rings the         *)
(* coefficient map along jf on Hom(Gamma_0(L), .) is injective, respects the *)
(* parabolic classes in both directions, commutes with every T_l (l <> 0:    *)
(* the primes of L included) and with the raising combination mlrsq_up. The  *)
(* case of a domain and a field of fractions is MLXI_COEFF_MAP_FRACTIONS.    *)
(* ========================================================================= *)

let MLXI_COEFF_MAP_MONOMORPHISM = prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) L.
     ring_monomorphism (O,Fr) jf /\ ~(L = 0)
     ==> (!f. f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O))) /\
              cohcarrier_coeff_map L
                (group_carrier(unit_group(integer_mod_ring L))) jf f =
              group_id(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module Fr)))
              ==> f = group_id(FST(cohcarrier_h1 L
                        (group_carrier(unit_group(integer_mod_ring L)))
                        (ring_module O)))) /\
         (!f. f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O)))
              ==> (cohcarrier_coeff_map L
                     (group_carrier(unit_group(integer_mod_ring L))) jf f IN
                   period_parabolic_homs
                     (cohcarrier_gamma_h L
                       (group_carrier(unit_group(integer_mod_ring L))))
                     (ring_module Fr) <=>
                   f IN period_parabolic_homs
                     (cohcarrier_gamma_h L
                       (group_carrier(unit_group(integer_mod_ring L))))
                     (ring_module O))) /\
         (!l f. ~(l = 0) /\
                f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O)))
                ==> cohcarrier_coeff_map L
                      (group_carrier(unit_group(integer_mod_ring L))) jf
                      (cohcarrier_hecke_t L
                        (group_carrier(unit_group(integer_mod_ring L))) l
                        (ring_module O) f) =
                    cohcarrier_hecke_t L
                      (group_carrier(unit_group(integer_mod_ring L))) l
                      (ring_module Fr)
                      (cohcarrier_coeff_map L
                        (group_carrier(unit_group(integer_mod_ring L))) jf
                        f)) /\
         (!q f. prime q /\ ~(q divides L) /\
                f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O)))
                ==> cohcarrier_coeff_map (L * q EXP 2)
                      (group_carrier(unit_group
                        (integer_mod_ring (L * q EXP 2)))) jf
                      (mlrsq_up O L q (ring_module O) f) =
                    mlrsq_up Fr L q (ring_module Fr)
                      (cohcarrier_coeff_map L
                        (group_carrier(unit_group(integer_mod_ring L))) jf
                        f))`,
  let top = `group_carrier(unit_group(integer_mod_ring L))` in
  let carO = CONJUNCT1(REWRITE_RULE[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE]
   (ISPECL [`O:R ring`; `L:num`; top; `ring_module (O:R ring)`]
      CARRIER_COHCARRIER_H1)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
      (FST(ring_module (O:R ring)),FST(ring_module (Fr:F ring))) (jf:R->F) /\
    group_homomorphism (ring_additive_group (O:R ring),
                        ring_additive_group (Fr:F ring)) (jf:R->F)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; FST] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->R` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`O:R ring`; `L:num`; top; `ring_module (O:R ring)`;
                   `ring_module (Fr:F ring)`; `jf:R->F`; `f:int^2^2->R`]
      MLLIFT_COEFF_MAP_NONZERO) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN ASM_MESON_TAC[];
    X_GEN_TAC `f:int^2^2->R` THEN DISCH_TAC THEN EQ_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN MATCH_MP_TAC MLCRP_PARABOLIC_COEFF_MAP THEN
      EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [carO]) THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; period_parabolic_hom] THEN
    STRIP_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC
     `(g:int^2^2) IN cohcarrier_gamma_h L
        (group_carrier(unit_group(integer_mod_ring L)))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION; o_THM] THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_0]) THEN
    MP_TAC(ISPECL [`O:R ring`; `L:num`; top; `ring_additive_group (O:R ring)`;
                   `ring_mul (O:R ring)`; `f:int^2^2->R`; `g:int^2^2`]
      COHCARRIER_H1_VALUES) THEN
    ASM_REWRITE_TAC[GSYM ring_module; CARRIER_SUBGROUP_OF;
                    MODULE_RING_MODULE; RING_ADDITIVE_GROUP];
    MAP_EVERY X_GEN_TAC [`l:num`; `f:int^2^2->R`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_HECKE_T THEN
    MAP_EVERY EXISTS_TAC [`O:R ring`; `Fr:F ring`] THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE];
    MAP_EVERY X_GEN_TAC [`q:num`; `f:int^2^2->R`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `ring_additive_group (O:R ring)`; `ring_mul (O:R ring)`;
      `ring_additive_group (Fr:F ring)`;
      `\(c:R) (x:F). ring_mul Fr ((jf:R->F) c) x`; `jf:R->F`; `L:num`;
      `q:num`; `f:int^2^2->R`] MLRSQ_COEFF_MAP_UP) THEN
    REWRITE_TAC[GSYM ring_module;
                GSYM(ISPECL [`O:R ring`; `Fr:F ring`; `jf:R->F`]
                       algebra_module)] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_ALGEBRA_MODULE] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
      REWRITE_TAC[ring_module; algebra_module; module_homomorphism] THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[mlrsq_up; algebra_module; ring_module; cohcarrier_h1;
                cohcarrier_hecke_t; product_module; FST; SND] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th])]);;

(* The base change from a domain to a field of fractions.                    *)
let MLXI_COEFF_MAP_FRACTIONS = prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) L.
     integral_domain O /\ field_of_fractions (O,Fr) jf /\ ~(L = 0)
     ==> (!f. f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O))) /\
              cohcarrier_coeff_map L
                (group_carrier(unit_group(integer_mod_ring L))) jf f =
              group_id(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module Fr)))
              ==> f = group_id(FST(cohcarrier_h1 L
                        (group_carrier(unit_group(integer_mod_ring L)))
                        (ring_module O)))) /\
         (!f. f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O)))
              ==> (cohcarrier_coeff_map L
                     (group_carrier(unit_group(integer_mod_ring L))) jf f IN
                   period_parabolic_homs
                     (cohcarrier_gamma_h L
                       (group_carrier(unit_group(integer_mod_ring L))))
                     (ring_module Fr) <=>
                   f IN period_parabolic_homs
                     (cohcarrier_gamma_h L
                       (group_carrier(unit_group(integer_mod_ring L))))
                     (ring_module O))) /\
         (!l f. ~(l = 0) /\
                f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O)))
                ==> cohcarrier_coeff_map L
                      (group_carrier(unit_group(integer_mod_ring L))) jf
                      (cohcarrier_hecke_t L
                        (group_carrier(unit_group(integer_mod_ring L))) l
                        (ring_module O) f) =
                    cohcarrier_hecke_t L
                      (group_carrier(unit_group(integer_mod_ring L))) l
                      (ring_module Fr)
                      (cohcarrier_coeff_map L
                        (group_carrier(unit_group(integer_mod_ring L))) jf
                        f)) /\
         (!q f. prime q /\ ~(q divides L) /\
                f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L)))
                  (ring_module O)))
                ==> cohcarrier_coeff_map (L * q EXP 2)
                      (group_carrier(unit_group
                        (integer_mod_ring (L * q EXP 2)))) jf
                      (mlrsq_up O L q (ring_module O) f) =
                    mlrsq_up Fr L q (ring_module Fr)
                      (cohcarrier_coeff_map L
                        (group_carrier(unit_group(integer_mod_ring L))) jf
                        f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  MATCH_MP_TAC MLXI_COEFF_MAP_MONOMORPHISM THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. THE BASE CHANGE OF THE OPERATOR. The central element is a sum of       *)
(* translates and an integer multiple, so it commutes with every additive    *)
(* map that commutes with the group; the coefficient map along a ring        *)
(* homomorphism jf of O to Fr therefore commutes with the operator of the    *)
(* central element (ML_XI_LEVEL_COEFF_MAP).                                  *)
(* ========================================================================= *)

let MLXB_GROUP_MODULE_INTEGER = prove
 (`!(r:R ring) (G:Z group) (M:X group#(R->X->X)) act.
     group_module r G M act
     ==> group_module integer_ring G
           (FST M,(\n x. group_zpow (FST M) x n)) act`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module; FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(M:X group#(R->X->X))`;
                 `SND(M:X group#(R->X->X))`] MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module integer_ring
     (FST(M:X group#(R->X->X)),(\n x. group_zpow (FST M) x n))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[MODULE_INTEGER_RING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:Z` THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
  ASM_REWRITE_TAC[FST] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:Z`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[MODULE_HOMOMORPHISM_GEN]);;

let MLXB_AFFINE_SUM_ADDITIVE = prove
 (`!(r:R ring) (r':S ring) (f:F ring) h (M:X group#(R->X->X))
    (N:Y group#(S->Y->Y)) act act' (j:X->Y) x.
     field f /\ FINITE(ring_carrier f) /\ h subgroup_of unit_group f /\
     group_module r (general_linear_group f) M act /\
     group_module r' (general_linear_group f) N act' /\
     group_homomorphism (FST M,FST N) j /\
     (!g x. g IN group_carrier(general_linear_group f) /\
            x IN group_carrier(FST M)
            ==> j (act g x) = act' g (j x)) /\
     x IN group_carrier(FST M)
     ==> j (gl2_affine_sum f h (FST M) act x) =
         gl2_affine_sum f h (FST N) act' (j x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `f:F ring`; `h:F->bool`;
    `(FST(M:X group#(R->X->X)),(\n x. group_zpow (FST M) x n))`;
    `(FST(N:Y group#(S->Y->Y)),(\n y. group_zpow (FST N) y n))`;
    `act:F^2^2->X->X`; `act':F^2^2->Y->Y`; `j:X->Y`; `x:X`]
   GL2_AFFINE_SUM_NATURAL) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MLXB_GROUP_MODULE_INTEGER];
    ASM_SMT_TAC[MLXB_GROUP_MODULE_INTEGER];
    ASM_REWRITE_TAC[group_module_homomorphism; FST] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[FST] THEN
    ASM_SMT_TAC[MLXB_GROUP_MODULE_INTEGER; group_module]]);;

let MLXB_COEFF_FUN = prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) (xs:P->bool).
     ring_homomorphism (O,Fr) jf
     ==> group_homomorphism
          (FST(product_module xs (\x:P. ring_module O)),
           FST(product_module xs (\x:P. ring_module Fr)))
          (\fn. RESTRICTION xs (\x. jf (fn x)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `fn:P->R` THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 MLXI_FUN_CLAUSES)) THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[MLXI_FUN_CLAUSES];
    MAP_EVERY X_GEN_TAC [`fn:P->R`; `gn:P->R`] THEN STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 MLXI_FUN_CLAUSES);
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[MLXI_FUN_CLAUSES]]);;

let MLXB_COORD_COEFF = mlxi_prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) p sq q y.
     ring_homomorphism (O,Fr) jf /\ prime q /\ q IN sq /\
     y IN group_carrier(FST(product_module (mgs_pairs sq)
            (\x:num->(int^2->bool)#(int^2->bool). ring_module O)))
     ==> gl2_affine_sum (integer_mod_ring q) (ml_xi_units p q)
           (FST(product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module O)))
           (ml_xi_coord_act sq q) y IN
         group_carrier(FST(product_module (mgs_pairs sq)
            (\x:num->(int^2->bool)#(int^2->bool). ring_module O))) /\
         gl2_affine_sum (integer_mod_ring q) (ml_xi_units p q)
           (FST(product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module Fr)))
           (ml_xi_coord_act sq q)
           (RESTRICTION (mgs_pairs sq) (\x. jf (y x))) =
         RESTRICTION (mgs_pairs sq)
           (\x. jf (gl2_affine_sum (integer_mod_ring q) (ml_xi_units p q)
                     (FST(product_module (mgs_pairs sq)
                       (\x:num->(int^2->bool)#(int^2->bool).
                           ring_module O)))
                     (ml_xi_coord_act sq q) y x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q:num`; `O:R ring`] MLXI_COORD_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (LABEL_TAC "mo"))] THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q:num`; `Fr:F ring`] MLXI_COORD_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mf" o CONJUNCT2)] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`O:R ring`; `integer_mod_ring q`; `ml_xi_units p q`;
      `product_module (mgs_pairs sq)
        (\x:num->(int^2->bool)#(int^2->bool). ring_module (O:R ring))`;
      `ml_xi_coord_act sq q
       :int^2^2->((num->(int^2->bool)#(int^2->bool))->R)
        ->((num->(int^2->bool)#(int^2->bool))->R)`]
     GL2_AFFINE_SUM_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                      ML_XI_UNITS_SUBGROUP];
      ALL_TAC] THEN
    REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `Fr:F ring`; `integer_mod_ring q`; `ml_xi_units p q`;
    `product_module (mgs_pairs sq)
      (\x:num->(int^2->bool)#(int^2->bool). ring_module (O:R ring))`;
    `product_module (mgs_pairs sq)
      (\x:num->(int^2->bool)#(int^2->bool). ring_module (Fr:F ring))`;
    `ml_xi_coord_act sq q
     :int^2^2->((num->(int^2->bool)#(int^2->bool))->R)
      ->((num->(int^2->bool)#(int^2->bool))->R)`;
    `ml_xi_coord_act sq q
     :int^2^2->((num->(int^2->bool)#(int^2->bool))->F)
      ->((num->(int^2->bool)#(int^2->bool))->F)`;
    `\fn:(num->(int^2->bool)#(int^2->bool))->R.
        RESTRICTION (mgs_pairs sq) (\x. (jf:R->F) (fn x))`;
    `y:(num->(int^2->bool)#(int^2->bool))->R`]
   MLXB_AFFINE_SUM_ADDITIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 ML_XI_UNITS_SUBGROUP; MLXB_COEFF_FUN] THEN
    MAP_EVERY X_GEN_TAC
     [`g:int^2^2`; `w:(num->(int^2->bool)#(int^2->bool))->R`] THEN
    STRIP_TAC THEN
    REWRITE_TAC[ml_xi_coord_act; MLSHAP_GL_INV; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:num->(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    USE_THEN "ga" (MP_TAC o SPECL
     [`group_inv (general_linear_group (integer_mod_ring q)) (g:int^2^2)`;
      `z:num->(int^2->bool)#(int^2->bool)`] o CONJUNCT1 o
      REWRITE_RULE[group_action]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let MLXB_ELTS_COEFF = mlxi_prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) p sq.
     ring_homomorphism (O,Fr) jf /\ FINITE sq /\ (!r. r IN sq ==> prime r)
     ==> !fn. fn IN group_carrier(FST(product_module (mgs_pairs sq)
                     (\x:num->(int^2->bool)#(int^2->bool). ring_module O)))
              ==> ml_xi_elts Fr p sq
                    (RESTRICTION (mgs_pairs sq) (\x. jf (fn x))) =
                  RESTRICTION (mgs_pairs sq)
                    (\x. jf (ml_xi_elts O p sq fn x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ml_xi_elts; gl2_affine_sums] THEN
  SUBGOAL_THEN
   `!l. (!q. MEM q l ==> q IN sq)
        ==> !fn. fn IN group_carrier(FST(product_module (mgs_pairs sq)
                     (\x:num->(int^2->bool)#(int^2->bool).
                         ring_module (O:R ring))))
                 ==> ITLIST
                      (\i. gl2_affine_sum (integer_mod_ring i)
                             (ml_xi_units p i)
                             (FST(product_module (mgs_pairs sq)
                               (\x:num->(int^2->bool)#(int^2->bool).
                                   ring_module O)))
                             (ml_xi_coord_act sq i)) l fn IN
                     group_carrier(FST(product_module (mgs_pairs sq)
                       (\x:num->(int^2->bool)#(int^2->bool).
                           ring_module O))) /\
                     ITLIST
                      (\i. gl2_affine_sum (integer_mod_ring i)
                             (ml_xi_units p i)
                             (FST(product_module (mgs_pairs sq)
                               (\x:num->(int^2->bool)#(int^2->bool).
                                   ring_module (Fr:F ring))))
                             (ml_xi_coord_act sq i)) l
                      (RESTRICTION (mgs_pairs sq) (\x. (jf:R->F) (fn x))) =
                     RESTRICTION (mgs_pairs sq)
                      (\x. jf (ITLIST
                         (\i. gl2_affine_sum (integer_mod_ring i)
                                (ml_xi_units p i)
                                (FST(product_module (mgs_pairs sq)
                                  (\x:num->(int^2->bool)#(int^2->bool).
                                      ring_module O)))
                                (ml_xi_coord_act sq i)) l fn x))`
  (fun th -> ASM_SIMP_TAC[th; MEM_LIST_OF_SET]) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MEM] THEN SIMP_TAC[];
    REWRITE_TAC[ITLIST; MEM]] THEN
  DISCH_TAC THEN X_GEN_TAC `fn:(num->(int^2->bool)#(int^2->bool))->R` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC
     `fn:(num->(int^2->bool)#(int^2->bool))->R`)] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLXB_COORD_COEFF THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

let MLXB_CROSSED_COEFF = prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) N m (xs:P->bool) a x0 f.
     ring_homomorphism (O,Fr) jf /\ ~(N = 0) /\ ~(m = 0) /\
     mgs_torus_set m xs a x0 /\
     f IN crossed_homomorphisms
           (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h N
               (group_carrier(unit_group(integer_mod_ring N)))))
           (product_module xs (\x:P. ring_module O))
           (ml_red_act m (mgs_fun_act m a xs))
     ==> RESTRICTION
          (cohcarrier_gamma_h N
            (group_carrier(unit_group(integer_mod_ring N))))
          (\g. RESTRICTION xs (\x. jf (f g x))) IN
         crossed_homomorphisms
           (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h N
               (group_carrier(unit_group(integer_mod_ring N)))))
           (product_module xs (\x:P. ring_module Fr))
           (ml_red_act m (mgs_fun_act m a xs))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `O:R ring`]
   MLXI_TORUS_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "car" o el 2 o CONJUNCTS)] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [mgs_torus_set]) THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `m:num`;
    `xs:P->bool`; `a:int^2^2->P->P`; `O:R ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "car" (fun c0 ->
    LABEL_TAC "gax" (REWRITE_RULE[group_action; c0] (CONJUNCT1 th)) THEN
    LABEL_TAC "afo" (REWRITE_RULE[c0] (CONJUNCT1(CONJUNCT2 th))))) THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `m:num`;
    `xs:P->bool`; `a:int^2^2->P->P`; `Fr:F ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "car" (fun c0 ->
    LABEL_TAC "aff" (REWRITE_RULE[c0] (CONJUNCT1(CONJUNCT2 th))))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `f:int^2^2->P->R` (concl th))) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  USE_THEN "car" (fun th ->
    REWRITE_TAC[th; RESTRICTION_IN_EXTENSIONAL;
                CONJUNCT2(CONJUNCT2 MLXI_FUN_CLAUSES)]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "r1"))) THEN
  SUBGOAL_THEN
   `!g x. g IN cohcarrier_gamma_h N
                 (group_carrier(unit_group(integer_mod_ring N))) /\
          x IN xs
          ==> (f:int^2^2->P->R) g x IN ring_carrier O`
  ASSUME_TAC THENL [ASM_MESON_TAC[MLXI_FUN_CLAUSES]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 MLXI_FUN_CLAUSES)) THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h N
        (group_carrier(unit_group(integer_mod_ring N))))`;
    `g:int^2^2`; `h:int^2^2`] GROUP_MUL) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h N
        (group_carrier(unit_group(integer_mod_ring N))))`;
    `g:int^2^2`] GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "aff" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  USE_THEN "gax" (fun th ->
    MP_TAC(SPECL
     [`group_inv
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h N
            (group_carrier(unit_group(integer_mod_ring N))))) g`;
      `x:P`] (CONJUNCT1 th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let MLXB_RESTRICTION_IN = prove
 (`!s (f:B->C) x. x IN s ==> RESTRICTION s f x = f x`,
  SIMP_TAC[RESTRICTION]);;

let MLXB_OP_COEFF_MAP = prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) N m (xs:P->bool) a x0 u u' z.
     ring_homomorphism (O,Fr) jf /\ ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
     mgs_torus_set m xs a x0 /\
     group_module_homomorphism O (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module O),
        product_module xs (\x:P. ring_module O))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u /\
     group_module_homomorphism Fr (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module Fr),
        product_module xs (\x:P. ring_module Fr))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u' /\
     (!fn. fn IN group_carrier(FST(product_module xs (\x:P. ring_module O)))
           ==> u' (RESTRICTION xs (\x. jf (fn x))) =
               RESTRICTION xs (\x. jf (u fn x))) /\
     z IN group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
            (ring_module O)))
     ==> cohcarrier_coeff_map (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))) jf
           (ml_xi_op O N m xs a x0 u z) =
         ml_xi_op Fr N m xs a x0 u'
           (cohcarrier_coeff_map (N * m EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
             jf z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `O:R ring`;
    `u:(P->R)->(P->R)`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "vo" (el 2 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `z:int^2^2->R` (el 3 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->R`
   (CONJUNCTS_THEN2 (LABEL_TAC "cf") (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `Fr:F ring`;
    `u':(P->F)->(P->F)`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "vf" o el 2 o CONJUNCTS)] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `Fr:F ring`; `jf:R->F`; `N:num`; `m:num`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:int^2^2->P->R`] MLXB_CROSSED_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cg")] THEN
  MP_TAC(ISPECL
   [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `O:R ring`]
   MLXI_TORUS_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "car" (el 2 (CONJUNCTS th)) THEN
                       LABEL_TAC "cl" (el 3 (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [mgs_torus_set]) THEN
  USE_THEN "cf" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "m1") THEN
  USE_THEN "vo" (fun th -> USE_THEN "cf" (fun c ->
    SUBST1_TAC(CONJUNCT2(MATCH_MP th c)))) THEN
  SUBGOAL_THEN
   `cohcarrier_coeff_map (N * m EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))) jf
      (ml_xi_restrict N m (x0:P) (f:int^2^2->P->R)) =
    ml_xi_restrict N m x0
     (RESTRICTION
       (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N))))
       (\g. RESTRICTION xs (\x. (jf:R->F) (f g x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[cohcarrier_coeff_map; ml_xi_restrict; RESTRICTION_EXTENSION;
                o_THM] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[MLXB_RESTRICTION_IN];
    ALL_TAC] THEN
  USE_THEN "vf" (fun th -> USE_THEN "cg" (fun c ->
    SUBST1_TAC(CONJUNCT2(MATCH_MP th c)))) THEN
  REWRITE_TAC[cohcarrier_coeff_map; ml_xi_restrict; RESTRICTION_EXTENSION;
              o_THM] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "cl" (MP_TAC o SPEC `y:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "m1" (MP_TAC o SPEC `cohcarrier_conj_lower m y`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[MLXB_RESTRICTION_IN] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `(f:int^2^2->P->R) (cohcarrier_conj_lower m y)` o
    check (fun th -> free_in `u':(P->F)->(P->F)` (concl th) &&
                     free_in `u:(P->R)->(P->R)` (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[MLXB_RESTRICTION_IN]);;

let ML_XI_LEVEL_COEFF_MAP = mlxi_prove
 (`!(O:R ring) (Fr:F ring) (jf:R->F) p N sq z.
     ring_homomorphism (O,Fr) jf /\ ~(N = 0) /\ FINITE sq /\
     (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     z IN group_carrier(FST(cohcarrier_h1 (N * nproduct sq (\r. r) EXP 2)
            (group_carrier(unit_group
              (integer_mod_ring (N * nproduct sq (\r. r) EXP 2))))
            (ring_module O)))
     ==> cohcarrier_coeff_map (N * nproduct sq (\r. r) EXP 2)
           (group_carrier(unit_group
             (integer_mod_ring (N * nproduct sq (\r. r) EXP 2)))) jf
           (ml_xi_level O p N sq z) =
         ml_xi_level Fr p N sq
           (cohcarrier_coeff_map (N * nproduct sq (\r. r) EXP 2)
             (group_carrier(unit_group
               (integer_mod_ring (N * nproduct sq (\r. r) EXP 2)))) jf z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ml_xi_level] THEN
  SUBGOAL_THEN
   `~(nproduct sq (\r. r) = 0) /\ coprime(nproduct sq (\r. r),N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC MLXB_OP_COEFF_MAP THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `O:R ring`; `p:num`]
      ML_XI_LEVEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `Fr:F ring`; `p:num`]
      ML_XI_LEVEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MP_TAC(ISPECL [`O:R ring`; `Fr:F ring`; `jf:R->F`; `p:num`;
                   `sq:num->bool`] MLXB_ELTS_COEFF) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]]]);;

the_interface := ml_aut_xi_pos_saved_interface;;
type_invention_error := ml_aut_xi_pos_saved_tie;;
