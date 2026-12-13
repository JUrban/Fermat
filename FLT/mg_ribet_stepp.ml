(* ========================================================================= *)
(* Level lowering, the step at p: an integral model that is semistable and   *)
(* peu ramifiee at an odd prime p, with irreducible p-torsion, and           *)
(* residually modular of a level M that p divides exactly once, is           *)
(* residually modular of level M DIV p: lemmas of the proof.                 *)
(* The step for the Frey model stands in                                     *)
(* FLT/mg_g8_close.ml, behind the statements on the Jacobians J_0(n)         *)
(* that it uses: MG_STEPP_POINT and MG_NOT_RM_2P, MG_SPF (from the Neron     *)
(* data at the level 2 p alone).                                             *)
(*                                                                           *)
(* The theorems of this file.                                                *)
(*   MG_EC_FLAT_QBAR, MG_EC_INERTIA_SQUARE, MG_STEPP_ENGINE                  *)
(*                    the curve over k at p and the engine of the step       *)
(*   MG_STEPP_SETTING, MG_FREY_AT_P                                          *)
(*                    a place over p; the Frey model at p                    *)
(*                                                                           *)
(* How the proof goes. Let M = N p. The realization gives a maximal ideal m  *)
(* over p and an embedding iota of the p-torsion of the curve into the       *)
(* m-torsion of J_0(N p). The p-torsion is a flat Galois module over Z_(p)   *)
(* (MG_EC_FLAT_QBAR, from FLT/ectateh11.ml), so its image lies in the        *)
(* part finpart p of the Neron data (raynaud). The ideal m is not            *)
(* Eisenstein (NOT_IS_EVENTUALLY_EISENSTEIN_OF_MOD_REP_IS_IRREDUCIBLE), and  *)
(* T_l - (l + 1) maps finpart p into fin p, so the image lies in fin p       *)
(* (MG_MODULE_TORSION_IN_SUBMODULE). An inertia element at p that squares    *)
(* the p-th roots of unity squares the elements of toric p, but not every    *)
(* point of the p-torsion (MG_EC_INERTIA_SQUARE: its determinant is 2, not   *)
(* 4). So some iota R lies in fin p and not in toric p (MG_STEPP_ENGINE),    *)
(* which gives m-torsion of lower level in J_0(N), and the way back gives    *)
(* RM(N). At N = 2 with fin p inside toric p this is a contradiction.        *)
(*                                                                           *)
(* The general lemmas of the proof (MG_MODULE_TORSION_IN_SUBMODULE,          *)
(* MG_EC_GALOIS_REP_POW_SCALAR, MG_EC_QBAR_FACTS, MG_HECKE_ALG_OF_INT) are   *)
(* in FLT/mg_ribet_lib.ml.                                                   *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/ecflatconv.ml            CVW_FLAT_TORS, CVN_INDEX_NOT_MULTIPLE      *)
(*   FLT/ectateh11.ml             EC_GALOIS_REP_FLAT_AT_SEMISTABLE_          *)
(*                                     BASE_CHANGE                           *)
(*   FLT/tateidentities.ml        TATE_SERIES_IDENTITIES (read by            *)
(*                                     FLT/ectateh11.ml)                     *)
(*   FLT/eventuallyeisenstein.ml  NOT_IS_EVENTUALLY_EISENSTEIN_OF_MOD_       *)
(*                                     REP_IS_IRREDUCIBLE                    *)
(*   FLT/mg_ribet_lib.ml          MG_EC_QBAR_FACTS, mg_asm_mp_then and       *)
(*                                     the other shared lemmas; through it   *)
(*                                     FLT/mg_ribet_jzero.ml                 *)
(*                                     (mg_core_data, mg_jzero_act),         *)
(*                                     FLT/jzerohecke.ml (MODULE_HECKE_      *)
(*                                     MODULE_BAR), Elliptic/ecgalrep.ml     *)
(*                                     (EC_GALOIS_REP_DET, EC_TORSION_BASIS_ *)
(*                                     EXISTS)                               *)
(*   FLT/mf_heckeqcoeffap.ml      VALUATION_LIES_OVER_EXISTS                 *)
(*   FLT/cycloinertia.ml          QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_         *)
(*                                     POWER                                 *)
(*   FLT/localfield_l2g.ml        PADIC_EMBEDDING_EXISTS                     *)
(*   Elliptic/freypkg.ml               FREY_CURVE_INT_DISC_INDEX_P           *)
(* The lines marked "for the order" bring files of the closure of            *)
(* FLT/mg_ribet_lib.ml under the numeral priorities of a fresh load of       *)
(* that file (they do not pin their own); every other line but the first     *)
(* has a pin for the same reason. The file pins the priorities for its own   *)
(* text and restores the interface and the type invention flag at its end.   *)
(* ========================================================================= *)

let mg_ribet_stepp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ecflatconv.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ectateh11.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/eventuallyeisenstein.ml";;
(* for the order *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_laurent.ml";;
(* for the order *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jq.ml";;
(* for the order *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_x0.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ribet_lib.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeqcoeffap.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/localfield_l2g.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Elliptic/freypkg.ml";;
type_invention_error := mg_ribet_stepp_saved_tie;;

let mg_ribet_stepp_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The curve over k at the prime p.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The p-torsion of a model that is semistable and peu ramifiee at an odd    *)
(* prime p is a flat Galois module over Z_(p) inside k: the flatness of the  *)
(* representation after the base change F_p -> F_p (FLT/ectateh11.ml)        *)
(* and CVW_FLAT_TORS of FLT/ecflatconv.ml.                                   *)
(* ------------------------------------------------------------------------- *)

let MG_EC_FLAT_QBAR = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 p.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
        ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
         ==> ~((&p:int) divides ec_c4(integer_ring,a1,a2,a3,a4,a6))) /\
        ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
         ==> ?e D. ec_disc(integer_ring,a1,a2,a3,a4,a6) =
                   (&p:int) pow (p * e) * D /\
                   ~((&p:int) divides D))
        ==> flat_galois_module
             (subring_generated k (rat_localized_at k p),k) (\x. x)
             (subgroup_generated
               (ec_group(k,ring_of_int k a1,ring_of_int k a2,ring_of_int k a3,
                           ring_of_int k a4,ring_of_int k a6))
               (ec_tors(k,ring_of_int k a1,ring_of_int k a2,ring_of_int k a3,
                          ring_of_int k a4,ring_of_int k a6) p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`] MG_EC_QBAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k a1:A`; `ring_of_int k a2:A`;
      `ring_of_int k a3:A`; `ring_of_int k a4:A`; `ring_of_int k a6:A`;
      `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
    (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPEC `padic_number_field p` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`
   (X_CHOOSE_THEN
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`; `k:A ring`]
   PADIC_EMBEDDING_EXISTS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `e:A->((num->int->bool)#(num->int->bool)->bool)#num`) THEN
  MATCH_MP_TAC(INST_TYPE [`:int`,`:K`] CVW_FLAT_TORS) THEN
  MAP_EVERY EXISTS_TAC
   [`integer_mod_ring p`; `\x:int. x`; `P:(A#A)option`; `Q:(A#A)option`] THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               PRIME_IMP_NZ; RING_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC(INST_TYPE
   [`:((num->int->bool)#(num->int->bool)->bool)#num`,`:C`]
   EC_GALOIS_REP_FLAT_AT_SEMISTABLE_BASE_CHANGE) THEN
  MAP_EVERY EXISTS_TAC
   [`c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`;
    `e:A->((num->int->bool)#(num->int->bool)->bool)#num`] THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ; RING_HOMOMORPHISM_ID]);;

(* ------------------------------------------------------------------------- *)
(* Inertia at p does not act on the p-torsion through the cyclotomic         *)
(* exponent: for an odd prime p and a place (v,mm) of k over p there are an  *)
(* inertia element sg that squares the p-th roots of unity and a point R of  *)
(* order dividing p with sg R different from 2 R. For such an sg exists      *)
(* (QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER of FLT/cycloinertia.ml),         *)
(* its determinant on the p-torsion is 2 (EC_GALOIS_REP_DET of               *)
(* Elliptic/ecgalrep.ml), and the scalar 2 has determinant 4.                *)
(* ------------------------------------------------------------------------- *)

let MG_EC_INERTIA_SQUARE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 p v mm.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
        valuation_lies_over k (v,mm) p
        ==> ?sg R.
              sg IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                        (subring_generated k v) mm) /\
              (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                   ==> sg z = ring_pow k z 2) /\
              R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                            ring_of_int k a3,ring_of_int k a4,
                            ring_of_int k a6) p /\
              ~(ec_map sg R =
                group_pow (ec_group (k,ring_of_int k a1,ring_of_int k a2,
                                     ring_of_int k a3,ring_of_int k a4,
                                     ring_of_int k a6)) R 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`] MG_EC_QBAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k a1:A`; `ring_of_int k a2:A`;
      `ring_of_int k a3:A`; `ring_of_int k a4:A`; `ring_of_int k a6:A`;
      `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
    (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `1`;
                 `&2:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; EXP_1] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_LE; INT_OF_NUM_LT;
                INT_OF_NUM_EQ; GSYM num_coprime] THEN
    ASM_REWRITE_TAC[ARITH] THEN CONJ_TAC THENL
     [UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `3 <= p` THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sg:A->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(sg:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) mm)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k a1:A`; `ring_of_int k a2:A`;
    `ring_of_int k a3:A`; `ring_of_int k a4:A`; `ring_of_int k a6:A`;
    `p:num`; `P:(A#A)option`; `Q:(A#A)option`; `sg:A->A`; `2`]
   MG_EC_GALOIS_REP_POW_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 MOD p = 2` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_det (integer_mod_ring p):int^2^2->int`) THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k a1:A`; `ring_of_int k a2:A`; `ring_of_int k a3:A`;
    `ring_of_int k a4:A`; `ring_of_int k a6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`; `sg:A->A`] EC_GALOIS_REP_DET) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(&2:int) IN ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; INTEGER_MOD_RING_POW] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SUBGOAL_THEN `(&2:int) = &2 rem &p` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `(&2 == &4) (mod p) ==> (p:int) divides &2`)) THEN
  REWRITE_TAC[GSYM num_divides] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  UNDISCH_TAC `3 <= p` THEN ARITH_TAC);;

(* ========================================================================= *)
(* The engine at p (with the p-torsion of the curve for its module V): under *)
(* the Neron data mg_core_data at the level N p and a realization iota of    *)
(* the p-torsion in the m-torsion of J_0(N p), some iota R lies in fin p and *)
(* not in toric p.                                                           *)
(* The image of iota is a flat Galois module, so it lies in finpart p        *)
(* (raynaud); m is not Eisenstein, so it lies in fin p                       *)
(* (MG_MODULE_TORSION_IN_SUBMODULE); and the inertia element of              *)
(* MG_EC_INERTIA_SQUARE squares toric p but not the point R.                 *)
(* ========================================================================= *)

(* The terms of the proofs are written with a variable Ek for the curve     *)
(* over k and Jt, et for J_0(N p) with its Hecke action; mgs_inst puts the   *)
(* terms in. The classes of J_0 have the type mg_jzero_class                 *)
(* (FLT/mg_ribet_jzero.ml).                                                  *)

let mgs_inst =
  let ek =
   `(k:A ring,ring_of_int k (a1:int),ring_of_int k (a2:int),
     ring_of_int k (a3:int),ring_of_int k (a4:int),ring_of_int k (a6:int))`
  and jt = `jzero (k:A ring) (h:real->A) (N * p)`
  and et = `hecke_module_bar (k:A ring) (h:real->A) (N * p)` in
  fun tm ->
    let fv = frees tm in
    let pick n t =
      try [t,find (fun v -> fst(dest_var v) = n &&
                            type_of v = type_of t) fv]
      with Failure _ -> [] in
    vsubst (pick "Ek" ek @ pick "Jt" jt @ pick "et" et) tm;;

let MG_STEPP_ENGINE = prove
 (`!(k:A ring) (h:real->A) a1 a2 a3 a4 a6 p N v mm toric fin finpart m iota.
      qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
      prime p /\ ~(p = 2) /\
      ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
      ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
       ==> ~((&p:int) divides ec_c4(integer_ring,a1,a2,a3,a4,a6))) /\
      ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\
      ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
       ==> ?e D. ec_disc(integer_ring,a1,a2,a3,a4,a6) =
                 (&p:int) pow (p * e) * D /\
                 ~((&p:int) divides D)) /\
      ~(N = 0) /\ valuation_lies_over k (v,mm) p /\
      (!l. prime l ==> hecke_inputs_along k h (N * p) l) /\
      hecke_operators_commute_bar k h (N * p) /\
      mg_core_data k h N p (v,mm) (toric,fin,finpart) /\
      maximal_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
      (!l. prime l /\ ec_good_prime_for (a1,a2,a3,a4,a6) l /\
           ~(l divides N * p) /\ ~(l = p)
           ==> ring_sub hecke_alg (hecke_gen l)
                 (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l)) IN m) /\
      group_homomorphism
       (subgroup_generated
         (ec_group (k,ring_of_int k a1,ring_of_int k a2,ring_of_int k a3,
                    ring_of_int k a4,ring_of_int k a6))
         (ec_tors (k,ring_of_int k a1,ring_of_int k a2,ring_of_int k a3,
                   ring_of_int k a4,ring_of_int k a6) p),
        jzero k h (N * p)) iota /\
      (!R R'. R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                            ring_of_int k a3,ring_of_int k a4,
                            ring_of_int k a6) p /\
              R' IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                             ring_of_int k a3,ring_of_int k a4,
                             ring_of_int k a6) p /\
              iota R = iota R'
              ==> R = R') /\
      (!sg R. sg IN group_carrier
                      (galois_group (subfield_generated k {},k) I) /\
              R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                            ring_of_int k a3,ring_of_int k a4,
                            ring_of_int k a6) p
              ==> iota (ec_map sg R) = mg_jzero_act k sg (iota R)) /\
      (!R. R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                         ring_of_int k a3,ring_of_int k a4,
                         ring_of_int k a6) p
           ==> iota R IN
               hecke_torsion
                (jzero k h (N * p),hecke_module_bar k h (N * p)) m)
      ==> ?R. R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                            ring_of_int k a3,ring_of_int k a4,
                            ring_of_int k a6) p /\
              iota R IN fin p /\ ~(iota R IN toric p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["fsub"; "incl"; "fhecke"; "itor"; "eis"; "ray"]
          (CONJUNCTS(GEN_REWRITE_RULE I [mg_core_data] th)))) THEN
  REMOVE_THEN "eis" (fun th -> FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    LABEL_TAC "eis" (MP th (CONJ a b))))) THEN
  REMOVE_THEN "ray" (fun th -> FIRST_ASSUM(fun a ->
    LABEL_TAC "ray" (MP th a))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`] MG_EC_QBAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   (mgs_inst `ec_tors (Ek:(A)ring#A#A#A#A#A) p subgroup_of ec_group Ek`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mgs_inst
     `group_carrier
       (subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                           (ec_tors Ek p)) = ec_tors Ek p`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!sg:A->A.
      sg IN group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) mm)
      ==> sg IN group_carrier(galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "inert") THENL
   [REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  (* The image of iota lies in finpart p: raynaud. *)
  SUBGOAL_THEN
   (mgs_inst
     `IMAGE (iota:(A#A)option->mg_jzero_class)
            (ec_tors (Ek:(A)ring#A#A#A#A#A) p) SUBSET finpart (p:num)`)
  ASSUME_TAC THENL
   [USE_THEN "ray" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [mgs_inst `subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                                     (ec_tors Ek p)`;
        `jzero (k:A ring) (h:real->A) (N * p)`;
        `iota:(A#A)option->mg_jzero_class`] SUBGROUP_GROUP_IMAGE) THEN
      ASM_REWRITE_TAC[group_image];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `R:(A#A)option` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [mgs_inst `subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                                     (ec_tors Ek p)`;
        `jzero (k:A ring) (h:real->A) (N * p)`;
        `iota:(A#A)option->mg_jzero_class`; `R:(A#A)option`; `p:num`]
       GRA_HOM_TORSION) THEN
      ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; SUBGROUP_GENERATED] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      UNDISCH_TAC
       (mgs_inst
         `(R:(A#A)option) IN ec_tors (Ek:(A)ring#A#A#A#A#A) p`) THEN
      ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM];
      MATCH_MP_TAC(INST_TYPE [`:(A#A)option`,`:V`]
        FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
      MAP_EVERY EXISTS_TAC
       [mgs_inst `subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                                     (ec_tors Ek p)`;
        `\g:A->A. ec_map g:(A#A)option->(A#A)option`;
        `iota:(A#A)option->mg_jzero_class`] THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MG_EC_FLAT_QBAR THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`iota:(A#A)option->mg_jzero_class`;
          mgs_inst `subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                                       (ec_tors Ek p)`;
          `jzero (k:A ring) (h:real->A) (N * p)`]
         GROUP_ISOMORPHISM_ONTO_IMAGE) THEN
        ASM_REWRITE_TAC[group_image] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[group_monomorphism];
        ASM_SIMP_TAC[RAT_LOCALIZED_AT_GALOIS_GROUP] THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* A prime outside N p at which m is not Eisenstein. *)
  SUBGOAL_THEN
   `?l0. prime l0 /\ ~(l0 divides N * p) /\
         ~(ring_sub hecke_alg (hecke_gen l0)
             (poly_const integer_ring (&l0 + &1:int)) IN m)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `p:num`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
      `a6:int`; `{l:num | l divides N * p}`; `0`;
      `m:((num->num)->int)->bool`]
     NOT_IS_EVENTUALLY_EISENSTEIN_OF_MOD_REP_IS_IRREDUCIBLE) THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; MULT_EQ_0; MULT_CLAUSES; DIVIDES_0;
                 PRIME_IMP_NZ; MAXIMAL_IMP_RING_IDEAL; IN_ELIM_THM;
                 INT_POW; INT_MUL_LID] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
        REWRITE_TAC[proper_ideal; PSUBSET] THEN MESON_TAC[];
        X_GEN_TAC `l:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(p divides N * p)` THEN
        REWRITE_TAC[NUMBER_RULE `(p:num) divides N * p`]];
      REWRITE_TAC[is_eventually_eisenstein; NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `{l:num | l divides N * p}`) THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; MULT_EQ_0; PRIME_IMP_NZ;
                   IN_ELIM_THM] THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* The image of iota lies in fin p. *)
  SUBGOAL_THEN
   (mgs_inst
     `!R:(A#A)option.
         R IN ec_tors (Ek:(A)ring#A#A#A#A#A) p
         ==> (iota:(A#A)option->mg_jzero_class) R IN fin (p:num)`)
  ASSUME_TAC THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`hecke_alg`; `jzero (k:A ring) (h:real->A) (N * p)`;
      `hecke_module_bar (k:A ring) (h:real->A) (N * p)`;
      `m:((num->num)->int)->bool`;
      `(fin:num->mg_jzero_class->bool) p`;
      `ring_sub hecke_alg (hecke_gen l0)
         (poly_const integer_ring (&l0 + &1:int))`]
     MG_MODULE_TORSION_IN_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "hecke_torsion")) (concl th)
      then mg_asm_mp_then
            (STRIP_ASSUME_TAC o REWRITE_RULE[hecke_torsion; IN_ELIM_THM])
            (SPEC `R:(A#A)option` th)
      else failwith "") THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN USE_THEN "fhecke" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_SUB THEN
      REWRITE_TAC[hecke_alg; hecke_gen; POLY_VAR; POLY_CONST; INTEGER_RING;
                  IN_UNIV; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "eis" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The point outside toric p. *)
  MP_TAC(ISPECL [`k:A ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`; `p:num`; `v:A->bool`; `mm:A->bool`]
    MG_EC_INERTIA_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:A->A`
    (X_CHOOSE_THEN `R0:(A#A)option` STRIP_ASSUME_TAC)) THEN
  USE_THEN "inert" (mg_asm_mp_then ASSUME_TAC o SPEC `sg:A->A`) THEN
  EXISTS_TAC `R0:(A#A)option` THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   (mgs_inst
     `~(ec_map (sg:A->A) (R0:(A#A)option) =
        group_pow (ec_group (Ek:(A)ring#A#A#A#A#A)) R0 2)`) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let c = snd(strip_forall(concl th)) in
    if is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
       is_var(rand(rand c))
    then MATCH_MP_TAC th else failwith "") THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k a1:A`; `ring_of_int k a2:A`; `ring_of_int k a3:A`;
      `ring_of_int k a4:A`; `ring_of_int k a6:A`; `sg:A->A`]
     EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS
     (mgs_inst
       `group_pow (Jt:(mg_jzero_class)group)
                  ((iota:(A#A)option->mg_jzero_class) R0) 2`) THEN
    CONJ_TAC THENL
     [USE_THEN "itor" (mg_asm_mp_then (SUBST1_TAC o SYM) o SPECL
       [`p:num`; `sg:A->A`; `2`;
        `(iota:(A#A)option->mg_jzero_class) R0`]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [mgs_inst `subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                                     (ec_tors Ek p)`;
        `jzero (k:A ring) (h:real->A) (N * p)`;
        `iota:(A#A)option->mg_jzero_class`] GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
      DISCH_THEN(MP_TAC o SPECL [`R0:(A#A)option`; `2`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]]);;

(* ========================================================================= *)
(* The step at p.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The field k has a homomorphism of the rationals and a place over p.       *)
(* ------------------------------------------------------------------------- *)

let MG_STEPP_SETTING = prove
 (`!(k:A ring) p.
      qbar_setting k /\ prime p
      ==> ?(h:real->A) v mm.
            ring_homomorphism (rational_field,k) h /\
            valuation_lies_over k (v,mm) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_LIES_OVER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `mm:A->bool`)) THEN
  MAP_EVERY EXISTS_TAC [`h:real->A`; `v:A->bool`; `mm:A->bool`] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The Frey model at p: p is an odd prime, the discriminant is not 0, the    *)
(* model is semistable at p and peu ramifiee at p in the form of             *)
(* Elliptic/ecflatsemi.ml (FREY_CURVE_INT_DISC_INDEX_P with                  *)
(* CVN_INDEX_NOT_MULTIPLE of FLT/ecflatconv.ml).                             *)
(* ------------------------------------------------------------------------- *)

let MG_FREY_AT_P = prove
 (`!a b c p A1 A2 A3 A4 A6.
      frey_package (a,b,c,p) /\ frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
      ==> prime p /\ ~(p = 2) /\
          ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
          ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
           ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
          ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
           ==> ?e D. ec_disc(integer_ring,A1,A2,A3,A4,A6) =
                     (&p:int) pow (p * e) * D /\
                     ~((&p:int) divides D))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package] o
    CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP FREY_CURVE_INT_DISC) THEN
  FIRST_ASSUM(LABEL_TAC "ss" o MATCH_MP FREY_CURVE_INT_SEMISTABLE) THEN
  FIRST_ASSUM(LABEL_TAC "ix" o CONJUNCT1 o
    MATCH_MP FREY_CURVE_INT_DISC_INDEX_P) THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN USE_THEN "ss" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC(TAUT `(~q ==> F) ==> q`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `ec_disc(integer_ring,A1:int,A2,A3,A4,A6)`]
      CVN_INDEX_NOT_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let mgs_frey_coeffs =
  striplist dest_pair (rand(concl(SPEC_ALL frey_curve_int)));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ribet_stepp_saved_interface;;
type_invention_error := mg_ribet_stepp_saved_tie;;
