(* ========================================================================= *)
(* The Galois representation of a point of the Hecke algebra of Gamma_0(N)   *)
(* with a quotient map from the Tate module of J_0(N).                       *)
(*                                                                           *)
(* Let a be a complete discrete valuation ring of characteristic 0 with      *)
(* finite residue field and p in its maximal ideal, and chi a homomorphism   *)
(* of the Hecke algebra of the cusp forms of weight 2 on Gamma_0(N) (outside *)
(* a finite set sp of primes) into a. The file proves: there are a finite    *)
(* extension b of a, again a complete discrete valuation ring, and a         *)
(* representation rc of the Galois group in GL_2(b), adic, unramified        *)
(* outside N p, with trace chi (T_l) and determinant l at the Frobenius      *)
(* elements at the primes l outside sp, and an additive, Z_p-semilinear,     *)
(* Galois equivariant map qm of the Tate module of J_0(N) into b^2 with two  *)
(* values of nonzero determinant.                                            *)
(*                                                                           *)
(* The proof: Z_p maps into a (injectively, a lemma here) and Q_p into the   *)
(* fraction field K0 of a; in an algebraic closure Om of K0, taken on the    *)
(* type of sequences in a, the point extends to a homomorphism lam of the    *)
(* rational Hecke algebra hk of J_0(N) (the theorem                          *)
(* EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_EXTENDS_HECKE_CHAR of FLT/         *)
(* mg_e_jzero3.ml); hk is finite over                                        *)
(* Q_p (a lemma here: the zero ring where J_0(N) is trivial, and otherwise   *)
(* from the rank two statement), so K0 and lam (hk) generate a finite        *)
(* extension L' of K0; b is the integral closure of a in L'                  *)
(* (COMPLETE_DVR_INTEGRAL_CLOSURE_SEPARABLE), and the representation and the *)
(* map are those of FLT/mg_e_jzero2.ml for lam.                              *)
(* ========================================================================= *)

needs "FLT/mg_e_jzero2.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/fielddegree.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/adicresidue.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/dvrclosure.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/integralextend.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_heckefinite.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_heckeprime.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/qbarclosure.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecfrob.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecisog.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/mordell.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nagell.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/flt4.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecreduce.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/congruent.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/eisenstein.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/flt3.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/euler.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/eds.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/mwheight.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/posdef.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/descent3.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecrank.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ectorsion.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/edsval.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/frey.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/minimal.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecjinv.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/supersing.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/velu.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/veluiso.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/kohel.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecdual.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/tatemod.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/frobtate.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecgalrep.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/diophantine.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nfdioph.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nfheight.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/descent2.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/mordellweil.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nfmw.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nfcanheight.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/mordell3.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/sylvester.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/kodaira.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nfreduce.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nfredgen.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecgalfrob.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ectaterep.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nftate.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nftamagawa.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/nfminimal.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/tate.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/ecgalq.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_e_jzero3.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_ranktwo.ml";;

let mg_e_jzero4_saved_interface = !the_interface;;
let mg_e_jzero4_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The type of sequences in a type with two elements is infinite, and it     *)
(* receives every field of fractions of a ring on that type.                 *)
(* ------------------------------------------------------------------------- *)

let INFINITE_NUM_FUNSPACE_UNIV = prove
 (`!a b:A. ~(a = b) ==> INFINITE (:num->A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `IMAGE (\n:num. (\i. if i = n then (a:A) else b)) (:num)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    INFINITE_IMAGE_INJ) THEN
  REWRITE_TAC[num_INFINITE] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let FIELD_OF_FRACTIONS_CARD_LE_NUM_FUNSPACE = prove
 (`!(r:A ring) (k:B ring) h.
        field_of_fractions (r,k) h ==> ring_carrier k <=_c (:num->A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_X_ASSUM(MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (is_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:B->A` (X_CHOOSE_THEN `de:B->A`
    (LABEL_TAC "fr"))) THEN
  REWRITE_TAC[le_c; IN_UNIV] THEN
  EXISTS_TAC `\x:B. (\i:num. if i = 0 then (nu:B->A) x else de x)` THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]))) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)) THEN
  REWRITE_TAC[ARITH_EQ] THEN REPEAT DISCH_TAC THEN
  REMOVE_THEN "fr" (fun th ->
    MP_TAC(SPEC `y:B` th) THEN MP_TAC(SPEC `x:B` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) (nu (y:B)) IN ring_carrier k /\
    h (de y) IN ring_carrier k /\ ~(h (de y) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MG_E_FIELD_TAC `k:B ring`);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of Z_p into an integral domain of characteristic 0 is      *)
(* injective.                                                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_RING_HOMOMORPHISM_MONOMORPHISM = prove
 (`!p (r:A ring) f.
        prime p /\ integral_domain r /\ ring_char r = 0 /\
        ring_homomorphism (padic_integer_ring p,r) f
        ==> ring_monomorphism (padic_integer_ring p,r) f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `x:num->int->bool` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p) /\
    (f:(num->int->bool)->A) (padic_integer_map p (&p)) = ring_of_num r p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `integer_ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING;
                   IN_UNIV];
      MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                     `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      DISCH_THEN(MP_TAC o SPEC `&p:int`) THEN
      REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `padic_integer_map p (&p)`;
                 `x:num->int->bool`] DVR_DIVIDES_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:num->int->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o AP_TERM `f:(num->int->bool)->A`)))) THEN
  SUBGOAL_THEN `(f:(num->int->bool)->A) d IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; GSYM RING_OF_NUM_EXP] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  UNDISCH_TAC `ring_char (r:A ring) = 0` THEN REWRITE_TAC[RING_CHAR_EQ_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; EXP_EQ_0]) THEN
  ASM_MESON_TAC[PRIME_IMP_NZ]);;

(* ========================================================================= *)
(* The rational Hecke algebra hk of J_0(N) is finite over Q_p. Where J_0(N)  *)
(* is trivial (the levels of genus 0) hk is the zero ring                    *)
(* (RATIONAL_HECKE_ALGEBRA_TRIVIAL_GROUP). Otherwise the rational Tate       *)
(* module V is finite over Q_p, and t |-> t b0 embeds hk into V for a basis  *)
(* b0, b1 of V over hk, which the rank two statement gives there.            *)
(* ========================================================================= *)

let RATIONAL_HECKE_ALGEBRA_JZERO_FINITE = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p
     ==> finite_algebra
          (padic_number_field p,
           rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
          (\c. RESTRICTION
                (group_carrier(FST(rational_tate_module (jzero k h N) p)))
                (SND(rational_tate_module (jzero k h N) p) c))`,
  let jz = "(jzero k h N)" in
  let vms = "(rational_tate_module " ^ jz ^ " p)" in
  let hks = "(rational_hecke_algebra " ^ jz ^ " p (hecke_module_bar k h N))"
  and scs =
    "(\\c. RESTRICTION (group_carrier(FST" ^ vms ^ ")) (SND" ^ vms ^ " c))" in
  let ams =
    "(algebra_module (padic_number_field p," ^ hks ^ ") " ^ scs ^ ")" in
  REPEAT GEN_TAC THEN STRIP_TAC THEN mg_e_setting_tac THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] CB1_J0_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MG_E_ISPECL [jz; "p"; "hecke_module_bar k h N"]
    RATIONAL_HECKE_ALGEBRA_STRUCTURE THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "sc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "schom")
     (LABEL_TAC "mod"))))) THEN
  MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASSUME_TAC(MATCH_MP FIELD_IMP_NOETHERIAN_RING
   (ASSUME `field(padic_number_field p)`)) THEN
  MG_E_ISPECL [jz; "p"] MODULE_RATIONAL_TATE_MODULE THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MG_E_SUBGOAL_THEN ("noetherian_module (padic_number_field p) " ^ vms)
   ASSUME_TAC THENL
   [MG_E_ISPECL
     [jz; "p";
      "2 * curve_genus (k,modular_function_field_bar k h N) (laurent_const k)"]
     RATIONAL_TATE_MODULE_BASIS THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `&p:int`]
          JZERO_ZPOW_SURJECTIVE) THEN
        ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ; GROUP_NPOW];
        X_GEN_TAC `m:num` THEN
        MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `m:num`]
          JZERO_TORSION_CARD_GENUS) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]];
      ALL_TAC] THEN
    DISCH_THEN(CHOOSE_THEN (fun th ->
      let th1,th2 = CONJ_PAIR th in
      ASSUME_TAC(MATCH_MP MODULE_BASIS_IMP_FINITELY_GENERATED
        (CONJ (CONJUNCT1(REWRITE_RULE[HAS_SIZE] th2)) th1)))) THEN
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC `trivial_group (jzero (k:B ring) (h:real->B) N)` THENL
   [REWRITE_TAC[finite_algebra] THEN
    CONJ_TAC THENL [USE_THEN "schom" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN USE_THEN "schom" ACCEPT_TAC;
      REWRITE_TAC[algebra_module; FST; RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC TRIVIAL_IMP_FINITE_RING THEN
      MATCH_MP_TAC RATIONAL_HECKE_ALGEBRA_TRIVIAL_GROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`]
    RATIONAL_RANK_TWO_CYCLOTOMIC_FAMILY) THEN
  ASM_REWRITE_TAC[rational_rank_two_cyclotomic;
                  rational_rank_two_cyclotomic_of; rational_galois_rep] THEN
  DISCH_THEN(CHOOSE_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bas") (K ALL_TAC))))) THEN
  USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
  USE_THEN "mod" (fun th ->
    ASSUME_TAC(REWRITE_RULE[] (MATCH_MP MODULE_0_SMUL th)) THEN
    ASSUME_TAC(REWRITE_RULE[] (MATCH_MP MODULE_ADD_SMUL th)) THEN
    ASSUME_TAC(REWRITE_RULE[] (MATCH_MP MODULE_MUL_SMUL th)) THEN
    ASSUME_TAC(REWRITE_RULE[] (MATCH_MP MODULE_SMUL th))) THEN
  (fun gl -> USE_THEN "mod" (fun th ->
     let hkt = rand(rator(concl th)) and pr = rand(concl th) in
     let gt = rand(rator pr) and et = rand pr in
     MP_TAC(ISPECL [hkt; gt; et; mg_e_term gl "b0"; mg_e_term gl "b1"]
       MODULE_BASIS_DOUBLETON_COORDINATES)) gl) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN (CHOOSE_THEN
   (LABEL_TAC "val" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2))) THEN
  MG_E_SUBGOAL_THEN
   ("!a. a IN ring_carrier " ^ hks ^ " ==> c0 (a b0) = a")
   (LABEL_TAC "c0b0") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "val" (MG_E_SPECL ["a"; "ring_0 " ^ hks] MP_TAC) THEN
    ASM_SIMP_TAC[RING_0; GROUP_MUL_RID];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN
   ("module_monomorphism (padic_number_field p) (" ^ ams ^ "," ^ vms ^
    ") (\\t. t b0)")
   ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[module_monomorphism; module_homomorphism;
                group_monomorphism; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    REMOVE_THEN "c0b0" (fun th ->
      MG_E_SPECL ["x"] MP_TAC th THEN MG_E_SPECL ["y"] MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN ("module (padic_number_field p) " ^ ams)
   ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN USE_THEN "schom" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[finite_algebra] THEN
  CONJ_TAC THENL [USE_THEN "schom" ACCEPT_TAC; ALL_TAC] THEN
  (fun gl ->
     let b0v = mg_e_term gl "b0" in
     let tv = mk_var("t",mk_fun_ty (type_of b0v) (type_of b0v)) in
     MP_TAC(ISPECL [mg_e_term gl "padic_number_field p"; mg_e_term gl ams;
                    mg_e_term gl vms; mk_abs(tv,mk_comb(tv,b0v))]
       NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) gl) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]);;

(* ========================================================================= *)
(* The representation of a point.                                            *)
(* ========================================================================= *)

(* Existential variables with given names (their types are long).            *)

let MG_E_CHOOSE_NAMED (names:string list) (ttac:thm_tactic) : thm_tactic =
  fun th ->
    let rec go ns th =
      match ns with
        [] -> ttac th
      | n::rest ->
          let v = fst(dest_exists(concl th)) in
          X_CHOOSE_THEN (mk_var(n,type_of v)) (go rest) th in
    go names th;;

let MG_E_PRIME_NOT_DIVIDES_MUL = prove
 (`!l p N. prime l /\ prime p /\ ~(l divides N) /\ ~(l = p)
           ==> ~(l divides N * p)`,
  MESON_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]);;

let EXISTS_GALOIS_REP_OF_POINT_TATE_MODULE_JZERO_QUOTIENT = prove
 (`!(k:B ring) (h:real->B) (p:num) (N:num) (sp:num->bool).
    qbar_setting k /\ algebraic_extension (rational_field,k) h /\
    prime p /\ FINITE sp /\ p IN sp /\
    (!q. prime q /\ q divides N ==> q IN sp)
    ==> !(a:P ring) j ev chi.
          DVR a /\ maximal_ideal a j /\ adically_complete a j /\
          FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
          ring_of_num a p IN j /\
          ring_homomorphism (gamma0_hecke_algebra N sp,a) chi /\
          (!l. ev l = chi (heckerest N (hecke l 2)))
          ==> ?(b:(num->P) ring) hh jb (rc:(B->B)->(num->P)^2^2) i0 qm.
                ring_homomorphism (a,b) hh /\
                (!x. x IN ring_carrier a /\ hh x = ring_0 b
                     ==> x = ring_0 a) /\
                (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                     ==> ring_unit a x) /\
                finite_algebra (a,b) hh /\
                DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
                FINITE(ring_carrier(quotient_ring b jb)) /\
                ring_char b = 0 /\
                galois_rep_adic (subfield_generated k {},k) I b jb rc /\
                (!l v m f.
                    prime l /\ ~(l divides N) /\ ~(l IN sp) /\
                    valuation_lies_over k (v,m) l /\
                    is_frobenius_at (subfield_generated k {},k) I (v,m) l f
                    ==> ring_matrix_trace b (rc f) = hh (ev l) /\
                        ring_matrix_det b (rc f) = ring_of_num b l) /\
                (!l. prime l /\ ~(l divides N) /\ ~(l = p)
                     ==> galois_rep_unramified_at
                           (subfield_generated k {},k) I
                           (general_linear_group b) rc l) /\
                ring_homomorphism (padic_integer_ring p,b) i0 /\
                (let tm = tate_module (jzero k h N) p in
                 group_homomorphism (tm,ring_vector_group b) qm /\
                 (!c x. c IN ring_carrier(padic_integer_ring p) /\
                        x IN group_carrier tm
                        ==> qm (tate_module_smul (jzero k h N) p c x) =
                            (lambda i. ring_mul b (i0 c) (qm x$i))) /\
                 (!sg x.
                     sg IN group_carrier
                            (galois_group (subfield_generated k {},k) I) /\
                     x IN group_carrier tm
                     ==> qm (\n. IMAGE (frag_extend (frag_of o
                                   IMAGE (laurent_coeffmap (k,k) sg))) (x n)) =
                         ring_matrix_vector_mul b (rc sg) (qm x)) /\
                 (?x y. x IN group_carrier tm /\ y IN group_carrier tm /\
                        ~(ring_sub b (ring_mul b (qm x$1) (qm y$2))
                                     (ring_mul b (qm x$2) (qm y$1)) =
                          ring_0 b)))`,
  let jz = "(jzero k h N)" in
  let vms = "(rational_tate_module " ^ jz ^ " p)" in
  let hks = "(rational_hecke_algebra " ^ jz ^ " p (hecke_module_bar k h N))"
  and scs =
    "(\\c. RESTRICTION (group_carrier(FST" ^ vms ^ ")) (SND" ^ vms ^ " c))" in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraically_closed_field (k:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `qbar_setting (k:B ring)` THEN SIMP_TAC[qbar_setting];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC PRIMES_INFINITE THEN REWRITE_TAC[INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `sp:num->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[DIVIDES_0];
    ALL_TAC] THEN
  mg_e_setting_tac THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "geq") THEN
  SUBGOAL_THEN `integral_domain (a:P ring) /\ local_ring a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (a:P ring)` THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`p:num`; `a:P ring`; `j:P->bool`]
    PADIC_INTEGER_RING_HOMOMORPHISM_EXISTS_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ia:(num->int->bool)->P`) THEN
  MP_TAC(ISPECL [`p:num`; `a:P ring`; `ia:(num->int->bool)->P`]
    PADIC_INTEGER_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `a:P ring` FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_REWRITE_TAC[] THEN
  MG_E_ABBREV_TAC "kf = fraction_ring a" THEN
  MG_E_ABBREV_TAC "ef = ring_fractionate a {x | ring_regular a x}" THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  (fun gl -> MP_TAC(ISPEC (mg_e_term gl "kf")
     (INST_TYPE [`:num->P`,`:B`] ALGEBRAIC_CLOSURE_EXISTS)) gl) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INFINITE_NUM_FUNSPACE_UNIV THEN
      MAP_EVERY EXISTS_TAC [`ring_1 (a:P ring)`; `ring_0 (a:P ring)`] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
      MATCH_MP_TAC FIELD_OF_FRACTIONS_CARD_LE_NUM_FUNSPACE THEN
      MAP_EVERY MG_E_EXISTS_TAC ["a"; "ef"] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MG_E_CHOOSE_NAMED ["om"; "fo"] STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  (fun gl -> MP_TAC(ISPECL
    [`padic_integer_ring p`; `padic_number_field p`;
     `padic_integer_inclusion p`; mg_e_term gl "kf"; mg_e_term gl "ef o ia"]
    FRACTION_FIELD_MAP) gl) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `a:P ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_E_ABBREV_TAC
   ("jl = fraction_field_map (padic_integer_ring p,padic_number_field p) " ^
    "(padic_integer_inclusion p) kf (ef o ia)") THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jli")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MG_E_SUBGOAL_THEN "ring_homomorphism (padic_number_field p,om) (fo o jl)"
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN MG_E_EXISTS_TAC "kf" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN "ring_monomorphism (a,om) (fo o ef)" MP_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN MG_E_EXISTS_TAC "kf" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_E_ABBREV_TAC "ha = fo o ef" THEN DISCH_TAC THEN
  MG_E_SUBGOAL_THEN
   "ring_homomorphism (gamma0_hecke_algebra N sp,om) (ha o chi)"
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `a:P ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MG_E_ISPECL ["k"; "h"; "N"; "p"; "sp"; "om"; "fo o jl"; "ha o chi"]
    EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_EXTENDS_HECKE_CHAR THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC HECKE_INPUTS_ALONG_OF_PRIME THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(MG_E_CHOOSE_NAMED ["lam"] (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lamc") (LABEL_TAC "lamt")))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`]
    RATIONAL_HECKE_ALGEBRA_JZERO_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MG_E_ISPECL ["padic_number_field p"; hks; scs; "kf"; "om"; "fo"; "lam"]
    FINITE_ALGEBRA_HOMOMORPHISM_SUBFIELD_GENERATED_FINITE THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "lamc" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_E_ABBREV_TAC
   ("lf = subfield_generated om (IMAGE fo (ring_carrier kf) UNION " ^
    "IMAGE lam (ring_carrier " ^ hks ^ "))") THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MG_E_ISPECL ["a"; "kf"; "ef"] RING_CHAR_MONOMORPHIC_IMAGE THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MG_E_ISPECL ["fo"; "kf"; "lf"] SEPARABLE_EXTENSION_CHAR0 THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MG_E_ISPECL ["a"; "kf"; "lf"; "ef"; "fo"]
    FIELD_OF_FRACTIONS_INTEGRAL_CLOSURE THEN
  MG_E_ISPECL ["a"; "kf"; "lf"; "ef"; "fo"; "j"]
    COMPLETE_DVR_INTEGRAL_CLOSURE_SEPARABLE THEN
  ASM_REWRITE_TAC[] THEN
  MG_E_ABBREV_TAC
   "rb = subring_generated lf {y | integral_element (a,lf) ha y}" THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "comp"))) THEN
  DISCH_TAC THEN
  MG_E_SUBGOAL_THEN "?jb. maximal_ideal rb jb"
   (X_CHOOSE_TAC `jb:(num->P)->bool`) THENL
   [UNDISCH_TAC `DVR (rb:(num->P) ring)` THEN
    SIMP_TAC[DVR; local_ring; EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  USE_THEN "comp" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  SUBGOAL_THEN `local_ring (rb:(num->P) ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (rb:(num->P) ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MG_E_SUBGOAL_THEN "ring_monomorphism (a,rb) ha" ASSUME_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [finite_algebra]);
      MG_E_SUBGOAL_THEN "ring_0 rb = ring_0 om" SUBST1_TAC THENL
       [MAP_EVERY EXPAND_TAC ["rb"; "lf"] THEN
        REWRITE_TAC[SUBRING_GENERATED; SUBFIELD_GENERATED];
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT])]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "inj0" o CONJUNCT2 o
    GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
  MG_E_SUBGOAL_THEN "integral_extension (a,rb) ha" ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN
   ("!x. x IN ring_carrier a ==> ha x IN ring_carrier rb /\\ " ^
    "(ring_unit rb (ha x) <=> ring_unit a x)")
   (LABEL_TAC "unitr") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:P ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGRAL_EXTENSION_UNIT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN
   "!x. x IN ring_carrier a /\\ ring_unit rb (ha x) ==> ring_unit a x"
   (LABEL_TAC "unit2") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "unitr" (MP_TAC o SPEC `x:P`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN "!x. x IN j ==> ha x IN jb" (LABEL_TAC "jjb") THENL
   [MP_TAC(ISPECL [`a:P ring`; `j:P->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    MG_E_ISPECL ["rb"; "jb"] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "unitr" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN "ring_of_num rb p IN jb" ASSUME_TAC THENL
   [MG_E_ISPECL ["a"; "rb"; "ha"] RING_HOMOMORPHISM_RING_OF_NUM THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "jjb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN "FINITE(ring_carrier(quotient_ring rb jb))"
   ASSUME_TAC THENL
   [(fun gl -> MATCH_MP_TAC(ISPECL
      (map (mg_e_term gl) ["a"; "rb"; "ha"; "j"; "jb"])
      FINITE_TYPE_MAXIMAL_QUOTIENT_FINITE) gl) THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "jjb" ACCEPT_TAC;
    ALL_TAC] THEN
  MG_E_ISPECL ["a"; "rb"; "ha"] RING_CHAR_MONOMORPHIC_IMAGE THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MG_E_SUBGOAL_THEN ("ring_homomorphism (" ^ hks ^ ",lf) lam")
   ASSUME_TAC THENL
   [EXPAND_TAC "lf" THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      MG_E_EXISTS_TAC hks THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN "ring_homomorphism (padic_integer_ring p,rb) (ha o ia)"
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `a:P ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v m l sg.
        is_frobenius_at (rational_field,k) (h:real->B) (v,m) l sg <=>
        is_frobenius_at (subfield_generated k {},k) I (v,m) l sg) /\
    (!(r:(B->B)->(num->P)^2^2) l.
        galois_rep_unramified_at (rational_field,k) h
          (general_linear_group (rb:(num->P) ring)) r l <=>
        galois_rep_unramified_at (subfield_generated k {},k) I
          (general_linear_group rb) r l) /\
    (!(r:(B->B)->(num->P)^2^2).
        galois_rep_adic (rational_field,k) h rb jb r <=>
        galois_rep_adic (subfield_generated k {},k) I rb jb r)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[is_frobenius_at; galois_rep_unramified_at;
                    decomposition_group; inertia_group; galois_rep_adic;
                    galois_rep_adic_continuous; galois_rep_finite_level];
    ALL_TAC] THEN
  MG_E_ISPECL
   ["k"; "h"; "N"; "p"; "rb"; "jb"; "lf"; "I:(num->P)->(num->P)";
    "ha o ia"; "lam"]
   EXISTS_GALOIS_REP_ADIC_OF_HECKE_CHAR_TATE_MODULE_QUOTIENT THEN
  REWRITE_TAC[I_THM; o_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `padic_integer_inclusion p z IN ring_carrier(padic_number_field p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "ha" THEN REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MG_E_CHOOSE_NAMED ["rc"; "qm"]
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pfrob")
   (CONJUNCTS_THEN2 (LABEL_TAC "punr") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     ASSUME_TAC))))))) THEN
  MG_E_SUBGOAL_THEN
   ("!l v m f. prime l /\\ ~(l divides N) /\\ ~(l IN sp) /\\ " ^
    "valuation_lies_over k (v,m) l /\\ " ^
    "is_frobenius_at (subfield_generated k {},k) I (v,m) l f " ^
    "==> ring_matrix_trace rb (rc f) = " ^
    "ha (chi (heckerest N (hecke l 2))) /\\ " ^
    "ring_matrix_det rb (rc f) = ring_of_num rb l")
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "pfrob" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MG_E_PRIME_NOT_DIVIDES_MUL THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `~(l IN (sp:num->bool))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:P ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `gamma0_hecke_algebra N sp` THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_T];
      USE_THEN "lamt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_E_SUBGOAL_THEN
   ("!l. prime l /\\ ~(l divides N) /\\ ~(l = p) ==> " ^
    "galois_rep_unramified_at (subfield_generated k {},k) I " ^
    "(general_linear_group rb) rc l")
   ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN USE_THEN "punr" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MG_E_PRIME_NOT_DIVIDES_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY MG_E_EXISTS_TAC ["rb"; "ha"; "jb"; "rc"; "ha o ia"; "qm"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]);;

the_interface := mg_e_jzero4_saved_interface;;
type_invention_error := mg_e_jzero4_saved_tie;;
