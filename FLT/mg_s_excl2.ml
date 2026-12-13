(* ========================================================================= *)
(* The exclusion modulo 2 for the type of the weight one form of Langlands   *)
(* and Tunnell at a prime where the 3-torsion is ramified.                   *)
(*                                                                           *)
(* MG_S_EXCL_2: let (k, w, rb, psi, iota, N1, f1, N, b, h) be the data of    *)
(* Langlands and Tunnell for a semistable elliptic curve (mgs_lt_data): rb   *)
(* the representation on the 3-torsion, psi the section into                 *)
(* GL2(Z[sqrt -2]), f1 the newform of weight one and level N1, h the form of *)
(* level N with the coefficients iota(b l). Let q be a prime dividing N,     *)
(* other than 2 and 3. Then the type of f1 at q (mgs_w1 q N1 f1, a           *)
(* representation of GL2(Z/q)) has no line reduction over a residue ring of  *)
(* characteristic 2: there is no lattice in it whose reduction is a          *)
(* subquotient sa/sb of the functions on the projective line over Z/q with   *)
(* sb = 0 or (sa, sb) = (augmentation, constants).                           *)
(*                                                                           *)
(* The proof. Such a reduction makes the system l |-> FST(b l) modulo 2      *)
(* occur in H^1(Gamma_0(n), sa/sb), N = n q^2 (MG_S_LEMMA_AN applied to the  *)
(* form mgs_f0 and its type), then in H^1 with all functions on the          *)
(* projective line as coefficients (MG_S_PROJLINE_SUBQUOTIENT_2 of           *)
(* FLT/mg_s_quot2.ml), then in H^1(Gamma_0(n q)) with constant               *)
(* coefficients (MLSHAP_COEFF_SHAPIRO_P1_TOP), so that it is the system      *)
(* modulo 2 of an eigenform of weight two on Gamma_0(n q)                    *)
(* (ML_AUT_DICT_DOWN): this is MGSE_RES_MODULAR_2. The 2-adic representation *)
(* of that form reduces to a residual representation with the same traces as *)
(* the reduction modulo sqrt -2 of psi o rb (MGSE_RESIDUAL_OF_RES_MODULAR,   *)
(* MGSE_R2_COMPARE), and it is unipotent on inertia at q, because q divides  *)
(* the level n q exactly once: trace 0 modulo 2 at every element of inertia  *)
(* at q. But psi o rb has trace -1 at some element of inertia at q           *)
(* (MG_S_INERTIA_Q).                                                         *)
(*                                                                           *)
(* MGSE_RESIDUAL_OF_RES_MODULAR and MG_S_EXCL_2 use the Galois               *)
(* representations of eigenforms of weight two (ML_RESREP_EIGENFORM_ADIC)    *)
(* and their unipotence on inertia at the primes that divide the level       *)
(* exactly once (MG_ES4_UNIPOTENT_ON_INERTIA_AT_ALL_PRIMES), at the types of *)
(* this file.                                                                *)
(*                                                                           *)
(* Sections: 1 two general lemmas; 2 the residue map on iota(Z[sqrt -2])     *)
(* and the level at q; 3 from a line reduction to an eigenform modulo 2; 4   *)
(* the representation of an eigenform congruent to a system of integers      *)
(* modulo p (any prime p); 5 the comparison and the exclusion.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines. The files that this file uses:                           *)
(*   mg_top_g1.ml        (read at this place for the order of the load);     *)
(*   mg_es4_unipotent.ml MG_ES4_UNIPOTENT_ON_INERTIA_AT_ALL_PRIMES;          *)
(*   mg_s_quot2.ml       MG_S_PROJLINE_SUBQUOTIENT_2;                        *)
(*   mg_s_an.ml          MG_S_LEMMA_AN (with mg_s_phi.ml: MG_S_PAIRS_TORUS,  *)
(*                       and mg_s_typea.ml: MGSA_TYPE_SUBMODULE);            *)
(*   mg_s_f0.ml          MG_S_F0_FORM, MG_S_F0_TYPE, MGSF_LEVEL_AT_Q;        *)
(*   mg_s_galois2.ml     MG_S_TH2, MG_S_R2, MG_S_INERTIA_Q and the lemmas    *)
(*                       MGSG_..;                                            *)
(*   ml_aut_dict.ml      ML_AUT_DICT_DOWN (with ml_aut_shapiro.ml:           *)
(*                       MLSHAP_COEFF_SHAPIRO_P1_TOP, and ml_aut_point.ml:   *)
(*                       MLPT_POINT_OF_NEWFORM);                             *)
(*   ml_frame_resrep.ml  ML_RESREP_EIGENFORM_ADIC, ML_RESREP_ADIC_RESIDUAL,  *)
(*                       ML_RESREP_CONGRUENCE_HOM (with galrepfrob.ml:       *)
(*                       GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND).       *)
(* The other needs lines below are files of their closures, in the order of  *)
(* a fresh load; with the calls of prioritize between them every file is     *)
(* read under the numeral priorities of a fresh load of one of them.         *)
(* Library/agm.ml is named before FLT/mf_frickespan.ml because               *)
(* Elliptic/ecdensity.ml reads it a second time and then forgets it.         *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file; the interface and the flag are put back at the end.            *)
(* ------------------------------------------------------------------------- *)

let mg_s_excl2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
needs "FLT/mg_top_g1.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_real();;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_es4_unipotent.ml";;
type_invention_error := false;;
needs "FLT/mg_s_an.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mg_s_f0.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_absval.ml";;
type_invention_error := false;;
needs "FLT/localfield_qbarp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_cyclo.ml";;
type_invention_error := false;;
needs "FLT/mg_s_galois2.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/heckedatapoly.ml";;
type_invention_error := false;;
needs "FLT/cohh1torsspan.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Algebra/cohenmacaulay.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_dict.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mf_ratslash.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_ext.ml";;
type_invention_error := false;;
needs "FLT/dssemisimplerep.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/sl2crossedlift.ml";;
type_invention_error := false;;
needs "FLT/mg_s_quot2.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_s_defs.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := mg_s_excl2_saved_tie;;

let mg_s_excl2_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

type_invention_error := true;;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* In a ring of characteristic 2, 1 + 1 = 0.                                 *)
let MGSE_RING_CHAR_2_ADD_1 = prove
 (`!r:A ring. ring_char r = 2 ==> ring_add r (ring_1 r) (ring_1 r) = ring_0 r`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `2`] RING_OF_NUM_EQ_0) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; ring_of_num] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_1]);;

(* A ring homomorphism of Z[sqrt -2] into a field of characteristic 2 kills  *)
(* sqrt -2: it is x + y sqrt -2 |-> the image of x.                          *)
let MGSE_ZSQRTD_CHAR2 = prove
 (`!(kf:K ring) (c:int#int->K).
        field kf /\ ring_char kf = 2 /\
        ring_homomorphism(zsqrtd_ring(--(&2)),kf) c
        ==> !x. c x = ring_of_int kf (FST x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a b a' b'. (c:int#int->K)(a + a',b + b') =
                 ring_add kf (c(a,b)) (c(a',b'))) /\
    (!a b a' b'. (c:int#int->K)(a * a' + --(&2) * b * b',a * b' + b * a') =
                 ring_mul kf (c(a,b)) (c(a',b'))) /\
    (!n. (c:int#int->K)(n,&0) = ring_of_int kf n) /\
    (!x. (c:int#int->K) x IN ring_carrier kf)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cadd") (CONJUNCTS_THEN2 (LABEL_TAC "cmul")
    (CONJUNCTS_THEN2 (LABEL_TAC "cint") (LABEL_TAC "cin")))) THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(zsqrtd_ring(--(&2)),kf) (c:int#int->K)`
      THEN
      REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; IN_UNIV; FORALL_PAIR_THM;
                  FST; SND] THEN
      SIMP_TAC[];
      UNDISCH_TAC `ring_homomorphism(zsqrtd_ring(--(&2)),kf) (c:int#int->K)`
      THEN
      REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; IN_UNIV; FORALL_PAIR_THM;
                  FST; SND] THEN
      SIMP_TAC[];
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
       `ring_homomorphism(zsqrtd_ring(--(&2)),kf) (c:int#int->K)`)) THEN
      REWRITE_TAC[LT_ZSQRTD_RING_OF_INT];
      UNDISCH_TAC `ring_homomorphism(zsqrtd_ring(--(&2)),kf) (c:int#int->K)`
      THEN
      REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; SUBSET; FORALL_IN_IMAGE;
                  IN_UNIV] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int kf (--(&2)):K = ring_0 kf` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `--(&1):int` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:int#int->K)(&0,&1) = ring_0 kf` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul kf ((c:int#int->K)(&0,&1)) (c(&0,&1)) = ring_0 kf`
    MP_TAC THENL
     [USE_THEN "cmul" (MP_TAC o SPECL
       [`&0:int`; `&1:int`; `&0:int`; `&1:int`]) THEN
      CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "cint" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `(c:int#int->K)(&0,&1)`; `(c:int#int->K)(&0,&1)`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`x1:int`; `x2:int`] THEN
  USE_THEN "cadd" (MP_TAC o SPECL
   [`x1:int`; `&0:int`; `&0:int`; `x2:int`]) THEN
  REWRITE_TAC[INT_ADD_LID; INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cmul" (MP_TAC o SPECL
   [`x2:int`; `&0:int`; `&0:int`; `&1:int`]) THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_MUL_RID; INT_ADD_LID;
              INT_ADD_RID] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_OF_INT]);;

(* ========================================================================= *)
(* 2. The residue map on the image of Z[sqrt -2], and the level at q.        *)
(* ========================================================================= *)

(* Over a discrete valuation ring os of residue characteristic 2 inside the  *)
(* complex numbers that holds iota(Z[sqrt -2]), the residue map sends        *)
(* iota(x + y sqrt -2) to the image of x.                                    *)
let MGSE_PL_IOTA = prove
 (`!os (kf:K ring) pl (iota:int#int->complex).
        mgs_res_ring os kf pl /\ ring_char kf = 2 /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        (!x. iota x IN os)
        ==> !x. pl(iota x) = ring_of_int kf (FST x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_res_ring; residue_map] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `(pl:complex->K) o (iota:int#int->complex)`]
   MGSE_ZSQRTD_CHAR2) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `subring_generated complex_ring (os:complex->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    MATCH_MP_TAC RING_EPIMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[]]);;

(* The level at a prime q <> 3 of N: N = n q^2 with q not dividing n.        *)
let MGSE_LEVEL = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        prime q /\ ~(q = 3) /\ q divides N
        ==> ~(N = 0) /\ ~(N DIV q EXP 2 = 0) /\
            N = N DIV q EXP 2 * q EXP 2 /\ ~(q divides N DIV q EXP 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mgs_lt_data]) STRIP_ASSUME_TAC)
  THEN
  MP_TAC(SPECL [`N1:num`; `N:num`; `q:num`] MGSF_LEVEL_AT_Q) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "galois_rep_unramified_at")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `d:num`
    STRIP_ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[MULT_EQ_0];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`q:num`; `n1 * d`] PRIME_COPRIME_EQ) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* 3. From a line reduction of a type to H^1 of the level away from q, and   *)
(* to an eigenform of level n q modulo 2.                                    *)
(* ========================================================================= *)

(* A line reduction of a submodule wt of the functions on the pairs of lines *)
(* modulo q, and a cusp form fw of weight 2 on Gamma_0(n q^2) with           *)
(* coefficients in os, first coefficient 1, its values PHI in wt, and        *)
(* eigenvalues th modulo the maximal ideal: the system th occurs in H^1 of   *)
(* Gamma_0(n) with coefficients in a subquotient sa/sb of the functions on   *)
(* the projective line, sb = 0 or sa/sb the heart (MG_S_LEMMA_AN at the      *)
(* torus set of the pairs of lines).                                         *)
let MGSE_AN_LINE = prove
 (`!q n os (kf:K ring) pl wt fw tl sp th.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\
        mgs_res_ring os kf pl /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring q))
          (product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) wt /\
        mgs_line_reduction q os kf pl wt /\
        cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) fw /\
        (!j. qcoefficient (&1) fw j IN os) /\
            qcoefficient (&1) fw 1 = Cx(&1) /\
        (!z. z IN upper_halfplane
             ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) fw z IN wt) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides n * q)
             ==> tl l IN os /\ pl(tl l) = th(INL l) /\
                 !j. qcoefficient (&1) (hecke l 2 fw) j -
                     tl l * qcoefficient (&1) fw j
                     IN os /\
                     pl(qcoefficient (&1) (hecke l 2 fw) j -
                        tl l * qcoefficient (&1) fw j) = ring_0 kf)
        ==> ?sa sb.
              group_submodule kf (general_linear_group (integer_mod_ring q))
                (product_module (cuspidal_projline q)
                   (\L:int^2->bool. ring_module kf))
                (cuspidal_ind q kf) sa /\
              group_submodule kf (general_linear_group (integer_mod_ring q))
                (product_module (cuspidal_projline q)
                   (\L:int^2->bool. ring_module kf))
                (cuspidal_ind q kf) sb /\
              sb SUBSET sa /\
              (sb = {group_id(FST(product_module (cuspidal_projline q)
                                    (\L:int^2->bool. ring_module kf)))} \/
               sa = permutation_augmentation (cuspidal_projline q) kf /\
               sb = permutation_constants (cuspidal_projline q) kf) /\
              ml_coeff_eigen n
                (group_carrier(unit_group(integer_mod_ring n))) q
                (mgs_sq_module
                  (product_module (cuspidal_projline q)
                     (\L:int^2->bool. ring_module kf)) sa sb)
                (mgs_sq_act
                  (product_module (cuspidal_projline q)
                     (\L:int^2->bool. ring_module kf)) sa sb
                  (cuspidal_ind q kf))
                sp th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mgs_line_reduction]) THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:((int^2->bool)->K)->bool`
   (X_CHOOSE_THEN `sb:((int^2->bool)->K)->bool`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`sa:((int^2->bool)->K)->bool`; `sb:((int^2->bool)->K)->bool`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC(INST_TYPE
   [`:(int^2->bool)#(int^2->bool)`,`:P`;
    `:((int^2->bool)->K)->bool`,`:B`] MG_S_LEMMA_AN) THEN
  MAP_EVERY EXISTS_TAC
   [`ml_line_pairs q`; `mgs_pairs_act q`; `ml_line_pairs_base q`;
    `os:complex->bool`; `kf:K ring`; `pl:complex->K`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `fw:complex->complex`; `tl:num->complex`] THEN
  ASM_SIMP_TAC[MG_S_PAIRS_TORUS; PRIME_IMP_NZ; PRIME_COPRIME_EQ]);;

(* A line reduction of the type of f1 at q over a ring of residue            *)
(* characteristic 2 that holds iota(Z[sqrt -2]) gives a normalized eigenform *)
(* of weight 2 on Gamma_0(n q), n = N / q^2, whose coefficients at the       *)
(* primes l not dividing 6 N are congruent to FST(b l) modulo a maximal      *)
(* ideal over 2: the form F0 = h(z) E1(m z) has its values PHI in the type   *)
(* and is an eigenform modulo 2 for the system l |-> FST(b l), so that       *)
(* system occurs in H^1(Gamma_0(n),sa/sb) (MGSE_AN_LINE), then in            *)
(* H^1(Gamma_0(n),all functions on the projective line)                      *)
(* (MG_S_PROJLINE_SUBQUOTIENT_2), then in H^1(Gamma_0(n q)) with constant    *)
(* coefficients (MLSHAP_COEFF_SHAPIRO_P1_TOP), and ML_AUT_DICT_DOWN gives    *)
(* the form.                                                                 *)
let MGSE_RES_MODULAR_2 = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q os (kf:K ring) pl.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        prime q /\ ~(q = 2) /\ ~(q = 3) /\ q divides N /\
        mgs_res_ring os kf pl /\ ring_char kf = 2 /\ (!x. iota x IN os) /\
        mgs_line_reduction q os kf pl (mgs_w1 q N1 f1)
        ==> ml_res_modular 2 (N DIV q EXP 2 * q)
              {l | prime l /\ l divides 6 * N} (\l. FST(b l))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "data") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "res")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ios")
       (LABEL_TAC "line"))))))))) THEN
  (* the level: N = n q^2 *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `q:num`] MGSE_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = N DIV q EXP 2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))) THEN
  (* the form F0 and its type *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `nproduct {q | prime q /\ ~(q = 3) /\ q divides N} (\r. r)`]
   MG_S_F0_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `nproduct {q | prime q /\ ~(q = 3) /\ q divides N} (\r. r)`; `q:num`]
   MG_S_F0_TYPE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fw = mgs_f0 (nproduct {q | prime q /\ ~(q = 3) /\ q divides N} (\r. r))
                h` THEN
  DISCH_THEN(LABEL_TAC "ftype") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fcusp") (CONJUNCTS_THEN2
   (LABEL_TAC "fone") (CONJUNCTS_THEN2 (LABEL_TAC "fcoef")
     (LABEL_TAC "fhecke")))) THEN
  (* the residue ring and the residue map on iota(Z[sqrt -2]) *)
  USE_THEN "res" (STRIP_ASSUME_TAC o
    REWRITE_RULE[mgs_res_ring; residue_map; ring_epimorphism]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring)
      (iota:int#int->complex)`
  ASSUME_TAC THENL
   [USE_THEN "data" (MP_TAC o GEN_REWRITE_RULE I [mgs_lt_data]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`os:complex->bool`; `kf:K ring`; `pl:complex->K`;
    `iota:int#int->complex`] MGSE_PL_IOTA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pliota")] THEN
  (* the set of primes of 6 N, and the system modulo 2 *)
  ABBREV_TAC `sp = {l | prime l /\ l divides 6 * N}` THEN
  SUBGOAL_THEN `FINITE(sp:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d:num | d divides 6 * N}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[SUBSET; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `kf:K ring`; `sp:num->bool`] MG_S_TH2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r0")) THEN
  ABBREV_TAC `th = ml_theta_int (kf:K ring) (\l. FST((b:num->int#int) l))`
  THEN
  (* the system occurs in H^1 with coefficients in a subquotient *)
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `os:complex->bool`; `kf:K ring`; `pl:complex->K`;
    `mgs_w1 q N1 f1`; `fw:complex->complex`;
    `\l:num. (iota:int#int->complex) (b l)`; `sp:num->bool`;
    `th:num+int->K`] MGSE_AN_LINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "res" ACCEPT_TAC;
      REWRITE_TAC[mgs_w1] THEN MATCH_MP_TAC MGSA_TYPE_SUBMODULE THEN
      MATCH_MP_TAC MG_S_PAIRS_TORUS THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "line" ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN
      USE_THEN "fcoef" (X_CHOOSE_THEN `x:int#int` SUBST1_TAC o
        SPEC `j:num`) THEN
      USE_THEN "ios" MATCH_ACCEPT_TAC;
      USE_THEN "fone" ACCEPT_TAC;
      USE_THEN "ftype" ACCEPT_TAC;
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "ios" MATCH_ACCEPT_TAC;
        USE_THEN "pliota" (fun th -> REWRITE_TAC[th]) THEN
        EXPAND_TAC "th" THEN REWRITE_TAC[MGSG_THETA_INT_INL];
        ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN
      SUBGOAL_THEN `~((l:num) divides 6 * N)` ASSUME_TAC THENL
       [UNDISCH_TAC `~((l:num) IN sp)` THEN EXPAND_TAC "sp" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      USE_THEN "fhecke" (MP_TAC o SPECL [`l:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:int#int` SUBST1_TAC) THEN
      SUBGOAL_THEN
       `Cx(&6) IN os /\ (pl:complex->K) (Cx(&6)) = ring_0 kf`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MGSN_SUBRING_NUM);
          MP_TAC(ISPECL
           [`subring_generated complex_ring (os:complex->bool)`;
            `kf:K ring`; `pl:complex->K`]
           RING_HOMOMORPHISM_RING_OF_NUM) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o SPEC `6`) THEN
          REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_OF_NUM]
          THEN DISCH_THEN SUBST1_TAC THEN
          ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_2] THEN
          CONV_TAC NUM_REDUCE_CONV];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`complex_ring`; `os:complex->bool`; `Cx(&6)`;
          `(iota:int#int->complex) x`] IN_SUBRING_MUL) THEN
        ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
        ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
        MP_TAC(ISPECL [`os:complex->bool`; `kf:K ring`; `pl:complex->K`]
          MGSN_KERNEL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:((int^2->bool)->K)->bool`
   (X_CHOOSE_THEN `sb:((int^2->bool)->K)->bool`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  (* from the subquotient to all functions on the projective line *)
  MP_TAC(ISPECL
   [`n:num`; `q:num`; `kf:K ring`; `sa:((int^2->bool)->K)->bool`;
    `sb:((int^2->bool)->K)->bool`; `sp:num->bool`; `th:num+int->K`]
   MG_S_PROJLINE_SUBQUOTIENT_2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "th" THEN
      REWRITE_TAC[MLDICT_THETA_INT_CARRIER];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN EXPAND_TAC "sp" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `N = n * q EXP 2` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[EXP_2; MULT_ASSOC] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "r0" MP_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      EXPAND_TAC "th" THEN REWRITE_TAC[MGSG_THETA_INT_INL];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ml_coeff_eigen")) (concl th))) THEN
      REWRITE_TAC[mgs_sq_module; mgs_sq_act]];
    DISCH_TAC] THEN
  (* Shapiro's lemma for the projective line, then the dictionary *)
  MP_TAC(ISPECL
   [`n:num`; `q:num`; `kf:K ring`; `sp:num->bool`; `th:num+int->K`]
   MLSHAP_COEFF_SHAPIRO_P1_TOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "th" THEN
    REWRITE_TAC[MLDICT_THETA_INT_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`2`; `n * q`; `sp:num->bool`; `\l:num. FST((b:num->int#int) l)`;
    `kf:K ring`] ML_AUT_DICT_DOWN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_2; MULT_EQ_0] THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* 4. The Galois representation of an eigenform that is congruent to a       *)
(* system of integers modulo a prime over p, reduced modulo p (any prime p). *)
(* ========================================================================= *)

(* Let c be a system of integers that is the system of a normalized          *)
(* eigenform of weight two on Gamma_0(M) modulo a maximal ideal over p       *)
(* (ml_res_modular p M sp c), sp a finite set that holds p and the primes of *)
(* M. Then there are a ring O with a maximal ideal j whose residue field has *)
(* characteristic p and an adic representation rho over O such that the      *)
(* reduction of rho is a residual representation with trace c l and          *)
(* determinant l at the Frobenius elements at the primes l outside sp, and   *)
(* rho is unipotent on inertia at the primes q <> p that divide M exactly    *)
(* once. The representation is that of ML_RESREP_EIGENFORM_ADIC; the point   *)
(* of the Hecke algebra with its eigenvalues (MLPT_POINT_OF_NEWFORM) brings  *)
(* the unipotence; ML_RESREP_ADIC_RESIDUAL and ML_RESREP_CONGRUENCE_HOM give *)
(* the reduction and its traces.                                             *)
let MGSE_RESIDUAL_OF_RES_MODULAR = prove
 (`!(k:A ring) p M sp c.
        qbar_setting k /\ prime p /\ ~(M = 0) /\ FINITE sp /\ p IN sp /\
        (!l. prime l /\ l divides M ==> l IN sp) /\
        ml_res_modular p M sp c
        ==> ?(O:(num->num->complex->bool) ring) j
             (rho:(A->A)->(num->num->complex->bool)^2^2).
               maximal_ideal O j /\
               field(quotient_ring O j) /\
               ring_char(quotient_ring O j) = p /\
               galois_rep_adic (subfield_generated k {},k) I O j rho /\
               residual_galois_rep (subfield_generated k {},k) I
                 (quotient_ring O j)
                 (\t. ring_matrix_map (ring_coset O j) (rho t)) /\
               (!l v m t.
                  prime l /\ ~(l IN sp) /\
                  valuation_lies_over k (v,m) l /\
                  is_frobenius_at (subfield_generated k {},k) I (v,m) l t
                  ==> ring_matrix_trace (quotient_ring O j)
                        (ring_matrix_map (ring_coset O j) (rho t)) =
                      ring_of_int (quotient_ring O j) (c l) /\
                      ring_matrix_det (quotient_ring O j)
                        (ring_matrix_map (ring_coset O j) (rho t)) =
                      ring_of_num (quotient_ring O j) l) /\
               (!q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
                    ~(q = p)
                    ==> galois_rep_unipotent_on_inertia_at
                          (subfield_generated k {},k) I O rho q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "spM")
      (MP_TAC o GEN_REWRITE_RULE I [ml_res_modular]))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong")))))) THEN
  (* the adic representation of the eigenform *)
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `f:complex->complex`; `mi:complex->bool`; `p:num`]
   ML_RESREP_EIGENFORM_ADIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
    (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
     (X_CHOOSE_THEN `iota:complex->num->num->complex->bool`
      (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
        MP_TAC))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fs0") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "jm") (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "tr")))))))))))))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated complex_ring s0,O)
      (iota:complex->num->num->complex->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) ==> ~(l divides M) /\ ~(l = p)`
  (LABEL_TAC "out") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
      USE_THEN "spM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((p:num) IN sp)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the point of the Hecke algebra with the eigenvalues of f *)
  MP_TAC(ISPECL
   [`M:num`; `M:num`; `sp:num->bool`; `O:(num->num->complex->bool) ring`;
    `f:complex->complex`; `iota:complex->num->num->complex->bool`]
   MLPT_POINT_OF_NEWFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC `s0:complex->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi:((complex->complex)->complex->complex)->num->num->complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chi"))) THEN
  (* rho is unipotent on inertia at the primes dividing M exactly once *)
  SUBGOAL_THEN
   `!q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ ~(q = p)
        ==> galois_rep_unipotent_on_inertia_at
              (subfield_generated (k:A ring) {},k) I
              (O:(num->num->complex->bool) ring)
              (rho:(A->A)->(num->num->complex->bool)^2^2) q`
  (LABEL_TAC "unip") THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`] (INST_TYPE
      [`:A`,`:B`; `:num->num->complex->bool`,`:P`]
      MG_ES4_UNIPOTENT_ON_INERTIA_AT_ALL_PRIMES)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`M:num`; `sp:num->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`O:(num->num->complex->bool) ring`;
      `j:(num->num->complex->bool)->bool`;
      `\l. (chi:((complex->complex)->complex->complex)
                ->num->num->complex->bool) (heckerest M (hecke l 2))`;
      `chi:((complex->complex)->complex->complex)
           ->num->num->complex->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `rho:(A->A)->(num->num->complex->bool)^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "out" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "chi" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "tr" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the reduction of rho and its traces *)
  MP_TAC(ISPECL
   [`k:A ring`; `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`; `s0:complex->bool`;
    `iota:complex->num->num->complex->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`;
    `qcoefficient (&1) (f:complex->complex)`; `M:num`; `p:num`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "chom") (CONJUNCTS_THEN2 (LABEL_TAC "c0")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rtr")))))) THEN
  MAP_EVERY EXISTS_TAC
   [`O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
  STRIP_TAC THEN
  USE_THEN "out" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "rtr" (MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REWRITE_TAC[] THEN
  (* the congruence of the coefficient, read in the residue field *)
  MP_TAC(ISPECL
   [`quotient_ring (O:(num->num->complex->bool) ring) j`;
    `s0:complex->bool`;
    `\x:complex. ring_coset (O:(num->num->complex->bool) ring) j
                  ((iota:complex->num->num->complex->bool) x)`;
    `mi:complex->bool`; `qcoefficient (&1) (f:complex->complex) l`;
    `(c:num->int) l`] ML_RESREP_CONGRUENCE_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    USE_THEN "c0" (MP_TAC o SPEC `y:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "jm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ========================================================================= *)
(* 5. The comparison of the two representations modulo 2 and the exclusion.  *)
(* ========================================================================= *)

(* A 2 x 2 matrix over a ring with the characteristic polynomial of the      *)
(* identity has trace 1 + 1; its reduction modulo an ideal with a quotient   *)
(* of characteristic 2 has trace 0.                                          *)
let MGSE_UNIPOTENT_TRACE_CHAR2 = prove
 (`!(a:R ring) j (x:R^2^2).
        ring_ideal a j /\ ring_char(quotient_ring a j) = 2 /\
        ring_matrix a x /\
        ring_matrix_charpoly a x =
        ring_matrix_charpoly a (ring_matrix_1 a:R^2^2)
        ==> ring_matrix_trace (quotient_ring a j)
              (ring_matrix_map (ring_coset a j) x) =
            ring_0(quotient_ring a j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL [`a:R ring`; `x:R^2^2`; `ring_matrix_1 (a:R ring):R^2^2`]
    RING_MATRIX_CHARPOLY_EQ_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_1]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2] THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_1] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`a:R ring`; `quotient_ring (a:R ring) j`; `ring_coset (a:R ring) j`;
    `x:R^2^2`] RING_MATRIX_TRACE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL [`ring_1 (a:R ring)`; `ring_1 (a:R ring)`]
      (MATCH_MP RING_HOMOMORPHISM_ADD th))) THEN
  REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  MATCH_MP_TAC MGSE_RING_CHAR_2_ADD_1 THEN ASM_REWRITE_TAC[]);;

(* The trace of the reduction modulo sqrt -2 of a matrix over Z[sqrt -2],    *)
(* read in a ring of characteristic 2.                                       *)
let MGSE_RED2_TRACE = prove
 (`!(r:B ring) (y:(int#int)^2^2).
        ring_char r = 2
        ==> ring_matrix_trace r
              (ring_matrix_map (ring_of_int r) (ring_matrix_map mgs_red2 y)) =
            ring_of_int r
              (FST(ring_matrix_trace (zsqrtd_ring(--(&2))) y) rem &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 2`; `r:B ring`; `ring_of_int (r:B ring)`;
    `ring_matrix_map mgs_red2 (y:(int#int)^2^2)`] RING_MATRIX_TRACE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL] THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `zsqrtd_ring(--(&2))` THEN
    REWRITE_TAC[MGSG_RED2_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`zsqrtd_ring(--(&2))`; `integer_mod_ring 2`; `mgs_red2`;
    `y:(int#int)^2^2`] RING_MATRIX_TRACE_MAP) THEN
  REWRITE_TAC[MGSG_RED2_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[mgs_red2]);;

(* In a ring of characteristic 2 the image of an odd prime is 1.             *)
let MGSE_RING_OF_NUM_ODD_PRIME = prove
 (`!(r:B ring) l.
        ring_char r = 2 /\ prime l /\ ~(l = 2) ==> ring_of_num r l = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `l:num`] RING_OF_NUM_MOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC `l:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_MOD] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_OF_NUM_1]);;

(* A residual representation r1 over a field kq of characteristic 2 whose    *)
(* traces and determinants at the Frobenius elements at the primes l outside *)
(* a finite set sp (which holds 2 and the primes of 3 N) are the images of   *)
(* FST(b l) and of l has the traces of the reduction modulo sqrt -2 of       *)
(* psi o rb, on the whole Galois group: both are residual representations    *)
(* over kq (MG_S_R2, RESIDUAL_GALOIS_REP_BASE_CHANGE) with the same traces   *)
(* and determinants at those Frobenius elements (MGSG_TH2_FROBENIUS; the     *)
(* determinants are 1 on both sides), and the Frobenius elements are dense   *)
(* (GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND).                            *)
let MGSE_R2_COMPARE = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h (kq:B ring) (r1:(A->A)->B^2^2) sp.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        ring_char kq = 2 /\
        residual_galois_rep (subfield_generated k {},k) I kq r1 /\
        FINITE sp /\
        (!l. prime l /\ ~(l IN sp) ==> ~(l divides 3 * N) /\ ~(l = 2)) /\
        (!l v m t.
           prime l /\ ~(l IN sp) /\ valuation_lies_over k (v,m) l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) l t
           ==> ring_matrix_trace kq (r1 t) = ring_of_int kq (FST(b l)) /\
               ring_matrix_det kq (r1 t) = ring_of_num kq l)
        ==> !t. t IN group_carrier(galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_trace kq (r1 t) =
                    ring_matrix_trace kq
                     (ring_matrix_map (ring_of_int kq)
                       (ring_matrix_map mgs_red2 (psi(rb t))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "data") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "res1") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "spout") (LABEL_TAC "tr1")))))) THEN
  USE_THEN "res1" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN `qbar_setting (k:A ring)`
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THENL
   [USE_THEN "data" (MP_TAC o GEN_REWRITE_RULE I [mgs_lt_data]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the reduction modulo sqrt -2 over Z/2 and over kq *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`]
   MG_S_R2) THEN
  ANTS_TAC THENL [USE_THEN "data" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "res2a" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring 2,kq) (ring_of_int (kq:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring 2`; `kq:B ring`; `ring_of_int (kq:B ring)`;
    `\sg:A->A. ring_matrix_map mgs_red2
                ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) sg))`]
   RESIDUAL_GALOIS_REP_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  (* the Frobenius elements are dense *)
  MP_TAC(ISPECL
   [`k:A ring`; `kq:B ring`; `r1:(A->A)->B^2^2`;
    `\t:A->A. ring_matrix_map (ring_of_int (kq:B ring))
               (ring_matrix_map mgs_red2
                 ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) t)))`;
    `sp:num->bool`] GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    USE_THEN "spout" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tr1" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)] THEN
    SUBGOAL_THEN
     `(t:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,m) l t` THEN
      REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (integer_mod_ring 2)
        (ring_matrix_map mgs_red2
          ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) t))) /\
      ring_matrix_det (integer_mod_ring 2)
        (ring_matrix_map mgs_red2 (psi (rb t))) = &1`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "res2a" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [residual_galois_rep]) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A->A` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                      MGSG_Z2_UNIT_CASES];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`integer_mod_ring 2`; `kq:B ring`; `ring_of_int (kq:B ring)`;
        `ring_matrix_map mgs_red2
          ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) t))`]
       RING_MATRIX_TRACE_MAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
        `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
        `f1:complex->complex`; `N:num`; `b:num->int#int`;
        `h:complex->complex`; `l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]
       MGSG_TH2_FROBENIUS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_OF_INT_REM_CHAR_DIVIDES THEN
      ASM_REWRITE_TAC[DIVIDES_REFL];
      MP_TAC(ISPECL
       [`integer_mod_ring 2`; `kq:B ring`; `ring_of_int (kq:B ring)`;
        `ring_matrix_map mgs_red2
          ((psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) t))`]
       RING_MATRIX_DET_MAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[RING_OF_INT_1] THEN
      MATCH_MP_TAC MGSE_RING_OF_NUM_ODD_PRIME THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN MP_TAC(SPEC `t:A->A` th)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* THE EXCLUSION MODULO 2. Let q be a prime of the level N other than 2 and  *)
(* 3. If the type of f1 at q had a line reduction over a residue ring of     *)
(* characteristic 2, the system l |-> FST(b l) modulo 2 would be the system  *)
(* of an eigenform of weight two on Gamma_0(n q), N = n q^2                  *)
(* (MGSE_RES_MODULAR_2). The representation rho of that form is unipotent on *)
(* inertia at q, so its reduction has trace 1 + 1 = 0 there                  *)
(* (MGSE_UNIPOTENT_TRACE_CHAR2). The reduction has the traces of the         *)
(* reduction modulo sqrt -2 of psi o rb on the whole Galois group            *)
(* (MGSE_R2_COMPARE), and psi o rb has trace -1 at an element of inertia at  *)
(* q (MG_S_INERTIA_Q), which is 1 modulo sqrt -2: so 0 = 1 in a field.       *)
(* ------------------------------------------------------------------------- *)

let MG_S_EXCL_2 = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q os (kf:K ring) pl.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ prime q /\ ~(q = 2) /\ ~(q = 3)
       /\ q divides N /\
     mgs_res_ring os kf pl /\ ring_char kf = 2 /\ (!x. iota x IN os)
     ==> ~(mgs_line_reduction q os kf pl (mgs_w1 q N1 f1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "data") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "res")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ios")))))))) THEN
  DISCH_THEN(LABEL_TAC "line") THEN
  (* the system l |-> FST(b l) is modular of level n q modulo 2 *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `q:num`; `os:complex->bool`; `kf:K ring`; `pl:complex->K`]
   MGSE_RES_MODULAR_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mod2")] THEN
  (* the level: N = n q^2, q not dividing n *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `q:num`] MGSE_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = N DIV q EXP 2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lev" o SYM) ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `qbar_setting (k:A ring)` ASSUME_TAC THENL
   [USE_THEN "data" (MP_TAC o GEN_REWRITE_RULE I [mgs_lt_data]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the set of primes of 6 N *)
  ABBREV_TAC `sp = {l | prime l /\ l divides 6 * N}` THEN
  SUBGOAL_THEN `FINITE(sp:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d:num | d divides 6 * N}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[SUBSET; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 IN (sp:num->bool)` (LABEL_TAC "sp2") THENL
   [EXPAND_TAC "sp" THEN REWRITE_TAC[IN_ELIM_THM; PRIME_2; divides] THEN
    EXISTS_TAC `3 * N` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. prime l /\ l divides n * q ==> l IN sp`
  (LABEL_TAC "spM") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN EXPAND_TAC "sp" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "lev" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `6 * n * q EXP 2 = (n * q) * (6 * q)` SUBST1_TAC THENL
     [CONV_TAC NUM_RING; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) ==> ~(l divides 3 * N) /\ ~(l = 2)`
  (LABEL_TAC "spout") THENL
   [X_GEN_TAC `l:num` THEN EXPAND_TAC "sp" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l:num) divides 6 * N)` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `6 * N = (3 * N) * 2` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(2 divides 6 * (N:num))` THEN
      REWRITE_TAC[divides] THEN EXISTS_TAC `3 * N` THEN ARITH_TAC];
    ALL_TAC] THEN
  (* the representation of the form of level n q and its reduction *)
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [`k:A ring`; `2`; `n * q`; `sp:num->bool`;
    `\l:num. FST((b:num->int#int) l)`] MGSE_RESIDUAL_OF_RES_MODULAR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PRIME_2; MULT_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
   (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
    (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "adic")
       (CONJUNCTS_THEN2 (LABEL_TAC "res1") (CONJUNCTS_THEN2
         (LABEL_TAC "tr1") (LABEL_TAC "unip")))))))))) THEN
  (* it suffices to show 1 = 0 in the residue field *)
  MP_TAC(ISPEC `quotient_ring (O:(num->num->complex->bool) ring) j`
    FIELD_NONTRIVIAL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  (* an element of inertia at q where psi o rb has trace -1 *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `q:num`] MG_S_INERTIA_Q) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `sg:A->A` STRIP_ASSUME_TAC)) o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(sg:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MGSG_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the two reductions have the same trace at sg *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
    `f1:complex->complex`; `N:num`; `b:num->int#int`; `h:complex->complex`;
    `quotient_ring (O:(num->num->complex->bool) ring) j`;
    `\t:A->A. ring_matrix_map
               (ring_coset (O:(num->num->complex->bool) ring) j)
               ((rho:(A->A)->(num->num->complex->bool)^2^2) t)`;
    `sp:num->bool`] MGSE_R2_COMPARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  (* the left side is 0: rho is unipotent on inertia at q *)
  SUBGOAL_THEN
   `ring_matrix_trace (quotient_ring (O:(num->num->complex->bool) ring) j)
      (ring_matrix_map (ring_coset O j)
        ((rho:(A->A)->(num->num->complex->bool)^2^2) sg)) =
    ring_0(quotient_ring O j)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MGSE_UNIPOTENT_TRACE_CHAR2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "adic" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [galois_rep_adic]) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `sg:A->A` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "unip" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          CONV_TAC NUMBER_RULE;
          ASM_SIMP_TAC[EXP_2; DIVIDES_RMUL2_EQ];
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the right side is 1: the trace of psi(rb sg) is -1 *)
  MP_TAC(ISPECL
   [`quotient_ring (O:(num->num->complex->bool) ring) j`;
    `(psi:int^2^2->(int#int)^2^2) ((rb:(A->A)->int^2^2) sg)`]
   MGSE_RED2_TRACE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[FST] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[RING_OF_INT_1] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

the_interface := mg_s_excl2_saved_interface;;
type_invention_error := mg_s_excl2_saved_tie;;
