(* ========================================================================= *)
(* The Eichler-Shimura basis of the part of a system of Hecke eigenvalues in *)
(* the parabolic cohomology of Gamma_0(L) over the complex numbers, with the *)
(* action of the operators U_q on it.                                        *)
(*                                                                           *)
(* Let L >= 1, let f0 be a normalized newform of weight 2 and level M0 | L,  *)
(* and let sp be a finite set that holds the primes dividing L. Write top    *)
(* for group_carrier(unit_group(integer_mod_ring L)), so that                *)
(* cohcarrier_gamma_h L top = congruence_subgroup_0 L, and U_q for           *)
(* cohcarrier_hecke_t L top q at a prime q dividing L. The main theorem      *)
(* ML_ES_DILATE_BASIS says: the classes z in period_parabolic_homs           *)
(* (cohcarrier_gamma_h L top) (ring_module complex_ring) with                *)
(* T_l z = a_l(f0) z for every prime l outside sp have the basis w d s,      *)
(* d a divisor of L DIV M0 and s a boolean (w d T is the period class of     *)
(* the dilate z |-> f0(d z), w d F its complex conjugate), and               *)
(*     U_q (w d s) = w (d DIV q) s                    if q divides d,        *)
(*     U_q (w d s) = a_q(f0) w d s                    if not and q | M0,     *)
(*     U_q (w d s) = a_q(f0) w d s - q w (d * q) s    otherwise.             *)
(* It also records that a_q(f0) is real of absolute value < q + 1 for the    *)
(* primes q not dividing M0, and that for the primes q dividing M0 it is 0   *)
(* if q^2 divides M0 and 1 or -1 if not. Independence and spanning are       *)
(* stated pointwise on the group, with coefficients c d s.                   *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(* 1. The operator. cohcarrier_hecke_t M top q is a transfer over the left   *)
(*    cosets of Gamma_0(M) n Gamma^0(q) in Gamma_0(M). For q dividing M it   *)
(*    is the operator U_q of the forms' side (not its adjoint):              *)
(*    MLEB_HECKE_T_EQ_COHOM1_HECKEU, by GROUP_TRANSFER_SUM_SECTION with the  *)
(*    section through the matrices (1 -b; 0 1), b < q. (The tree has the     *)
(*    case of a prime not dividing M, COHCARRIER_HECKE_T_EQ_COHOM1_HECKET.)  *)
(* 2. Period classes. U_q of the period class of a cusp form f is the period *)
(*    class of uop q 2 f (MLEB_PERIOD_CLASS_HECKE_U); the operators commute  *)
(*    with complex conjugation of the values (MLEB_HECKE_T_COND_CNJ).        *)
(* 3. Eichler-Shimura in the notions of the carrier: every complex parabolic *)
(*    class is the period class of one cusp form plus the conjugate class of *)
(*    another (MLEB_ES_DECOMPOSITION, from GAMMA0_PARABOLIC_HOM_EICHLER_     *)
(*    SHIMURA and GAMMA0_GENUS_FORMULA_LE_DIM_S2), and the two forms are     *)
(*    unique (EICHLER_SHIMURA_INJECTIVE).                                    *)
(* 4. The forms. A cusp form of level L with the eigenvalues of f0 at the    *)
(*    primes outside sp is a combination of the dilates f0(d z), d dividing  *)
(*    L DIV M0 (MLEB_EIGENSPACE_DILATES): expand it in the Atkin-Lehner      *)
(*    basis of level L (AL_SPAN); by its independence (AL_INDEP, ALMO_ALL)   *)
(*    every member with a nonzero coefficient is a dilate of a normalized    *)
(*    newform with the eigenvalues of f0 outside sp, which is f0 by          *)
(*    NORMNEW_PRIME_QCOEFF_LEVEL_EQ at a multiple of L that all primes of sp *)
(*    divide. U_q on the dilates: MLEB_UOP_DILATE_DIV (UOP_DILATE_GAMMA0)    *)
(*    and MLEB_UOP_DILATE_COPRIME (MODULAR_FORM_UOP_ADD_DIAG_EIGEN_DILATE    *)
(*    with the Hecke relation HECKEREL_PRIME_MUL of the coefficients).       *)
(* 5. Classes of the dilates. Periods are linear in the form; a relation     *)
(*    between cusp forms with real coefficients passes to the period classes *)
(*    and to their conjugates (MLEB_CLASS_RELATION); a class is an           *)
(*    eigenclass for T_l exactly when its two forms are eigenforms           *)
(*    (MLEB_ES_EIGEN; the eigenvalues are real by NORMNEW_REAL).             *)
(* 6. ML_ES_DILATE_BASIS puts these together; the bound is                   *)
(*    GAMMA0_NORMALIZED_EIGENFORM_QCOEFF_PRIME_NORM_LT and the values at the *)
(*    primes dividing M0 are NEWFORM_BAD_PRIME_COEFF.                        *)
(*                                                                           *)
(* Sections 1 to 5 are lemmas stated in general form (any level N >= 1,      *)
(* any cusp form of weight 2, any abelian group of values in section 1).     *)
(* ========================================================================= *)

let ml_aut_esbasis_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/cohcarrier_calculus.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/mf_eigenbound.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/cohcarrier_matrices.ml";;
type_invention_error := false;;
needs "FLT/mf_arith.ml";;
type_invention_error := false;;
needs "FLT/mf_primitiveform.ml";;
needs "FLT/cohcarrier_base.ml";;
type_invention_error := true;;

let ml_aut_esbasis_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* Sections 1 to 5 (general lemmas).                                         *)
(* ========================================================================= *)

(* ========================================================================= *)
(* 1. THE CARRIER OPERATOR AT A DIVISOR q OF THE LEVEL IS U_q.               *)
(*                                                                           *)
(* cohcarrier_hecke_t M top q is the transfer over the left cosets of        *)
(* K = Gamma_0(M) n Gamma^0(q) in Gamma_0(M), after conj_upper q. For q | M  *)
(* these cosets are the rho(m) K, rho(m) = (1 -b; 0 1), m = (1 b; 0 q) in    *)
(* upmats q. With the section X |-> the rho(m) in X the transfer element at  *)
(* the coset of rho(hact q g m) is rho(m)^-1 g rho(hact q g m), and          *)
(* conj_upper q of it is hcoc M q g m: the sum is the one of cohom1_heckeU,  *)
(* the operator U_q of the forms' side (EPERIOD_COHOM1_HECKEU).              *)
(* ========================================================================= *)

let MLEB_UNIP_IN_GAMMA0 = prove
 (`!M t. ring_mat2 (&1) t (&0) (&1) IN congruence_subgroup_0 M`,
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_0] THEN
  INT_ARITH_TAC);;

let MLEB_UPPER_SUBGROUP = prove
 (`!M q. group_carrier
          (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 M)) = congruence_subgroup_0 M /\
         (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper q)
         subgroup_of
         subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M) /\
         (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper q) SUBSET
         congruence_subgroup_0 M`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
           INTER_SUBSET] THEN
  MP_TAC(SPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                `q:num`] COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP]);;

let MLEB_UPPER_COSET_UNIP_INJ = prove
 (`!M q b b'.
        b < q /\ b' < q /\
        left_coset
         (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M))
         (ring_mat2 (&1) (-- &b) (&0) (&1))
         (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper q) =
        left_coset
         (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M))
         (ring_mat2 (&1) (-- &b') (&0) (&1))
         (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper q)
        ==> b = b'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  STRIP_ASSUME_TAC(SPECL [`M:num`; `q:num`] MLEB_UPPER_SUBGROUP) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o lhand o snd) THEN
  ASM_REWRITE_TAC[MLEB_UNIP_IN_GAMMA0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  SIMP_TAC[COHCARRIER_INV_MUL_MAT2;
           INT_ARITH `!t:int. &1 * &1 - t * &0 = &1`] THEN
  REWRITE_TAC[IN_INTER; IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&b':int == &b) (mod &q)` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; DISCH_TAC] THEN
  SUBGOAL_THEN `&b':int = &b` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&q:int` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`b < q:num`; `b' < q:num`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_EQ] THEN ARITH_TAC]);;

let MLEB_CARD_UPMATS = prove
 (`!p. CARD(upmats p) = p`,
  GEN_TAC THEN REWRITE_TAC[upmats] THEN
  MP_TAC(ISPECL
         [`\b:num. (ring_mat2 (&1) (&b) (&0) (&p):mat2)`; `{b:num | b < p}`]
        CARD_IMAGE_INJ) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; MAT2_EQ; INT_OF_NUM_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[]);;

(* The cosets of K are the rho(m) K, m in upmats q, each once. *)

let MLEB_UPPER_COSETS_UPMATS = prove
 (`!M q. ~(q = 0) /\ q divides M
         ==> (!m m'. m IN upmats q /\ m' IN upmats q /\
                     left_coset
                      (subgroup_generated (special_linear_group integer_ring)
                        (congruence_subgroup_0 M))
                      (ring_mat2 (&1) (--(m$1$2)) (&0) (&1))
                      (congruence_subgroup_0 M INTER
                       cohcarrier_gamma0_upper q) =
                     left_coset
                      (subgroup_generated (special_linear_group integer_ring)
                        (congruence_subgroup_0 M))
                      (ring_mat2 (&1) (--(m'$1$2)) (&0) (&1))
                      (congruence_subgroup_0 M INTER
                       cohcarrier_gamma0_upper q)
                     ==> m = m') /\
             IMAGE (\m. left_coset
                         (subgroup_generated
                           (special_linear_group integer_ring)
                           (congruence_subgroup_0 M))
                         (ring_mat2 (&1) (--(m$1$2)) (&0) (&1))
                         (congruence_subgroup_0 M INTER
                          cohcarrier_gamma0_upper q))
                   (upmats q) =
             {left_coset
               (subgroup_generated (special_linear_group integer_ring)
                 (congruence_subgroup_0 M)) x
               (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper q) |x|
              x IN congruence_subgroup_0 M}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_UPMATS] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b':num` STRIP_ASSUME_TAC) MP_TAC)) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; MAT2_EQ; INT_OF_NUM_EQ] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC MLEB_UPPER_COSET_UNIP_INJ THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `q:num`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                  `q:num`] COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `m:mat2` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_mat2 (&1) (--((m:mat2)$1$2)) (&0) (&1):int^2^2` THEN
    REWRITE_TAC[MLEB_UNIP_IN_GAMMA0];
    MP_TAC(SPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                  `q:num`] COHCARRIER_INDEX_GAMMA_H_UPPER_DVD) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[FINITE_UPMATS]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MLEB_CARD_UPMATS]]]);;

(* The integer equations and inequations among the assumptions. *)

let MLEB_INT_EQS_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    is_eq c' && type_of(lhs c') = `:int`)));;

(* MLEB_ASM lbl tms ttac: the instance at tms of the labelled assumption    *)
(* !xs. P ==> Q, with P proved by ASM_REWRITE_TAC, is handed to ttac. (An    *)
(* instance that is put into the goal by MP_TAC would be rewritten to T by   *)
(* the assumption itself in a later ASM_REWRITE_TAC.)                        *)

let MLEB_ASM lbl tms ttac =
  USE_THEN lbl (fun th ->
    let th' = SPECL tms th in
    SUBGOAL_THEN (lhand(concl th')) (fun ath -> ttac(MP th' ath)) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC]);;

(* The matrix identity: if m g = h m' with m = (1 b; 0 q), m' = (1 b'; 0 q) *)
(* then rho(m)^-1 g rho(m') = (h1, q h2; g3, h4) lies in K, and conj_upper   *)
(* q of it is h.                                                             *)

let MLEB_UPMATS_TRANSFER_MATRIX = prove
 (`!M q b b' a1 a2 a3 a4 h1 h2 h3 h4.
        ~(q = 0) /\
        ring_matrix_mul integer_ring (ring_mat2 (&1) (&b) (&0) (&q))
            (ring_mat2 a1 a2 a3 a4) =
        ring_matrix_mul integer_ring (ring_mat2 h1 h2 h3 h4)
            (ring_mat2 (&1) (&b') (&0) (&q)) /\
        ring_mat2 a1 a2 a3 a4 IN congruence_subgroup_0 M
        ==> group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring)
               (ring_mat2 (&1) (-- &b) (&0) (&1)))
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 a1 a2 a3 a4)
               (ring_mat2 (&1) (-- &b') (&0) (&1))) =
            ring_mat2 h1 (&q * h2) a3 h4 /\
            ring_mat2 h1 (&q * h2) a3 h4 IN
            congruence_subgroup_0 M INTER cohcarrier_gamma0_upper q /\
            cohcarrier_conj_upper q (ring_mat2 h1 (&q * h2) a3 h4) =
            ring_mat2 h1 h2 h3 h4`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; IN_CONGRUENCE_SUBGROUP_0_MAT2]
  THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    SIMP_TAC[COHCARRIER_INV_MUL_MAT2;
             INT_ARITH `!t:int. &1 * &1 - t * &0 = &1`] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN MLEB_INT_EQS_TAC THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[IN_INTER; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC];
      CONJ_TAC THENL [ALL_TAC; CONV_TAC INTEGER_RULE]] THEN
    MLEB_INT_EQS_TAC THEN CONV_TAC INT_RING;
    REWRITE_TAC[COHCARRIER_CONJ_UPPER_MAT2] THEN
    ASM_SIMP_TAC[INT_DIV_MUL] THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    MLEB_INT_EQS_TAC THEN CONV_TAC INT_RING]);;

let MLEB_MAT2_CASES = prove
 (`!m:mat2. ?a b c d. m = ring_mat2 a b c d`,
  REWRITE_TAC[FORALL_MAT2] THEN MESON_TAC[]);;

(* The bridge: for q <> 0 dividing M the carrier operator at q, on the      *)
(* homomorphisms of Gamma_0(M) into any abelian group, is cohom1_heckeU.     *)
(* (COHCARRIER_HECKE_T_EQ_COHOM1_HECKET is the case of a prime not           *)
(* dividing M, with cohom1_heckeT.)                                          *)

let MLEB_HECKE_T_EQ_COHOM1_HECKEU = prove
 (`!M q (mo:B group#(R->B->B)) f x.
        ~(q = 0) /\ q divides M /\ abelian_group(FST mo) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 M),FST mo) f /\
        x IN congruence_subgroup_0 M
        ==> cohcarrier_hecke_t M
              (group_carrier(unit_group(integer_mod_ring M))) q mo f x =
            cohom1_heckeU M q (FST mo) f x`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `gp = subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M)` THEN
  ABBREV_TAC
   `ku = congruence_subgroup_0 M INTER cohcarrier_gamma0_upper q` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLEB_UPPER_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (gp:(int^2^2)group) =
    group_mul (special_linear_group integer_ring) /\
    group_inv gp = group_inv (special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gp" THEN REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLEB_UPPER_COSETS_UPMATS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "img")) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated gp ku,FST(mo:B group#(R->B->B)))
     ((f:int^2^2->B) o cohcarrier_conj_upper q)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `subgroup_generated gp ku =
      subgroup_generated (special_linear_group integer_ring)
        (ku:int^2^2->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "gp" THEN MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `gp:(int^2^2)group` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                  `q:num`] COHCARRIER_CONJ_UPPER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `q:num`; `upmats q`] GAMMA0_HECKE_DATUM_PROPS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_DATUM_UPMATS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "perm")
   (CONJUNCTS_THEN2 (LABEL_TAC "mem")
     (CONJUNCTS_THEN2 (LABEL_TAC "hinj") (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `FINITE {left_coset gp y ku |y| y IN congruence_subgroup_0 M}`
  ASSUME_TAC THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN
    cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`; `q:num`;
    `mo:B group#(R->B->B)`; `f:int^2^2->B`; `x:int^2^2`]
   COHCARRIER_HECKE_T_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; cohom1_heckeU; cohom1_hecke;
                  RESTRICTION] THEN
  ABBREV_TAC
   `sec = \co:int^2^2->bool.
            @y:int^2^2. y IN co /\
                        ?m. m IN upmats q /\
                            y = ring_mat2 (&1) (--(m$1$2)) (&0) (&1)` THEN
  SUBGOAL_THEN
   `!m. m IN upmats q
        ==> (sec:(int^2^2->bool)->int^2^2)
             (left_coset gp (ring_mat2 (&1) (--(m$1$2)) (&0) (&1)) ku) =
            ring_mat2 (&1) (--(m$1$2)) (&0) (&1)`
  (LABEL_TAC "sec1") THENL
   [X_GEN_TAC `m:mat2` THEN DISCH_TAC THEN EXPAND_TAC "sec" THEN
    MATCH_MP_TAC(MESON[SELECT_AX]
     `!P c:int^2^2. P c /\ (!y. P y ==> y = c) ==> (@y. P y) = c`) THEN
    BETA_TAC THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
        ASM_REWRITE_TAC[MLEB_UNIP_IN_GAMMA0];
        EXISTS_TAC `m:mat2` THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `y:int^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `m':mat2`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
      SUBGOAL_THEN `m':mat2 = m` (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`gp:(int^2^2)group`; `ku:int^2^2->bool`;
        `ring_mat2 (&1) (--((m:mat2)$1$2)) (&0) (&1):int^2^2`;
        `ring_mat2 (&1) (--((m':mat2)$1$2)) (&0) (&1):int^2^2`]
       LEFT_COSET_OF_MEMBER) THEN
      ASM_REWRITE_TAC[MLEB_UNIP_IN_GAMMA0] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!co. co IN {left_coset gp y ku |y| y IN congruence_subgroup_0 M}
         ==> (sec:(int^2^2->bool)->int^2^2) co IN co`
  ASSUME_TAC THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `m:mat2` THEN DISCH_TAC THEN
    USE_THEN "sec1" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
    ASM_REWRITE_TAC[MLEB_UNIP_IN_GAMMA0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gp:(int^2^2)group`; `ku:int^2^2->bool`; `FST(mo:B group#(R->B->B))`;
    `(f:int^2^2->B) o cohcarrier_conj_upper q`;
    `sec:(int^2^2->bool)->int^2^2`; `x:int^2^2`]
   GROUP_TRANSFER_SUM_SECTION) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{left_coset gp y ku |y| y IN congruence_subgroup_0 M} =
    IMAGE (\m. left_coset gp
                (ring_mat2 (&1) (--((hact q x m)$1$2)) (&0) (&1)) ku)
          (upmats q)`
  SUBST1_TAC THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN
    USE_THEN "perm" (MP_TAC o SPEC `x:mat2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:mat2`; `m':mat2`] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN USE_THEN "hinj" MATCH_MP_TAC THEN
    EXISTS_TAC `x:mat2` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MLEB_ASM "mem" [`x:mat2`; `m:mat2`] MP_TAC THEN
    MLEB_ASM "mem" [`x:mat2`; `m':mat2`] MP_TAC THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `m:mat2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M:num`; `q:num`; `x:mat2`; `m:mat2`] UACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP HCOC)) THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `(m:mat2) IN upmats q`))
  THEN GEN_REWRITE_TAC LAND_CONV [IN_UPMATS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [IN_UPMATS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  X_CHOOSE_THEN `h1:int` (X_CHOOSE_THEN `h2:int` (X_CHOOSE_THEN `h3:int`
   (X_CHOOSE_THEN `h4:int` SUBST_ALL_TAC)))
   (SPEC `hcoc M q x (ring_mat2 (&1) (&b) (&0) (&q):mat2)` MLEB_MAT2_CASES)
   THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&b') (&0) (&q):mat2) IN
      upmats q` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPMATS] THEN EXISTS_TAC `b':num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `q:num`; `b:num`; `b':num`;
    `(x:int^2^2)$1$1`; `(x:int^2^2)$1$2`; `(x:int^2^2)$2$1`;
    `(x:int^2^2)$2$2`; `h1:int`; `h2:int`; `h3:int`; `h4:int`]
   MLEB_UPMATS_TRANSFER_MATRIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND]; ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MLEB_ASM "sec1" [`(ring_mat2 (&1) (&b) (&0) (&q):mat2)`] MP_TAC THEN
  MLEB_ASM "sec1" [`(ring_mat2 (&1) (&b') (&0) (&q):mat2)`] MP_TAC THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) x
      (ring_mat2 (&1) (-- &b') (&0) (&1)) IN congruence_subgroup_0 M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0; MLEB_UNIP_IN_GAMMA0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `left_coset gp
     (group_mul (special_linear_group integer_ring) x
       (ring_mat2 (&1) (-- &b') (&0) (&1))) ku =
    left_coset gp (ring_mat2 (&1) (-- &b) (&0) (&1)) ku`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o snd) THEN
    ASM_REWRITE_TAC[MLEB_UNIP_IN_GAMMA0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; MLEB_UNIP_IN_GAMMA0] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. PERIOD CLASSES. For a cusp form f of weight 2 on Gamma_0(N) the period *)
(* class is x |-> eperiod f x on Gamma_0(N) (read on int^2^2 through         *)
(* ring_mat2; FLT/ml_aut_point.ml has it parabolic, with T_l at the          *)
(* primes l not dividing N). Here: U_q at the q dividing N, and the          *)
(* conjugate classes.                                                        *)
(* ========================================================================= *)

(* U_q on the period class of ANY cusp form of weight 2, at any q <> 0 that  *)
(* divides the level: the period class of uop q 2 f.                         *)

let MLEB_PERIOD_CLASS_HECKE_U = prove
 (`!N q (f:complex->complex) (x:int^2^2).
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
        ~(q = 0) /\ q divides N /\ x IN congruence_subgroup_0 N
        ==> cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) q
              (ring_module complex_ring)
              (RESTRICTION (congruence_subgroup_0 N)
                (eperiod f)) x =
            eperiod (uop q 2 f) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `f:complex->complex`]
        MLPT_PERIOD_CLASS_PARABOLIC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w = RESTRICTION (congruence_subgroup_0 N)
          (eperiod f)`
          THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `q:num`; `ring_module complex_ring`; `w:int^2^2->complex`;
    `x:int^2^2`] MLEB_HECKE_T_EQ_COHOM1_HECKEU) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_module; ABELIAN_RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `FST(ring_module complex_ring) = cadd_group` SUBST1_TAC THENL
   [REWRITE_TAC[ring_module; GROUPS_EQ; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; CADD_GROUP; FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:int^2^2->complex) =
    RESTRICTION (congruence_subgroup_0 N) (eperiod f)`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_MAT2;
                RESTRICTION; RING_MAT2_COMPONENT;
                IN_CONGRUENCE_SUBGROUP_0_MAT2;
                IN_CONGRUENCE_SUBGROUP_0_MAT2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `f:complex->complex`]
        EPERIOD_COHOM1_HECKEU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* The carrier operators commute with complex conjugation of the values. *)

let MLEB_HECKE_T_COND_CNJ = prove
 (`!N l s (w:int^2^2->complex).
        ~(l = 0)
        ==> cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l
              (ring_module complex_ring)
              (RESTRICTION (congruence_subgroup_0 N)
                (\x. if s then w x else cnj(w x))) =
            RESTRICTION (congruence_subgroup_0 N)
             (\x. if s
                  then cohcarrier_hecke_t N
                        (group_carrier(unit_group(integer_mod_ring N))) l
                        (ring_module complex_ring) w x
                  else cnj(cohcarrier_hecke_t N
                            (group_carrier(unit_group(integer_mod_ring N)))
                            l (ring_module complex_ring) w x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `l:num`;
    `ring_module complex_ring`; `ring_module complex_ring`;
    `\z:complex. if s then z else cnj z`; `w:int^2^2->complex`]
   COHCARRIER_HECKE_T_COMP_COEFF) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP; o_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ring_module; ABELIAN_RING_ADDITIVE_GROUP; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV;
              SUBSET_UNIV] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_ADD]);;

let MLEB_PARABOLIC_HOMS_COND_CNJ = prove
 (`!N s (w:int^2^2->complex).
        w IN period_parabolic_homs (congruence_subgroup_0 N)
                                   (ring_module complex_ring)
        ==> RESTRICTION (congruence_subgroup_0 N)
              (\x. if s then w x else cnj(w x)) IN
            period_parabolic_homs (congruence_subgroup_0 N)
                                  (ring_module complex_ring)`,
  REPEAT GEN_TAC THEN ASSUME_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL; period_parabolic_hom; ring_module;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; SUBSET_UNIV;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) x y IN
      congruence_subgroup_0 N`
    ASSUME_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; CNJ_ADD] THEN
    BOOL_CASES_TAC `s:bool` THEN REWRITE_TAC[];
    X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; CNJ_CX; COND_ID]]);;

(* ========================================================================= *)
(* 3. EICHLER-SHIMURA ON THE CARRIER: every parabolic class of Gamma_0(N)    *)
(* over C is the period class of a cusp form plus the conjugate class of     *)
(* another, and the two forms are unique.                                    *)
(* ========================================================================= *)

let MLEB_ES_DECOMPOSITION = prove
 (`!N (z:int^2^2->complex).
        ~(N = 0) /\
        z IN period_parabolic_homs (congruence_subgroup_0 N)
                                   (ring_module complex_ring)
        ==> ?f ga. cusp_form 2 (congruence_subgroup_0 N) f /\
            cusp_form 2 (congruence_subgroup_0 N) ga /\
                  !x. x IN congruence_subgroup_0 N
                      ==> z x =
                          eperiod f x
                              +
                          cnj(eperiod ga x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`N:num`;
    `(z:int^2^2->complex)`]
   GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA) THEN
  ASM_SIMP_TAC[GAMMA0_GENUS_FORMULA_LE_DIM_S2] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(z:int^2^2->complex) IN
      period_parabolic_homs (congruence_subgroup_0 N)
                            (ring_module complex_ring)` THEN
    ASSUME_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; period_parabolic_hom;
                ring_module; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                sl2z_parabolic_hom] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; SUBSET_UNIV;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2
        SPECIAL_LINEAR_GROUP_INTEGER_MAT2))] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2];
      REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; sl2z_parabolic;
                  IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
                      RING_MATRIX_TRACE_INTEGER_MAT2] THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ga:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int^2^2` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `(x:int^2^2)`) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT;
                  GSYM RING_MAT2_EXPAND]);;

(* ========================================================================= *)
(* 4. THE FORMS: the dilates z |-> f0(d z) of a normalized newform f0 of     *)
(* level M0, d dividing L DIV M0, at level L. T_l (l prime to L) and U_q     *)
(* (q dividing L) on them, and the eigenspace of the system of f0.           *)
(* ========================================================================= *)

let MLEB_DILATE_FACTS = prove
 (`!L M0 d. ~(L = 0) /\ M0 divides L /\ d divides L DIV M0
            ==> ~(M0 = 0) /\ ~(d = 0) /\ ~(L DIV M0 = 0) /\
                (d * M0) divides L /\ (M0 * d) divides L`,
  MESON_TAC[DIVISOR_DILATE_FACTS; DIVISOR_NZ; MULT_SYM]);;

let MLEB_DILATE_CUSP_FORM = prove
 (`!L M0 (f:complex->complex) d.
        ~(L = 0) /\ M0 divides L /\ cusp_form 2 (congruence_subgroup_0 M0) f /\
        d divides L DIV M0
        ==> cusp_form 2 (congruence_subgroup_0 L) (\z. f(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORM_DILATE_DIVIDES THEN
  EXISTS_TAC `M0:num` THEN ASM_MESON_TAC[MLEB_DILATE_FACTS]);;

(* T_l at a prime l that divides neither the level of h nor d. *)

let MLEB_HECKE_DILATE_NORMNEW = prove
 (`!M (h:complex->complex) d l z.
        normnew M 2 h /\ ~(d = 0) /\ prime l /\ ~(l divides M) /\
        ~(l divides d) /\ z IN upper_halfplane
        ==> hecke l 2 (\w. h(Cx(&d) * w)) z =
            qcoefficient (&1) h l * h(Cx(&d) * z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 M) (h:complex->complex)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMNEW_CUSP_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l,d) /\ coprime(l,M)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&d) * z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `M:num`; `d:num`; `l:num`; `h:complex->complex`;
                `z:complex`] HECKE_DILATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`M:num`; `2`; `h:complex->complex`] NORMNEW_HECKE) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* U_q at a prime q that divides d: the dilate by d DIV q. *)

let MLEB_UOP_DILATE_DIV = prove
 (`!L M0 (f:complex->complex) q d z.
        ~(L = 0) /\ cusp_form 2 (congruence_subgroup_0 M0) f /\ prime q /\
            q divides d /\
        (d * M0) divides L /\ z IN upper_halfplane
        ==> uop q 2 (\w. f(Cx(&d) * w)) z = f(Cx(&(d DIV q)) * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  UNDISCH_TAC `(q:num) divides d` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN MATCH_MP_TAC UOP_DILATE_GAMMA0 THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `M0:num`] THEN ASM_REWRITE_TAC[]);;

(* U_q at a prime q that does not divide d, for a normalized eigenform f0 of *)
(* level M0: a_q(f0) times the dilate, minus q times the dilate by d q when  *)
(* q does not divide M0 (chi_0 M0 q is 1 then, and 0 when q divides M0).     *)

let MLEB_UOP_DILATE_COPRIME = prove
 (`!M0 (f0:complex->complex) q d z.
        gamma0_normalized_eigenform M0 2 f0 /\ prime q /\ ~(d = 0) /\
        ~(q divides d) /\ z IN upper_halfplane
        ==> uop q 2 (\w. f0(Cx(&d) * w)) z =
            qcoefficient (&1) f0 q * f0(Cx(&d) * z) -
            chi_0 M0 q * Cx(&q) * f0(Cx(&(d * q)) * z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,d)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [gamma0_normalized_eigenform]) THEN
  SUBGOAL_THEN `modular_form 2 (congruence_subgroup_0 M0)
      (f0:complex->complex)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form 2 (congruence_subgroup_0 (M0 * d))
       (\w. (f0:complex->complex)(Cx(&d) * w))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `M0:num`; `d:num`; `f0:complex->complex`]
      MODULAR_FORM_LEVEL_RAISE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1) f0 (q * n) +
        chi_0 M0 q * Cx(&q) pow (2 - 1) *
        (if q divides n then qcoefficient (&1) f0 (n DIV q) else Cx(&0)) =
        qcoefficient (&1) f0 q * qcoefficient (&1) f0 n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`chi_0 M0`; `2`; `qcoefficient (&1) (f0:complex->complex)`; `q:num`;
      `n:num`] HECKEREL_PRIME_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CUSP_FORM_GAMMA0_QCOEFF_0 THEN
    MAP_EVERY EXISTS_TAC [`2`; `M0:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `congruence_subgroup_0 M0`; `congruence_subgroup_0 (M0 * d)`;
    `f0:complex->complex`;
    `\w:complex. (f0:complex->complex)(Cx(&d) * w)`; `chi_0 M0 q`;
    `q:num`; `d:num`] MODULAR_FORM_UOP_ADD_DIAG_EIGEN_DILATE) THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION; MOEBIUS_HECKE_DIAG_MATRIX;
                  ARITH_RULE `1 <= 2`] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_POW_1; GSYM REAL_OF_NUM_MUL; CX_MUL;
              COMPLEX_MUL_ASSOC] THEN
  CONV_TAC COMPLEX_RING);;

(* A level that sees every prime of a finite set. *)

let MLEB_EXISTS_LEVEL_AVOIDING = prove
 (`!sp. FINITE sp
        ==> !L. ~(L = 0)
                ==> ?N. ~(N = 0) /\ L divides N /\
                        !l. prime l /\ ~(l divides N) ==> ~(l IN sp)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `L:num` THEN DISCH_TAC THEN EXISTS_TAC `L:num` THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `L:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `L:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `x = 0` THENL
   [EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  EXISTS_TAC `N * x:num` THEN ASM_REWRITE_TAC[MULT_EQ_0; IN_INSERT] THEN
  ASM_MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL; DIVIDES_REFL]);;

(* The eigenspace of the system of f0 in the cusp forms of level L: a form   *)
(* with the eigenvalues a_l(f0) at the primes l outside a finite set sp that *)
(* holds the primes of L is a combination of the dilates of f0. (The         *)
(* Atkin-Lehner basis AL_SPAN, AL_INDEP with ALMO_ALL; the members with a    *)
(* nonzero coefficient have the system of f0 at the primes outside sp, so    *)
(* they are dilates of f0 by NORMNEW_PRIME_QCOEFF_LEVEL_EQ at a level that   *)
(* sees sp.)                                                                 *)

let MLEB_EIGENSPACE_DILATES = prove
 (`!L sp M0 (f0:complex->complex) (ga:complex->complex).
        ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
        M0 divides L /\ normnew M0 2 f0 /\
            cusp_form 2 (congruence_subgroup_0 L) ga /\
        (!l z. prime l /\ ~(l IN sp) /\ z IN upper_halfplane
               ==> hecke l 2 ga z = qcoefficient (&1) f0 l * ga z)
        ==> ?c. !z. z IN upper_halfplane
                    ==> ga z = vsum {d | d divides L DIV M0}
                                   (\d. c d * f0(Cx(&d) * z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sp") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "sys"))))))) THEN
  SUBGOAL_THEN
   `!M. M divides L ==> ?y:(complex->complex)->bool. newbasis M 2 y`
   (X_CHOOSE_THEN `bs:num->(complex->complex)->bool` (LABEL_TAC "nb") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THENL
   [X_GEN_TAC `M:num` THEN DISCH_TAC THEN MATCH_MP_TAC NEWBASIS_EXISTS THEN
    REWRITE_TAC[ARITH] THEN DISCH_TAC THEN UNDISCH_TAC `M divides L` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `2`; `bs:num->(complex->complex)->bool`]
        AL_SPAN) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(MP_TAC o SPEC `ga:complex->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex`
    (LABEL_TAC "exp")) THEN
  MP_TAC(SPECL [`L:num`; `2`; `bs:num->(complex->complex)->bool`]
        AL_INDEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC ALMO_ALL THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[findep] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")) (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `!b. b IN alfam L bs
        ==> ?M h d. M divides L /\ h IN bs M /\ d divides L DIV M /\
                    b = (\z:complex. (h:complex->complex)(Cx(&d) * z))`
   (X_CHOOSE_THEN `lv:(complex->complex)->num`
     (X_CHOOSE_THEN `hb:(complex->complex)->complex->complex`
       (X_CHOOSE_THEN `db:(complex->complex)->num` (LABEL_TAC "rep"))) o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THENL
   [REWRITE_TAC[alfam; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `sp:num->bool` MLEB_EXISTS_LEVEL_AVOIDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `L:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "av")))) THEN
  SUBGOAL_THEN
   `!b. b IN alfam L bs
        ==> ~(lv b = 0) /\ ~(db b = 0) /\
            normnew (lv b) 2 ((hb:(complex->complex)->complex->complex) b) /\
            (!l. prime l /\ ~(l IN sp)
                 ==> ~(l divides lv b) /\ ~(l divides db b))`
  (LABEL_TAC "fac") THENL
   [X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN
    MLEB_ASM "rep" [`b:complex->complex`] MP_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1))) THEN
    MP_TAC(SPECL [`L:num`; `(lv:(complex->complex)->num) b`;
                  `(db:(complex->complex)->num) b`] DIVISOR_DILATE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MLEB_ASM "nb" [`(lv:(complex->complex)->num) b`] MP_TAC THEN
      REWRITE_TAC[newbasis] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(l divides L)` ASSUME_TAC THENL
       [DISCH_TAC THEN MLEB_ASM "sp" [`l:num`] MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~(l divides L)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THENL
       [EXISTS_TAC `(lv:(complex->complex)->num) b`;
        EXISTS_TAC `(db:(complex->complex)->num) b`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b l z. b IN alfam L bs /\ prime l /\ ~(l IN sp) /\ z IN upper_halfplane
            ==> hecke l 2 b z =
                qcoefficient (&1) ((hb:(complex->complex)->complex->complex) b)
                    l *
                b z`
  (LABEL_TAC "eig") THENL
   [REPEAT STRIP_TAC THEN
    MLEB_ASM "rep" [`b:complex->complex`] MP_TAC THEN
    MLEB_ASM "fac" [`b:complex->complex`] MP_TAC THEN
    SPEC_TAC(`(hb:(complex->complex)->complex->complex) b`,
             `h:complex->complex`) THEN
    SPEC_TAC(`(db:(complex->complex)->num) b`,`d:num`) THEN
    SPEC_TAC(`(lv:(complex->complex)->num) b`,`m:num`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_THEN(SUBST_ALL_TAC o last o CONJUNCTS) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MLEB_HECKE_DILATE_NORMNEW THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN alfam L bs
        ==> ?d. d divides L DIV M0 /\
                !z. z IN upper_halfplane
                    ==> c b * b z = c b * (f0:complex->complex)(Cx(&d) * z)`
   (X_CHOOSE_THEN `dm:(complex->complex)->num` (LABEL_TAC "dm") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THENL
   [X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(c:(complex->complex)->complex) b = Cx(&0)` THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[DIVIDES_1; COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. prime l /\ ~(l IN sp)
          ==> qcoefficient (&1) ((hb:(complex->complex)->complex->complex) b) l
              =
              qcoefficient (&1) f0 l`
    ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN
        ASM_REWRITE_TAC[PRIME_0];
        ALL_TAC] THEN
      USE_THEN "ind" (MP_TAC o SPEC
       `\b:complex->complex.
           c b * (qcoefficient (&1)
                   ((hb:(complex->complex)->complex->complex) b) l -
                  qcoefficient (&1) (f0:complex->complex) l)`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS
         `vsum (alfam L bs) (\b:complex->complex. c b * hecke l 2 b z) -
          qcoefficient (&1) f0 l * vsum (alfam L bs) (\b. c b * b z)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB] THEN
          MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b1:complex->complex` THEN
          DISCH_TAC THEN REWRITE_TAC[] THEN
          MLEB_ASM "eig" [`b1:complex->complex`; `l:num`; `z:complex`]
            SUBST1_TAC THEN
          CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        MLEB_ASM "exp" [`z:complex`] (SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL
         [`l:num`; `2`; `\b:complex->complex. b`;
          `c:(complex->complex)->complex`;
          `alfam L (bs:num->(complex->complex)->bool)`] HECKE_VSUM) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o C AP_THM `z:complex`) THEN REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN
         `hecke l 2 (\z. vsum (alfam L bs)
                           (\b:complex->complex. c b * b z)) z =
          hecke l 2 ga z`
        SUBST1_TAC THENL
         [MATCH_MP_TAC HECKE_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
          MLEB_ASM "exp" [`w:complex`] (SUBST1_TAC o SYM) THEN
          REFL_TAC;
          MLEB_ASM "sys" [`l:num`; `z:complex`] SUBST1_TAC THEN
          REWRITE_TAC[COMPLEX_SUB_REFL]];
        DISCH_THEN(MP_TAC o SPEC `b:complex->complex`) THEN
        ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0]];
      ALL_TAC] THEN
    MLEB_ASM "rep" [`b:complex->complex`] MP_TAC THEN
    MLEB_ASM "fac" [`b:complex->complex`] MP_TAC THEN STRIP_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "beq")))) THEN
    MP_TAC(SPECL
     [`N:num`; `(lv:(complex->complex)->num) b`; `M0:num`;
      `(hb:(complex->complex)->complex->complex) b`; `f0:complex->complex`]
     NORMNEW_PRIME_QCOEFF_LEVEL_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `l:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "av" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    EXISTS_TAC `(db:(complex->complex)->num) b` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "beq" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`(hb:(complex->complex)->complex->complex) b`; `f0:complex->complex`]
     QEXP1_UHP_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN
      MATCH_MP_TAC QEXP1_GAMMA0 THEN
      MAP_EVERY EXISTS_TAC [`2`; `M0:num`] THEN
      MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
      MATCH_MP_TAC NORMNEW_CUSP_FORM THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC UHP_CMUL_NUM THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((db:(complex->complex)->num) b = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC
   `\d. vsum {b | b IN alfam L (bs:num->(complex->complex)->bool) /\
                  (dm:(complex->complex)->num) b = d}
             (c:(complex->complex)->complex)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MLEB_ASM "exp" [`z:complex`] SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (alfam L bs)
         (\b:complex->complex. c b * (f0:complex->complex)(Cx(&(dm b)) * z))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MLEB_ASM "dm" [`b:complex->complex`] (MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`dm:(complex->complex)->num`;
    `\b:complex->complex. c b * (f0:complex->complex)(Cx(&(dm b)) * z)`;
    `alfam L (bs:num->(complex->complex)->bool)`;
    `{d | d divides L DIV M0}`] VSUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN
    MLEB_ASM "dm" [`b:complex->complex`] MP_TAC THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_RESTRICT] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* 5. THE CLASSES OF THE DILATES. Periods are linear in the form; a relation *)
(* op(fa) = a f1 + b f2 between cusp forms with REAL a, b (op = T_l at a     *)
(* prime l not dividing N, U_l at a prime l dividing N) gives the same       *)
(* relation between the period classes and between their conjugates.         *)
(* ========================================================================= *)

let MLEB_EPERIOD_COMB = prove
 (`!N (ga:complex->complex) f1 f2 a b m.
        cusp_form 2 (congruence_subgroup_0 N) f1 /\
            cusp_form 2 (congruence_subgroup_0 N) f2 /\
        (!z. z IN upper_halfplane ==> ga z = a * f1 z + b * f2 z) /\
            m IN congruence_subgroup_0 N
        ==> eperiod ga m = a * eperiod f1 m + b * eperiod f2 m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `f1:complex->complex`; `m:mat2`]
        CUSP_FORM_GAMMA0_PARTS) THEN
  MP_TAC(SPECL [`N:num`; `f2:complex->complex`; `m:mat2`]
        CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `eperiod (\z. a * (f1:complex->complex) z + b * f2 z) m` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EPERIOD_UHP_EQ THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL;
                 HOLOMORPHIC_ON_CONST; ETA_AX];
    MATCH_MP_TAC EPERIOD_LINEAR THEN ASM_REWRITE_TAC[]]);;

let MLEB_EPERIOD_VSUM_UHP = prove
 (`!N (ga:complex->complex) (fs:num->complex->complex) c t m.
        FINITE t /\
            (!d. d IN t ==> cusp_form 2 (congruence_subgroup_0 N) (fs d)) /\
        (!z. z IN upper_halfplane ==> ga z = vsum t (\d. c d * fs d z)) /\
            m IN congruence_subgroup_0 N
        ==> eperiod ga m = vsum t (\d. c d * eperiod (fs d) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `t:num->bool`; `fs:num->complex->complex`;
                 `c:num->complex`; `m:mat2`] EPERIOD_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EPERIOD_UHP_EQ THEN
  MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`; `fs:num->complex->complex`;
                 `c:num->complex`; `t:num->bool`] CUSP_FORM_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`N:num`; `\z. vsum t (\d. c d * (fs:num->complex->complex) d z)`;
    `m:mat2`] CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_SIMP_TAC[]);;

let MLEB_COND_CNJ_COMB = prove
 (`!s a b (u:complex) v.
        real a /\ real b
        ==> (if s then a * u + b * v else cnj(a * u + b * v)) =
            a * (if s then u else cnj u) + b * (if s then v else cnj v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_CNJ] THEN STRIP_TAC THEN
  BOOL_CASES_TAC `s:bool` THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL]);;

(* The carrier operators are additive on arbitrary complex functions. *)

let MLEB_HECKE_T_ADD = prove
 (`!N l (u:int^2^2->complex) v x.
        ~(l = 0) /\ x IN congruence_subgroup_0 N
        ==> cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l
              (ring_module complex_ring)
              (RESTRICTION (congruence_subgroup_0 N) (\y. u y + v y)) x =
            cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l
              (ring_module complex_ring) u x +
            cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l
              (ring_module complex_ring) v x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN
    cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP]; ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  SUBGOAL_THEN `FST(ring_module complex_ring) = cadd_group` SUBST1_TAC THENL
   [REWRITE_TAC[ring_module; GROUPS_EQ; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; CADD_GROUP; FUN_EQ_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                `l:num`] COHCARRIER_HECKE_T_COSETS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_CADD; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `co:int^2^2->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_TOP] THEN ASM_SIMP_TAC[RESTRICTION]);;

let MLEB_CLASS_RELATION = prove
 (`!N l s (fa:complex->complex) f1 f2 a b (x:int^2^2).
        ~(N = 0) /\ prime l /\ cusp_form 2 (congruence_subgroup_0 N) fa /\
        cusp_form 2 (congruence_subgroup_0 N) f1 /\
            cusp_form 2 (congruence_subgroup_0 N) f2 /\
        real a /\ real b /\
        (!z. z IN upper_halfplane
             ==> (if l divides N then uop l 2 fa z else hecke l 2 fa z) =
                 a * f1 z + b * f2 z) /\
        x IN congruence_subgroup_0 N
        ==> cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l
              (ring_module complex_ring)
              (RESTRICTION (congruence_subgroup_0 N)
                (\x. if s
                     then RESTRICTION (congruence_subgroup_0 N)
                           (eperiod fa) x
                     else cnj(RESTRICTION (congruence_subgroup_0 N)
                               (eperiod fa)
                               x))) x =
            a *
            (if s then eperiod f1 x
                 else cnj(eperiod f1
                           x)) +
            b *
            (if s then eperiod f2 x
                 else cnj(eperiod f2 x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN
       congruence_subgroup_0 N`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) l
      (ring_module complex_ring)
      (RESTRICTION (congruence_subgroup_0 N)
        (eperiod fa)) x
            =
    a * eperiod f1 x +
    b * eperiod f2 x`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `l divides N` THENL
     [MP_TAC(SPECL [`N:num`; `l:num`; `fa:complex->complex`; `x:int^2^2`]
        MLEB_PERIOD_CLASS_HECKE_U);
      MP_TAC(SPECL [`N:num`; `l:num`; `fa:complex->complex`; `x:int^2^2`]
        MLPT_PERIOD_CLASS_HECKE)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MLEB_EPERIOD_COMB THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLEB_HECKE_T_COND_CNJ] THEN REWRITE_TAC[ETA_AX] THEN
  GEN_REWRITE_TAC LAND_CONV [RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLEB_COND_CNJ_COMB THEN ASM_REWRITE_TAC[]);;

(* From an eigenclass to eigenforms: if z = (period class of f) + (conjugate *)
(* class of ga) and T_l z = a z with a real, l a prime not dividing N, then  *)
(* T_l f = a f and T_l ga = a ga.                                            *)

let MLEB_ES_EIGEN = prove
 (`!N l a (z:int^2^2->complex) (f:complex->complex) (ga:complex->complex).
        ~(N = 0) /\ prime l /\ ~(l divides N) /\ real a /\
        cusp_form 2 (congruence_subgroup_0 N) f /\
            cusp_form 2 (congruence_subgroup_0 N) ga /\
        z IN EXTENSIONAL (congruence_subgroup_0 N) /\
        (!x. x IN congruence_subgroup_0 N
             ==> z x =
                 eperiod f x +
                 cnj(eperiod ga x))
                     /\
        (!x. x IN congruence_subgroup_0 N
             ==> cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) l
                   (ring_module complex_ring) z x = a * z x)
        ==> (!w. w IN upper_halfplane ==> hecke l 2 f w = a * f w) /\
            (!w. w IN upper_halfplane ==> hecke l 2 ga w = a * ga w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l,N)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `prime l` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 N) (hecke l 2 f) /\
    cusp_form 2 (congruence_subgroup_0 N) (hecke l 2 ga)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w. w IN upper_halfplane
         ==> Cx(&1) * hecke l 2 f w + --a * (f:complex->complex) w =
             Cx(&0)) /\
    (!w. w IN upper_halfplane
         ==> Cx(&1) * hecke l 2 ga w + --a * (ga:complex->complex) w =
             Cx(&0))`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN MATCH_MP_TAC MONO_FORALL THEN
    GEN_TAC THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING] THEN
  MP_TAC(SPECL
   [`N:num`; `\w. Cx(&1) * hecke l 2 f w + --a * (f:complex->complex) w`;
    `\w. Cx(&1) * hecke l 2 ga w + --a * (ga:complex->complex) w`]
   EICHLER_SHIMURA_INJECTIVE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_GAMMA0_LINEAR THEN REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CUSP_FORM_GAMMA0_LINEAR THEN REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN
       congruence_subgroup_0 N`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:num`; `\w. Cx(&1) * hecke l 2 f w + --a * (f:complex->complex) w`;
    `hecke l 2 (f:complex->complex)`; `f:complex->complex`; `Cx(&1)`;
    `--a:complex`; `(x:int^2^2)`]
   MLEB_EPERIOD_COMB) THEN
  MP_TAC(SPECL
   [`N:num`; `\w. Cx(&1) * hecke l 2 ga w + --a * (ga:complex->complex) w`;
    `hecke l 2 (ga:complex->complex)`; `ga:complex->complex`; `Cx(&1)`;
    `--a:complex`; `(x:int^2^2)`]
   MLEB_EPERIOD_COMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(z:int^2^2->complex) =
    RESTRICTION (congruence_subgroup_0 N)
     (\y:int^2^2.
        RESTRICTION (congruence_subgroup_0 N)
         (eperiod f) y
             +
        RESTRICTION (congruence_subgroup_0 N)
         (\x:int^2^2.
            cnj(RESTRICTION (congruence_subgroup_0 N)
                 (eperiod ga) x))
         y)`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `congruence_subgroup_0 N` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2` o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "cohcarrier_hecke_t")) (concl th)))
  THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MLEB_HECKE_T_ADD] THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[REWRITE_RULE[]
                (SPECL [`N:num`; `l:num`; `F`] MLEB_HECKE_T_COND_CNJ)] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[MLPT_PERIOD_CLASS_HECKE] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CX] THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [REAL_CNJ]) THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* 6. THE MAIN THEOREM.                                                      *)
(* ========================================================================= *)

let ML_ES_DILATE_BASIS =
  let fd = `\z:complex. (f0:complex->complex)(Cx(&d) * z)` in
  let fdiv = vsubst [`d DIV q`,`d:num`] fd
  and fmul = vsubst [`d * q`,`d:num`] fd in
  prove
 (`!L (sp:num->bool) M0 (f0:complex->complex).
     ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0
     ==> (!q. prime q /\ ~(q divides M0)
              ==> real(qcoefficient (&1) f0 q) /\
                  norm(qcoefficient (&1) f0 q) < &q + &1) /\
         (!q. prime q /\ q divides M0
              ==> if q EXP 2 divides M0 then qcoefficient (&1) f0 q = Cx(&0)
                  else qcoefficient (&1) f0 q = Cx(&1) \/
                       qcoefficient (&1) f0 q = --Cx(&1)) /\
         ?w:num->bool->int^2^2->complex.
           (!d s. d divides L DIV M0
                  ==> w d s IN
                      period_parabolic_homs
                       (cohcarrier_gamma_h L
                         (group_carrier(unit_group(integer_mod_ring L))))
                       (ring_module complex_ring) /\
                      (!l. prime l /\ ~(l IN sp)
                           ==> cohcarrier_hecke_t L
                                (group_carrier(unit_group
                                  (integer_mod_ring L))) l
                                (ring_module complex_ring) (w d s) =
                               SND(cohcarrier_h1 L
                                    (group_carrier(unit_group
                                      (integer_mod_ring L)))
                                    (ring_module complex_ring))
                                (qcoefficient (&1) f0 l) (w d s))) /\
           (!c:num->bool->complex.
                (!x. x IN cohcarrier_gamma_h L
                           (group_carrier(unit_group(integer_mod_ring L)))
                     ==> vsum {d | d divides L DIV M0}
                              (\d. c d T * w d T x + c d F * w d F x) =
                         Cx(&0))
                ==> !d s. d divides L DIV M0 ==> c d s = Cx(&0)) /\
           (!z. z IN period_parabolic_homs
                      (cohcarrier_gamma_h L
                        (group_carrier(unit_group(integer_mod_ring L))))
                      (ring_module complex_ring) /\
                (!l. prime l /\ ~(l IN sp)
                     ==> cohcarrier_hecke_t L
                          (group_carrier(unit_group(integer_mod_ring L))) l
                          (ring_module complex_ring) z =
                         SND(cohcarrier_h1 L
                              (group_carrier(unit_group(integer_mod_ring L)))
                              (ring_module complex_ring))
                          (qcoefficient (&1) f0 l) z)
                ==> ?c:num->bool->complex.
                       !x. x IN cohcarrier_gamma_h L
                                 (group_carrier(unit_group
                                   (integer_mod_ring L)))
                           ==> z x =
                               vsum {d | d divides L DIV M0}
                                    (\d. c d T * w d T x +
                                         c d F * w d F x)) /\
           (!q d s x.
                prime q /\ q divides L /\ d divides L DIV M0 /\
                x IN cohcarrier_gamma_h L
                      (group_carrier(unit_group(integer_mod_ring L)))
                ==> cohcarrier_hecke_t L
                     (group_carrier(unit_group(integer_mod_ring L))) q
                     (ring_module complex_ring) (w d s) x =
                    if q divides d then w (d DIV q) s x
                    else if q divides M0
                    then qcoefficient (&1) f0 q * w d s x
                    else qcoefficient (&1) f0 q * w d s x -
                         Cx(&q) * w (d * q) s x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sp") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `normnew M0 2 (f0:complex->complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[normnew]; ALL_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `M0 divides L` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 M0) (f0:complex->complex)`
  ASSUME_TAC
  THENL [MATCH_MP_TAC NORMNEW_CUSP_FORM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q divides M0)
        ==> real(qcoefficient (&1) (f0:complex->complex) q) /\
            norm(qcoefficient (&1) f0 q) < &q + &1`
  (LABEL_TAC "good") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NORMNEW_REAL THEN
      MAP_EVERY EXISTS_TAC [`M0:num`; `2`] THEN
      ASM_SIMP_TAC[ARITH; PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
      UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
      MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_QCOEFF_PRIME_NORM_LT THEN
      EXISTS_TAC `M0:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides M0
        ==> if q EXP 2 divides M0
            then qcoefficient (&1) (f0:complex->complex) q = Cx(&0)
            else qcoefficient (&1) f0 q = Cx(&1) \/
                qcoefficient (&1) f0 q = --Cx(&1)`
  (LABEL_TAC "bad") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(SPECL [`M0:num`; `f0:complex->complex`; `q:num`]
        NEWFORM_BAD_PRIME_COEFF) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NEWFORM_AL_WEIGHT2 THEN EXISTS_TAC `M0:num` THEN
      ASM_REWRITE_TAC[GSYM EXP_2]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q
      ==> real(qcoefficient (&1) (f0:complex->complex) q)`
  (LABEL_TAC "rl") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q divides M0` THENL
     [MLEB_ASM "bad" [`q:num`] MP_TAC THEN
      COND_CASES_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM CX_NEG; REAL_CX];
      MLEB_ASM "good" [`q:num`] MP_TAC THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d divides L DIV M0
        ==> ~(d = 0) /\ d divides L /\ (d * M0) divides L /\
            cusp_form 2 (congruence_subgroup_0 L)
                (\z. (f0:complex->complex)(Cx(&d) * z))`
  (LABEL_TAC "cf") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`L:num`; `M0:num`; `d:num`] MLEB_DILATE_FACTS) THEN
    MP_TAC(SPECL [`L:num`; `M0:num`; `d:num`] DIVISOR_DILATE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLEB_DILATE_CUSP_FORM THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {d | d divides L DIV M0}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN
    MP_TAC(SPECL [`L:num`; `M0:num`] DIVISOR_NZ) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cv. cusp_form 2 (congruence_subgroup_0 L)
          (\z. vsum {d | d divides L DIV M0}
                    (\d. cv d * (f0:complex->complex)(Cx(&d) * z)))`
  (LABEL_TAC "cfs") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`2`; `congruence_subgroup_0 L`;
      `\(d:num) (z:complex). (f0:complex->complex)(Cx(&d) * z)`;
      `cv:num->complex`; `{d | d divides L DIV M0}`] CUSP_FORM_VSUM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MLEB_ASM "cf" [`d:num`] MP_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cv m. m IN congruence_subgroup_0 L
           ==> eperiod (\z. vsum {d | d divides L DIV M0}
                                 (\d. cv d *
                                      (f0:complex->complex)(Cx(&d) * z))) m =
               vsum {d | d divides L DIV M0}
                    (\d. cv d * eperiod (\z. f0(Cx(&d) * z)) m)`
  (LABEL_TAC "pv") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `{d | d divides L DIV M0}`;
      `\(d:num) (z:complex). (f0:complex->complex)(Cx(&d) * z)`;
      `cv:num->complex`; `m:mat2`] EPERIOD_VSUM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MLEB_ASM "cf" [`d:num`] MP_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cv. (!z. z IN upper_halfplane
              ==> vsum {d | d divides L DIV M0}
                       (\d. cv d * (f0:complex->complex)(Cx(&d) * z)) =
                  Cx(&0))
         ==> !d. d divides L DIV M0 ==> cv d = Cx(&0)`
  (LABEL_TAC "di") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`2`; `M0:num`; `L:num`; `f0:complex->complex`;
      `{d | d divides L DIV M0}`; `cv:num->complex`] DILATE_INDEP) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CUSP_FORM_IMP_MODULAR_FORM; CX_INJ;
                 REAL_OF_NUM_EQ; ARITH_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MLEB_ASM "cf" [`d:num`] MP_TAC THEN
    SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  EXISTS_TAC
   `\d s. RESTRICTION (congruence_subgroup_0 L)
           (\x:int^2^2.
              if s
              then RESTRICTION (congruence_subgroup_0 L)
                    (eperiod (\z. (f0:complex->complex)(Cx(&d) * z))) x
              else cnj(RESTRICTION (congruence_subgroup_0 L)
                        (eperiod (\z. (f0:complex->complex)(Cx(&d) * z)))
                        x))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* 1: the classes are parabolic eigenclasses *)
    MAP_EVERY X_GEN_TAC [`d:num`; `s:bool`] THEN DISCH_TAC THEN
    MLEB_ASM "cf" [`d:num`] STRIP_ASSUME_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLEB_PARABOLIC_HOMS_COND_CNJ THEN
      REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC MLPT_PERIOD_CLASS_PARABOLIC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides L)` ASSUME_TAC THENL
     [DISCH_TAC THEN MLEB_ASM "sp" [`l:num`] MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l divides M0) /\ ~(l divides d)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~(l divides L)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THENL
       [EXISTS_TAC `M0:num`; EXISTS_TAC `d:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE; COHCARRIER_GAMMA_H_TOP;
                COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `l:num`; `s:bool`; fd; fd; fd;
      `qcoefficient (&1) (f0:complex->complex) l`; `Cx(&0)`; `x:int^2^2`]
     MLEB_CLASS_RELATION) THEN
    ASM_REWRITE_TAC[REAL_CX] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "rl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`M0:num`; `f0:complex->complex`; `d:num`; `l:num`;
                    `z:complex`] MLEB_HECKE_DILATE_NORMNEW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      CONV_TAC COMPLEX_RING];
    (* 2: independence *)
    X_GEN_TAC `c:num->bool->complex` THEN DISCH_THEN(LABEL_TAC "hyp") THEN
    MP_TAC(SPECL
     [`L:num`;
      `\z. vsum {d | d divides L DIV M0}
                (\d. (c:num->bool->complex) d T *
                     (f0:complex->complex)(Cx(&d) * z))`;
      `\z. vsum {d | d divides L DIV M0}
                (\d. cnj((c:num->bool->complex) d F) *
                     (f0:complex->complex)(Cx(&d) * z))`]
     EICHLER_SHIMURA_INJECTIVE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "cfs" (MP_TAC o SPEC `\d:num. (c:num->bool->complex) d T`)
        THEN REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "cfs" (MP_TAC o SPEC
          `\d:num. cnj((c:num->bool->complex) d F)`) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:int^2^2) IN
           congruence_subgroup_0 L`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MLEB_ASM "pv"
       [`\d:num. (c:num->bool->complex) d T`;
        `(x:int^2^2)`]
       (SUBST1_TAC o REWRITE_RULE[]) THEN
      MLEB_ASM "pv"
       [`\d:num. cnj((c:num->bool->complex) d F)`;
        `(x:int^2^2)`]
       (SUBST1_TAC o REWRITE_RULE[]) THEN
      REMOVE_THEN "hyp" (MP_TAC o SPEC `x:int^2^2`) THEN
      ASM_SIMP_TAC[RESTRICTION; CNJ_VSUM; CNJ_MUL; CNJ_CNJ; GSYM VSUM_ADD];
      ALL_TAC] THEN
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`d:num`; `s:bool`] THEN DISCH_TAC THEN
    BOOL_CASES_TAC `s:bool` THENL
     [USE_THEN "di" (MP_TAC o SPEC `\d:num. (c:num->bool->complex) d T`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[];
      USE_THEN "di" (MP_TAC o SPEC
        `\d:num. cnj((c:num->bool->complex) d F)`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[CNJ_EQ_0]];
    (* 3: spanning *)
    X_GEN_TAC `z:int^2^2->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeig")) THEN
    MP_TAC(SPECL [`L:num`; `z:int^2^2->complex`] MLEB_ES_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `ga:complex->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "zfg"))))) THEN
    SUBGOAL_THEN
     `!l. prime l /\ ~(l IN sp)
          ==> (!w. w IN upper_halfplane
                   ==> hecke l 2 f w =
                       qcoefficient (&1) (f0:complex->complex) l * f w) /\
              (!w. w IN upper_halfplane
               ==> hecke l 2 ga w = qcoefficient (&1) f0 l * ga w)`
    (LABEL_TAC "fgeig") THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC MLEB_ES_EIGEN THEN
      MAP_EVERY EXISTS_TAC [`L:num`; `z:int^2^2->complex`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [DISCH_TAC THEN MLEB_ASM "sp" [`l:num`] MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "rl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MLPT_PARABOLIC_HOMS_EXTENSIONAL THEN
        EXISTS_TAC `complex_ring` THEN ASM_REWRITE_TAC[];
        MLEB_ASM "zeig" [`l:num`] MP_TAC THEN
        REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE; COHCARRIER_GAMMA_H_TOP;
                    COMPLEX_RING_CLAUSES]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`L:num`; `sp:num->bool`; `M0:num`; `f0:complex->complex`;
                  `f:complex->complex`] MLEB_EIGENSPACE_DILATES) THEN
    MP_TAC(SPECL [`L:num`; `sp:num->bool`; `M0:num`; `f0:complex->complex`;
                  `ga:complex->complex`] MLEB_EIGENSPACE_DILATES) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MLEB_ASM "fgeig" [`l:num`] MP_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `cg1:num->complex` (LABEL_TAC "gexp"))] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MLEB_ASM "fgeig" [`l:num`] MP_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `cf1:num->complex` (LABEL_TAC "fexp"))] THEN
    EXISTS_TAC `\d s. if s then (cf1:num->complex) d else cnj(cg1 d)` THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(x:int^2^2) IN
         congruence_subgroup_0 L`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MLEB_ASM "zfg" [`x:int^2^2`] SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `f:complex->complex`;
      `\(d:num) (z:complex). (f0:complex->complex)(Cx(&d) * z)`;
      `cf1:num->complex`; `{d | d divides L DIV M0}`;
      `(x:int^2^2)`]
     MLEB_EPERIOD_VSUM_UHP) THEN
    MP_TAC(ISPECL
     [`L:num`; `ga:complex->complex`;
      `\(d:num) (z:complex). (f0:complex->complex)(Cx(&d) * z)`;
      `cg1:num->complex`; `{d | d divides L DIV M0}`;
      `(x:int^2^2)`]
     MLEB_EPERIOD_VSUM_UHP) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!d. d divides L DIV M0
          ==> cusp_form 2 (congruence_subgroup_0 L)
              (\z. (f0:complex->complex)(Cx(&d) * z))`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      MLEB_ASM "cf" [`d:num`] MP_TAC THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; CNJ_VSUM; CNJ_MUL; GSYM VSUM_ADD];
    (* 4: the operators U_q *)
    MAP_EVERY X_GEN_TAC [`q:num`; `d:num`; `s:bool`; `x:int^2^2`] THEN
    STRIP_TAC THEN
    MLEB_ASM "cf" [`d:num`] STRIP_ASSUME_TAC THEN
    ASM_CASES_TAC `q divides d` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(d DIV q) divides L DIV M0` ASSUME_TAC THENL
       [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `d:num` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_DIV_SELF THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MLEB_ASM "cf" [`d DIV q`] STRIP_ASSUME_TAC THEN
      MP_TAC(ISPECL
       [`L:num`; `q:num`; `s:bool`; fd; fdiv; fdiv; `Cx(&1)`; `Cx(&0)`;
        `x:int^2^2`] MLEB_CLASS_RELATION) THEN
      ASM_REWRITE_TAC[REAL_CX] THEN ANTS_TAC THENL
       [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`L:num`; `M0:num`; `f0:complex->complex`; `q:num`;
                      `d:num`; `z:complex`] MLEB_UOP_DILATE_DIV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC COMPLEX_RING;
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    ASM_CASES_TAC `q divides M0` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL
       [`L:num`; `q:num`; `s:bool`; fd; fd; fd;
        `qcoefficient (&1) (f0:complex->complex) q`; `Cx(&0)`; `x:int^2^2`]
       MLEB_CLASS_RELATION) THEN
      ASM_REWRITE_TAC[REAL_CX] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "rl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`M0:num`; `f0:complex->complex`; `q:num`; `d:num`;
                      `z:complex`] MLEB_UOP_DILATE_COPRIME) THEN
        ASM_REWRITE_TAC[chi_0] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
        DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d * q) divides L DIV M0` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`q:num`; `M0:num`; `L DIV M0`] PRIME_DIVPROD) THEN
        SUBGOAL_THEN `M0 * L DIV M0 = L` SUBST1_TAC THENL
         [ONCE_REWRITE_TAC[MULT_SYM] THEN
          ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT];
          ASM_REWRITE_TAC[]];
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
      ALL_TAC] THEN
    MLEB_ASM "cf" [`d * q`] STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `q:num`; `s:bool`; fd; fd; fmul;
      `qcoefficient (&1) (f0:complex->complex) q`; `--Cx(&q)`; `x:int^2^2`]
     MLEB_CLASS_RELATION) THEN
    ASM_REWRITE_TAC[GSYM CX_NEG; REAL_CX] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "rl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`M0:num`; `f0:complex->complex`; `q:num`; `d:num`;
                    `z:complex`] MLEB_UOP_DILATE_COPRIME) THEN
      ASM_REWRITE_TAC[chi_0] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING]]);;

the_interface := ml_aut_esbasis_saved_interface;;
type_invention_error := ml_aut_esbasis_saved_tie;;
