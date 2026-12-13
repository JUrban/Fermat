(* ========================================================================= *)
(* Hecke operators on H^1(Gamma0(N), A). For M in hecke_matrices n and g in  *)
(* Gamma0(N), M g = h M' with M' = hact n g M and h = hcoc N n g M in        *)
(* Gamma0(N) when (n, N) = 1 or M is in upmats p with p | N (HACT_GAMMA0,    *)
(* UACT), and                                                                *)
(*   (T_R u)(g) = sum_(M in R) u(hcoc N n g M)                               *)
(* is the corestriction formula for the double coset of R.                   *)
(*                                                                           *)
(*   gamma0_hecke_datum N n R, cohom1_hecke N n R A: for a set R of HNFs     *)
(*   permuted by Gamma0(N) with cocycle in Gamma0(N), T_R maps cohom1        *)
(*   (congruence_subgroup_0 N) A to itself and is a homomorphism             *)
(*   (COHOM1_HECKE, COHOM1_HECKE_MUL); T_n and U_p (cohom1_heckeT,           *)
(*   cohom1_heckeU, COHOM1_HECKET, COHOM1_HECKEU).                           *)
(*                                                                           *)
(*   EPERIOD_COHOM1: the periods of f in S_2(Gamma0(N)) form an element of   *)
(*   H^1(Gamma0(N), C) (cadd_group, the additive group of C);                *)
(*   EPERIOD_COHOM1_HECKET and EPERIOD_COHOM1_HECKEU: the period map         *)
(*   commutes with T_n and U_p.                                              *)
(*                                                                           *)
(* Proofs. hact is a right action (HACT_MUL, by HNFREP_UNIQUE), and the      *)
(* cocycle identity hcoc (g h) M = hcoc g M * hcoc h (hact g M) (HCOC_MUL)   *)
(* follows by cancelling the HNF on the right (MAT2_MUL_RCANCEL). Since      *)
(* hact g permutes R, the sum of u(hcoc h (hact g M)) over M in R is         *)
(* (T_R u)(h) (GROUP_SUM_IMAGE), so T_R u is multiplicative. Group sums in   *)
(* cadd_group are vector sums (GROUP_SUM_CADD), so EPERIOD_HECKE and         *)
(* EPERIOD_UOP of mf_periods.ml become the equivariance.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 16 theorems of this file are kept.  *)

needs "Library/group_cohomology.ml";;
needs "FLT/mf_parhoms.ml";;
needs "FLT/mf_g0gens.ml";;
let mf_heckecoh_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The HNF action is a right action, and its Gamma0(N) cocycle hcoc is       *)
(* multiplicative.                                                           *)
(* ------------------------------------------------------------------------- *)

let HACT_MUL = prove
 (`!n g h M. ~(n = 0) /\ g IN group_carrier modular_group /\
  h IN group_carrier modular_group /\ M IN hecke_matrices n
             ==> hact n (ring_matrix_mul integer_ring g h) M =
                 hact n h (hact n g M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `g:mat2`; `M:mat2`] HACT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `M1 = hact n g M` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h1:mat2` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`n:num`; `h:mat2`; `M1:mat2`] HACT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `M2 = hact n h M1` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h2:mat2` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[hact] THEN MATCH_MP_TAC HNFREP_UNIQUE THEN
  EXISTS_TAC `ring_matrix_mul integer_ring (h1:mat2) (h2:mat2)` THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[]);;

let GAMMA0_MUL_IN = prove
 (`!N g h. g IN congruence_subgroup_0 N /\ h IN congruence_subgroup_0 N
  ==> ring_matrix_mul integer_ring g h IN congruence_subgroup_0 N`,
  MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SL2Z_SUBGROUP_OF]);;

let HCOC_MUL = prove
 (`!N n g h M.
        ~(n = 0) /\ g IN congruence_subgroup_0 N /\
            h IN congruence_subgroup_0 N /\ M IN hecke_matrices n /\
        (?c. c IN congruence_subgroup_0 N /\
         ring_matrix_mul integer_ring M g =
             ring_matrix_mul integer_ring c (hact n g M)) /\
        (?c. c IN congruence_subgroup_0 N /\
             ring_matrix_mul integer_ring (hact n g M) h =
                 ring_matrix_mul integer_ring c (hact n h (hact n g M)))
        ==> hcoc N n (ring_matrix_mul integer_ring g h) M =
            ring_matrix_mul integer_ring (hcoc N n g M)
                (hcoc N n h (hact n g M)) /\
            hcoc N n (ring_matrix_mul integer_ring g h) M IN
                congruence_subgroup_0 N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP HCOC)
                     (STRIP_ASSUME_TAC o MATCH_MP HCOC)))))) THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group /\
      (h:mat2) IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hact n g M IN hecke_matrices n /\
       hact n h (hact n g M) IN hecke_matrices n /\
    hact n (ring_matrix_mul integer_ring g h) M = hact n h (hact n g M)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HACT; HACT_MUL]; ALL_TAC] THEN
  ABBREV_TAC `M1 = hact n g M` THEN ABBREV_TAC `M2 = hact n h M1` THEN
  ABBREV_TAC `c1 = hcoc N n g M` THEN ABBREV_TAC `c2 = hcoc N n h M1` THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring M (ring_matrix_mul integer_ring (g:mat2) h) =
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring (c1:mat2) c2)
           (M2:mat2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
         [`N:num`; `n:num`; `ring_matrix_mul integer_ring (g:mat2) (h:mat2)`;
          `M:mat2`] HCOC) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `ring_matrix_mul integer_ring (c1:mat2) (c2:mat2)` THEN
    ASM_SIMP_TAC[GAMMA0_MUL_IN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAT2_MUL_RCANCEL THEN EXISTS_TAC `M2:mat2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `&0 < x:int ==> ~(x = &0)`) THEN
    MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke operators on H^1(Gamma0(N), A) from a finite set R of HNFs of       *)
(* determinant n permuted by Gamma0(N) through hact with cocycle hcoc in     *)
(* Gamma0(N): (T_R u)(g) = sum_(M in R) u(hcoc N n g M).                     *)
(* ------------------------------------------------------------------------- *)

let gamma0_hecke_datum = new_definition
 `gamma0_hecke_datum N n R <=>
    ~(n = 0) /\ R SUBSET hecke_matrices n /\
    (!g. g IN congruence_subgroup_0 N ==> IMAGE (hact n g) R = R) /\
    (!g M. g IN congruence_subgroup_0 N /\ M IN R
           ==> ?c. c IN congruence_subgroup_0 N /\
               ring_matrix_mul integer_ring M g =
                   ring_matrix_mul integer_ring c (hact n g M))`;;

let cohom1_hecke = new_definition
 `cohom1_hecke N n R (A:B group) u =
    RESTRICTION (congruence_subgroup_0 N)
        (\g. group_sum A R (\M. u(hcoc N n g M)))`;;

let GAMMA0_HECKE_DATUM_PROPS = prove
 (`!N n R. gamma0_hecke_datum N n R
           ==> FINITE R /\
               (!g. g IN congruence_subgroup_0 N ==> IMAGE (hact n g) R = R) /\
               (!g M. g IN congruence_subgroup_0 N /\ M IN R
                      ==> hcoc N n g M IN congruence_subgroup_0 N /\
                          hact n g M IN R) /\
               (!g M1 M2. g IN congruence_subgroup_0 N /\ M1 IN R /\ M2 IN R /\
                          hact n g M1 = hact n g M2 ==> M1 = M2) /\
               (!g h M. g IN congruence_subgroup_0 N /\
                h IN congruence_subgroup_0 N /\ M IN R
                        ==> hcoc N n (ring_matrix_mul integer_ring g h) M =
                            ring_matrix_mul integer_ring (hcoc N n g M)
                                     (hcoc N n h (hact n g M)))`,
  REWRITE_TAC[gamma0_hecke_datum] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g M. g IN congruence_subgroup_0 N /\ M IN R
          ==> hcoc N n g M IN congruence_subgroup_0 N /\ hact n g M IN R`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HCOC]; ASM_MESON_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_HECKE_MATRICES];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HACT_INJ THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `g:mat2`] THEN
    ASM_MESON_TAC[SUBSET; GAMMA0_SUBSET_SL2Z];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `g:mat2`; `h:mat2`; `M:mat2`]
      HCOC_MUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* T_n for (n, N) = 1 (R = hecke_matrices n) and                             *)
(* U_p for p | N (R = upmats p).                                             *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_DATUM_HNF = prove
 (`!N n. ~(n = 0) /\ coprime(n,N)
  ==> gamma0_hecke_datum N n (hecke_matrices n)`,
  SIMP_TAC[gamma0_hecke_datum; SUBSET_REFL; HACT_GAMMA0] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HACT_PERMUTES THEN
  ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]);;

let GAMMA0_HECKE_DATUM_UPMATS = prove
 (`!N p. ~(p = 0) /\ p divides N ==> gamma0_hecke_datum N p (upmats p)`,
  SIMP_TAC[gamma0_hecke_datum; UPMATS_SUBSET_HNF; UACT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC UACT_PERMUTES THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

let cohom1_heckeT = new_definition
 `cohom1_heckeT N n (A:B group) = cohom1_hecke N n (hecke_matrices n) A`;;

let cohom1_heckeU = new_definition
 `cohom1_heckeU N p (A:B group) = cohom1_hecke N p (upmats p) A`;;

(* ------------------------------------------------------------------------- *)
(* The additive group of C, and the periods of a weight-2 cusp form as an    *)
(* element of H^1(Gamma0(N), C) on which T_n and U_p act as on the form.     *)
(* ------------------------------------------------------------------------- *)

let cadd_group = new_definition
 `cadd_group = group((:complex),Cx(&0),(\z. --z),(\z w. z + w))`;;

let CADD_GROUP = prove
 (`group_carrier cadd_group = (:complex) /\
   group_id cadd_group = Cx(&0) /\
   group_inv cadd_group = (\z. --z) /\
   group_mul cadd_group = (\z w. z + w)`,
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl cadd_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM cadd_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING;
    DISCH_TAC THEN ASM_REWRITE_TAC[group_carrier; group_id; group_inv;
                                   group_mul]]);;

let ABELIAN_CADD_GROUP = prove
 (`abelian_group cadd_group`,
  REWRITE_TAC[abelian_group; CADD_GROUP; IN_UNIV] THEN
  CONV_TAC COMPLEX_RING);;

let GROUP_SUM_CADD = prove
 (`!(f:A->complex) s. FINITE s ==> group_sum cadd_group s f = vsum s f`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS); VSUM_CLAUSES;
              CADD_GROUP; COMPLEX_VEC_0] THEN
  SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; ABELIAN_CADD_GROUP; FINITE_RESTRICT;
           CADD_GROUP; IN_UNIV; VSUM_CLAUSES]);;

let EPERIOD_COHOM1_HECKET = prove
 (`!N n f. ~(n = 0) /\ coprime(n,N) /\ cusp_form 2 (congruence_subgroup_0 N) f
           ==> RESTRICTION (congruence_subgroup_0 N) (eperiod (hecke n 2 f)) =
               cohom1_heckeT N n cadd_group
                (RESTRICTION (congruence_subgroup_0 N) (eperiod f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `hecke_matrices n`] GAMMA0_HECKE_DATUM_PROPS)
  THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_DATUM_HNF] THEN STRIP_TAC THEN
  REWRITE_TAC[cohom1_heckeT; cohom1_hecke; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EPERIOD_HECKE; GROUP_SUM_CADD; FINITE_HECKE_MATRICES] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let EPERIOD_COHOM1_HECKEU = prove
 (`!N p f. ~(p = 0) /\ p divides N /\ cusp_form 2 (congruence_subgroup_0 N) f
           ==> RESTRICTION (congruence_subgroup_0 N) (eperiod (uop p 2 f)) =
               cohom1_heckeU N p cadd_group
                (RESTRICTION (congruence_subgroup_0 N) (eperiod f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `upmats p`] GAMMA0_HECKE_DATUM_PROPS) THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_DATUM_UPMATS] THEN STRIP_TAC THEN
  REWRITE_TAC[cohom1_heckeU; cohom1_hecke; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EPERIOD_UOP; GROUP_SUM_CADD; FINITE_UPMATS] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION]);;
the_interface := mf_heckecoh_saved_interface;;
