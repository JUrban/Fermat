(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE PAIRING ON THE PARABOLIC    *)
(* HOMOMORPHISMS OF Gamma_0(M), in the form Q1a, and                         *)
(* COHCARRIER_PERFECT_PAIRING_MAP_I_DEG_OF_PARABOLIC_HOMS from it.           *)
(*                                                                           *)
(*   MLPAIR_BASE_CHANGE  the text of Q1a from any family bz M of forms on    *)
(*                  the integer valued parabolic homomorphisms of the        *)
(*                  groups Gamma_0(M) that are linear, antisymmetric,        *)
(*                  represent every functional, for which T_q is             *)
(*                  self-adjoint (every q <> 0) and j_d' is adjoint to i_d   *)
(*                  (d d' = M' DIV M).                                       *)
(*   MLPAIR_INT_FORM     these clauses for bz M x y = b(x, W_M y), for any   *)
(*                  b with the three properties of ML_MANIN_FORM.            *)
(*   ML_TPAIR_Q1A   Q1a, from which COHCARRIER_PERFECT_PAIRING_MAP_I_DEG_OF_ *)
(*                  PARABOLIC_HOMS is proved behind it (its helpers: FLT/    *)
(*                  FLT/cohpairing.ml): for every integral domain l of       *)
(*                  characteristic 0                                         *)
(*                  a family bp M of perfect l-bilinear forms on the         *)
(*                  parabolic homomorphisms of Gamma_0(M) into l, for which  *)
(*                  T_q is self-adjoint for EVERY q <> 0, the diamonds are   *)
(*                  self-adjoint, and j_d' is adjoint to i_d for d d' =      *)
(*                  M' DIV M.                                                *)
(*   ML_TPAIR_BF    the family Bf that the rung at p takes (FLT/             *)
(*                  cohrungp.ml), from ML_TPAIR_Q1A by that theorem.         *)
(*                                                                           *)
(* The form: bp M x y = b(x, W_M y), where b is the cup product form on the  *)
(* parabolic classes of Gamma_0(M) with values in Z (bilinear,               *)
(* antisymmetric, unimodular; the transfer is adjoint to the restriction; b  *)
(* is invariant under conjugation by an integer matrix of positive           *)
(* determinant: the theorem ML_MANIN_FORM of FLT/manin_pairing.ml) and       *)
(* W_M is the Fricke involution (cohcarrier_fricke_h1, FLT/                  *)
(* cohfricke.ml), extended from Z to l bilinearly in the coordinates of a    *)
(* Z-basis.                                                                  *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  (1) Over Z, for any b with the three properties of ML_MANIN_FORM:        *)
(*      - T_q = transfer from Gamma_H(M) INTER Gamma^0(q) after conj_upper   *)
(*        q is adjoint to the lower operator T_q' = transfer from Gamma_H(M) *)
(*        INTER Gamma_0(q M) after conj_lower q (MLPAIR_HECKE_T_ADJOINT):    *)
(*        the two subgroups are conjugate under diag(1,q);                   *)
(*      - b(W x, W y) = b(x, y) (MLPAIR_FRICKE_INVARIANT): conjugation by    *)
(*        (0 -1; M 0), of determinant M;                                     *)
(*      - b_M(j_d y, x) = b_M'(y, i_d x) (MLPAIR_DEG_ADJOINT): conjugation   *)
(*        by diag(d,1);                                                      *)
(*      - W T_q' = T_q W (COHCARRIER_FRICKE_H1_HECKE_LOWER) and              *)
(*        i_d' W_M = W_M' i_d for d d' = M' DIV M (MLPAIR_I_DEG_FRICKE).     *)
(*      So bz M x y = b(x, W_M y) has the clauses of MLPAIR_INT_FORM.        *)
(*  (2) Base change. For a torsion-free ring l EXISTS_BASIS_                 *)
(*      PERIOD_PARABOLIC_HOMS_TORSION_FREE gives integer parabolic           *)
(*      homomorphisms e_i whose casts are a basis over l (unique             *)
(*      coordinates). Applied to the prime subring of l it shows that the    *)
(*      e_i are a basis over Z as well (MLPAIR_INT_COORDINATES). bp M is     *)
(*      the bilinear form with the Gram matrix of bz M in these              *)
(*      coordinates; it takes the cast of bz M on casts, so the casts of     *)
(*      dual families over Z are dual families over l, which gives           *)
(*      perfectness (MLPAIR_UNIMODULAR_BASE_CHANGE, MLPAIR_LEVEL_FORM), and  *)
(*      a bilinear identity between operators that commute with the cast     *)
(*      (T_q, i_d, j_d) passes from Z to l by extension from the basis       *)
(*      (MLPAIR_HECKE_BASE_CHANGE, MLPAIR_DEG_BASE_CHANGE). The diamonds     *)
(*      are the identity at the full level (COHCARRIER_DIAMOND_TOP).         *)
(*                                                                           *)
(* The first section holds general lemmas on submodules of the module of     *)
(* functions k -> r with a finite basis in coordinates.                      *)
(* No new constant.                                                          *)
(*                                                                           *)
(* Needs lines and what each is for:                                         *)
(*   FLT/heckeopcomm.ml     COHCARRIER_HECKE_T_COMP_COEFF                    *)
(*   FLT/cohpairing.ml      the helpers of the theorem that is               *)
(*                               proved here from ML_TPAIR_Q1A               *)
(*   FLT/cohfricke.ml       the Fricke involution on H1,                     *)
(*                               COHCARRIER_FRICKE_H1_HECKE_LOWER            *)
(*   FLT/cohperiodbasis.ml  EXISTS_BASIS_PERIOD_PARABOLIC_HOMS_              *)
(*                               TORSION_FREE                                *)
(*   FLT/cohcarriercomp.ml  COHCARRIER_DIAMOND_TOP,                          *)
(*                               COHCARRIER_J_DEG_COMP_COEFF                 *)
(*   FLT/cohlevelpara.ml    COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS              *)
(*   FLT/manin_pairing.ml   ML_MANIN_FORM                                    *)
(* The order (heckeopcomm.ml first, manin_pairing.ml, which pins its         *)
(* numeral priorities, after the other files) is the one in which a fresh    *)
(* load reads every file of the closure under the numeral priorities of a    *)
(* fresh load of the needs line that brings it. The file pins its own        *)
(* numeral priorities and restores the interface and the flag                *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 80 of the 85 theorems of this file are kept.  *)

let ml_aut_pairing_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/heckeopcomm.ml";;
type_invention_error := false;;
needs "FLT/cohpairing.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_matrices.ml";;
type_invention_error := false;;
needs "FLT/cohperiodbasis.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_commute.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_index.ml";;
type_invention_error := false;;
needs "FLT/manin_pairing.ml";;
type_invention_error := true;;

let ml_aut_pairing_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Submodules of the module of functions k -> r (product_module k (\i.       *)
(* ring_module r)) with a finite basis given by coordinates.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The module of functions k -> r: carrier and operations.                   *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_PRODUCT_RING_MODULE = prove
 (`!(r:A ring) (k:K->bool).
      group_carrier(FST(product_module k (\i:K. ring_module r))) =
      cartesian_product k (\i. ring_carrier r) /\
      group_id(FST(product_module k (\i:K. ring_module r))) =
      RESTRICTION k (\i. ring_0 r) /\
      group_inv(FST(product_module k (\i:K. ring_module r))) =
      (\x. RESTRICTION k (\i. ring_neg r (x i))) /\
      group_mul(FST(product_module k (\i:K. ring_module r))) =
      (\x y. RESTRICTION k (\i. ring_add r (x i) (y i))) /\
      SND(product_module k (\i:K. ring_module r)) =
      (\a x. RESTRICTION k (\i. ring_mul r a (x i)))`,
  REWRITE_TAC[product_module; ring_module; PRODUCT_GROUP; FST; SND;
              RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* A submodule of it: a set of extensional functions with values in r that   *)
(* is closed under the pointwise operations.                                 *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FUNCTION_SUBMODULE = prove
 (`!(r:A ring) (k:K->bool) W.
      submodule r (product_module k (\i:K. ring_module r)) W <=>
      (!x. x IN W
           ==> EXTENSIONAL k x /\ !i. i IN k ==> x i IN ring_carrier r) /\
      RESTRICTION k (\i. ring_0 r) IN W /\
      (!x. x IN W ==> RESTRICTION k (\i. ring_neg r (x i)) IN W) /\
      (!x y. x IN W /\ y IN W
             ==> RESTRICTION k (\i. ring_add r (x i) (y i)) IN W) /\
      (!a x. a IN ring_carrier r /\ x IN W
             ==> RESTRICTION k (\i. ring_mul r a (x i)) IN W)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; MLPAIR_PRODUCT_RING_MODULE;
              SUBSET; IN_CARTESIAN_PRODUCT; GSYM CONJ_ASSOC] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The linear functionals on such a submodule W, in elementary terms; a      *)
(* functional vanishes at the zero function.                                 *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FUNCTION_MODULE_HOMOMORPHISM = prove
 (`!(r:A ring) (k:K->bool) W (f:(K->A)->A).
      submodule r (product_module k (\i:K. ring_module r)) W
      ==> (module_homomorphism r
             ((subgroup_generated
                (FST(product_module k (\i:K. ring_module r))) W,
               SND(product_module k (\i:K. ring_module r))),
              ring_module r) f <=>
           (!x. x IN W ==> f x IN ring_carrier r) /\
           (!x y. x IN W /\ y IN W
                  ==> f(RESTRICTION k (\i. ring_add r (x i) (y i))) =
                      ring_add r (f x) (f y)) /\
           (!a x. a IN ring_carrier r /\ x IN W
                  ==> f(RESTRICTION k (\i. ring_mul r a (x i))) =
                      ring_mul r a (f x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; RING_MODULE_FST_SND;
              GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; MLPAIR_PRODUCT_RING_MODULE;
              SUBSET; FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MLPAIR_FUNCTION_MODULE_HOMOMORPHISM_0 = prove
 (`!(r:A ring) (k:K->bool) W (f:(K->A)->A).
      module_homomorphism r
        ((subgroup_generated
           (FST(product_module k (\i:K. ring_module r))) W,
          SND(product_module k (\i:K. ring_module r))),
         ring_module r) f
      ==> f(RESTRICTION k (\i. ring_0 r)) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[FST; RING_MODULE_FST_SND; CONJUNCT2 SUBGROUP_GENERATED;
              MLPAIR_PRODUCT_RING_MODULE; RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Two tactics for the proofs below: the closure properties of a submodule   *)
(* W of functions (labels Wc, W0, Wn, Wa, Wm) and the elementary properties  *)
(* of a linear functional on it (labels Hc, Ha, Hm, H0 with a suffix).       *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_SUBMODULE_TAC th =
  (CONJUNCTS_THEN2 (LABEL_TAC "Wc")
    (CONJUNCTS_THEN2 (LABEL_TAC "W0")
      (CONJUNCTS_THEN2 (LABEL_TAC "Wn")
        (CONJUNCTS_THEN2 (LABEL_TAC "Wa") (LABEL_TAC "Wm")))))
  (GEN_REWRITE_RULE I [MLPAIR_FUNCTION_SUBMODULE] th);;

let MLPAIR_HOMOMORPHISM_TAC s sub hom =
  let eq = PART_MATCH (lhand o rand)
             MLPAIR_FUNCTION_MODULE_HOMOMORPHISM (concl hom) in
  let th1 = BETA_RULE(EQ_MP (MP eq sub) hom)
  and th2 = BETA_RULE(MATCH_MP MLPAIR_FUNCTION_MODULE_HOMOMORPHISM_0 hom) in
  (CONJUNCTS_THEN2 (LABEL_TAC ("Hc"^s))
    (CONJUNCTS_THEN2 (LABEL_TAC ("Ha"^s)) (LABEL_TAC ("Hm"^s)))) th1 THEN
  LABEL_TAC ("H0"^s) th2;;

(* ------------------------------------------------------------------------- *)
(* Left commutativity of the multiplication; sums against a Kronecker delta. *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_RING_MUL_LCOMM = prove
 (`!(r:A ring) x y z.
      x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
      ==> ring_mul r x (ring_mul r y z) = ring_mul r y (ring_mul r x z)`,
  MESON_TAC[RING_MUL_AC]);;

let MLPAIR_RING_SUM_DELTA_RIGHT = prove
 (`!(r:A ring) n (h:num->A) j.
      j < n /\ (!m. m < n ==> h m IN ring_carrier r)
      ==> ring_sum r {m | m < n}
            (\m. ring_mul r (h m) (if m = j then ring_1 r else ring_0 r)) =
          h j`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {m | m < n}
      (\m. if m = j then (h:num->A) j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[]]);;

let MLPAIR_RING_SUM_DELTA_LEFT = prove
 (`!(r:A ring) n (h:num->A) j.
      j < n /\ (!m. m < n ==> h m IN ring_carrier r)
      ==> ring_sum r {m | m < n}
            (\m. ring_mul r (if m = j then ring_1 r else ring_0 r) (h m)) =
          h j`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {m | m < n}
      (\m. if m = j then (h:num->A) j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A finite linear combination of elements of W, written pointwise, lies in  *)
(* W, and a linear functional takes it to the same combination of its        *)
(* values (induction on the number of terms).                                *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FUNCTION_MODULE_SUM = prove
 (`!(r:A ring) (k:K->bool) W (f:(K->A)->A) (u:num->K->A) (c:num->A) n.
      submodule r (product_module k (\i:K. ring_module r)) W /\
      module_homomorphism r
        ((subgroup_generated
           (FST(product_module k (\i:K. ring_module r))) W,
          SND(product_module k (\i:K. ring_module r))),
         ring_module r) f /\
      (!i. i < n ==> u i IN W) /\ (!i. i < n ==> c i IN ring_carrier r)
      ==> RESTRICTION k
            (\t. ring_sum r {i | i < n} (\i. ring_mul r (c i) (u i t)))
          IN W /\
          f(RESTRICTION k
              (\t. ring_sum r {i | i < n} (\i. ring_mul r (c i) (u i t)))) =
          ring_sum r {i | i < n} (\i. ring_mul r (c i) (f(u i)))`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(LABEL_TAC "sub") THEN DISCH_THEN(LABEL_TAC "hom") THEN
  USE_THEN "sub" MLPAIR_SUBMODULE_TAC THEN
  USE_THEN "sub" (fun sub ->
    USE_THEN "hom" (MLPAIR_HOMOMORPHISM_TAC "" sub)) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "u") THEN DISCH_THEN(LABEL_TAC "c") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "u" MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "c" MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sn") (LABEL_TAC "fn")) THEN
  SUBGOAL_THEN `(u:num->K->A) n IN W /\ (c:num->A) n IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "u" MATCH_MP_TAC; USE_THEN "c" MATCH_MP_TAC] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION k
      (\t:K. ring_sum r {i | i < SUC n}
               (\i. ring_mul r ((c:num->A) i) ((u:num->K->A) i t))) =
    RESTRICTION k
      (\i. ring_add r
            (RESTRICTION k
              (\t. ring_sum r {i | i < n}
                     (\i. ring_mul r (c i) (u i t))) i)
            (RESTRICTION k (\i. ring_mul r (c n) (u n i)) i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:K` THEN
    DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; RING_SUM_CLAUSES_NUMSEG_LT] THEN
    SUBGOAL_THEN
     `ring_mul r ((c:num->A) n) ((u:num->K->A) n t) IN ring_carrier r`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Wc" (fun th -> MATCH_MP_TAC(CONJUNCT2(MATCH_MP th
      (ASSUME `(u:num->K->A) n IN W`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION k (\i:K. ring_mul r ((c:num->A) n) ((u:num->K->A) n i))
    IN W`
  ASSUME_TAC THENL
   [USE_THEN "Wm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "Wa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  USE_THEN "Ha" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[ETA_AX])] THEN
  USE_THEN "fn" SUBST1_TAC THEN
  USE_THEN "Hm" (MP_TAC o SPECL [`(c:num->A) n`; `(u:num->K->A) n`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `ring_mul r ((c:num->A) n) ((f:(K->A)->A)(u n)) IN ring_carrier r`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "Hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A finite linear combination of linear functionals is a linear functional. *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FUNCTION_MODULE_HOMOMORPHISM_SUM = prove
 (`!(r:A ring) (k:K->bool) W n (c:num->A) (fs:num->(K->A)->A).
      submodule r (product_module k (\i:K. ring_module r)) W /\
      (!i. i < n ==> c i IN ring_carrier r) /\
      (!i. i < n
           ==> module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module r))) W,
                   SND(product_module k (\i:K. ring_module r))),
                  ring_module r) (fs i))
      ==> module_homomorphism r
            ((subgroup_generated
               (FST(product_module k (\i:K. ring_module r))) W,
              SND(product_module k (\i:K. ring_module r))),
             ring_module r)
            (\x. ring_sum r {i | i < n} (\i. ring_mul r (c i) (fs i x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
    (CONJUNCTS_THEN2 (LABEL_TAC "c") MP_TAC)) THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP MLPAIR_FUNCTION_MODULE_HOMOMORPHISM th]) THEN
  REWRITE_TAC[RING_SUM] THEN DISCH_THEN(LABEL_TAC "fs") THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:K->A`; `y:K->A`] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fs" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fs" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_ADD_LDISTRIB THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:K->A`] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fs" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fs" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MLPAIR_RING_MUL_LCOMM THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A basis in coordinates: u 0, .., u (n - 1) in W such that every x in W is *)
(* the pointwise sum of c i * u i for exactly one family c of scalars that   *)
(* vanishes from n on (the form of                                           *)
(* EXISTS_BASIS_PERIOD_PARABOLIC_HOMS_TORSION_FREE). Then the coordinates co *)
(* x are linear in x, co (u j) is the Kronecker delta, and x |-> sum of co x *)
(* i * v i is the linear functional with the values v j at the u j           *)
(* (MLPAIR_COORDINATES).                                                     *)
(* MLPAIR_POINT_RULE: the value x t from the expansion of x.                 *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_POINT_RULE th xin tin =
  let e = CONJUNCT2(CONJUNCT2(MATCH_MP th xin)) in
  CONV_RULE(RAND_CONV(REWRITE_CONV[RESTRICTION; tin]))
           (AP_THM e (lhand(concl tin)));;

let MLPAIR_COORDINATES = prove
 (`!(r:A ring) (k:K->bool) W n (u:num->K->A).
      submodule r (product_module k (\i:K. ring_module r)) W /\
      (!i. i < n ==> u i IN W) /\
      (!x. x IN W
           ==> ?!c. (!i. n <= i ==> c i = ring_0 r) /\
                    (!i. c i IN ring_carrier r) /\
                    x = RESTRICTION k
                         (\t. ring_sum r {i | i < n}
                                (\i. ring_mul r (c i) (u i t))))
      ==> ?co:(K->A)->num->A.
            (!x. x IN W
                 ==> (!i. n <= i ==> co x i = ring_0 r) /\
                     (!i. co x i IN ring_carrier r) /\
                     x = RESTRICTION k
                          (\t. ring_sum r {i | i < n}
                                 (\i. ring_mul r (co x i) (u i t)))) /\
            (!x c. x IN W /\
                   (!i. n <= i ==> c i = ring_0 r) /\
                   (!i. c i IN ring_carrier r) /\
                   x = RESTRICTION k
                        (\t. ring_sum r {i | i < n}
                               (\i. ring_mul r (c i) (u i t)))
                   ==> co x = c) /\
            (!j. j < n
                 ==> co (u j) =
                     (\i. if i = j then ring_1 r else ring_0 r)) /\
            (!v. (!i. i < n ==> v i IN ring_carrier r)
                 ==> module_homomorphism r
                       ((subgroup_generated
                          (FST(product_module k (\i:K. ring_module r))) W,
                         SND(product_module k (\i:K. ring_module r))),
                        ring_module r)
                       (\x. ring_sum r {i | i < n}
                              (\i. ring_mul r (co x i) (v i)))) /\
            (!v j. (!i. i < n ==> v i IN ring_carrier r) /\ j < n
                   ==> ring_sum r {i | i < n}
                         (\i. ring_mul r (co (u j) i) (v i)) = v j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
    (CONJUNCTS_THEN2 (LABEL_TAC "bas") (LABEL_TAC "crd"))) THEN
  USE_THEN "sub" MLPAIR_SUBMODULE_TAC THEN
  SUBGOAL_THEN
   `!x:K->A. ?c:num->A.
        x IN W
        ==> (!i. n <= i ==> c i = ring_0 r) /\
            (!i. c i IN ring_carrier r) /\
            x = RESTRICTION k
                 (\t. ring_sum r {i | i < n}
                        (\i. ring_mul r (c i) ((u:num->K->A) i t)))`
  (X_CHOOSE_THEN `co:(K->A)->num->A` (LABEL_TAC "co") o
   REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `x:K->A` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN USE_THEN "crd" (MP_TAC o SPEC `x:K->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:K->A) (c:num->A).
        x IN W /\
        (!i. n <= i ==> c i = ring_0 r) /\
        (!i. c i IN ring_carrier r) /\
        x = RESTRICTION k
             (\t. ring_sum r {i | i < n}
                    (\i. ring_mul r (c i) ((u:num->K->A) i t)))
        ==> (co:(K->A)->num->A) x = c`
  (LABEL_TAC "uq") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc")) THEN
    USE_THEN "crd" (MP_TAC o SPEC `x:K->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN CONJ_TAC THENL
     [USE_THEN "co" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pc" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i (t:K). i < n /\ t IN k ==> (u:num->K->A) i t IN ring_carrier r`
  (LABEL_TAC "ut") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "Wc" (MP_TAC o SPEC `(u:num->K->A) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "bas" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:K->A) i. x IN W /\ n <= i ==> (co:(K->A)->num->A) x i = ring_0 r`
  (LABEL_TAC "cz") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "co" (MP_TAC o SPEC `x:K->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:K->A) i. x IN W ==> (co:(K->A)->num->A) x i IN ring_carrier r`
  (LABEL_TAC "cc") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "co" (MP_TAC o SPEC `x:K->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> (co:(K->A)->num->A) ((u:num->K->A) j) =
            (\i. if i = j then ring_1 r else ring_0 r)`
  (LABEL_TAC "cb") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "uq" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "bas" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(i:num = j)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1];
      REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN CONJ_TAC THENL
       [USE_THEN "Wc" (MP_TAC o SPEC `(u:num->K->A) j`) THEN
        ANTS_TAC THENL
         [USE_THEN "bas" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          SIMP_TAC[]];
        X_GEN_TAC `t:K` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`r:A ring`; `n:num`; `\i:num. (u:num->K->A) i t`;
                       `j:num`] MLPAIR_RING_SUM_DELTA_LEFT) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `m:num` THEN DISCH_TAC THEN
          USE_THEN "ut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:K->A) (y:K->A).
        x IN W /\ y IN W
        ==> (co:(K->A)->num->A)
              (RESTRICTION k (\i. ring_add r (x i) (y i))) =
            (\i. ring_add r (co x i) (co y i))`
  (LABEL_TAC "cadd") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "uq" MATCH_MP_TAC THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "Wa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
      GEN_TAC THEN MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:K` THEN
      DISCH_TAC THEN
      USE_THEN "co" (fun th ->
        SUBST1_TAC(MLPAIR_POINT_RULE th
          (ASSUME `(x:K->A) IN W`) (ASSUME `(t:K) IN k`)) THEN
        SUBST1_TAC(MLPAIR_POINT_RULE th
          (ASSUME `(y:K->A) IN W`) (ASSUME `(t:K) IN k`))) THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:A) (x:K->A).
        a IN ring_carrier r /\ x IN W
        ==> (co:(K->A)->num->A)
              (RESTRICTION k (\i. ring_mul r a (x i))) =
            (\i. ring_mul r a (co x i))`
  (LABEL_TAC "cmul") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "uq" MATCH_MP_TAC THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "Wm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:K` THEN
      DISCH_TAC THEN
      USE_THEN "co" (fun th ->
        SUBST1_TAC(MLPAIR_POINT_RULE th
          (ASSUME `(x:K->A) IN W`) (ASSUME `(t:K) IN k`))) THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `co:(K->A)->num->A` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "co" ACCEPT_TAC;
    USE_THEN "uq" ACCEPT_TAC;
    USE_THEN "cb" ACCEPT_TAC;
    X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
    USE_THEN "sub" (fun th ->
      REWRITE_TAC[MATCH_MP MLPAIR_FUNCTION_MODULE_HOMOMORPHISM th]) THEN
    REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:K->A`; `y:K->A`] THEN STRIP_TAC THEN
      USE_THEN "cadd" (MP_TAC o SPECL [`x:K->A`; `y:K->A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`b:A`; `x:K->A`] THEN STRIP_TAC THEN
      USE_THEN "cmul" (MP_TAC o SPECL [`b:A`; `x:K->A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`v:num->A`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "cb" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `j < n`)]) THEN
    MATCH_MP_TAC MLPAIR_RING_SUM_DELTA_LEFT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bilinear form with a given Gram matrix in a basis in coordinates.     *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_GRAM_FORM = prove
 (`!(r:A ring) (k:K->bool) W n (u:num->K->A) (gr:num->num->A).
      submodule r (product_module k (\i:K. ring_module r)) W /\
      (!i. i < n ==> u i IN W) /\
      (!x. x IN W
           ==> ?!c. (!i. n <= i ==> c i = ring_0 r) /\
                    (!i. c i IN ring_carrier r) /\
                    x = RESTRICTION k
                         (\t. ring_sum r {i | i < n}
                                (\i. ring_mul r (c i) (u i t)))) /\
      (!i j. i < n /\ j < n ==> gr i j IN ring_carrier r)
      ==> ?bf:(K->A)->(K->A)->A.
            (!x. x IN W
                 ==> module_homomorphism r
                       ((subgroup_generated
                          (FST(product_module k (\i:K. ring_module r))) W,
                         SND(product_module k (\i:K. ring_module r))),
                        ring_module r) (bf x)) /\
            (!y. y IN W
                 ==> module_homomorphism r
                       ((subgroup_generated
                          (FST(product_module k (\i:K. ring_module r))) W,
                         SND(product_module k (\i:K. ring_module r))),
                        ring_module r) (\x. bf x y)) /\
            (!i j. i < n /\ j < n ==> bf (u i) (u j) = gr i j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
    (CONJUNCTS_THEN2 (LABEL_TAC "bas")
      (CONJUNCTS_THEN2 (LABEL_TAC "crd") (LABEL_TAC "gr")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`; `n:num`;
                 `u:num->K->A`] MLPAIR_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `co:(K->A)->num->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "co") (CONJUNCTS_THEN2 (LABEL_TAC "uq")
      (CONJUNCTS_THEN2 (LABEL_TAC "cb")
        (CONJUNCTS_THEN2 (LABEL_TAC "fl") (LABEL_TAC "fv")))))) THEN
  EXISTS_TAC
   `\(x:K->A) (y:K->A).
       ring_sum r {i | i < n}
        (\i. ring_mul r ((co:(K->A)->num->A) x i)
               (ring_sum r {j | j < n}
                 (\j. ring_mul r (co y j) ((gr:num->num->A) i j))))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`; `n:num`;
      `(co:(K->A)->num->A) x`;
      `\i (y:K->A). ring_sum r {j | j < n}
          (\j. ring_mul r ((co:(K->A)->num->A) y j)
                          ((gr:num->num->A) i j))`]
     MLPAIR_FUNCTION_MODULE_HOMOMORPHISM_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "sub" ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "co" (MP_TAC o SPEC `x:K->A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fl" (MATCH_MP_TAC o SPEC `(gr:num->num->A) i`) THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "gr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:K->A` THEN DISCH_TAC THEN
    USE_THEN "fl" (MP_TAC o SPEC
     `\i. ring_sum r {j | j < n}
            (\j. ring_mul r ((co:(K->A)->num->A) y j)
                            ((gr:num->num->A) i j))`) THEN
    REWRITE_TAC[RING_SUM] THEN DISCH_THEN ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r {m | m < n}
        (\m. ring_mul r ((co:(K->A)->num->A) ((u:num->K->A) i) m)
                        ((gr:num->num->A) m j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "fv" (MATCH_MP_TAC o SPECL [`(gr:num->num->A) m`; `j:num`]) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      USE_THEN "gr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "fv" (MATCH_MP_TAC o BETA_RULE o
        SPECL [`\m:num. (gr:num->num->A) m j`; `i:num`]) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      USE_THEN "gr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Two linear functionals that agree on a basis in coordinates agree.        *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_BASIS_EXTENSION = prove
 (`!(r:A ring) (k:K->bool) W n (u:num->K->A) (f1:(K->A)->A)
    (f2:(K->A)->A).
      submodule r (product_module k (\i:K. ring_module r)) W /\
      (!i. i < n ==> u i IN W) /\
      (!x. x IN W
           ==> ?!c. (!i. n <= i ==> c i = ring_0 r) /\
                    (!i. c i IN ring_carrier r) /\
                    x = RESTRICTION k
                         (\t. ring_sum r {i | i < n}
                                (\i. ring_mul r (c i) (u i t)))) /\
      module_homomorphism r
        ((subgroup_generated
           (FST(product_module k (\i:K. ring_module r))) W,
          SND(product_module k (\i:K. ring_module r))),
         ring_module r) f1 /\
      module_homomorphism r
        ((subgroup_generated
           (FST(product_module k (\i:K. ring_module r))) W,
          SND(product_module k (\i:K. ring_module r))),
         ring_module r) f2 /\
      (!i. i < n ==> f1 (u i) = f2 (u i))
      ==> !x. x IN W ==> f1 x = f2 x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
    (CONJUNCTS_THEN2 (LABEL_TAC "bas")
      (CONJUNCTS_THEN2 (LABEL_TAC "crd")
        (CONJUNCTS_THEN2 (LABEL_TAC "h1")
          (CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "eq")))))) THEN
  X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
  USE_THEN "crd" (MP_TAC o SPEC `x:K->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A`
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "cc") SUBST1_TAC)) o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`;
                 `f1:(K->A)->A`; `u:num->K->A`; `c:num->A`; `n:num`]
    MLPAIR_FUNCTION_MODULE_SUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`;
                 `f2:(K->A)->A`; `u:num->K->A`; `c:num->A`; `n:num`]
    MLPAIR_FUNCTION_MODULE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A bilinear form on a module with a basis u in coordinates that has a left *)
(* dual family z (bf (z i) (u j) = delta) and a right dual family w          *)
(* (bf (u i) (w j) = delta) is perfect in the first slot: x |-> bf x is      *)
(* injective and every linear functional is some bf x.                       *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_PERFECT_OF_DUAL_FAMILIES = prove
 (`!(r:A ring) (k:K->bool) W n (u:num->K->A) (bf:(K->A)->(K->A)->A)
    (z:num->K->A) (w:num->K->A).
      submodule r (product_module k (\i:K. ring_module r)) W /\
      (!i. i < n ==> u i IN W) /\
      (!x. x IN W
           ==> ?!c. (!i. n <= i ==> c i = ring_0 r) /\
                    (!i. c i IN ring_carrier r) /\
                    x = RESTRICTION k
                         (\t. ring_sum r {i | i < n}
                                (\i. ring_mul r (c i) (u i t)))) /\
      (!x. x IN W
           ==> module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module r))) W,
                   SND(product_module k (\i:K. ring_module r))),
                  ring_module r) (bf x)) /\
      (!y. y IN W
           ==> module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module r))) W,
                   SND(product_module k (\i:K. ring_module r))),
                  ring_module r) (\x. bf x y)) /\
      (!j. j < n ==> z j IN W /\ w j IN W) /\
      (!i j. i < n /\ j < n
             ==> bf (z i) (u j) = (if i = j then ring_1 r else ring_0 r)) /\
      (!i j. i < n /\ j < n
             ==> bf (u i) (w j) = (if i = j then ring_1 r else ring_0 r))
      ==> (!x x'. x IN W /\ x' IN W /\ (!y. y IN W ==> bf x y = bf x' y)
                  ==> x = x') /\
          (!f. module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module r))) W,
                   SND(product_module k (\i:K. ring_module r))),
                  ring_module r) f
               ==> ?x. x IN W /\ !y. y IN W ==> f y = bf x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
    (CONJUNCTS_THEN2 (LABEL_TAC "bas")
      (CONJUNCTS_THEN2 (LABEL_TAC "crd")
        (CONJUNCTS_THEN2 (LABEL_TAC "b1")
          (CONJUNCTS_THEN2 (LABEL_TAC "b2")
            (CONJUNCTS_THEN2 (LABEL_TAC "zw")
              (CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "d2")))))))) THEN
  USE_THEN "zw" (fun th ->
    LABEL_TAC "zj" (GEN `j:num` (DISCH `j < n`
      (CONJUNCT1 (UNDISCH (SPEC `j:num` th))))) THEN
    LABEL_TAC "wj" (GEN `j:num` (DISCH `j < n`
      (CONJUNCT2 (UNDISCH (SPEC `j:num` th)))))) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!(c:num->A) j.
        (!i. c i IN ring_carrier r) /\ j < n
        ==> (bf:(K->A)->(K->A)->A)
              (RESTRICTION k
                (\t. ring_sum r {i | i < n}
                       (\i. ring_mul r (c i) ((u:num->K->A) i t))))
              ((w:num->K->A) j) = c j`
    (LABEL_TAC "ev") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`;
        `\x:K->A. (bf:(K->A)->(K->A)->A) x ((w:num->K->A) j)`;
        `u:num->K->A`; `c:num->A`; `n:num`] MLPAIR_FUNCTION_MODULE_SUM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "sub" ACCEPT_TAC;
          USE_THEN "b2" MATCH_MP_TAC THEN USE_THEN "wj" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "bas" ACCEPT_TAC;
          ASM_REWRITE_TAC[]];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum r {i | i < n}
          (\i. ring_mul r ((c:num->A) i)
                 (if i = j then ring_1 r else ring_0 r))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
        USE_THEN "d2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MLPAIR_RING_SUM_DELTA_RIGHT THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:K->A`; `x':K->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj"))) THEN
    USE_THEN "crd" (MP_TAC o SPEC `x:K->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A`
      (CONJUNCTS_THEN2 (K ALL_TAC)
        (CONJUNCTS_THEN2 (LABEL_TAC "c1") SUBST_ALL_TAC)) o CONJUNCT1) THEN
    USE_THEN "crd" (MP_TAC o SPEC `x':K->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':num->A`
      (CONJUNCTS_THEN2 (K ALL_TAC)
        (CONJUNCTS_THEN2 (LABEL_TAC "c2") SUBST_ALL_TAC)) o CONJUNCT1) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:K` THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "ev" (MP_TAC o SPECL [`c:num->A`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ev" (MP_TAC o SPECL [`c':num->A`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN USE_THEN "wj" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `f:(K->A)->A` THEN DISCH_THEN(LABEL_TAC "f") THEN
  USE_THEN "sub" (fun sub ->
    USE_THEN "f" (MLPAIR_HOMOMORPHISM_TAC "f" sub)) THEN
  SUBGOAL_THEN
   `!j. j < n ==> (f:(K->A)->A) ((u:num->K->A) j) IN ring_carrier r`
  (LABEL_TAC "fu") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "Hcf" MATCH_MP_TAC THEN
    USE_THEN "bas" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s:K->A. s IN W /\
             !m. m < n
                 ==> (bf:(K->A)->(K->A)->A) s ((u:num->K->A) m) =
                     (f:(K->A)->A) (u m)`
  (X_CHOOSE_THEN `s:K->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sv"))) THENL
   [EXISTS_TAC
     `RESTRICTION k
       (\t:K. ring_sum r {j | j < n}
          (\j. ring_mul r ((f:(K->A)->A) ((u:num->K->A) j))
                          ((z:num->K->A) j t)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`; `f:(K->A)->A`;
        `z:num->K->A`; `\j:num. (f:(K->A)->A) ((u:num->K->A) j)`; `n:num`]
       MLPAIR_FUNCTION_MODULE_SUM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "sub" ACCEPT_TAC; USE_THEN "f" ACCEPT_TAC;
          USE_THEN "zj" ACCEPT_TAC; USE_THEN "fu" ACCEPT_TAC];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`;
        `\x:K->A. (bf:(K->A)->(K->A)->A) x ((u:num->K->A) m)`;
        `z:num->K->A`; `\j:num. (f:(K->A)->A) ((u:num->K->A) j)`; `n:num`]
       MLPAIR_FUNCTION_MODULE_SUM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "sub" ACCEPT_TAC;
          USE_THEN "b2" MATCH_MP_TAC THEN USE_THEN "bas" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "zj" ACCEPT_TAC; USE_THEN "fu" ACCEPT_TAC];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum r {j | j < n}
          (\j. ring_mul r ((f:(K->A)->A) ((u:num->K->A) j))
                 (if j = m then ring_1 r else ring_0 r))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
        USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`r:A ring`; `n:num`; `\j:num. (f:(K->A)->A) ((u:num->K->A) j)`;
          `m:num`] MLPAIR_RING_SUM_DELTA_RIGHT) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; USE_THEN "fu" ACCEPT_TAC]]];
    ALL_TAC] THEN
  EXISTS_TAC `s:K->A` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`; `n:num`; `u:num->K->A`;
    `f:(K->A)->A`; `(bf:(K->A)->(K->A)->A) s`] MLPAIR_BASIS_EXTENSION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "sub" ACCEPT_TAC; USE_THEN "bas" ACCEPT_TAC;
      USE_THEN "crd" ACCEPT_TAC; USE_THEN "f" ACCEPT_TAC;
      USE_THEN "b1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "sv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Functionals and the cast from the integers. Let WZ be a submodule of the  *)
(* integer valued functions on k spanned by e 0, .., e (n - 1), W a          *)
(* submodule of the l-valued functions that contains the casts of the e i,   *)
(* h a linear functional on WZ and f one on W with f(cast (e i)) =           *)
(* cast(h (e i)). Then f(cast x) = cast(h x) for all x in WZ.                *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_CAST_FUNCTIONAL = prove
 (`!(l:R ring) (k:K->bool) WZ W n (e:num->K->int) (h:(K->int)->int)
    (f:(K->R)->R).
      submodule integer_ring
        (product_module k (\i:K. ring_module integer_ring)) WZ /\
      submodule l (product_module k (\i:K. ring_module l)) W /\
      (!i. i < n ==> e i IN WZ) /\
      (!i. i < n ==> RESTRICTION k (\t. ring_of_int l (e i t)) IN W) /\
      (!x. x IN WZ
           ==> ?c. x = RESTRICTION k
                        (\t. ring_sum integer_ring {i | i < n}
                               (\i. ring_mul integer_ring (c i) (e i t)))) /\
      module_homomorphism integer_ring
        ((subgroup_generated
           (FST(product_module k (\i:K. ring_module integer_ring))) WZ,
          SND(product_module k (\i:K. ring_module integer_ring))),
         ring_module integer_ring) h /\
      module_homomorphism l
        ((subgroup_generated
           (FST(product_module k (\i:K. ring_module l))) W,
          SND(product_module k (\i:K. ring_module l))),
         ring_module l) f /\
      (!i. i < n
           ==> f(RESTRICTION k (\t. ring_of_int l (e i t))) =
               ring_of_int l (h(e i)))
      ==> !x. x IN WZ
              ==> f(RESTRICTION k (\t. ring_of_int l (x t))) =
                  ring_of_int l (h x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "subz")
    (CONJUNCTS_THEN2 (LABEL_TAC "subl")
      (CONJUNCTS_THEN2 (LABEL_TAC "ez")
        (CONJUNCTS_THEN2 (LABEL_TAC "el")
          (CONJUNCTS_THEN2 (LABEL_TAC "spn")
            (CONJUNCTS_THEN2 (LABEL_TAC "hz")
              (CONJUNCTS_THEN2 (LABEL_TAC "fl") (LABEL_TAC "eq")))))))) THEN
  X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
  USE_THEN "spn" (MP_TAC o SPEC `x:K->int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `!(a:num->int) (y:num->int).
        ring_of_int (l:R ring)
          (ring_sum integer_ring {i | i < n}
             (\i. ring_mul integer_ring (a i) (y i))) =
        ring_sum l {i | i < n}
          (\i. ring_mul l (ring_of_int l (a i)) (ring_of_int l (y i)))`
  (LABEL_TAC "cs") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_SUM_MUL THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_NUMSEG_LT;
                INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION k
     (\t:K. ring_of_int (l:R ring)
        (RESTRICTION k
          (\t. ring_sum integer_ring {i | i < n}
                 (\i. ring_mul integer_ring ((c:num->int) i)
                                            ((e:num->K->int) i t))) t)) =
    RESTRICTION k
     (\t. ring_sum l {i | i < n}
            (\i. ring_mul l (ring_of_int l (c i))
                   (RESTRICTION k (\t. ring_of_int l (e i t)) t)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:R ring`; `k:K->bool`; `W:(K->R)->bool`; `f:(K->R)->R`;
    `\i:num. RESTRICTION k
               (\t:K. ring_of_int (l:R ring) ((e:num->K->int) i t))`;
    `\i:num. ring_of_int (l:R ring) ((c:num->int) i)`; `n:num`]
   MLPAIR_FUNCTION_MODULE_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "subl" ACCEPT_TAC; USE_THEN "fl" ACCEPT_TAC;
      USE_THEN "el" ACCEPT_TAC; REWRITE_TAC[RING_OF_INT]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `k:K->bool`; `WZ:(K->int)->bool`; `h:(K->int)->int`;
    `e:num->K->int`; `c:num->int`; `n:num`] MLPAIR_FUNCTION_MODULE_SUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "subz" ACCEPT_TAC; USE_THEN "hz" ACCEPT_TAC;
      USE_THEN "ez" ACCEPT_TAC; REWRITE_TAC[INTEGER_RING; IN_UNIV]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  USE_THEN "eq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* An antisymmetric integer valued form that is linear in the second         *)
(* argument is linear in the first.                                          *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_ANTISYMMETRIC_LINEAR_LEFT = prove
 (`!(k:K->bool) W (bf:(K->int)->(K->int)->int).
      submodule integer_ring
        (product_module k (\i:K. ring_module integer_ring)) W /\
      (!x. x IN W
           ==> module_homomorphism integer_ring
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module integer_ring)))
                    W,
                   SND(product_module k (\i:K. ring_module integer_ring))),
                  ring_module integer_ring) (bf x)) /\
      (!x y. x IN W /\ y IN W ==> bf y x = --(bf x y))
      ==> !y. y IN W
              ==> module_homomorphism integer_ring
                    ((subgroup_generated
                       (FST(product_module k
                             (\i:K. ring_module integer_ring))) W,
                      SND(product_module k (\i:K. ring_module integer_ring))),
                     ring_module integer_ring) (\x. bf x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
    (CONJUNCTS_THEN2 (LABEL_TAC "lin") (LABEL_TAC "anti"))) THEN
  X_GEN_TAC `y:K->int` THEN DISCH_TAC THEN
  USE_THEN "sub" MLPAIR_SUBMODULE_TAC THEN
  USE_THEN "lin" (MP_TAC o SPEC `y:K->int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP MLPAIR_FUNCTION_MODULE_HOMOMORPHISM th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "ha") (LABEL_TAC "hm"))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[INTEGER_RING; IN_UNIV];
    MAP_EVERY X_GEN_TAC [`x:K->int`; `x':K->int`] THEN STRIP_TAC THEN
    USE_THEN "anti" (MP_TAC o SPECL
     [`y:K->int`;
      `RESTRICTION k
        (\i:K. ring_add integer_ring ((x:K->int) i) (x' i))`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "Wa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ha" (MP_TAC o SPECL [`x:K->int`; `x':K->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "anti" (MP_TAC o SPECL [`y:K->int`; `x:K->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "anti" (MP_TAC o SPECL [`y:K->int`; `x':K->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INTEGER_RING] THEN CONV_TAC INT_RING;
    MAP_EVERY X_GEN_TAC [`a:int`; `x:K->int`] THEN STRIP_TAC THEN
    USE_THEN "anti" (MP_TAC o SPECL
     [`y:K->int`;
      `RESTRICTION k (\i:K. ring_mul integer_ring a ((x:K->int) i))`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "Wm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hm" (MP_TAC o SPECL [`a:int`; `x:K->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "anti" (MP_TAC o SPECL [`y:K->int`; `x:K->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INTEGER_RING] THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* A linear functional on W' composed with a map t : W -> W' that is         *)
(* additive and homogeneous for the pointwise operations is a linear         *)
(* functional on W.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FUNCTIONAL_COMPOSE = prove
 (`!(r:A ring) (k:K->bool) (k':L->bool) W W' (t:(K->A)->(L->A))
    (f:(L->A)->A).
      submodule r (product_module k (\i:K. ring_module r)) W /\
      (!x. x IN W ==> t x IN W') /\
      (!x y. x IN W /\ y IN W
             ==> t(RESTRICTION k (\i. ring_add r (x i) (y i))) =
                 RESTRICTION k' (\i. ring_add r (t x i) (t y i))) /\
      (!a x. a IN ring_carrier r /\ x IN W
             ==> t(RESTRICTION k (\i. ring_mul r a (x i))) =
                 RESTRICTION k' (\i. ring_mul r a (t x i))) /\
      submodule r (product_module k' (\i:L. ring_module r)) W' /\
      module_homomorphism r
        ((subgroup_generated
           (FST(product_module k' (\i:L. ring_module r))) W',
          SND(product_module k' (\i:L. ring_module r))),
         ring_module r) f
      ==> module_homomorphism r
            ((subgroup_generated
               (FST(product_module k (\i:K. ring_module r))) W,
              SND(product_module k (\i:K. ring_module r))),
             ring_module r) (\x. f(t x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
    (CONJUNCTS_THEN2 (LABEL_TAC "tw")
      (CONJUNCTS_THEN2 (LABEL_TAC "ta")
        (CONJUNCTS_THEN2 (LABEL_TAC "tm")
          (CONJUNCTS_THEN2 (LABEL_TAC "sub'") (LABEL_TAC "hom")))))) THEN
  USE_THEN "sub'" (fun sub ->
    USE_THEN "hom" (MLPAIR_HOMOMORPHISM_TAC "" sub)) THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP MLPAIR_FUNCTION_MODULE_HOMOMORPHISM th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN USE_THEN "Hc" MATCH_MP_TAC THEN
    USE_THEN "tw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:K->A`; `y:K->A`] THEN STRIP_TAC THEN
    USE_THEN "ta" (MP_TAC o SPECL [`x:K->A`; `y:K->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "Ha" MATCH_MP_TAC THEN CONJ_TAC THEN
    USE_THEN "tw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `x:K->A`] THEN STRIP_TAC THEN
    USE_THEN "tm" (MP_TAC o SPECL [`a:A`; `x:K->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "Hm" MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Two bilinear maps on W x W' that agree on the pairs of basis elements     *)
(* agree (W and W' with bases in coordinates).                               *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_BILINEAR_EXTENSION = prove
 (`!(r:A ring) (k:K->bool) (k':L->bool) W W' n n' (u:num->K->A)
    (u':num->L->A) (g1:(K->A)->(L->A)->A) (g2:(K->A)->(L->A)->A).
      submodule r (product_module k (\i:K. ring_module r)) W /\
      (!i. i < n ==> u i IN W) /\
      (!x. x IN W
           ==> ?!c. (!i. n <= i ==> c i = ring_0 r) /\
                    (!i. c i IN ring_carrier r) /\
                    x = RESTRICTION k
                         (\t. ring_sum r {i | i < n}
                                (\i. ring_mul r (c i) (u i t)))) /\
      submodule r (product_module k' (\i:L. ring_module r)) W' /\
      (!i. i < n' ==> u' i IN W') /\
      (!x. x IN W'
           ==> ?!c. (!i. n' <= i ==> c i = ring_0 r) /\
                    (!i. c i IN ring_carrier r) /\
                    x = RESTRICTION k'
                         (\t. ring_sum r {i | i < n'}
                                (\i. ring_mul r (c i) (u' i t)))) /\
      (!x. x IN W
           ==> module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k' (\i:L. ring_module r))) W',
                   SND(product_module k' (\i:L. ring_module r))),
                  ring_module r) (g1 x)) /\
      (!x. x IN W
           ==> module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k' (\i:L. ring_module r))) W',
                   SND(product_module k' (\i:L. ring_module r))),
                  ring_module r) (g2 x)) /\
      (!y. y IN W'
           ==> module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module r))) W,
                   SND(product_module k (\i:K. ring_module r))),
                  ring_module r) (\x. g1 x y)) /\
      (!y. y IN W'
           ==> module_homomorphism r
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module r))) W,
                   SND(product_module k (\i:K. ring_module r))),
                  ring_module r) (\x. g2 x y)) /\
      (!i j. i < n /\ j < n' ==> g1 (u i) (u' j) = g2 (u i) (u' j))
      ==> !x y. x IN W /\ y IN W' ==> g1 x y = g2 x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "bas") (CONJUNCTS_THEN2 (LABEL_TAC "crd")
    (CONJUNCTS_THEN2 (LABEL_TAC "sub'") (CONJUNCTS_THEN2 (LABEL_TAC "bas'")
     (CONJUNCTS_THEN2 (LABEL_TAC "crd'") (CONJUNCTS_THEN2 (LABEL_TAC "r1")
      (CONJUNCTS_THEN2 (LABEL_TAC "r2") (CONJUNCTS_THEN2 (LABEL_TAC "l1")
       (CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "eq"))))))))))) THEN
  SUBGOAL_THEN
   `!j. j < n'
        ==> !x:K->A. x IN W
                     ==> (g1:(K->A)->(L->A)->A) x ((u':num->L->A) j) =
                         g2 x (u' j)`
  (LABEL_TAC "half") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:K->bool`; `W:(K->A)->bool`; `n:num`; `u:num->K->A`;
      `\x:K->A. (g1:(K->A)->(L->A)->A) x ((u':num->L->A) j)`;
      `\x:K->A. (g2:(K->A)->(L->A)->A) x ((u':num->L->A) j)`]
     MLPAIR_BASIS_EXTENSION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "sub" ACCEPT_TAC; USE_THEN "bas" ACCEPT_TAC;
      USE_THEN "crd" ACCEPT_TAC;
      USE_THEN "l1" MATCH_MP_TAC THEN USE_THEN "bas'" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "l2" MATCH_MP_TAC THEN USE_THEN "bas'" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K->A`; `y:L->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k':L->bool`; `W':(L->A)->bool`; `n':num`; `u':num->L->A`;
    `(g1:(K->A)->(L->A)->A) x`; `(g2:(K->A)->(L->A)->A) x`]
   MLPAIR_BASIS_EXTENSION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "sub'" ACCEPT_TAC; USE_THEN "bas'" ACCEPT_TAC;
      USE_THEN "crd'" ACCEPT_TAC;
      USE_THEN "r1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "r2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "half" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Parabolic homomorphisms of subgroups of SL2(Z) (period_parabolic_homs):   *)
(* membership, the module structure in the form of the function modules      *)
(* above, restriction to a subgroup, composition with a trace preserving     *)
(* homomorphism, the cast from the integers.                                 *)
(* ========================================================================= *)

let MLPAIR_IN_PARABOLIC_HOMS = prove
 (`!(gm:int^2^2->bool) (mo:B group#(R->B->B)) f.
      f IN period_parabolic_homs gm mo <=>
      f IN EXTENSIONAL gm /\
      group_homomorphism
       (subgroup_generated (special_linear_group integer_ring) gm,FST mo) f /\
      (!s. s IN gm /\ ring_matrix_trace integer_ring s pow 2 = &4
           ==> f s = group_id(FST mo))`,
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM]);;

let MLPAIR_PARABOLIC_HOMS_SUBMODULE = prove
 (`!(r:R ring) M (H:int->bool).
      H subgroup_of unit_group(integer_mod_ring M)
      ==> submodule r
            (product_module (cohcarrier_gamma_h M H)
                            (\s:int^2^2. ring_module r))
            (period_parabolic_homs (cohcarrier_gamma_h M H)
                                   (ring_module r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`]
    SUBMODULE_PERIOD_PARABOLIC_HOMS) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
  REWRITE_TAC[cohcarrier_h1; SUBMODULE_GEN; FST; SND;
              SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  SIMP_TAC[]);;

let MLPAIR_PARABOLIC_HOMS_MODULE = prove
 (`!M (H:int->bool) (mo:B group#(R->B->B)).
      subgroup_generated (FST(cohcarrier_h1 M H mo))
        (period_parabolic_homs (cohcarrier_gamma_h M H) mo) =
      subgroup_generated
        (FST(product_module (cohcarrier_gamma_h M H) (\s:int^2^2. mo)))
        (period_parabolic_homs (cohcarrier_gamma_h M H) mo) /\
      SND(cohcarrier_h1 M H mo) =
      SND(product_module (cohcarrier_gamma_h M H) (\s:int^2^2. mo))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_h1; FST; SND] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
  REWRITE_TAC[period_parabolic_homs; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MLPAIR_PARABOLIC_RESTRICT = prove
 (`!(gm:int^2^2->bool) gm' (mo:B group#(R->B->B)) y.
      gm subgroup_of special_linear_group integer_ring /\
      gm' subgroup_of special_linear_group integer_ring /\
      gm' SUBSET gm /\ y IN period_parabolic_homs gm mo
      ==> RESTRICTION gm' y IN period_parabolic_homs gm' mo`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLPAIR_IN_PARABOLIC_HOMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ss") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "hy") (LABEL_TAC "py")))))) THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "hy" MP_TAC THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "ss" (MP_TAC o REWRITE_RULE[SUBSET]) THEN MESON_TAC[];
    X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "py" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ss" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let MLPAIR_PARABOLIC_COMPOSE = prove
 (`!(gm:int^2^2->bool) gm2 (mo:B group#(R->B->B)) (c:int^2^2->int^2^2) y.
      gm2 subgroup_of special_linear_group integer_ring /\
      gm subgroup_of special_linear_group integer_ring /\
      group_homomorphism
       (subgroup_generated (special_linear_group integer_ring) gm2,
        subgroup_generated (special_linear_group integer_ring) gm) c /\
      (!s. s IN gm2
           ==> ring_matrix_trace integer_ring (c s) =
               ring_matrix_trace integer_ring s) /\
      y IN period_parabolic_homs gm mo
      ==> RESTRICTION gm2 (\s. y(c s)) IN period_parabolic_homs gm2 mo`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLPAIR_IN_PARABOLIC_HOMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2 (LABEL_TAC "tr")
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "hy") (LABEL_TAC "py"))))))) THEN
  SUBGOAL_THEN `!s:int^2^2. s IN gm2 ==> (c:int^2^2->int^2^2) s IN gm`
  (LABEL_TAC "cin") THENL
   [USE_THEN "hc" (MP_TAC o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (gm:int^2^2->bool)` THEN
    CONJ_TAC THENL [USE_THEN "hc" ACCEPT_TAC; USE_THEN "hy" ACCEPT_TAC];
    X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "py" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "cin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tr" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(s:int^2^2) IN gm2`)]) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

let MLPAIR_PARABOLIC_CAST = prove
 (`!(l:R ring) (gm:int^2^2->bool) x.
      gm subgroup_of special_linear_group integer_ring /\
      x IN period_parabolic_homs gm (ring_module integer_ring)
      ==> RESTRICTION gm (\s. ring_of_int l (x s)) IN
          period_parabolic_homs gm (ring_module l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MLPAIR_IN_PARABOLIC_HOMS; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hx") (LABEL_TAC "px")))) THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_additive_group integer_ring` THEN CONJ_TAC THENL
     [USE_THEN "hx" ACCEPT_TAC;
      MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]];
    X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "px" (MP_TAC o SPEC `s:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INTEGER_RING; RING_OF_INT_0]]);;

(* ========================================================================= *)
(* The groups of the pairing: Gamma_H(M), Gamma_H(M) INTER Gamma^0(q),       *)
(* Gamma_H(M) INTER Gamma_0(q M) and the image of Gamma_H'(M') under         *)
(* conj_lower d are subgroups of finite index of SL2(Z) (each contains a     *)
(* principal congruence subgroup) and contain -1 when Gamma_H(M) does.       *)
(* ========================================================================= *)

let MLPAIR_FINITE_INDEX_SUPERSET = prove
 (`!n gm. ~(n = 0) /\ gm subgroup_of special_linear_group integer_ring /\
          principal_congruence_subgroup n SUBSET gm
          ==> FINITE {left_coset (special_linear_group integer_ring) x gm |
                      x | x IN group_carrier
                                (special_linear_group integer_ring)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `principal_congruence_subgroup n` THEN
  ASM_SIMP_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP;
               SUBSET_REFL; INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT]);;

let MLPAIR_PRINCIPAL_SUBSET_GAMMA_H = prove
 (`!M n (H:int->bool).
      H subgroup_of unit_group(integer_mod_ring M) /\ M divides n
      ==> principal_congruence_subgroup n SUBSET cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_divides] THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_COHCARRIER_GAMMA_H_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(&n:int) divides c` THEN
    UNDISCH_TAC `(&M:int) divides &n` THEN CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN `d rem &M = group_id(unit_group(integer_mod_ring M))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ] THEN
      UNDISCH_TAC `(d:int == &1) (mod &n)` THEN
      UNDISCH_TAC `(&M:int) divides &n` THEN CONV_TAC INTEGER_RULE;
      ASM_MESON_TAC[subgroup_of]]]);;

let MLPAIR_FI_GAMMA_H = prove
 (`!M (H:int->bool).
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
      ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H
      ==> cohcarrier_gamma_h M H subgroup_of
          special_linear_group integer_ring /\
          FINITE {left_coset (special_linear_group integer_ring) x
                    (cohcarrier_gamma_h M H) |
                  x | x IN group_carrier
                            (special_linear_group integer_ring)} /\
          ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MATCH_MP_TAC MLPAIR_FINITE_INDEX_SUPERSET THEN EXISTS_TAC `M:num` THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MATCH_MP_TAC MLPAIR_PRINCIPAL_SUBSET_GAMMA_H THEN
  ASM_REWRITE_TAC[DIVIDES_REFL]);;

let MLPAIR_FI_UPPER = prove
 (`!M (H:int->bool) q.
      ~(M = 0) /\ ~(q = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H
      ==> (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q)
          subgroup_of special_linear_group integer_ring /\
          FINITE {left_coset (special_linear_group integer_ring) x
                    (cohcarrier_gamma_h M H INTER
                     cohcarrier_gamma0_upper q) |
                  x | x IN group_carrier
                            (special_linear_group integer_ring)} /\
          ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN
          cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLPAIR_FINITE_INDEX_SUPERSET THEN EXISTS_TAC `q * M` THEN
    ASM_REWRITE_TAC[MULT_EQ_0; SUBSET_INTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLPAIR_PRINCIPAL_SUBSET_GAMMA_H THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
                  IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
                  IN_COHCARRIER_GAMMA0_UPPER_MAT2; GSYM INT_OF_NUM_MUL] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&q * &M:int) divides b` THEN CONV_TAC INTEGER_RULE];
    REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2; INT_DIVIDES_0] THEN
    INT_ARITH_TAC]);;

let MLPAIR_FI_LOWER = prove
 (`!M (H:int->bool) q.
      ~(M = 0) /\ ~(q = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H
      ==> (cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M))
          subgroup_of special_linear_group integer_ring /\
          FINITE {left_coset (special_linear_group integer_ring) x
                    (cohcarrier_gamma_h M H INTER
                     congruence_subgroup_0 (q * M)) |
                  x | x IN group_carrier
                            (special_linear_group integer_ring)} /\
          ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN
          cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)) subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLPAIR_FINITE_INDEX_SUPERSET THEN EXISTS_TAC `q * M` THEN
    ASM_REWRITE_TAC[MULT_EQ_0; SUBSET_INTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLPAIR_PRINCIPAL_SUBSET_GAMMA_H THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      MESON_TAC[CONGRUENCE_SUBGROUPS_SUBSET; SUBSET_TRANS]];
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_0] THEN
    INT_ARITH_TAC]);;

let MLPAIR_FI_DEG = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
      cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M') /\
      ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M' H'
      ==> (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
           subgroup_of special_linear_group integer_ring /\
           FINITE {left_coset (special_linear_group integer_ring) x
                     (IMAGE (cohcarrier_conj_lower d)
                            (cohcarrier_gamma_h M' H')) |
                   x | x IN group_carrier
                             (special_linear_group integer_ring)} /\
           ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN
           IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')) /\
          IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET
          cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLPAIR_FINITE_INDEX_SUPERSET THEN
    EXISTS_TAC `M' * d` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `cohcarrier_gamma_h M (H:int->bool) INTER
                principal_congruence_subgroup (M' * d)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET_INTER; SUBSET_REFL] THEN
      MATCH_MP_TAC MLPAIR_PRINCIPAL_SUBSET_GAMMA_H THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `cohcarrier_level_le M M' (H:int->bool) (H':int->bool) d`
      THEN REWRITE_TAC[cohcarrier_level_le] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC COHCARRIER_IOTA_DEG_RANGE_PRINCIPAL THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mat2 (--(&1:int)) (&0) (&0) (--(&1))` THEN
    ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_MAT2; RING_MAT2_EQ;
                    INT_MUL_LZERO; INT_DIV_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Gamma_0(M) (the full level) contains -1; the lower level of a level       *)
(* relation with nonzero upper level is nonzero.                             *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_NEG_ONE_IN_GAMMA0 = prove
 (`!M. ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN
       cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M)))`,
  GEN_TAC THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INT_DIVIDES_0] THEN
  INT_ARITH_TAC);;

let MLPAIR_LEVEL_LE_NONZERO = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
      cohcarrier_level_le M M' H H' d /\ ~(M' = 0) ==> ~(M = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_level_le] THEN
  STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `0 divides M'` THEN ASM_REWRITE_TAC[DIVIDES_ZERO]);;

(* ========================================================================= *)
(* Integer 2 x 2 matrices: the three conjugations as intertwining            *)
(* relations a s = s' a with a = diag(1,q) (conj_upper q),                   *)
(* a = diag(d,1) (conj_lower d) and a = (0 -1; M 0) (the Fricke matrix);     *)
(* traces.                                                                   *)
(* ========================================================================= *)

let MLPAIR_INT_MATRIX_MUL_MAT2 = prove
 (`!a b c d a' b' c' d':int.
      ring_matrix_mul integer_ring (ring_mat2 a b c d)
                                   (ring_mat2 a' b' c' d') =
      ring_mat2 (a * a' + b * c') (a * b' + b * d')
                (c * a' + d * c') (c * b' + d * d')`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV]);;

let MLPAIR_INT_MATRIX_DET_MAT2 = prove
 (`!a b c d:int.
      ring_matrix_det integer_ring (ring_mat2 a b c d) = a * d - b * c`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; INTEGER_RING; IN_UNIV; ring_sub;
           GSYM INT_SUB]);;

let MLPAIR_INTERTWINE_UPPER = prove
 (`!q s s'.
      ~(q = 0) /\ &q divides s$1$2
      ==> (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&q)) s =
           ring_matrix_mul integer_ring s' (ring_mat2 (&1) (&0) (&0) (&q)) <=>
           s' = cohcarrier_conj_upper q s)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `a':int`; `b':int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[MLPAIR_INT_MATRIX_MUL_MAT2; COHCARRIER_CONJ_UPPER_MAT2;
               RING_MAT2_EQ; INT_DIV_MUL] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    UNDISCH_TAC `~(&q:int = &0)` THEN CONV_TAC INT_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    CONV_TAC INT_RING]);;

let MLPAIR_INTERTWINE_LOWER = prove
 (`!d s s'.
      ~(d = 0) /\ &d divides s$2$1
      ==> (ring_matrix_mul integer_ring (ring_mat2 (&d) (&0) (&0) (&1)) s =
           ring_matrix_mul integer_ring s' (ring_mat2 (&d) (&0) (&0) (&1)) <=>
           s' = cohcarrier_conj_lower d s)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`;
                       `a':int`; `b':int`; `c':int`; `e':int`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
  SUBGOAL_THEN `~(&d:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[MLPAIR_INT_MATRIX_MUL_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
               RING_MAT2_EQ; INT_DIV_MUL] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    UNDISCH_TAC `~(&d:int = &0)` THEN CONV_TAC INT_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    CONV_TAC INT_RING]);;

let MLPAIR_INTERTWINE_FRICKE = prove
 (`!M s s'.
      ~(M = 0) /\ &M divides s$2$1
      ==> (ring_matrix_mul integer_ring
             (ring_mat2 (&0) (--(&1)) (&M) (&0)) s =
           ring_matrix_mul integer_ring s'
             (ring_mat2 (&0) (--(&1)) (&M) (&0)) <=>
           s' = cohcarrier_fricke_mat M s)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `a':int`; `b':int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
  SUBGOAL_THEN `~(&M:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[MLPAIR_INT_MATRIX_MUL_MAT2; COHCARRIER_FRICKE_MAT_MAT2;
               RING_MAT2_EQ; INT_DIV_MUL] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    UNDISCH_TAC `~(&M:int = &0)` THEN CONV_TAC INT_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    CONV_TAC INT_RING]);;

let MLPAIR_TRACE_CONJ_LOWER = prove
 (`!d s:int^2^2.
      ring_matrix_trace integer_ring (cohcarrier_conj_lower d s) =
      ring_matrix_trace integer_ring s`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
                           RING_MATRIX_TRACE_INTEGER_MAT2]);;

let MLPAIR_TRACE_FRICKE_MAT = prove
 (`!M s:int^2^2.
      ring_matrix_trace integer_ring (cohcarrier_fricke_mat M s) =
      ring_matrix_trace integer_ring s`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; COHCARRIER_FRICKE_MAT_MAT2;
                           RING_MATRIX_TRACE_INTEGER_MAT2] THEN
  REPEAT GEN_TAC THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* The operators as transfers in the form of ML_MANIN_FORM: the              *)
(* corestriction along c from a subgroup h of Gamma_H(M) is the transfer of  *)
(* the function RESTRICTION h (f o c) on h; so T_q, the lower operator and   *)
(* j_d are transfers.                                                        *)
(* ========================================================================= *)

let MLPAIR_CORES_TRANSFER = prove
 (`!M (H:int->bool) h (c:int^2^2->int^2^2) (mo:B group#(R->B->B)) f.
      H subgroup_of unit_group(integer_mod_ring M) /\
      h subgroup_of
      subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)
      ==> cohcarrier_cores M H h c mo f =
          RESTRICTION (cohcarrier_gamma_h M H)
           (\s. group_sum (FST mo)
                 {left_coset
                    (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H)) u h |
                  u | u IN cohcarrier_gamma_h M H}
                 (\xc. RESTRICTION h (\s. f(c s))
                        (group_transfer_element
                          (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) s xc)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_cores; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `xc:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `h:int^2^2->bool`; `s:int^2^2`; `xc:int^2^2->bool`]
   GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MLPAIR_HECKE_T_TRANSFER = prove
 (`!M (H:int->bool) q (mo:B group#(R->B->B)) f.
      H subgroup_of unit_group(integer_mod_ring M)
      ==> cohcarrier_hecke_t M H q mo f =
          RESTRICTION (cohcarrier_gamma_h M H)
           (\s. group_sum (FST mo)
                 {left_coset
                    (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H)) u
                    (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) |
                  u | u IN cohcarrier_gamma_h M H}
                 (\xc. RESTRICTION
                        (cohcarrier_gamma_h M H INTER
                         cohcarrier_gamma0_upper q)
                        (\s. f(cohcarrier_conj_upper q s))
                        (group_transfer_element
                          (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) s xc)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COHCARRIER_HECKE_T_CORES] THEN
  MATCH_MP_TAC MLPAIR_CORES_TRANSFER THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF]);;

let MLPAIR_HECKE_LOWER_TRANSFER = prove
 (`!M (H:int->bool) q (mo:B group#(R->B->B)) f.
      H subgroup_of unit_group(integer_mod_ring M)
      ==> cohcarrier_hecke_lower M H q mo f =
          RESTRICTION (cohcarrier_gamma_h M H)
           (\s. group_sum (FST mo)
                 {left_coset
                    (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H)) u
                    (cohcarrier_gamma_h M H INTER
                     congruence_subgroup_0 (q * M)) |
                  u | u IN cohcarrier_gamma_h M H}
                 (\xc. RESTRICTION
                        (cohcarrier_gamma_h M H INTER
                         congruence_subgroup_0 (q * M))
                        (\s. f(cohcarrier_conj_lower q s))
                        (group_transfer_element
                          (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) s xc)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_hecke_lower] THEN
  MATCH_MP_TAC MLPAIR_CORES_TRANSFER THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF]);;

let MLPAIR_J_DEG_TRANSFER = prove
 (`!M (H:int->bool) M' (H':int->bool) d (mo:B group#(R->B->B)) f.
      cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M')
      ==> cohcarrier_j_deg M H M' H' d mo f =
          RESTRICTION (cohcarrier_gamma_h M H)
           (\s. group_sum (FST mo)
                 {left_coset
                    (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H)) u
                    (IMAGE (cohcarrier_conj_lower d)
                           (cohcarrier_gamma_h M' H')) |
                  u | u IN cohcarrier_gamma_h M H}
                 (\xc. RESTRICTION
                        (IMAGE (cohcarrier_conj_lower d)
                               (cohcarrier_gamma_h M' H'))
                        (\s. f(cohcarrier_conj_upper d s))
                        (group_transfer_element
                          (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) s xc)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COHCARRIER_J_DEG_CORES] THEN
  MATCH_MP_TAC MLPAIR_CORES_TRANSFER THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX]);;

(* ------------------------------------------------------------------------- *)
(* conj_upper q maps Gamma_H(M) INTER Gamma^0(q) into Gamma_H(M) INTER       *)
(* Gamma_0(q M), and conj_lower q maps the second group into the first (the  *)
(* two maps are inverse to each other: COHCARRIER_CONJ_LOWER_CONJ_UPPER,     *)
(* COHCARRIER_CONJ_UPPER_CONJ_LOWER).                                        *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_CONJ_UPPER_IN_LOWER = prove
 (`!M (H:int->bool) q s.
      ~(q = 0) /\
      s IN cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q
      ==> cohcarrier_conj_upper q s IN
          cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IN_INTER; FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
              IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_CONJ_UPPER_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&q:int) divides b`)) THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
      CONV_TAC INT_RING) THEN
  UNDISCH_TAC `(&M:int) divides c` THEN CONV_TAC INTEGER_RULE);;

let MLPAIR_CONJ_LOWER_IN_UPPER = prove
 (`!M (H:int->bool) q s.
      ~(q = 0) /\
      s IN cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)
      ==> cohcarrier_conj_lower q s IN
          cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_INTER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_LOWER_CONJ_LOWER_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`s:int^2^2`,`s:int^2^2`) THEN
  REWRITE_TAC[IN_INTER; FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
              IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&q * &M:int) divides c`)) THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(&q * &M) * t = &q * (&M * t):int` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* THE FORM OVER Z. The lemmas of this section are stated for an arbitrary   *)
(* b with the three properties of ML_MANIN_FORM (they are theorems without   *)
(* hypotheses of the shape "!b. (the body of ML_MANIN_FORM) ==> ..": the     *)
(* body is taken from the theorem ML_MANIN_FORM by mlpair_form_goal).        *)
(* ========================================================================= *)

let mlpair_form_var,mlpair_form_body = dest_exists(concl ML_MANIN_FORM);;

let mlpair_form_goal tm =
  mk_forall(mlpair_form_var,mk_imp(mlpair_form_body,tm));;

(* ------------------------------------------------------------------------- *)
(* The invariance (A3) for a pair of mutually inverse maps c : gm2 -> gm and *)
(* c' : gm -> gm2 that realize the relation a s = s' a as s' = c s.          *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FORM_CONJUGATION = prove
 (mlpair_form_goal
   `!gm gm2 (a:int^2^2) (c:int^2^2->int^2^2) (c':int^2^2->int^2^2)
     x y x2 y2.
      (gm subgroup_of special_linear_group integer_ring /\
       FINITE {left_coset (special_linear_group integer_ring) u gm | u |
               u IN group_carrier(special_linear_group integer_ring)} /\
       ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm) /\
      (gm2 subgroup_of special_linear_group integer_ring /\
       FINITE {left_coset (special_linear_group integer_ring) u gm2 | u |
               u IN group_carrier(special_linear_group integer_ring)} /\
       ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm2) /\
      &0 < ring_matrix_det integer_ring a /\
      (!s. s IN gm2 ==> c s IN gm /\ c'(c s) = s) /\
      (!s'. s' IN gm ==> c' s' IN gm2 /\ c(c' s') = s') /\
      (!s s'. s IN gm2
              ==> (ring_matrix_mul integer_ring a s =
                   ring_matrix_mul integer_ring s' a <=> s' = c s)) /\
      x IN period_parabolic_homs gm (ring_module integer_ring) /\
      y IN period_parabolic_homs gm (ring_module integer_ring) /\
      x2 IN period_parabolic_homs gm2 (ring_module integer_ring) /\
      y2 IN period_parabolic_homs gm2 (ring_module integer_ring) /\
      (!s. s IN gm2 ==> x2 s = x(c s) /\ y2 s = y(c s))
      ==> (b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int)
            gm2 x2 y2 = b gm x y`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "A3" o CONJUNCT2 o CONJUNCT2) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1")
   (CONJUNCTS_THEN2 (LABEL_TAC "f2") (CONJUNCTS_THEN2 (LABEL_TAC "det")
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (CONJUNCTS_THEN2 (LABEL_TAC "iff") (CONJUNCTS_THEN2 (LABEL_TAC "x")
      (CONJUNCTS_THEN2 (LABEL_TAC "y") (CONJUNCTS_THEN2 (LABEL_TAC "x2")
       (CONJUNCTS_THEN2 (LABEL_TAC "y2") (LABEL_TAC "rel"))))))))))) THEN
  USE_THEN "A3" MATCH_MP_TAC THEN EXISTS_TAC `a:int^2^2` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC `(c:int^2^2->int^2^2) s` THEN
    USE_THEN "c1" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(s:int^2^2) IN gm2`)]) THEN
    USE_THEN "iff" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(s:int^2^2) IN gm2`)]);
    X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC `(c':int^2^2->int^2^2) t` THEN
    USE_THEN "c2" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:int^2^2) IN gm`))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "iff" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(c':int^2^2->int^2^2) t IN gm2`)]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "iff" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(s:int^2^2) IN gm2`)]) THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "rel" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* mlpair_mem x gs: the term "x IN period_parabolic_homs gs (ring_module     *)
(* integer_ring)" (for the subgoals of the proofs below).                    *)
(* ------------------------------------------------------------------------- *)

let mlpair_mem x gs =
  vsubst [x,`xv:int^2^2->int`; gs,`gv:int^2^2->bool`]
   `(xv:int^2^2->int) IN
    period_parabolic_homs (gv:int^2^2->bool) (ring_module integer_ring)`;;

(* ------------------------------------------------------------------------- *)
(* The adjoint of T_q is the lower operator:                                 *)
(* T_q is the transfer from Gs = Gamma_H(M) INTER Gamma^0(q) of x o          *)
(* conj_upper q, the lower operator the transfer from Gf = Gamma_H(M) INTER  *)
(* Gamma_0(q M) of y o conj_lower q, and diag(1,q) conjugates Gs to Gf.      *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_HECKE_T_ADJOINT =
  let gm = `cohcarrier_gamma_h M (H:int->bool)`
  and gs = `cohcarrier_gamma_h M (H:int->bool) INTER
            cohcarrier_gamma0_upper q`
  and gf = `cohcarrier_gamma_h M (H:int->bool) INTER
            congruence_subgroup_0 (q * M)`
  and xs = `RESTRICTION
             (cohcarrier_gamma_h M (H:int->bool) INTER
              cohcarrier_gamma0_upper q)
             (\s. (x:int^2^2->int) (cohcarrier_conj_upper q s))`
  and yf = `RESTRICTION
             (cohcarrier_gamma_h M (H:int->bool) INTER
              congruence_subgroup_0 (q * M))
             (\s. (y:int^2^2->int) (cohcarrier_conj_lower q s))`
  and ys = `RESTRICTION
             (cohcarrier_gamma_h M (H:int->bool) INTER
              cohcarrier_gamma0_upper q) (y:int^2^2->int)`
  and xf = `RESTRICTION
             (cohcarrier_gamma_h M (H:int->bool) INTER
              congruence_subgroup_0 (q * M)) (x:int^2^2->int)`
  and zm = `ring_module integer_ring` in
  prove
   (mlpair_form_goal
     `!M (H:int->bool) q x y.
        ~(M = 0) /\ ~(q = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H /\
        x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                   (ring_module integer_ring) /\
        y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                   (ring_module integer_ring)
        ==> (b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int)
              (cohcarrier_gamma_h M H)
              (cohcarrier_hecke_t M H q (ring_module integer_ring) x) y =
            b (cohcarrier_gamma_h M H) x
              (cohcarrier_hecke_lower M H q (ring_module integer_ring) y)`,
    GEN_TAC THEN DISCH_THEN(LABEL_TAC "form") THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`] MLPAIR_FI_GAMMA_H) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fG")] THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `q:num`] MLPAIR_FI_UPPER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fU")] THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `q:num`] MLPAIR_FI_LOWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fL")] THEN
    SUBGOAL_THEN (mlpair_mem xs gs) (LABEL_TAC "xs") THENL
     [MATCH_MP_TAC MLPAIR_PARABOLIC_COMPOSE THEN EXISTS_TAC gm THEN
      ASM_SIMP_TAC[ETA_AX; COHCARRIER_CONJ_UPPER_HOMOMORPHISM;
                   RING_MATRIX_TRACE_COHCARRIER_CONJ_UPPER];
      ALL_TAC] THEN
    SUBGOAL_THEN (mlpair_mem yf gf) (LABEL_TAC "yf") THENL
     [MATCH_MP_TAC MLPAIR_PARABOLIC_COMPOSE THEN EXISTS_TAC gm THEN
      ASM_SIMP_TAC[ETA_AX; COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM;
                   MLPAIR_TRACE_CONJ_LOWER];
      ALL_TAC] THEN
    SUBGOAL_THEN (mlpair_mem ys gs) (LABEL_TAC "ys") THENL
     [MATCH_MP_TAC MLPAIR_PARABOLIC_RESTRICT THEN EXISTS_TAC gm THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN (mlpair_mem xf gf) (LABEL_TAC "xf") THENL
     [MATCH_MP_TAC MLPAIR_PARABOLIC_RESTRICT THEN EXISTS_TAC gm THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `q:num`; zm; `x:int^2^2->int`]
      MLPAIR_HECKE_T_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tq" o SYM)] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `q:num`; zm; `y:int^2^2->int`]
      MLPAIR_HECKE_LOWER_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tl" o SYM)] THEN
    USE_THEN "form" (MP_TAC o ISPECL [gm; gs; xs; `y:int^2^2->int`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "e1")) THEN
    USE_THEN "form" (MP_TAC o ISPECL [gm; gf; yf; `x:int^2^2->int`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "e2")) THEN
    USE_THEN "form" (MP_TAC o SPEC gm o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`cohcarrier_hecke_lower M (H:int->bool) q (ring_module integer_ring)
         (y:int^2^2->int)`; `x:int^2^2->int`] o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "s1")] THEN
    USE_THEN "form" (MP_TAC o SPEC gf o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [yf; xf] o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "s2")] THEN
    USE_THEN "form" (MP_TAC o ISPECL
     [gf; gs; `ring_mat2 (&1:int) (&0) (&0) (&q)`;
      `cohcarrier_conj_upper q`; `cohcarrier_conj_lower q`;
      xf; yf; xs; ys] o MATCH_MP MLPAIR_FORM_CONJUGATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MLPAIR_INT_MATRIX_DET_MAT2; INT_MUL_LID;
                      INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC MLPAIR_CONJ_UPPER_IN_LOWER THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_UPPER THEN
          ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
          SIMP_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM]];
        X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC MLPAIR_CONJ_LOWER_IN_UPPER THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN
          ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`M:num`; `H:int->bool`; `q:num`; `t:int^2^2`]
            COHCARRIER_GAMMA_H_LOWER_DVD_ENTRY) THEN
          ASM_SIMP_TAC[]];
        MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN DISCH_TAC THEN
        MATCH_MP_TAC MLPAIR_INTERTWINE_UPPER THEN ASM_REWRITE_TAC[] THEN
        POP_ASSUM MP_TAC THEN
        SIMP_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM];
        X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&q divides (s:int^2^2)$1$2` ASSUME_TAC THENL
         [POP_ASSUM MP_TAC THEN
          SIMP_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM];
          ALL_TAC] THEN
        MP_TAC(SPECL [`M:num`; `H:int->bool`; `q:num`; `s:int^2^2`]
          MLPAIR_CONJ_UPPER_IN_LOWER) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        MP_TAC(SPECL [`q:num`; `s:int^2^2`]
          COHCARRIER_CONJ_LOWER_CONJ_UPPER) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION]];
      DISCH_THEN(LABEL_TAC "e3")] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution W = cohcarrier_fricke_h1 M H (f |-> f o W_M): it    *)
(* preserves parabolic homomorphisms, W (W x) = x for extensional x, it is   *)
(* additive and homogeneous pointwise; parabolic homomorphisms lie in the    *)
(* carrier H1.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_PARABOLIC_IN_H1 = prove
 (`!(r:R ring) M (H:int->bool) x.
      H subgroup_of unit_group(integer_mod_ring M) /\
      x IN period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module r)
      ==> x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `ring_module (r:R ring)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[MLPAIR_IN_PARABOLIC_HOMS; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MLPAIR_FRICKE_H1_PARABOLIC = prove
 (`!M (H:int->bool) (mo:B group#(R->B->B)) x.
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
      x IN period_parabolic_homs (cohcarrier_gamma_h M H) mo
      ==> cohcarrier_fricke_h1 M H x IN
          period_parabolic_homs (cohcarrier_gamma_h M H) mo`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_fricke_h1] THEN
  MATCH_MP_TAC MLPAIR_PARABOLIC_COMPOSE THEN
  EXISTS_TAC `cohcarrier_gamma_h M (H:int->bool)` THEN
  ASM_SIMP_TAC[ETA_AX; COHCARRIER_GAMMA_H_SUBGROUP;
               MLPAIR_TRACE_FRICKE_MAT] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
  MATCH_MP_TAC COHCARRIER_FRICKE_MAT_AUTOMORPHISM THEN ASM_REWRITE_TAC[]);;

let MLPAIR_FRICKE_H1_INVOLUTION = prove
 (`!M (H:int->bool) (x:int^2^2->B).
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
      x IN EXTENSIONAL (cohcarrier_gamma_h M H)
      ==> cohcarrier_fricke_h1 M H (cohcarrier_fricke_h1 M H x) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `cohcarrier_gamma_h M (H:int->bool)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_fricke_h1; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:int^2^2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[cohcarrier_fricke_h1; RESTRICTION;
               COHCARRIER_FRICKE_MAT_IN_GAMMA_H;
               COHCARRIER_FRICKE_MAT_INVOLUTION]);;

let MLPAIR_FRICKE_H1_ADD = prove
 (`!(r:A ring) M (H:int->bool) x y.
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
      ==> cohcarrier_fricke_h1 M H
            (RESTRICTION (cohcarrier_gamma_h M H)
              (\i. ring_add r (x i) (y i))) =
          RESTRICTION (cohcarrier_gamma_h M H)
            (\i. ring_add r (cohcarrier_fricke_h1 M H x i)
                            (cohcarrier_fricke_h1 M H y i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_fricke_h1; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; COHCARRIER_FRICKE_MAT_IN_GAMMA_H]);;

let MLPAIR_FRICKE_H1_MUL = prove
 (`!(r:A ring) M (H:int->bool) a x.
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
      ==> cohcarrier_fricke_h1 M H
            (RESTRICTION (cohcarrier_gamma_h M H)
              (\i. ring_mul r a (x i))) =
          RESTRICTION (cohcarrier_gamma_h M H)
            (\i. ring_mul r a (cohcarrier_fricke_h1 M H x i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_fricke_h1; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; COHCARRIER_FRICKE_MAT_IN_GAMMA_H]);;

(* ------------------------------------------------------------------------- *)
(* b(W x, W y) = b(x, y): conjugation by (0 -1; M 0).                        *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FRICKE_INVARIANT =
  let gm = `cohcarrier_gamma_h M (H:int->bool)` in
  prove
   (mlpair_form_goal
     `!M (H:int->bool) x y.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H /\
        x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                   (ring_module integer_ring) /\
        y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                   (ring_module integer_ring)
        ==> (b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int)
              (cohcarrier_gamma_h M H)
              (cohcarrier_fricke_h1 M H x) (cohcarrier_fricke_h1 M H y) =
            b (cohcarrier_gamma_h M H) x y`,
    GEN_TAC THEN DISCH_THEN(LABEL_TAC "form") THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`] MLPAIR_FI_GAMMA_H) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fG")] THEN
    SUBGOAL_THEN
     `!s. s IN cohcarrier_gamma_h M (H:int->bool)
          ==> s IN congruence_subgroup_0 M`
    (LABEL_TAC "g0") THENL
     [MESON_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
    USE_THEN "form" (MP_TAC o ISPECL
     [gm; gm; `ring_mat2 (&0:int) (--(&1)) (&M) (&0)`;
      `cohcarrier_fricke_mat M`; `cohcarrier_fricke_mat M`;
      `x:int^2^2->int`; `y:int^2^2->int`;
      `cohcarrier_fricke_h1 M (H:int->bool) (x:int^2^2->int)`;
      `cohcarrier_fricke_h1 M (H:int->bool) (y:int^2^2->int)`] o
      MATCH_MP MLPAIR_FORM_CONJUGATION) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MLPAIR_INT_MATRIX_DET_MAT2;
                  INT_ARITH `&0 * &0 - -- &1 * m:int = m`;
                  INT_OF_NUM_LT] THEN
      ASM_REWRITE_TAC[LT_NZ];
      X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC COHCARRIER_FRICKE_MAT_IN_GAMMA_H THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC COHCARRIER_FRICKE_MAT_INVOLUTION THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "g0" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC COHCARRIER_FRICKE_MAT_IN_GAMMA_H THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC COHCARRIER_FRICKE_MAT_INVOLUTION THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "g0" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN DISCH_TAC THEN
      MATCH_MP_TAC MLPAIR_INTERTWINE_FRICKE THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "g0" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(s:int^2^2) IN cohcarrier_gamma_h M H`))) THEN
      SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
      MATCH_MP_TAC MLPAIR_FRICKE_H1_PARABOLIC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLPAIR_FRICKE_H1_PARABOLIC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[cohcarrier_fricke_h1; RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* i_d preserves parabolic homomorphisms; j_d is adjoint to i_d: j_d is the  *)
(* transfer from D = conj_lower d (Gamma_H'(M')) of y o conj_upper d, and    *)
(* diag(d,1) conjugates Gamma_H'(M') to D.                                   *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_I_DEG_PARABOLIC = prove
 (`!M M' (H:int->bool) (H':int->bool) d (mo:B group#(R->B->B)) x.
      cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M') /\
      x IN period_parabolic_homs (cohcarrier_gamma_h M H) mo
      ==> cohcarrier_i_deg M' H' d x IN
          period_parabolic_homs (cohcarrier_gamma_h M' H') mo`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_i_deg; o_DEF] THEN
  MATCH_MP_TAC MLPAIR_PARABOLIC_COMPOSE THEN
  EXISTS_TAC `cohcarrier_gamma_h M (H:int->bool)` THEN
  ASM_SIMP_TAC[ETA_AX; COHCARRIER_GAMMA_H_SUBGROUP;
               MLPAIR_TRACE_CONJ_LOWER] THEN
  MATCH_MP_TAC COHCARRIER_IOTA_DEG_HOMOMORPHISM THEN ASM_REWRITE_TAC[]);;

let MLPAIR_DEG_ADJOINT =
  let gm = `cohcarrier_gamma_h M (H:int->bool)`
  and gm' = `cohcarrier_gamma_h M' (H':int->bool)`
  and dd = `IMAGE (cohcarrier_conj_lower d)
                  (cohcarrier_gamma_h M' (H':int->bool))`
  and yd = `RESTRICTION
             (IMAGE (cohcarrier_conj_lower d)
                    (cohcarrier_gamma_h M' (H':int->bool)))
             (\s. (y:int^2^2->int) (cohcarrier_conj_upper d s))`
  and xd = `RESTRICTION
             (IMAGE (cohcarrier_conj_lower d)
                    (cohcarrier_gamma_h M' (H':int->bool)))
             (x:int^2^2->int)`
  and ix = `cohcarrier_i_deg M' (H':int->bool) d (x:int^2^2->int)`
  and zm = `ring_module integer_ring` in
  prove
   (mlpair_form_goal
     `!M M' (H:int->bool) (H':int->bool) d x y.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M' H' /\
        x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                   (ring_module integer_ring) /\
        y IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                   (ring_module integer_ring)
        ==> (b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int)
              (cohcarrier_gamma_h M H)
              (cohcarrier_j_deg M H M' H' d (ring_module integer_ring) y)
              x =
            b (cohcarrier_gamma_h M' H') y (cohcarrier_i_deg M' H' d x)`,
    GEN_TAC THEN DISCH_THEN(LABEL_TAC "form") THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
      MLPAIR_LEVEL_LE_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`] MLPAIR_FI_GAMMA_H) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fG")] THEN
    MP_TAC(SPECL [`M':num`; `H':int->bool`] MLPAIR_FI_GAMMA_H) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fG'")] THEN
    MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
      MLPAIR_FI_DEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fD") (LABEL_TAC "dsub"))] THEN
    SUBGOAL_THEN
     `!s. s IN cohcarrier_gamma_h M' (H':int->bool) ==> &d divides s$2$1`
    (LABEL_TAC "dv") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
      MAP_EVERY EXISTS_TAC
       [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN cohcarrier_gamma_h M' (H':int->bool)
          ==> cohcarrier_conj_upper d (cohcarrier_conj_lower d s) = s`
    (LABEL_TAC "ul") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "dv" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (mlpair_mem yd dd) (LABEL_TAC "yd") THENL
     [MATCH_MP_TAC MLPAIR_PARABOLIC_COMPOSE THEN EXISTS_TAC gm' THEN
      ASM_SIMP_TAC[ETA_AX; RING_MATRIX_TRACE_COHCARRIER_CONJ_UPPER] THEN
      MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mlpair_mem xd dd) (LABEL_TAC "xd") THENL
     [MATCH_MP_TAC MLPAIR_PARABOLIC_RESTRICT THEN EXISTS_TAC gm THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mlpair_mem ix gm') (LABEL_TAC "ix") THENL
     [MATCH_MP_TAC MLPAIR_I_DEG_PARABOLIC THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `M':num`; `H':int->bool`;
                   `d:num`; zm; `y:int^2^2->int`] MLPAIR_J_DEG_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tj" o SYM)] THEN
    USE_THEN "form" (MP_TAC o ISPECL [gm; dd; yd; `x:int^2^2->int`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "e1")) THEN
    USE_THEN "form" (MP_TAC o ISPECL
     [dd; gm'; `ring_mat2 (&d:int) (&0) (&0) (&1)`;
      `cohcarrier_conj_lower d`; `cohcarrier_conj_upper d`;
      yd; xd; `y:int^2^2->int`; ix] o
      MATCH_MP MLPAIR_FORM_CONJUGATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MLPAIR_INT_MATRIX_DET_MAT2; INT_MUL_RID;
                      INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "ul" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `s:int^2^2` THEN
        DISCH_TAC THEN
        USE_THEN "ul" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(s:int^2^2) IN cohcarrier_gamma_h M' H'`)]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN DISCH_TAC THEN
        MATCH_MP_TAC MLPAIR_INTERTWINE_LOWER THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "dv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `cohcarrier_conj_lower d s IN
          IMAGE (cohcarrier_conj_lower d)
                (cohcarrier_gamma_h M' (H':int->bool))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        USE_THEN "ul" (fun th -> ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:int^2^2) IN cohcarrier_gamma_h M' H'`))) THEN
        ASM_REWRITE_TAC[cohcarrier_i_deg; RESTRICTION; o_THM]];
      DISCH_THEN(LABEL_TAC "e2")] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* i_d' o W_M = W_M' o i_d for d d' = M' DIV M: the matrices W_M diag(d',1)  *)
(* and diag(d,1) W_M' differ by the scalar d.                                *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_INT_DIV_EQ = prove
 (`!m n p:int. ~(m = &0) /\ p = m * n ==> p div m = n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_DIV_MUL]);;

let MLPAIR_FRICKE_CONJ_LOWER = prove
 (`!M d d' s.
      ~(M = 0) /\ ~(d = 0) /\ ~(d' = 0) /\ &((d * d') * M) divides s$2$1
      ==> cohcarrier_fricke_mat M (cohcarrier_conj_lower d' s) =
          cohcarrier_conj_lower d (cohcarrier_fricke_mat ((d * d') * M) s)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              COHCARRIER_CONJ_LOWER_MAT2; COHCARRIER_FRICKE_MAT_MAT2;
              GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])))) THEN
  SUBGOAL_THEN `~(&M:int = &0) /\ ~(&d:int = &0) /\ ~(&d':int = &0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(((&d * &d') * &M) * k) div &d' = &M * (&d * k):int /\
    (&M * (&d * k)) div &M = &d * k:int /\
    (((&d * &d') * &M) * k) div ((&d * &d') * &M) = k:int /\
    (--(((&d * &d') * &M) * b)) div &d = --(&d' * (&M * b)):int`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MLPAIR_INT_DIV_EQ THEN
    ASM_REWRITE_TAC[INT_ENTIRE] THEN CONV_TAC INT_RING;
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
    CONV_TAC INT_RING]);;

let MLPAIR_I_DEG_FRICKE = prove
 (`!M M' (H:int->bool) (H':int->bool) d d' (f:int^2^2->B).
      cohcarrier_level_le M M' H H' d /\
      cohcarrier_level_le M M' H H' d' /\
      ~(M' = 0) /\ ~(d = 0) /\ ~(d' = 0) /\ d * d' = M' DIV M /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M')
      ==> cohcarrier_i_deg M' H' d' (cohcarrier_fricke_h1 M H f) =
          cohcarrier_fricke_h1 M' H' (cohcarrier_i_deg M' H' d f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
    MLPAIR_LEVEL_LE_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `M' = (d * d') * M` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `d * d' = M' DIV M` THEN
    UNDISCH_TAC `cohcarrier_level_le M M' (H:int->bool) (H':int->bool) d`
    THEN REWRITE_TAC[cohcarrier_level_le; DIVIDES_DIV_MULT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_i_deg; cohcarrier_fricke_h1; RESTRICTION_EXTENSION;
              o_THM] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower d' s IN cohcarrier_gamma_h M (H:int->bool) /\
    cohcarrier_fricke_mat ((d * d') * M) s IN
    cohcarrier_gamma_h ((d * d') * M) (H':int->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
      MAP_EVERY EXISTS_TAC [`(d * d') * M`; `H':int->bool`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_FRICKE_MAT_IN_GAMMA_H THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MLPAIR_FRICKE_CONJ_LOWER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(d * d') * M`; `H':int->bool`]
    COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
  REWRITE_TAC[SUBSET; congruence_subgroup_0; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `s:int^2^2`) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Functionals on the integer valued parabolic homomorphisms: composition    *)
(* with the Fricke involution, the negative; the lower operator and T_q      *)
(* under the Fricke involution (from COHCARRIER_FRICKE_H1_HECKE_LOWER):      *)
(* T_q' (W y) = W (T_q y).                                                   *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_FRICKE_H1_FUNCTIONAL = prove
 (`!M (H:int->bool) (f:(int^2^2->int)->int).
      ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
      module_homomorphism integer_ring
        ((subgroup_generated
           (FST(product_module (cohcarrier_gamma_h M H)
                 (\s:int^2^2. ring_module integer_ring)))
           (period_parabolic_homs (cohcarrier_gamma_h M H)
                                  (ring_module integer_ring)),
          SND(product_module (cohcarrier_gamma_h M H)
                (\s:int^2^2. ring_module integer_ring))),
         ring_module integer_ring) f
      ==> module_homomorphism integer_ring
            ((subgroup_generated
               (FST(product_module (cohcarrier_gamma_h M H)
                     (\s:int^2^2. ring_module integer_ring)))
               (period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module integer_ring)),
              SND(product_module (cohcarrier_gamma_h M H)
                    (\s:int^2^2. ring_module integer_ring))),
             ring_module integer_ring)
            (\y. f(cohcarrier_fricke_h1 M H y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hom"))) THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`]
    MLPAIR_PARABOLIC_HOMS_SUBMODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sub")] THEN
  USE_THEN "sub" (fun sub ->
    USE_THEN "hom" (MLPAIR_HOMOMORPHISM_TAC "" sub)) THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP MLPAIR_FUNCTION_MODULE_HOMOMORPHISM th]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[INTEGER_RING; IN_UNIV];
    MAP_EVERY X_GEN_TAC [`y:int^2^2->int`; `y':int^2^2->int`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`;
                   `y:int^2^2->int`; `y':int^2^2->int`]
      MLPAIR_FRICKE_H1_ADD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "Ha" MATCH_MP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC MLPAIR_FRICKE_H1_PARABOLIC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:int`; `y:int^2^2->int`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`; `a:int`;
                   `y:int^2^2->int`] MLPAIR_FRICKE_H1_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "Hm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLPAIR_FRICKE_H1_PARABOLIC THEN ASM_REWRITE_TAC[]]);;

let MLPAIR_NEG_FUNCTIONAL = prove
 (`!(k:K->bool) W (f:(K->int)->int).
      submodule integer_ring
        (product_module k (\i:K. ring_module integer_ring)) W /\
      module_homomorphism integer_ring
        ((subgroup_generated
           (FST(product_module k (\i:K. ring_module integer_ring))) W,
          SND(product_module k (\i:K. ring_module integer_ring))),
         ring_module integer_ring) f
      ==> module_homomorphism integer_ring
            ((subgroup_generated
               (FST(product_module k (\i:K. ring_module integer_ring))) W,
              SND(product_module k (\i:K. ring_module integer_ring))),
             ring_module integer_ring) (\x. --(f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") MP_TAC) THEN
  USE_THEN "sub" (fun th ->
    REWRITE_TAC[MATCH_MP MLPAIR_FUNCTION_MODULE_HOMOMORPHISM th]) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC INT_RING);;

let MLPAIR_FRICKE_H1_HECKE_T = prove
 (`!(r:R ring) M (H:int->bool) q y.
      ~(M = 0) /\ ~(q = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      y IN period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module r)
      ==> cohcarrier_hecke_lower M H q (ring_module r)
            (cohcarrier_fricke_h1 M H y) =
          cohcarrier_fricke_h1 M H
            (cohcarrier_hecke_t M H q (ring_module r) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_fricke_h1 M H (y:int^2^2->R) IN
    period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLPAIR_FRICKE_H1_PARABOLIC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `q:num`;
    `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
    `cohcarrier_fricke_h1 M H (y:int^2^2->R)`]
   COHCARRIER_FRICKE_H1_HECKE_LOWER) THEN
  REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLPAIR_PARABOLIC_IN_H1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_fricke_h1 M H (cohcarrier_fricke_h1 M H (y:int^2^2->R)) = y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLPAIR_FRICKE_H1_INVOLUTION THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(y:int^2^2->R) IN
      period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module r)` THEN
    SIMP_TAC[MLPAIR_IN_PARABOLIC_HOMS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `cohcarrier_fricke_h1 M (H:int->bool):(int^2^2->R)->(int^2^2->R)`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MLPAIR_FRICKE_H1_INVOLUTION THEN
  ASM_REWRITE_TAC[cohcarrier_hecke_lower; cohcarrier_cores;
                  RESTRICTION_IN_EXTENSIONAL]);;

(* ========================================================================= *)
(* The operators T_q, i_d, j_d on the parabolic homomorphisms with values    *)
(* in a ring r: they preserve parabolic homomorphisms, they are additive     *)
(* and homogeneous for the pointwise operations (from the module             *)
(* homomorphisms on H1), and they commute with the cast from the             *)
(* integers.                                                                 *)
(* ========================================================================= *)

let MLPAIR_H1_RING_MODULE_OPS = prove
 (`!(r:R ring) M (H:int->bool).
      group_mul(FST(cohcarrier_h1 M H (ring_module r))) =
      (\x y. RESTRICTION (cohcarrier_gamma_h M H)
               (\i. ring_add r (x i) (y i))) /\
      SND(cohcarrier_h1 M H (ring_module r)) =
      (\a x. RESTRICTION (cohcarrier_gamma_h M H) (\i. ring_mul r a (x i)))`,
  REWRITE_TAC[ring_module; COHCARRIER_H1_OPS; RING_ADDITIVE_GROUP]);;

let MLPAIR_H1_LINEAR = prove
 (`!(r:R ring) M (H:int->bool) M' (H':int->bool)
    (t:(int^2^2->R)->(int^2^2->R)).
      H subgroup_of unit_group(integer_mod_ring M) /\
      module_homomorphism r
        (cohcarrier_h1 M H (ring_module r),
         cohcarrier_h1 M' H' (ring_module r)) t
      ==> (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r) /\
                 y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r)
                 ==> t(RESTRICTION (cohcarrier_gamma_h M H)
                        (\i. ring_add r (x i) (y i))) =
                     RESTRICTION (cohcarrier_gamma_h M' H')
                       (\i. ring_add r (t x i) (t y i))) /\
          (!a x. a IN ring_carrier r /\
                 x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r)
                 ==> t(RESTRICTION (cohcarrier_gamma_h M H)
                        (\i. ring_mul r a (x i))) =
                     RESTRICTION (cohcarrier_gamma_h M' H')
                       (\i. ring_mul r a (t x i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
                           MLPAIR_H1_RING_MODULE_OPS])) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (LABEL_TAC "add" o CONJUNCT2) (LABEL_TAC "mul")) THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [USE_THEN "add" MATCH_MP_TAC; USE_THEN "mul" MATCH_MP_TAC] THEN
  ASM_SIMP_TAC[MLPAIR_PARABOLIC_IN_H1]);;

let MLPAIR_HECKE_T_LINEAR = prove
 (`!(r:R ring) M (H:int->bool) q.
      ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
      ==> (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                          (ring_module r)
               ==> cohcarrier_hecke_t M H q (ring_module r) x IN
                   period_parabolic_homs (cohcarrier_gamma_h M H)
                                         (ring_module r)) /\
          (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r) /\
                 y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r)
                 ==> cohcarrier_hecke_t M H q (ring_module r)
                       (RESTRICTION (cohcarrier_gamma_h M H)
                         (\i. ring_add r (x i) (y i))) =
                     RESTRICTION (cohcarrier_gamma_h M H)
                       (\i. ring_add r
                             (cohcarrier_hecke_t M H q (ring_module r) x i)
                             (cohcarrier_hecke_t M H q (ring_module r) y i)))
          /\
          (!a x. a IN ring_carrier r /\
                 x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r)
                 ==> cohcarrier_hecke_t M H q (ring_module r)
                       (RESTRICTION (cohcarrier_gamma_h M H)
                         (\i. ring_mul r a (x i))) =
                     RESTRICTION (cohcarrier_gamma_h M H)
                       (\i. ring_mul r a
                             (cohcarrier_hecke_t M H q (ring_module r) x i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `M:num`; `H:int->bool`; `q:num`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
      `x:int^2^2->R`] COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `M:num`; `H:int->bool`;
    `cohcarrier_hecke_t M (H:int->bool) q (ring_module(r:R ring))`]
   MLPAIR_H1_LINEAR) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `q:num`;
    `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`]
   COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]);;

let MLPAIR_I_DEG_LINEAR = prove
 (`!(r:R ring) M M' (H:int->bool) (H':int->bool) d.
      cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M')
      ==> (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                          (ring_module r)
               ==> cohcarrier_i_deg M' H' d x IN
                   period_parabolic_homs (cohcarrier_gamma_h M' H')
                                         (ring_module r)) /\
          (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r) /\
                 y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r)
                 ==> cohcarrier_i_deg M' H' d
                       (RESTRICTION (cohcarrier_gamma_h M H)
                         (\i. ring_add r (x i) (y i))) =
                     RESTRICTION (cohcarrier_gamma_h M' H')
                       (\i. ring_add r (cohcarrier_i_deg M' H' d x i)
                                       (cohcarrier_i_deg M' H' d y i))) /\
          (!a x. a IN ring_carrier r /\
                 x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module r)
                 ==> cohcarrier_i_deg M' H' d
                       (RESTRICTION (cohcarrier_gamma_h M H)
                         (\i. ring_mul r a (x i))) =
                     RESTRICTION (cohcarrier_gamma_h M' H')
                       (\i. ring_mul r a (cohcarrier_i_deg M' H' d x i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLPAIR_I_DEG_PARABOLIC THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `M':num`; `H':int->bool`;
    `cohcarrier_i_deg M' (H':int->bool) d:(int^2^2->R)->(int^2^2->R)`]
   MLPAIR_H1_LINEAR) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`;
    `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`]
   COHCARRIER_I_DEG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]);;

let MLPAIR_J_DEG_LINEAR = prove
 (`!(r:R ring) M (H:int->bool) M' (H':int->bool) d.
      cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M')
      ==> (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                          (ring_module r)
               ==> cohcarrier_j_deg M H M' H' d (ring_module r) x IN
                   period_parabolic_homs (cohcarrier_gamma_h M H)
                                         (ring_module r)) /\
          (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                            (ring_module r) /\
                 y IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                            (ring_module r)
                 ==> cohcarrier_j_deg M H M' H' d (ring_module r)
                       (RESTRICTION (cohcarrier_gamma_h M' H')
                         (\i. ring_add r (x i) (y i))) =
                     RESTRICTION (cohcarrier_gamma_h M H)
                       (\i. ring_add r
                         (cohcarrier_j_deg M H M' H' d (ring_module r) x i)
                         (cohcarrier_j_deg M H M' H' d (ring_module r) y i)))
          /\
          (!a x. a IN ring_carrier r /\
                 x IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                            (ring_module r)
                 ==> cohcarrier_j_deg M H M' H' d (ring_module r)
                       (RESTRICTION (cohcarrier_gamma_h M' H')
                         (\i. ring_mul r a (x i))) =
                     RESTRICTION (cohcarrier_gamma_h M H)
                       (\i. ring_mul r a
                         (cohcarrier_j_deg M H M' H' d (ring_module r) x i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `M:num`; `H:int->bool`; `M':num`; `H':int->bool`; `d:num`;
      `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`;
      `x:int^2^2->R`] COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M':num`; `H':int->bool`; `M:num`; `H:int->bool`;
    `cohcarrier_j_deg M (H:int->bool) M' (H':int->bool) d
       (ring_module(r:R ring))`]
   MLPAIR_H1_LINEAR) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `M':num`; `H':int->bool`; `d:num`;
    `FST(ring_module(r:R ring))`; `SND(ring_module(r:R ring))`]
   COHCARRIER_J_DEG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* T_q, i_d and j_d commute with the cast from the integers (for T_q and     *)
(* j_d: COHCARRIER_HECKE_T_COMP_COEFF, COHCARRIER_J_DEG_COMP_COEFF with      *)
(* the additive homomorphism ring_of_int l).                                 *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_HECKE_T_CAST = prove
 (`!(l:R ring) M (H:int->bool) q (x:int^2^2->int).
      ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
      ==> cohcarrier_hecke_t M H q (ring_module l)
            (RESTRICTION (cohcarrier_gamma_h M H)
              (\s. ring_of_int l (x s))) =
          RESTRICTION (cohcarrier_gamma_h M H)
            (\s. ring_of_int l
                  (cohcarrier_hecke_t M H q (ring_module integer_ring) x s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `H:int->bool`; `q:num`; `ring_module integer_ring`;
    `ring_module(l:R ring)`; `ring_of_int(l:R ring)`; `x:int^2^2->int`]
   COHCARRIER_HECKE_T_COMP_COEFF) THEN
  ASM_SIMP_TAC[RING_MODULE_FST_SND; ABELIAN_RING_ADDITIVE_GROUP;
               GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
               RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_ADDITIVE_GROUP;
               INTEGER_RING; IN_UNIV; o_DEF]);;

let MLPAIR_I_DEG_CAST = prove
 (`!(l:R ring) M M' (H:int->bool) (H':int->bool) d (x:int^2^2->int).
      cohcarrier_level_le M M' H H' d /\ ~(d = 0)
      ==> cohcarrier_i_deg M' H' d
            (RESTRICTION (cohcarrier_gamma_h M H)
              (\s. ring_of_int l (x s))) =
          RESTRICTION (cohcarrier_gamma_h M' H')
            (\s. ring_of_int l (cohcarrier_i_deg M' H' d x s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_i_deg; RESTRICTION_EXTENSION; o_THM] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower d s IN cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC [`M':num`; `H':int->bool`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RESTRICTION; o_THM]]);;

let MLPAIR_J_DEG_CAST = prove
 (`!(l:R ring) M (H:int->bool) M' (H':int->bool) d (y:int^2^2->int).
      cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M') /\
      y IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                 (ring_module integer_ring)
      ==> cohcarrier_j_deg M H M' H' d (ring_module l)
            (RESTRICTION (cohcarrier_gamma_h M' H')
              (\s. ring_of_int l (y s))) =
          RESTRICTION (cohcarrier_gamma_h M H)
            (\s. ring_of_int l
                  (cohcarrier_j_deg M H M' H' d
                     (ring_module integer_ring) y s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `H:int->bool`; `M':num`; `H':int->bool`; `d:num`;
    `ring_additive_group integer_ring`; `ring_mul integer_ring`;
    `ring_additive_group(l:R ring)`; `ring_mul(l:R ring)`;
    `ring_of_int(l:R ring)`; `y:int^2^2->int`]
   COHCARRIER_J_DEG_COMP_COEFF) THEN
  REWRITE_TAC[GSYM ring_module] THEN
  ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP;
               GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
               RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
               MLPAIR_PARABOLIC_IN_H1; o_DEF]);;

(* ========================================================================= *)
(* BASE CHANGE. An integral domain l of characteristic 0 is additively       *)
(* torsion-free, and so is its prime subring subring_generated l {} (the     *)
(* image of ring_of_int l), in which sums are the sums of l.                 *)
(* ========================================================================= *)

let MLPAIR_TORSION_FREE = prove
 (`!(l:R ring).
      integral_domain l /\ ring_char l = 0
      ==> !m x. ~(m = 0) /\ x IN ring_carrier l /\
                ring_mul l (ring_of_num l m) x = ring_0 l
                ==> x = ring_0 l`,
  GEN_TAC THEN REWRITE_TAC[RING_CHAR_EQ_0] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:R ring`; `ring_of_num (l:R ring) m`; `x:R`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let MLPAIR_RING_SUM_PRIME_SUBRING = prove
 (`!(l:R ring) (k:K->bool) (a:K->int) (y:K->int).
      ring_sum (subring_generated l {}) k
        (\i. ring_mul l (ring_of_int l (a i)) (ring_of_int l (y i))) =
      ring_sum l k
        (\i. ring_mul l (ring_of_int l (a i)) (ring_of_int l (y i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; RING_CARRIER_SUBRING_GENERATED_EMPTY;
              IN_UNIV; GSYM RING_OF_INT_MUL] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The basis of EXISTS_BASIS_PERIOD_PARABOLIC_HOMS_TORSION_FREE (integer     *)
(* valued parabolic homomorphisms e i whose casts have unique coordinates    *)
(* over every torsion-free ring of the type of l) is a basis over the        *)
(* integers too: the coordinates of the cast of x over the prime subring     *)
(* are casts of integers, and they are unique since they are unique over l.  *)
(* The conclusions are in the form of the first section.                     *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_INT_COORDINATES = prove
 (`!(l:R ring) (gm:int^2^2->bool) n (e:num->int^2^2->int).
      integral_domain l /\ ring_char l = 0 /\
      gm subgroup_of special_linear_group integer_ring /\
      (!(r:R ring).
          (!m x. ~(m = 0) /\ x IN ring_carrier r /\
                 ring_mul r (ring_of_num r m) x = ring_0 r
                 ==> x = ring_0 r)
          ==> (!i. i < n
                   ==> RESTRICTION gm (\s. ring_of_int r (e i s)) IN
                       period_parabolic_homs gm (ring_module r)) /\
              !f. f IN period_parabolic_homs gm (ring_module r)
                  ==> ?!c. (!i. n <= i ==> c i = ring_0 r) /\
                           (!i. c i IN ring_carrier r) /\
                           f = RESTRICTION gm
                                (\s. ring_sum r {i | i < n}
                                      (\i. ring_mul r (c i)
                                            (ring_of_int r (e i s)))))
      ==> (!x. x IN period_parabolic_homs gm (ring_module integer_ring)
               ==> ?!c. (!i. n <= i ==> c i = ring_0 integer_ring) /\
                        (!i. c i IN ring_carrier integer_ring) /\
                        x = RESTRICTION gm
                             (\t. ring_sum integer_ring {i | i < n}
                                    (\i. ring_mul integer_ring (c i)
                                                               (e i t)))) /\
          (!i. i < n
               ==> RESTRICTION gm (\s. ring_of_int l (e i s)) IN
                   period_parabolic_homs gm (ring_module l)) /\
          (!f. f IN period_parabolic_homs gm (ring_module l)
               ==> ?!c. (!i. n <= i ==> c i = ring_0 l) /\
                        (!i. c i IN ring_carrier l) /\
                        f = RESTRICTION gm
                             (\t. ring_sum l {i | i < n}
                                    (\i. ring_mul l (c i)
                                          (RESTRICTION gm
                                            (\s. ring_of_int l (e i s))
                                            t))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tf")))) THEN
  USE_THEN "tf" (MP_TAC o SPEC `l:R ring`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MLPAIR_TORSION_FREE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "el") (LABEL_TAC "cl")) THEN
  USE_THEN "tf" (MP_TAC o SPEC `subring_generated (l:R ring) {}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MLPAIR_TORSION_FREE THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                 RING_CHAR_SUBRING_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "cs" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!(a:num->int) (y:num->int).
        ring_of_int (l:R ring)
          (ring_sum integer_ring {i | i < n}
             (\i. ring_mul integer_ring (a i) (y i))) =
        ring_sum l {i | i < n}
          (\i. ring_mul l (ring_of_int l (a i)) (ring_of_int l (y i)))`
  (LABEL_TAC "hs") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_SUM_MUL THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_NUMSEG_LT;
                INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:int^2^2->int` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!a:num->int.
         (!i. n <= i ==> a i = ring_0 integer_ring) /\
         x = RESTRICTION gm
              (\t. ring_sum integer_ring {i | i < n}
                     (\i. ring_mul integer_ring (a i)
                                   ((e:num->int^2^2->int) i t)))
         ==> (!i. n <= i ==> ring_of_int (l:R ring) (a i) = ring_0 l) /\
             (!i. ring_of_int l (a i) IN ring_carrier l) /\
             RESTRICTION gm (\s. ring_of_int l (x s)) =
             RESTRICTION gm
              (\s. ring_sum l {i | i < n}
                     (\i. ring_mul l (ring_of_int l (a i))
                                     (ring_of_int l (e i s))))`
    (LABEL_TAC "up") THENL
     [GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      REWRITE_TAC[RING_OF_INT] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[INTEGER_RING; RING_OF_INT_0];
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `s:int^2^2` THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        USE_THEN "hs" (fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (l:R ring) {}`; `gm:int^2^2->bool`;
                     `x:int^2^2->int`] MLPAIR_PARABOLIC_CAST) THEN
      ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN DISCH_TAC THEN
      USE_THEN "cs" (MP_TAC o SPEC
       `RESTRICTION gm (\s:int^2^2. ring_of_int (l:R ring) (x s))`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->R`
        (CONJUNCTS_THEN2 (LABEL_TAC "c0")
          (CONJUNCTS_THEN2 (LABEL_TAC "c1")
            (LABEL_TAC "c2" o REWRITE_RULE[RESTRICTION_EXTENSION]))) o
        CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
      USE_THEN "c1" (X_CHOOSE_THEN `a:num->int` (LABEL_TAC "ca") o
        REWRITE_RULE[RING_CARRIER_SUBRING_GENERATED_EMPTY; IN_ELIM_THM;
                     IN_UNIV; SKOLEM_THM]) THEN
      EXISTS_TAC `a:num->int` THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[INTEGER_RING] THEN
        MP_TAC(ISPECL [`l:R ring`; `(a:num->int) i`; `&0:int`]
          RING_OF_INT_EQ_CHAR_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "ca" (fun th -> REWRITE_TAC[GSYM th; RING_OF_INT_0]) THEN
        USE_THEN "c0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[INTEGER_RING; IN_UNIV];
        MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `gm:int^2^2->bool` THEN
        REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
         [UNDISCH_TAC
           `(x:int^2^2->int) IN
            period_parabolic_homs gm (ring_module integer_ring)` THEN
          SIMP_TAC[MLPAIR_IN_PARABOLIC_HOMS];
          ALL_TAC] THEN
        X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        MP_TAC(ISPECL
         [`l:R ring`; `(x:int^2^2->int) t`;
          `ring_sum integer_ring {i | i < n}
             (\i. ring_mul integer_ring ((a:num->int) i)
                                        ((e:num->int^2^2->int) i t))`]
         RING_OF_INT_EQ_CHAR_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "hs" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "c2" (MP_TAC o SPEC `t:int^2^2`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "ca" (fun th ->
          REWRITE_TAC[th; MLPAIR_RING_SUM_PRIME_SUBRING])];
      MAP_EVERY X_GEN_TAC [`a1:num->int`; `a2:num->int`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "s1")
         (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "x1")))
       (CONJUNCTS_THEN2 (LABEL_TAC "s2")
         (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "x2")))) THEN
      USE_THEN "cl" (MP_TAC o SPEC
       `RESTRICTION gm (\s:int^2^2. ring_of_int (l:R ring) (x s))`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC MLPAIR_PARABOLIC_CAST THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`\i:num. ring_of_int (l:R ring) (a1 i)`;
        `\i:num. ring_of_int (l:R ring) (a2 i)`] o
        CONJUNCT2 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "up" (MATCH_MP_TAC o SPEC `a1:num->int`) THEN
          CONJ_TAC THENL
           [USE_THEN "s1" ACCEPT_TAC; USE_THEN "x1" ACCEPT_TAC];
          USE_THEN "up" (MATCH_MP_TAC o SPEC `a2:num->int`) THEN
          CONJ_TAC THENL
           [USE_THEN "s2" ACCEPT_TAC; USE_THEN "x2" ACCEPT_TAC]];
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[FUN_EQ_THM; MATCH_MP RING_OF_INT_EQ_CHAR_0 th])]];
    USE_THEN "el" ACCEPT_TAC;
    X_GEN_TAC `f:int^2^2->R` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!c:num->R.
         RESTRICTION gm
          (\t. ring_sum l {i | i < n}
                 (\i. ring_mul l (c i)
                       (RESTRICTION gm
                         (\s. ring_of_int (l:R ring)
                               ((e:num->int^2^2->int) i s)) t))) =
         RESTRICTION gm
          (\s. ring_sum l {i | i < n}
                 (\i. ring_mul l (c i) (ring_of_int l (e i s))))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      USE_THEN "cl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Dual families over the integers. If every linear functional on WZ is      *)
(* bzf x for some x in WZ and bzf is antisymmetric, then a basis e in        *)
(* coordinates has a left dual family z and a right dual family w (the       *)
(* representing elements of the coordinate functionals and their negatives). *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_DUAL_FAMILIES_INT = prove
 (`!(k:K->bool) WZ n (e:num->K->int) (bzf:(K->int)->(K->int)->int).
      submodule integer_ring
        (product_module k (\i:K. ring_module integer_ring)) WZ /\
      (!i. i < n ==> e i IN WZ) /\
      (!x. x IN WZ
           ==> ?!c. (!i. n <= i ==> c i = ring_0 integer_ring) /\
                    (!i. c i IN ring_carrier integer_ring) /\
                    x = RESTRICTION k
                         (\t. ring_sum integer_ring {i | i < n}
                                (\i. ring_mul integer_ring (c i) (e i t)))) /\
      (!x y. x IN WZ /\ y IN WZ ==> bzf y x = --(bzf x y)) /\
      (!f. module_homomorphism integer_ring
             ((subgroup_generated
                (FST(product_module k (\i:K. ring_module integer_ring))) WZ,
               SND(product_module k (\i:K. ring_module integer_ring))),
              ring_module integer_ring) f
           ==> ?x. x IN WZ /\ !y. y IN WZ ==> f y = bzf x y)
      ==> ?(z:num->K->int) (w:num->K->int).
            (!j. j < n ==> z j IN WZ /\ w j IN WZ) /\
            (!i j. i < n /\ j < n
                   ==> bzf (z i) (e j) = (if i = j then &1 else &0)) /\
            (!i j. i < n /\ j < n
                   ==> bzf (e i) (w j) = (if i = j then &1 else &0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "bas") (CONJUNCTS_THEN2 (LABEL_TAC "crd")
    (CONJUNCTS_THEN2 (LABEL_TAC "anti") (LABEL_TAC "rep"))))) THEN
  MP_TAC(ISPECL [`integer_ring`; `k:K->bool`; `WZ:(K->int)->bool`; `n:num`;
                 `e:num->K->int`] MLPAIR_COORDINATES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "sub" ACCEPT_TAC; USE_THEN "bas" ACCEPT_TAC;
      USE_THEN "crd" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `co:(K->int)->num->int`
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC)
        (CONJUNCTS_THEN2 (LABEL_TAC "fl") (LABEL_TAC "fv")))))) THEN
  SUBGOAL_THEN
   `!m. ?z:K->int.
        z IN WZ /\
        !j. j < n
            ==> (bzf:(K->int)->(K->int)->int) z ((e:num->K->int) j) =
                (if m = j then &1 else &0)`
  (X_CHOOSE_THEN `z:num->K->int` (LABEL_TAC "z") o
   REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `m:num` THEN
    USE_THEN "rep" (MP_TAC o SPEC
     `\x:K->int. ring_sum integer_ring {i | i < n}
         (\i. ring_mul integer_ring ((co:(K->int)->num->int) x i)
                (if m = i then &1 else &0))`) THEN
    ANTS_TAC THENL
     [USE_THEN "fl" (MP_TAC o SPEC
       `\i:num. if m = i then &1:int else &0`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[INTEGER_RING; IN_UNIV]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:K->int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xr")) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "xr" (MP_TAC o SPEC `(e:num->K->int) j`) THEN
    ANTS_TAC THENL
     [USE_THEN "bas" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fv" (MP_TAC o SPECL
     [`\i:num. if m = i then &1:int else &0`; `j:num`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ?w:K->int.
        w IN WZ /\
        !i. i < n
            ==> (bzf:(K->int)->(K->int)->int) ((e:num->K->int) i) w =
                (if i = m then &1 else &0)`
  (X_CHOOSE_THEN `w:num->K->int` (LABEL_TAC "w") o
   REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `m:num` THEN
    USE_THEN "rep" (MP_TAC o SPEC
     `\x:K->int. --(ring_sum integer_ring {i | i < n}
         (\i. ring_mul integer_ring ((co:(K->int)->num->int) x i)
                (if i = m then &1 else &0)))`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`k:K->bool`; `WZ:(K->int)->bool`;
        `\x:K->int. ring_sum integer_ring {i | i < n}
           (\i. ring_mul integer_ring ((co:(K->int)->num->int) x i)
                  (if i = m then &1 else &0))`] MLPAIR_NEG_FUNCTIONAL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "sub" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "fl" (MP_TAC o SPEC
       `\i:num. if i = m then &1:int else &0`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[INTEGER_RING; IN_UNIV]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:K->int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yr")) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:num->K->int) i IN WZ` ASSUME_TAC THENL
     [USE_THEN "bas" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "anti" (MP_TAC o SPECL [`y:K->int`; `(e:num->K->int) i`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "yr" (MP_TAC o SPEC `(e:num->K->int) i`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_NEG_NEG] THEN
    USE_THEN "fv" (MP_TAC o SPECL
     [`\i:num. if i = m then &1:int else &0`; `i:num`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`z:num->K->int`; `w:num->K->int`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "z" (ACCEPT_TAC o CONJUNCT1 o SPEC `j:num`);
      USE_THEN "w" (ACCEPT_TAC o CONJUNCT1 o SPEC `j:num`)];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "z" (MATCH_MP_TAC o CONJUNCT2 o SPEC `i:num`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "w" (MATCH_MP_TAC o CONJUNCT2 o SPEC `j:num`) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Base change of a unimodular antisymmetric form. WZ a module of integer    *)
(* valued functions with a basis e in coordinates, W a module of l-valued    *)
(* functions in which the casts of the e i are a basis in coordinates, bzf   *)
(* an antisymmetric bilinear form on WZ that represents every functional.    *)
(* Then the l-bilinear form bf on W with the Gram matrix of bzf is perfect   *)
(* and takes the cast of bzf on casts.                                       *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_UNIMODULAR_BASE_CHANGE = prove
 (`!(l:R ring) (k:K->bool) WZ W n (e:num->K->int)
    (bzf:(K->int)->(K->int)->int).
      submodule integer_ring
        (product_module k (\i:K. ring_module integer_ring)) WZ /\
      submodule l (product_module k (\i:K. ring_module l)) W /\
      (!i. i < n ==> e i IN WZ) /\
      (!x. x IN WZ
           ==> ?!c. (!i. n <= i ==> c i = ring_0 integer_ring) /\
                    (!i. c i IN ring_carrier integer_ring) /\
                    x = RESTRICTION k
                         (\t. ring_sum integer_ring {i | i < n}
                                (\i. ring_mul integer_ring (c i) (e i t)))) /\
      (!x. x IN WZ ==> RESTRICTION k (\t. ring_of_int l (x t)) IN W) /\
      (!f. f IN W
           ==> ?!c. (!i. n <= i ==> c i = ring_0 l) /\
                    (!i. c i IN ring_carrier l) /\
                    f = RESTRICTION k
                         (\t. ring_sum l {i | i < n}
                                (\i. ring_mul l (c i)
                                      (RESTRICTION k
                                        (\s. ring_of_int l (e i s)) t)))) /\
      (!x. x IN WZ
           ==> module_homomorphism integer_ring
                 ((subgroup_generated
                    (FST(product_module k (\i:K. ring_module integer_ring)))
                    WZ,
                   SND(product_module k (\i:K. ring_module integer_ring))),
                  ring_module integer_ring) (bzf x)) /\
      (!x y. x IN WZ /\ y IN WZ ==> bzf y x = --(bzf x y)) /\
      (!f. module_homomorphism integer_ring
             ((subgroup_generated
                (FST(product_module k (\i:K. ring_module integer_ring))) WZ,
               SND(product_module k (\i:K. ring_module integer_ring))),
              ring_module integer_ring) f
           ==> ?x. x IN WZ /\ !y. y IN WZ ==> f y = bzf x y)
      ==> ?bf:(K->R)->(K->R)->R.
            (!x. x IN W
                 ==> module_homomorphism l
                       ((subgroup_generated
                          (FST(product_module k (\i:K. ring_module l))) W,
                         SND(product_module k (\i:K. ring_module l))),
                        ring_module l) (bf x)) /\
            (!y. y IN W
                 ==> module_homomorphism l
                       ((subgroup_generated
                          (FST(product_module k (\i:K. ring_module l))) W,
                         SND(product_module k (\i:K. ring_module l))),
                        ring_module l) (\x. bf x y)) /\
            (!x x'. x IN W /\ x' IN W /\ (!y. y IN W ==> bf x y = bf x' y)
                    ==> x = x') /\
            (!f. module_homomorphism l
                   ((subgroup_generated
                      (FST(product_module k (\i:K. ring_module l))) W,
                     SND(product_module k (\i:K. ring_module l))),
                    ring_module l) f
                 ==> ?x. x IN W /\ !y. y IN W ==> f y = bf x y) /\
            (!x y. x IN WZ /\ y IN WZ
                   ==> bf (RESTRICTION k (\t. ring_of_int l (x t)))
                          (RESTRICTION k (\t. ring_of_int l (y t))) =
                       ring_of_int l (bzf x y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "subz")
   (CONJUNCTS_THEN2 (LABEL_TAC "subl") (CONJUNCTS_THEN2 (LABEL_TAC "ez")
    (CONJUNCTS_THEN2 (LABEL_TAC "crdz") (CONJUNCTS_THEN2 (LABEL_TAC "cast")
     (CONJUNCTS_THEN2 (LABEL_TAC "crdl") (CONJUNCTS_THEN2 (LABEL_TAC "lin")
      (CONJUNCTS_THEN2 (LABEL_TAC "anti") (LABEL_TAC "rep"))))))))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> RESTRICTION k (\t:K. ring_of_int (l:R ring) ((e:num->K->int) i t))
            IN W`
  (LABEL_TAC "ul") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "cast" (MP_TAC o SPEC `(e:num->K->int) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K->bool`; `WZ:(K->int)->bool`;
                 `bzf:(K->int)->(K->int)->int`]
    MLPAIR_ANTISYMMETRIC_LINEAR_LEFT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "subz" ACCEPT_TAC; USE_THEN "lin" ACCEPT_TAC;
      USE_THEN "anti" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "linl")] THEN
  SUBGOAL_THEN
   `!x:K->int.
        x IN WZ
        ==> ?c. x = RESTRICTION k
                     (\t. ring_sum integer_ring {i | i < n}
                            (\i. ring_mul integer_ring (c i)
                                          ((e:num->K->int) i t)))`
  (LABEL_TAC "span") THENL
   [X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
    USE_THEN "crdz" (MP_TAC o SPEC `x:K->int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:R ring`; `k:K->bool`; `W:(K->R)->bool`; `n:num`;
    `\i:num. RESTRICTION k
              (\t:K. ring_of_int (l:R ring) ((e:num->K->int) i t))`;
    `\i j:num. ring_of_int (l:R ring)
                ((bzf:(K->int)->(K->int)->int) (e i) (e j))`]
   MLPAIR_GRAM_FORM) THEN
  REWRITE_TAC[RING_OF_INT] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "subl" ACCEPT_TAC; USE_THEN "ul" ACCEPT_TAC;
      USE_THEN "crdl" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:(K->R)->(K->R)->R`
    (CONJUNCTS_THEN2 (LABEL_TAC "b1")
      (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b3")))) THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> !x:K->int.
              x IN WZ
              ==> (bf:(K->R)->(K->R)->R)
                    (RESTRICTION k (\t. ring_of_int l (x t)))
                    (RESTRICTION k
                      (\t. ring_of_int l ((e:num->K->int) j t))) =
                  ring_of_int l ((bzf:(K->int)->(K->int)->int) x (e j))`
  (LABEL_TAC "half") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:R ring`; `k:K->bool`; `WZ:(K->int)->bool`; `W:(K->R)->bool`;
      `n:num`; `e:num->K->int`;
      `\x:K->int. (bzf:(K->int)->(K->int)->int) x ((e:num->K->int) j)`;
      `\x:K->R. (bf:(K->R)->(K->R)->R) x
         (RESTRICTION k
           (\t:K. ring_of_int (l:R ring) ((e:num->K->int) j t)))`]
     MLPAIR_CAST_FUNCTIONAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "subz" ACCEPT_TAC; USE_THEN "subl" ACCEPT_TAC;
      USE_THEN "ez" ACCEPT_TAC; USE_THEN "ul" ACCEPT_TAC;
      USE_THEN "span" ACCEPT_TAC;
      USE_THEN "linl" MATCH_MP_TAC THEN USE_THEN "ez" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "b2" MATCH_MP_TAC THEN USE_THEN "ul" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "b3" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:K->int.
        x IN WZ /\ y IN WZ
        ==> (bf:(K->R)->(K->R)->R)
              (RESTRICTION k (\t. ring_of_int l (x t)))
              (RESTRICTION k (\t. ring_of_int l (y t))) =
            ring_of_int l ((bzf:(K->int)->(K->int)->int) x y)`
  (LABEL_TAC "full") THENL
   [X_GEN_TAC `x:K->int` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:R ring`; `k:K->bool`; `WZ:(K->int)->bool`; `W:(K->R)->bool`;
      `n:num`; `e:num->K->int`; `(bzf:(K->int)->(K->int)->int) x`;
      `(bf:(K->R)->(K->R)->R)
         (RESTRICTION k (\t:K. ring_of_int (l:R ring) ((x:K->int) t)))`]
     MLPAIR_CAST_FUNCTIONAL) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "subz" ACCEPT_TAC; USE_THEN "subl" ACCEPT_TAC;
      USE_THEN "ez" ACCEPT_TAC; USE_THEN "ul" ACCEPT_TAC;
      USE_THEN "span" ACCEPT_TAC;
      USE_THEN "lin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "b1" MATCH_MP_TAC THEN USE_THEN "cast" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "half" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K->bool`; `WZ:(K->int)->bool`; `n:num`; `e:num->K->int`;
                 `bzf:(K->int)->(K->int)->int`] MLPAIR_DUAL_FAMILIES_INT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "subz" ACCEPT_TAC; USE_THEN "ez" ACCEPT_TAC;
      USE_THEN "crdz" ACCEPT_TAC; USE_THEN "anti" ACCEPT_TAC;
      USE_THEN "rep" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->K->int` (X_CHOOSE_THEN `w:num->K->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "zw")
      (CONJUNCTS_THEN2 (LABEL_TAC "dz") (LABEL_TAC "dw"))))) THEN
  MP_TAC(ISPECL
   [`l:R ring`; `k:K->bool`; `W:(K->R)->bool`; `n:num`;
    `\i:num. RESTRICTION k
              (\t:K. ring_of_int (l:R ring) ((e:num->K->int) i t))`;
    `bf:(K->R)->(K->R)->R`;
    `\i:num. RESTRICTION k
              (\t:K. ring_of_int (l:R ring) ((z:num->K->int) i t))`;
    `\i:num. RESTRICTION k
              (\t:K. ring_of_int (l:R ring) ((w:num->K->int) i t))`]
   MLPAIR_PERFECT_OF_DUAL_FAMILIES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "subl" ACCEPT_TAC; USE_THEN "ul" ACCEPT_TAC;
      USE_THEN "crdl" ACCEPT_TAC; USE_THEN "b1" ACCEPT_TAC;
      USE_THEN "b2" ACCEPT_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "zw" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `j < n`))) THEN
      CONJ_TAC THEN USE_THEN "cast" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ETA_AX];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      USE_THEN "full" (MP_TAC o SPECL
       [`(z:num->K->int) i`; `(e:num->K->int) j`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "zw" (fun th ->
            ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME `i < n`))));
          USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "dz" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT_0; RING_OF_INT_1];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      USE_THEN "full" (MP_TAC o SPECL
       [`(e:num->K->int) i`; `(w:num->K->int) j`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "zw" (fun th ->
            ACCEPT_TAC(CONJUNCT2(MATCH_MP th (ASSUME `j < n`))))];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "dw" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT_0; RING_OF_INT_1]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "sur")) THEN
  EXISTS_TAC `bf:(K->R)->(K->R)->R` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
    USE_THEN "inj" ACCEPT_TAC; USE_THEN "sur" ACCEPT_TAC;
    USE_THEN "full" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* One level. For Gamma_H(M) containing -1 and an antisymmetric bilinear     *)
(* form bzf on its integer valued parabolic homomorphisms that represents    *)
(* every functional: a basis e (n elements) of                               *)
(* EXISTS_BASIS_PERIOD_PARABOLIC_HOMS_TORSION_FREE and a perfect l-bilinear  *)
(* form bf on the parabolic homomorphisms with values in l that takes the    *)
(* cast of bzf on casts.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_LEVEL_FORM = prove
 (`!(l:R ring) M (H:int->bool)
    (bzf:(int^2^2->int)->(int^2^2->int)->int).
      integral_domain l /\ ring_char l = 0 /\ ~(M = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h M H /\
      (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module integer_ring)
           ==> module_homomorphism integer_ring
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M H)
                          (\s:int^2^2. ring_module integer_ring)))
                    (period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module integer_ring)),
                   SND(product_module (cohcarrier_gamma_h M H)
                         (\s:int^2^2. ring_module integer_ring))),
                  ring_module integer_ring) (bzf x)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring)
             ==> bzf y x = --(bzf x y)) /\
      (!f. module_homomorphism integer_ring
             ((subgroup_generated
                (FST(product_module (cohcarrier_gamma_h M H)
                      (\s:int^2^2. ring_module integer_ring)))
                (period_parabolic_homs (cohcarrier_gamma_h M H)
                                       (ring_module integer_ring)),
               SND(product_module (cohcarrier_gamma_h M H)
                     (\s:int^2^2. ring_module integer_ring))),
              ring_module integer_ring) f
           ==> ?x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                              (ring_module integer_ring) /\
                   !y. y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                                  (ring_module integer_ring)
                       ==> f y = bzf x y)
      ==> ?n (e:num->int^2^2->int) (bf:(int^2^2->R)->(int^2^2->R)->R).
            (!i. i < n
                 ==> e i IN
                     period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module integer_ring)) /\
            (!f. f IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module l)
                 ==> ?!c. (!i. n <= i ==> c i = ring_0 l) /\
                          (!i. c i IN ring_carrier l) /\
                          f = RESTRICTION (cohcarrier_gamma_h M H)
                               (\t. ring_sum l {i | i < n}
                                      (\i. ring_mul l (c i)
                                            (RESTRICTION
                                              (cohcarrier_gamma_h M H)
                                              (\s. ring_of_int l (e i s))
                                              t)))) /\
            (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module l)
                 ==> module_homomorphism l
                       ((subgroup_generated
                          (FST(product_module (cohcarrier_gamma_h M H)
                                (\s:int^2^2. ring_module l)))
                          (period_parabolic_homs (cohcarrier_gamma_h M H)
                                                 (ring_module l)),
                         SND(product_module (cohcarrier_gamma_h M H)
                               (\s:int^2^2. ring_module l))),
                        ring_module l) (bf x)) /\
            (!y. y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module l)
                 ==> module_homomorphism l
                       ((subgroup_generated
                          (FST(product_module (cohcarrier_gamma_h M H)
                                (\s:int^2^2. ring_module l)))
                          (period_parabolic_homs (cohcarrier_gamma_h M H)
                                                 (ring_module l)),
                         SND(product_module (cohcarrier_gamma_h M H)
                               (\s:int^2^2. ring_module l))),
                        ring_module l) (\x. bf x y)) /\
            (!x x'. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                               (ring_module l) /\
                    x' IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                                (ring_module l) /\
                    (!y. y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                                    (ring_module l)
                         ==> bf x y = bf x' y)
                    ==> x = x') /\
            (!f. module_homomorphism l
                   ((subgroup_generated
                      (FST(product_module (cohcarrier_gamma_h M H)
                            (\s:int^2^2. ring_module l)))
                      (period_parabolic_homs (cohcarrier_gamma_h M H)
                                             (ring_module l)),
                     SND(product_module (cohcarrier_gamma_h M H)
                           (\s:int^2^2. ring_module l))),
                    ring_module l) f
                 ==> ?x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                                    (ring_module l) /\
                         !y. y IN period_parabolic_homs
                                   (cohcarrier_gamma_h M H) (ring_module l)
                             ==> f y = bf x y) /\
            (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                              (ring_module integer_ring) /\
                   y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                              (ring_module integer_ring)
                   ==> bf (RESTRICTION (cohcarrier_gamma_h M H)
                            (\t. ring_of_int l (x t)))
                          (RESTRICTION (cohcarrier_gamma_h M H)
                            (\t. ring_of_int l (y t))) =
                       ring_of_int l (bzf x y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "anti") (LABEL_TAC "rep")))))))) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] MLPAIR_FI_GAMMA_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPEC `cohcarrier_gamma_h M (H:int->bool)`
    EXISTS_BASIS_PERIOD_PARABOLIC_HOMS_TORSION_FREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:num->int^2^2->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "ez") (LABEL_TAC "tf")))) THEN
  MP_TAC(ISPECL [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`; `n:num`;
                 `e:num->int^2^2->int`] MLPAIR_INT_COORDINATES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tf" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "crdz")
    (CONJUNCTS_THEN2 (LABEL_TAC "el") (LABEL_TAC "crdl"))) THEN
  MP_TAC(ISPECL
   [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
    `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                           (ring_module integer_ring)`;
    `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                           (ring_module(l:R ring))`;
    `n:num`; `e:num->int^2^2->int`;
    `bzf:(int^2^2->int)->(int^2^2->int)->int`]
   MLPAIR_UNIMODULAR_BASE_CHANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLPAIR_PARABOLIC_HOMS_SUBMODULE THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MLPAIR_PARABOLIC_HOMS_SUBMODULE THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ez" ACCEPT_TAC; USE_THEN "crdz" ACCEPT_TAC;
      X_GEN_TAC `x:int^2^2->int` THEN DISCH_TAC THEN
      MATCH_MP_TAC MLPAIR_PARABOLIC_CAST THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "crdl" ACCEPT_TAC; USE_THEN "lin" ACCEPT_TAC;
      USE_THEN "anti" ACCEPT_TAC; USE_THEN "rep" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:(int^2^2->R)->(int^2^2->R)->R`
    (LABEL_TAC "bf")) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `e:num->int^2^2->int`; `bf:(int^2^2->R)->(int^2^2->R)->R`] THEN
  CONJ_TAC THENL [USE_THEN "ez" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "crdl" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "bf" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Hecke clause over l. If bf is bilinear on the parabolic               *)
(* homomorphisms with values in l, takes the cast of bzf on casts, and T_q   *)
(* is self-adjoint for bzf over the integers, then T_q is self-adjoint for   *)
(* bf: both sides are bilinear and agree on the basis of casts.              *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_HECKE_BASE_CHANGE = prove
 (`!(l:R ring) M (H:int->bool) q n (e:num->int^2^2->int)
    (bzf:(int^2^2->int)->(int^2^2->int)->int)
    (bf:(int^2^2->R)->(int^2^2->R)->R).
      ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
      (!i. i < n
           ==> e i IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module integer_ring)) /\
      (!f. f IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> ?!c. (!i. n <= i ==> c i = ring_0 l) /\
                    (!i. c i IN ring_carrier l) /\
                    f = RESTRICTION (cohcarrier_gamma_h M H)
                         (\t. ring_sum l {i | i < n}
                                (\i. ring_mul l (c i)
                                      (RESTRICTION (cohcarrier_gamma_h M H)
                                        (\s. ring_of_int l (e i s)) t)))) /\
      (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M H)
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M H)
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (bf x)) /\
      (!y. y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M H)
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M H)
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (\x. bf x y)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring)
             ==> bf (RESTRICTION (cohcarrier_gamma_h M H)
                      (\t. ring_of_int l (x t)))
                    (RESTRICTION (cohcarrier_gamma_h M H)
                      (\t. ring_of_int l (y t))) =
                 ring_of_int l (bzf x y)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring)
             ==> bzf (cohcarrier_hecke_t M H q (ring_module integer_ring) x)
                     y =
                 bzf x
                     (cohcarrier_hecke_t M H q (ring_module integer_ring) y))
      ==> !x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l) /\
                y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)
                ==> bf (cohcarrier_hecke_t M H q (ring_module l) x) y =
                    bf x (cohcarrier_hecke_t M H q (ring_module l) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ez") (CONJUNCTS_THEN2 (LABEL_TAC "crdl")
    (CONJUNCTS_THEN2 (LABEL_TAC "b1") (CONJUNCTS_THEN2 (LABEL_TAC "b2")
     (CONJUNCTS_THEN2 (LABEL_TAC "full") (LABEL_TAC "zid")))))))) THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`]
    MLPAIR_PARABOLIC_HOMS_SUBMODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sub")] THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`; `q:num`]
    MLPAIR_HECKE_T_LINEAR) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tw")
    (CONJUNCTS_THEN2 (LABEL_TAC "ta") (LABEL_TAC "tm"))) THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`; `q:num`]
    MLPAIR_HECKE_T_LINEAR) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tz" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M (H:int->bool) subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
              (\t. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t)) IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module l)`
  (LABEL_TAC "ul") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
                   `(e:num->int^2^2->int) i`] MLPAIR_PARABOLIC_CAST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
    `cohcarrier_gamma_h M (H:int->bool)`;
    `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                           (ring_module(l:R ring))`;
    `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                           (ring_module(l:R ring))`;
    `n:num`; `n:num`;
    `\i:num. RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
        (\t:int^2^2. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t))`;
    `\i:num. RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
        (\t:int^2^2. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t))`;
    `\x:int^2^2->R. (bf:(int^2^2->R)->(int^2^2->R)->R)
        (cohcarrier_hecke_t M (H:int->bool) q (ring_module(l:R ring)) x)`;
    `\(x:int^2^2->R) (y:int^2^2->R). (bf:(int^2^2->R)->(int^2^2->R)->R) x
        (cohcarrier_hecke_t M (H:int->bool) q (ring_module(l:R ring)) y)`]
   MLPAIR_BILINEAR_EXTENSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub" ACCEPT_TAC; USE_THEN "ul" ACCEPT_TAC;
    USE_THEN "crdl" ACCEPT_TAC; USE_THEN "sub" ACCEPT_TAC;
    USE_THEN "ul" ACCEPT_TAC; USE_THEN "crdl" ACCEPT_TAC;
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "b1" MATCH_MP_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
      `cohcarrier_gamma_h M (H:int->bool)`;
      `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                             (ring_module(l:R ring))`;
      `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                             (ring_module(l:R ring))`;
      `cohcarrier_hecke_t M (H:int->bool) q (ring_module(l:R ring))`;
      `(bf:(int^2^2->R)->(int^2^2->R)->R) x`]
     MLPAIR_FUNCTIONAL_COMPOSE) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "sub" ACCEPT_TAC; USE_THEN "tw" ACCEPT_TAC;
      USE_THEN "ta" ACCEPT_TAC; USE_THEN "tm" ACCEPT_TAC;
      USE_THEN "sub" ACCEPT_TAC;
      USE_THEN "b1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
      `cohcarrier_gamma_h M (H:int->bool)`;
      `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                             (ring_module(l:R ring))`;
      `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                             (ring_module(l:R ring))`;
      `cohcarrier_hecke_t M (H:int->bool) q (ring_module(l:R ring))`;
      `\x:int^2^2->R. (bf:(int^2^2->R)->(int^2^2->R)->R) x y`]
     MLPAIR_FUNCTIONAL_COMPOSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "sub" ACCEPT_TAC; USE_THEN "tw" ACCEPT_TAC;
      USE_THEN "ta" ACCEPT_TAC; USE_THEN "tm" ACCEPT_TAC;
      USE_THEN "sub" ACCEPT_TAC;
      USE_THEN "b2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "b2" MATCH_MP_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:num->int^2^2->int) i IN
      period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                            (ring_module integer_ring) /\
      e j IN
      period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                            (ring_module integer_ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`; `q:num`;
                   `(e:num->int^2^2->int) i`] MLPAIR_HECKE_T_CAST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`; `q:num`;
                   `(e:num->int^2^2->int) j`] MLPAIR_HECKE_T_CAST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "full" (MP_TAC o SPECL
     [`cohcarrier_hecke_t M (H:int->bool) q (ring_module integer_ring)
         ((e:num->int^2^2->int) i)`;
      `(e:num->int^2^2->int) j`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "tz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "full" (MP_TAC o SPECL
     [`(e:num->int^2^2->int) i`;
      `cohcarrier_hecke_t M (H:int->bool) q (ring_module integer_ring)
         ((e:num->int^2^2->int) j)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "tz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "zid" MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The degeneracy clause over l, for two levels with their bases and forms:  *)
(* if j_d' is adjoint to i_d for bzf, bzf' over the integers, then it is for *)
(* bf, bf' (both sides are bilinear in (y, x) and agree on the casts of the  *)
(* basis elements).                                                          *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_DEG_BASE_CHANGE = prove
 (`!(l:R ring) M M' (H:int->bool) (H':int->bool) d d' n n'
    (e:num->int^2^2->int) (e':num->int^2^2->int)
    (bzf:(int^2^2->int)->(int^2^2->int)->int)
    (bzf':(int^2^2->int)->(int^2^2->int)->int)
    (bf:(int^2^2->R)->(int^2^2->R)->R)
    (bf':(int^2^2->R)->(int^2^2->R)->R).
      cohcarrier_level_le M M' H H' d /\
      cohcarrier_level_le M M' H H' d' /\
      ~(M' = 0) /\ ~(d = 0) /\ ~(d' = 0) /\
      H subgroup_of unit_group(integer_mod_ring M) /\
      H' subgroup_of unit_group(integer_mod_ring M') /\
      (!i. i < n
           ==> e i IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module integer_ring)) /\
      (!i. i < n'
           ==> e' i IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                             (ring_module integer_ring)) /\
      (!f. f IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> ?!c. (!i. n <= i ==> c i = ring_0 l) /\
                    (!i. c i IN ring_carrier l) /\
                    f = RESTRICTION (cohcarrier_gamma_h M H)
                         (\t. ring_sum l {i | i < n}
                                (\i. ring_mul l (c i)
                                      (RESTRICTION (cohcarrier_gamma_h M H)
                                        (\s. ring_of_int l (e i s)) t)))) /\
      (!f. f IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                      (ring_module l)
           ==> ?!c. (!i. n' <= i ==> c i = ring_0 l) /\
                    (!i. c i IN ring_carrier l) /\
                    f = RESTRICTION (cohcarrier_gamma_h M' H')
                         (\t. ring_sum l {i | i < n'}
                                (\i. ring_mul l (c i)
                                      (RESTRICTION (cohcarrier_gamma_h M' H')
                                        (\s. ring_of_int l (e' i s)) t)))) /\
      (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M H)
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M H)
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (bf x)) /\
      (!y. y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M H)
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M H)
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (\x. bf x y)) /\
      (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M' H')
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M' H')
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M' H')
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (bf' x)) /\
      (!y. y IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M' H')
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M' H')
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M' H')
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (\x. bf' x y)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring)
             ==> bf (RESTRICTION (cohcarrier_gamma_h M H)
                      (\t. ring_of_int l (x t)))
                    (RESTRICTION (cohcarrier_gamma_h M H)
                      (\t. ring_of_int l (y t))) =
                 ring_of_int l (bzf x y)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                        (ring_module integer_ring)
             ==> bf' (RESTRICTION (cohcarrier_gamma_h M' H')
                       (\t. ring_of_int l (x t)))
                     (RESTRICTION (cohcarrier_gamma_h M' H')
                       (\t. ring_of_int l (y t))) =
                 ring_of_int l (bzf' x y)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                        (ring_module integer_ring)
             ==> bzf (cohcarrier_j_deg M H M' H' d'
                        (ring_module integer_ring) y) x =
                 bzf' y (cohcarrier_i_deg M' H' d x))
      ==> !x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l) /\
                y IN period_parabolic_homs (cohcarrier_gamma_h M' H')
                                           (ring_module l)
                ==> bf (cohcarrier_j_deg M H M' H' d' (ring_module l) y) x =
                    bf' y (cohcarrier_i_deg M' H' d x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ez")
      (CONJUNCTS_THEN2 (LABEL_TAC "ez'") (CONJUNCTS_THEN2 (LABEL_TAC "crdl")
       (CONJUNCTS_THEN2 (LABEL_TAC "crdl'") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
        (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (LABEL_TAC "b1'")
         (CONJUNCTS_THEN2 (LABEL_TAC "b2'")
          (CONJUNCTS_THEN2 (LABEL_TAC "full")
           (CONJUNCTS_THEN2 (LABEL_TAC "full'")
            (LABEL_TAC "zid")))))))))))))))))) THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`]
    MLPAIR_PARABOLIC_HOMS_SUBMODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sub")] THEN
  MP_TAC(ISPECL [`l:R ring`; `M':num`; `H':int->bool`]
    MLPAIR_PARABOLIC_HOMS_SUBMODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sub'")] THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `M':num`; `H:int->bool`;
                 `H':int->bool`; `d:num`] MLPAIR_I_DEG_LINEAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iw")
    (CONJUNCTS_THEN2 (LABEL_TAC "ia") (LABEL_TAC "im"))) THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`; `M':num`;
                 `H':int->bool`; `d':num`] MLPAIR_J_DEG_LINEAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jw")
    (CONJUNCTS_THEN2 (LABEL_TAC "ja") (LABEL_TAC "jm"))) THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `M':num`; `H:int->bool`;
                 `H':int->bool`; `d:num`] MLPAIR_I_DEG_LINEAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "iz" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`; `M':num`;
                 `H':int->bool`; `d':num`] MLPAIR_J_DEG_LINEAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "jz" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M (H:int->bool) subgroup_of
    special_linear_group integer_ring /\
    cohcarrier_gamma_h M' (H':int->bool) subgroup_of
    special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
              (\t. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t)) IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module l)`
  (LABEL_TAC "ul") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
                   `(e:num->int^2^2->int) i`] MLPAIR_PARABOLIC_CAST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n'
        ==> RESTRICTION (cohcarrier_gamma_h M' (H':int->bool))
              (\t. ring_of_int (l:R ring) ((e':num->int^2^2->int) i t)) IN
            period_parabolic_homs (cohcarrier_gamma_h M' H') (ring_module l)`
  (LABEL_TAC "ul'") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:R ring`; `cohcarrier_gamma_h M' (H':int->bool)`;
                   `(e':num->int^2^2->int) i`] MLPAIR_PARABOLIC_CAST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ez'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:R ring`; `cohcarrier_gamma_h M' (H':int->bool)`;
    `cohcarrier_gamma_h M (H:int->bool)`;
    `period_parabolic_homs (cohcarrier_gamma_h M' (H':int->bool))
                           (ring_module(l:R ring))`;
    `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                           (ring_module(l:R ring))`;
    `n':num`; `n:num`;
    `\i:num. RESTRICTION (cohcarrier_gamma_h M' (H':int->bool))
        (\t:int^2^2. ring_of_int (l:R ring) ((e':num->int^2^2->int) i t))`;
    `\i:num. RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
        (\t:int^2^2. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t))`;
    `\y:int^2^2->R. (bf:(int^2^2->R)->(int^2^2->R)->R)
        (cohcarrier_j_deg M (H:int->bool) M' (H':int->bool) d'
           (ring_module(l:R ring)) y)`;
    `\(y:int^2^2->R) (x:int^2^2->R).
        (bf':(int^2^2->R)->(int^2^2->R)->R) y
          (cohcarrier_i_deg M' (H':int->bool) d x)`]
   MLPAIR_BILINEAR_EXTENSION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(LABEL_TAC "be") THEN REPEAT STRIP_TAC THEN
    USE_THEN "be" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub'" ACCEPT_TAC; USE_THEN "ul'" ACCEPT_TAC;
    USE_THEN "crdl'" ACCEPT_TAC; USE_THEN "sub" ACCEPT_TAC;
    USE_THEN "ul" ACCEPT_TAC; USE_THEN "crdl" ACCEPT_TAC;
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "b1" MATCH_MP_TAC THEN USE_THEN "jw" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
      `cohcarrier_gamma_h M' (H':int->bool)`;
      `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                             (ring_module(l:R ring))`;
      `period_parabolic_homs (cohcarrier_gamma_h M' (H':int->bool))
                             (ring_module(l:R ring))`;
      `cohcarrier_i_deg M' (H':int->bool) d:(int^2^2->R)->(int^2^2->R)`;
      `(bf':(int^2^2->R)->(int^2^2->R)->R) y`]
     MLPAIR_FUNCTIONAL_COMPOSE) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "sub" ACCEPT_TAC; USE_THEN "iw" ACCEPT_TAC;
      USE_THEN "ia" ACCEPT_TAC; USE_THEN "im" ACCEPT_TAC;
      USE_THEN "sub'" ACCEPT_TAC;
      USE_THEN "b1'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:R ring`; `cohcarrier_gamma_h M' (H':int->bool)`;
      `cohcarrier_gamma_h M (H:int->bool)`;
      `period_parabolic_homs (cohcarrier_gamma_h M' (H':int->bool))
                             (ring_module(l:R ring))`;
      `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                             (ring_module(l:R ring))`;
      `cohcarrier_j_deg M (H:int->bool) M' (H':int->bool) d'
         (ring_module(l:R ring))`;
      `\z:int^2^2->R. (bf:(int^2^2->R)->(int^2^2->R)->R) z x`]
     MLPAIR_FUNCTIONAL_COMPOSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "sub'" ACCEPT_TAC; USE_THEN "jw" ACCEPT_TAC;
      USE_THEN "ja" ACCEPT_TAC; USE_THEN "jm" ACCEPT_TAC;
      USE_THEN "sub" ACCEPT_TAC;
      USE_THEN "b2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "b2'" MATCH_MP_TAC THEN USE_THEN "iw" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e':num->int^2^2->int) i IN
      period_parabolic_homs (cohcarrier_gamma_h M' (H':int->bool))
                            (ring_module integer_ring) /\
      (e:num->int^2^2->int) j IN
      period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                            (ring_module integer_ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "ez'" MATCH_MP_TAC; USE_THEN "ez" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:R ring`; `M:num`; `H:int->bool`; `M':num`; `H':int->bool`;
      `d':num`; `(e':num->int^2^2->int) i`] MLPAIR_J_DEG_CAST) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`l:R ring`; `M:num`; `M':num`; `H:int->bool`; `H':int->bool`;
      `d:num`; `(e:num->int^2^2->int) j`] MLPAIR_I_DEG_CAST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "full" (MP_TAC o SPECL
     [`cohcarrier_j_deg M (H:int->bool) M' (H':int->bool) d'
         (ring_module integer_ring) ((e':num->int^2^2->int) i)`;
      `(e:num->int^2^2->int) j`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "jz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "full'" (MP_TAC o SPECL
     [`(e':num->int^2^2->int) i`;
      `cohcarrier_i_deg M' (H':int->bool) d ((e:num->int^2^2->int) j)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "iz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "zid" MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE BASE CHANGE THEOREM. The text of Q1a holds as soon as there is a      *)
(* family bz M of forms on the integer valued parabolic homomorphisms of     *)
(* the groups Gamma_0(M) = cohcarrier_gamma_h M (the full subgroup), M <> 0, *)
(* with the five clauses of mlpair_zclauses: linear in the second argument,  *)
(* antisymmetric, every functional is some bz M x, T_q self-adjoint for      *)
(* every q <> 0, j_d' adjoint to i_d for d d' = M' DIV M. In the term below  *)
(* HTOP M is the full subgroup of the units mod M, PPZ M the integer valued  *)
(* parabolic homomorphisms of Gamma_0(M) and PMZ M their module (the three   *)
(* are replaced by their meanings).                                          *)
(* ========================================================================= *)

let mlpair_zclauses =
  let tm =
   `(!M x. ~(M = 0) /\ x IN (PPZ:num->(int^2^2->int)->bool) M
           ==> module_homomorphism integer_ring
                 ((PMZ:num->(int^2^2->int)group#
                            (int->(int^2^2->int)->(int^2^2->int))) M,
                  ring_module integer_ring)
                 ((bz:num->(int^2^2->int)->(int^2^2->int)->int) M x)) /\
    (!M x y. ~(M = 0) /\ x IN PPZ M /\ y IN PPZ M
             ==> bz M y x = --(bz M x y)) /\
    (!M f. ~(M = 0) /\
           module_homomorphism integer_ring
             (PMZ M,ring_module integer_ring) f
           ==> ?x. x IN PPZ M /\ !y. y IN PPZ M ==> f y = bz M x y) /\
    (!M q x y.
        ~(M = 0) /\ ~(q = 0) /\ x IN PPZ M /\ y IN PPZ M
        ==> bz M (cohcarrier_hecke_t M ((HTOP:num->int->bool) M) q
                    (ring_module integer_ring) x) y =
            bz M x (cohcarrier_hecke_t M (HTOP M) q
                      (ring_module integer_ring) y)) /\
    (!M M' d d' x y.
        ~(M' = 0) /\ ~(d = 0) /\ ~(d' = 0) /\
        cohcarrier_level_le M M' (HTOP M) (HTOP M') d /\
        cohcarrier_level_le M M' (HTOP M) (HTOP M') d' /\
        d * d' = M' DIV M /\ x IN PPZ M /\ y IN PPZ M'
        ==> bz M (cohcarrier_j_deg M (HTOP M) M' (HTOP M') d'
                    (ring_module integer_ring) y) x =
            bz M' y (cohcarrier_i_deg M' (HTOP M') d x))` in
  let fv s = find (fun v -> fst(dest_var v) = s) (frees tm) in
  let htop = `\M. group_carrier(unit_group(integer_mod_ring M))`
  and ppz =
   `\M. period_parabolic_homs
         (cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M))))
         (ring_module integer_ring)`
  and pmz =
   `\M. subgroup_generated
         (FST(product_module
               (cohcarrier_gamma_h M
                 (group_carrier(unit_group(integer_mod_ring M))))
               (\s:int^2^2. ring_module integer_ring)))
         (period_parabolic_homs
           (cohcarrier_gamma_h M
             (group_carrier(unit_group(integer_mod_ring M))))
           (ring_module integer_ring)),
        SND(product_module
              (cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M))))
              (\s:int^2^2. ring_module integer_ring))` in
  let t1 = vsubst [htop,fv "HTOP"; ppz,fv "PPZ"; pmz,fv "PMZ"] tm in
  rand(concl(TOP_DEPTH_CONV BETA_CONV t1));;

(* ------------------------------------------------------------------------- *)
(* The text of Q1a, from which                                               *)
(* COHCARRIER_PERFECT_PAIRING_MAP_I_DEG_OF_PARABOLIC_HOMS is proved below.   *)
(* ------------------------------------------------------------------------- *)

let mlpair_q1a_tm =
 `(!(l:R ring) (p:num).
    integral_domain l /\ ring_char l = 0 /\ local_ring l /\
    prime p /\ ~(p = 2) /\ ~ring_unit l (ring_of_num l p)
    ==> ?bp:num->(int^2^2->R)->(int^2^2->R)->R.
         (!(M:num) (Hm:int->bool) (G:(int^2^2->R)group)
           (so:R->(int^2^2->R)->(int^2^2->R)) (W0:(int^2^2->R)->bool).
            ~(M = 0) /\
            Hm = group_carrier(unit_group(integer_mod_ring M)) /\
            (G,so) = cohcarrier_h1 M Hm (ring_module l) /\
            W0 = period_parabolic_homs (cohcarrier_gamma_h M Hm)
                   (ring_module l)
            ==> (!x. x IN W0
                     ==> module_homomorphism l
                           ((subgroup_generated G W0,so),ring_module l)
                           (bp M x)) /\
                (!y. y IN W0
                     ==> module_homomorphism l
                           ((subgroup_generated G W0,so),ring_module l)
                           (\x. bp M x y)) /\
                (!x x'. x IN W0 /\ x' IN W0 /\
                        (!y. y IN W0 ==> bp M x y = bp M x' y)
                        ==> x = x') /\
                (!f. module_homomorphism l
                       ((subgroup_generated G W0,so),ring_module l) f
                     ==> ?x. x IN W0 /\ !y. y IN W0 ==> f y = bp M x y) /\
                (!(q:num) (x:int^2^2->R) (y:int^2^2->R).
                    ~(q = 0) /\ x IN W0 /\ y IN W0 /\
                    cohcarrier_hecke_t M Hm q (ring_module l) x IN W0 /\
                    cohcarrier_hecke_t M Hm q (ring_module l) y IN W0
                    ==> bp M (cohcarrier_hecke_t M Hm q (ring_module l) x) y =
                        bp M x (cohcarrier_hecke_t M Hm q (ring_module l) y))
                          /\
                (!(du:int) (x:int^2^2->R) (y:int^2^2->R).
                    du IN Hm /\ x IN W0 /\ y IN W0 /\
                    cohcarrier_diamond M Hm du x IN W0 /\
                    cohcarrier_diamond M Hm du y IN W0
                    ==> bp M (cohcarrier_diamond M Hm du x) y =
                        bp M x (cohcarrier_diamond M Hm du y))) /\
         (!(M:num) (M':num) (Hm:int->bool) (Hm':int->bool) (d:num) (d':num)
           (W0:(int^2^2->R)->bool) (W1:(int^2^2->R)->bool).
            ~(M' = 0) /\ ~(d = 0) /\ ~(d' = 0) /\
            Hm = group_carrier(unit_group(integer_mod_ring M)) /\
            Hm' = group_carrier(unit_group(integer_mod_ring M')) /\
            cohcarrier_level_le M M' Hm Hm' d /\
            cohcarrier_level_le M M' Hm Hm' d' /\
            d * d' = M' DIV M /\
            W0 = period_parabolic_homs (cohcarrier_gamma_h M Hm)
                   (ring_module l) /\
            W1 = period_parabolic_homs (cohcarrier_gamma_h M' Hm')
                   (ring_module l)
            ==> !(x:int^2^2->R) (y:int^2^2->R).
                  x IN W0 /\ y IN W1 /\
                  cohcarrier_i_deg M' Hm' d x IN W1 /\
                  cohcarrier_j_deg M Hm M' Hm' d' (ring_module l) y IN W0
                  ==> bp M (cohcarrier_j_deg M Hm M' Hm' d' (ring_module l) y)
                         x =
                      bp M' y (cohcarrier_i_deg M' Hm' d x)))`;;

(* ------------------------------------------------------------------------- *)
(* A pair equation in components; the term "for every M there are n, e, bf   *)
(* with the conclusion of MLPAIR_LEVEL_FORM for Gamma_0(M) and bz M" (free   *)
(* variables l and bz).                                                      *)
(* ------------------------------------------------------------------------- *)

let MLPAIR_PAIR_EQ_FST_SND = prove
 (`!(a:A) (b:B) p. (a,b) = p <=> a = FST p /\ b = SND p`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND]);;

let mlpair_level_tm =
  let th = ISPECL
   [`l:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`] MLPAIR_LEVEL_FORM in
  let vs,bod = strip_exists(rand(concl th)) in
  mk_forall(`M:num`,list_mk_exists(vs,mk_imp(`~(M = 0)`,bod)));;

let MLPAIR_BASE_CHANGE = prove
 (mk_forall(`bz:num->(int^2^2->int)->(int^2^2->int)->int`,
            mk_imp(mlpair_zclauses,mlpair_q1a_tm)),
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Z1")
   (CONJUNCTS_THEN2 (LABEL_TAC "Z2") (CONJUNCTS_THEN2 (LABEL_TAC "Z3")
    (CONJUNCTS_THEN2 (LABEL_TAC "Z4") (LABEL_TAC "Z5"))))) THEN
  MAP_EVERY X_GEN_TAC [`l:R ring`; `p:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN mlpair_level_tm
   (X_CHOOSE_THEN `nn:num->num`
     (X_CHOOSE_THEN `ee:num->num->int^2^2->int`
       (X_CHOOSE_THEN `bq:num->(int^2^2->R)->(int^2^2->R)->R`
         (LABEL_TAC "lev"))) o REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `M:num` THEN ASM_CASES_TAC `M = 0` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`]
     MLPAIR_LEVEL_FORM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
        MATCH_ACCEPT_TAC MLPAIR_NEG_ONE_IN_GAMMA0;
        X_GEN_TAC `x:int^2^2->int` THEN DISCH_TAC THEN
        USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "Z2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `f:(int^2^2->int)->int` THEN DISCH_TAC THEN
        USE_THEN "Z3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN ACCEPT_TAC th);
    ALL_TAC] THEN
  EXISTS_TAC `bq:num->(int^2^2->R)->(int^2^2->R)->R` THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MLPAIR_PAIR_EQ_FST_SND] THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MLPAIR_PARABOLIC_HOMS_MODULE] THEN
    USE_THEN "lev" (MP_TAC o SPEC `M:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez")
     (CONJUNCTS_THEN2 (LABEL_TAC "crdl") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
      (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
       (CONJUNCTS_THEN2 (LABEL_TAC "sur") (LABEL_TAC "full"))))))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
      USE_THEN "inj" ACCEPT_TAC; USE_THEN "sur" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`q:num`; `x:int^2^2->R`; `y:int^2^2->R`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`l:R ring`; `M:num`;
        `group_carrier(unit_group(integer_mod_ring M))`; `q:num`;
        `(nn:num->num) M`; `(ee:num->num->int^2^2->int) M`;
        `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`;
        `(bq:num->(int^2^2->R)->(int^2^2->R)->R) M`]
       MLPAIR_HECKE_BASE_CHANGE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
          USE_THEN "ez" ACCEPT_TAC; USE_THEN "crdl" ACCEPT_TAC;
          USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
          USE_THEN "full" ACCEPT_TAC;
          REPEAT STRIP_TAC THEN USE_THEN "Z4" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`du:int`; `x:int^2^2->R`; `y:int^2^2->R`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `cohcarrier_diamond M
          (group_carrier(unit_group(integer_mod_ring M))) du
          (x:int^2^2->R) = x /\
        cohcarrier_diamond M
          (group_carrier(unit_group(integer_mod_ring M))) du
          (y:int^2^2->R) = y`
      (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
       [ALL_TAC; REFL_TAC] THEN
      CONJ_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`l:R ring`; `M:num`; `FST(ring_module(l:R ring))`;
        `SND(ring_module(l:R ring))`] COHCARRIER_DIAMOND_TOP) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
      MATCH_MP_TAC MLPAIR_PARABOLIC_IN_H1 THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLPAIR_LEVEL_LE_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`M':num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `group_carrier(unit_group(integer_mod_ring M'))`; `d:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "lev" (MP_TAC o SPEC `M:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez")
   (CONJUNCTS_THEN2 (LABEL_TAC "crdl") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
    (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "full"))))))) THEN
  USE_THEN "lev" (MP_TAC o SPEC `M':num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez'")
   (CONJUNCTS_THEN2 (LABEL_TAC "crdl'") (CONJUNCTS_THEN2 (LABEL_TAC "b1'")
    (CONJUNCTS_THEN2 (LABEL_TAC "b2'") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "full'"))))))) THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2->R`; `y:int^2^2->R`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:R ring`; `M:num`; `M':num`;
    `group_carrier(unit_group(integer_mod_ring M))`;
    `group_carrier(unit_group(integer_mod_ring M'))`; `d:num`; `d':num`;
    `(nn:num->num) M`; `(nn:num->num) M'`;
    `(ee:num->num->int^2^2->int) M`; `(ee:num->num->int^2^2->int) M'`;
    `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`;
    `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M'`;
    `(bq:num->(int^2^2->R)->(int^2^2->R)->R) M`;
    `(bq:num->(int^2^2->R)->(int^2^2->R)->R) M'`]
   MLPAIR_DEG_BASE_CHANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
      MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
      USE_THEN "ez" ACCEPT_TAC; USE_THEN "ez'" ACCEPT_TAC;
      USE_THEN "crdl" ACCEPT_TAC; USE_THEN "crdl'" ACCEPT_TAC;
      USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
      USE_THEN "b1'" ACCEPT_TAC; USE_THEN "b2'" ACCEPT_TAC;
      USE_THEN "full" ACCEPT_TAC; USE_THEN "full'" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "Z5" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE FORM OVER Z WITH THE FRICKE TWIST. For b as in ML_MANIN_FORM the      *)
(* family bz M x y = b (Gamma_0(M)) x (W_M y) has the five clauses of        *)
(* mlpair_zclauses (the statement is that term at this bz, beta-reduced).    *)
(* ========================================================================= *)

let mlpair_int_form_tm =
  let lam =
   `\M (x:int^2^2->int) (y:int^2^2->int).
       (b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int)
         (cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M)))) x
         (cohcarrier_fricke_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) y)` in
  let t1 = vsubst
    [lam,`bz:num->(int^2^2->int)->(int^2^2->int)->int`] mlpair_zclauses in
  rand(concl(TOP_DEPTH_CONV BETA_CONV t1));;

(* With ~(m = 0) among the assumptions and the body of ML_MANIN_FORM as      *)
(* "form": the full subgroup, -1 in Gamma_0(m), the three finiteness facts   *)
(* (label fG), and (A1) at Gamma_0(m): linear (A1a), antisymmetric (A1b),    *)
(* every functional is represented (A1d).                                    *)

let mlpair_level_facts_tac m =
  let ug = vsubst [m,`M:num`] `unit_group(integer_mod_ring M)`
  and top = vsubst [m,`M:num`]
   `group_carrier(unit_group(integer_mod_ring M))`
  and gm = vsubst [m,`M:num`]
   `cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M)))` in
  ASSUME_TAC(ISPEC ug CARRIER_SUBGROUP_OF) THEN
  ASSUME_TAC(SPEC m MLPAIR_NEG_ONE_IN_GAMMA0) THEN
  MP_TAC(SPECL [m; top] MLPAIR_FI_GAMMA_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fG")] THEN
  USE_THEN "form" (MP_TAC o SPEC gm o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A1a")
    (CONJUNCTS_THEN2 (LABEL_TAC "A1b")
      (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "A1d"))));;

let MLPAIR_INT_FORM =
  let top = `group_carrier(unit_group(integer_mod_ring M))`
  and gm = `cohcarrier_gamma_h M
              (group_carrier(unit_group(integer_mod_ring M)))`
  and wx = `cohcarrier_fricke_h1 M
              (group_carrier(unit_group(integer_mod_ring M)))
              (x:int^2^2->int)`
  and wy = `cohcarrier_fricke_h1 M
              (group_carrier(unit_group(integer_mod_ring M)))
              (y:int^2^2->int)`
  and wwy = `cohcarrier_fricke_h1 M
               (group_carrier(unit_group(integer_mod_ring M)))
               (cohcarrier_fricke_h1 M
                 (group_carrier(unit_group(integer_mod_ring M)))
                 (y:int^2^2->int)) = y` in
  let INVOLUTION_TAC =
    MATCH_MP_TAC MLPAIR_FRICKE_H1_INVOLUTION THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC (mlpair_mem `y:int^2^2->int` gm) THEN
    SIMP_TAC[MLPAIR_IN_PARABOLIC_HOMS]
  and PARABOLIC_TAC =
    MATCH_MP_TAC MLPAIR_FRICKE_H1_PARABOLIC THEN ASM_REWRITE_TAC[] in
  prove
   (mlpair_form_goal mlpair_int_form_tm,
    GEN_TAC THEN DISCH_THEN(LABEL_TAC "form") THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`M:num`; `x:int^2^2->int`] THEN STRIP_TAC THEN
      mlpair_level_facts_tac `M:num` THEN
      MP_TAC(ISPECL
       [`M:num`; top;
        mk_comb(mk_comb(mlpair_form_var,gm),`x:int^2^2->int`)]
       MLPAIR_FRICKE_H1_FUNCTIONAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "A1a" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`M:num`; `x:int^2^2->int`; `y:int^2^2->int`] THEN
      STRIP_TAC THEN mlpair_level_facts_tac `M:num` THEN
      SUBGOAL_THEN (mk_conj(mlpair_mem wx gm,mlpair_mem wy gm))
      STRIP_ASSUME_TAC THENL [CONJ_TAC THEN PARABOLIC_TAC; ALL_TAC] THEN
      USE_THEN "A1b" (MP_TAC o SPECL [wx; `y:int^2^2->int`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN
      USE_THEN "form" (MP_TAC o SPECL [`M:num`; top; `x:int^2^2->int`; wy] o
        MATCH_MP MLPAIR_FRICKE_INVARIANT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN wwy SUBST1_TAC THENL
       [INVOLUTION_TAC; DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`M:num`; `f:(int^2^2->int)->int`] THEN
      STRIP_TAC THEN mlpair_level_facts_tac `M:num` THEN
      USE_THEN "A1d" (MP_TAC o SPEC
       `\y:int^2^2->int.
          (f:(int^2^2->int)->int)
            (cohcarrier_fricke_h1 M
              (group_carrier(unit_group(integer_mod_ring M))) y)`) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`M:num`; top; `f:(int^2^2->int)->int`]
          MLPAIR_FRICKE_H1_FUNCTIONAL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2->int` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xr")) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:int^2^2->int` THEN DISCH_TAC THEN
      USE_THEN "xr" (MP_TAC o SPEC wy) THEN
      ANTS_TAC THENL [PARABOLIC_TAC; ALL_TAC] THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN wwy SUBST1_TAC THENL
       [INVOLUTION_TAC; DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC
       [`M:num`; `q:num`; `x:int^2^2->int`; `y:int^2^2->int`] THEN
      STRIP_TAC THEN mlpair_level_facts_tac `M:num` THEN
      SUBGOAL_THEN (mlpair_mem wy gm) ASSUME_TAC THENL
       [PARABOLIC_TAC; ALL_TAC] THEN
      USE_THEN "form" (MP_TAC o
        SPECL [`M:num`; top; `q:num`; `x:int^2^2->int`; wy] o
        MATCH_MP MLPAIR_HECKE_T_ADJOINT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC MLPAIR_FRICKE_H1_HECKE_T THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`M:num`; `M':num`; `d:num`; `d':num`; `x:int^2^2->int`;
        `y:int^2^2->int`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
       [MATCH_MP_TAC MLPAIR_LEVEL_LE_NONZERO THEN
        MAP_EVERY EXISTS_TAC
         [`M':num`; top;
          `group_carrier(unit_group(integer_mod_ring M'))`; `d:num`] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ASSUME_TAC(ISPEC `unit_group(integer_mod_ring M)`
        CARRIER_SUBGROUP_OF) THEN
      ASSUME_TAC(ISPEC `unit_group(integer_mod_ring M')`
        CARRIER_SUBGROUP_OF) THEN
      ASSUME_TAC(SPEC `M:num` MLPAIR_NEG_ONE_IN_GAMMA0) THEN
      ASSUME_TAC(SPEC `M':num` MLPAIR_NEG_ONE_IN_GAMMA0) THEN
      SUBGOAL_THEN (mlpair_mem wx gm) ASSUME_TAC THENL
       [PARABOLIC_TAC; ALL_TAC] THEN
      USE_THEN "form" (MP_TAC o
        SPECL [`M:num`; `M':num`; top;
               `group_carrier(unit_group(integer_mod_ring M'))`;
               `d':num`; wx; `y:int^2^2->int`] o
        MATCH_MP MLPAIR_DEG_ADJOINT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC MLPAIR_I_DEG_FRICKE THEN
      ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE TWO MAIN THEOREMS. ML_TPAIR_Q1A: the text of Q1a, from the theorem    *)
(* ML_MANIN_FORM (FLT/manin_pairing.ml): choose b, take the family of        *)
(* MLPAIR_INT_FORM, apply MLPAIR_BASE_CHANGE.                                *)
(* ========================================================================= *)

let ML_TPAIR_Q1A =
  let lam =
   `\M (x:int^2^2->int) (y:int^2^2->int).
       (b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int)
         (cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M)))) x
         (cohcarrier_fricke_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) y)` in
  let th1 = MP (SPEC mlpair_form_var MLPAIR_INT_FORM)
               (ASSUME mlpair_form_body) in
  let th2 = CONV_RULE(LAND_CONV(TOP_DEPTH_CONV BETA_CONV))
                     (ISPEC lam MLPAIR_BASE_CHANGE) in
  CHOOSE (mlpair_form_var,ML_MANIN_FORM) (MP th2 th1);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as they were before this file.                 *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_pairing_saved_interface;;
type_invention_error := ml_aut_pairing_saved_tie;;
