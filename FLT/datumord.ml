(* ========================================================================= *)
(* Local conditions V: a Hecke-Galois datum over T_m with ordinary residual  *)
(* is ordinary at lam when lam || M and lam <> 2. ES2 and the U_p dichotomy  *)
(* are hypotheses at the points, in the form of ES0 and on two algebras: the *)
(* points on HA, Ulam on HA' (gamma0_hecke_algebra M (S DELETE lam)), with a *)
(* ring homomorphism inc : HA -> HA'. The file needs                         *)
(* FLT/ordinarypoints.ml, FLT/datumflat.ml and                               *)
(* FLT/datumlocal.ml.                                                        *)
(*                                                                           *)
(*   GALOIS_REP_EQUIV_OF_EQ, GALOIS_REP_RESIDUAL_ORDINARY_AT_BASE_CHANGE,    *)
(*   GALOIS_REP_ORDINARY_AT_STABLE_LINE and                                  *)
(*   RESIDUE_MAP_RING_OF_NUM_KERNEL: residuals, stable lines and the         *)
(*   residue characteristic.                                                 *)
(*                                                                           *)
(*   POINTS_ES2_ORDINARY_AT and HECKE_LOCAL_ALGEBRA_DATUM_ORDINARY_AT: ES2   *)
(*   at the points, and a datum over T_m is ordinary at lam.                 *)
(* ========================================================================= *)

needs "FLT/ordinarypoints.ml";;
needs "FLT/datumflat.ml";;
needs "FLT/datumlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* Residuals and stable lines. GALOIS_REP_EQUIV_OF_EQ: representations equal *)
(* on the Galois group are equivalent (c = 1).                               *)
(* GALOIS_REP_RESIDUAL_ORDINARY_AT_BASE_CHANGE: along chi with chi(mT)       *)
(* SUBSET M, the residual of the base change is ordinary at p when the       *)
(* residual of rT is (GALOIS_REP_ORDINARY_AT_BASE_CHANGE along the induced   *)
(* T/mT -> R/M, and GALOIS_REP_ORDINARY_AT_EQUIV).                           *)
(* GALOIS_REP_ORDINARY_AT_STABLE_LINE: an ordinary representation over a     *)
(* nontrivial ring has, at each place over p, a nonzero vector whose line is *)
(* stable under the decomposition group. RESIDUE_MAP_RING_OF_NUM_KERNEL: if  *)
(* the residue field has lam = 0 with lam prime, the integers in the maximal *)
(* ideal are the multiples of lam.                                           *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_EQUIV_OF_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        (!g. g IN group_carrier(galois_group(k,l) h) ==> r2 g = r1 g)
        ==> galois_rep_equiv (k,l) h a r1 r2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_rep_equiv] THEN
  EXISTS_TAC `ring_matrix_1 a:R^N^N` THEN
  MP_TAC(ISPEC `general_linear_group(a:R ring):(R^N^N)group` GROUP_INV_ID) THEN
  MP_TAC(ISPEC `general_linear_group(a:R ring):(R^N^N)group` GROUP_ID) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r1:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID]);;

let GALOIS_REP_RESIDUAL_ORDINARY_AT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (R:X ring) Mx (chi:E->X)
    (rT:(B->B)->E^2^2) p.
        ring_homomorphism(Tr,R) chi /\ ring_ideal Tr mT /\ ring_ideal R Mx /\
        (!x. x IN mT ==> chi x IN Mx) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        galois_rep_ordinary_at (k,l) h (quotient_ring Tr mT)
          (\g. ring_matrix_map (ring_coset Tr mT) (rT g)) p
        ==> galois_rep_ordinary_at (k,l) h (quotient_ring R Mx)
              (\g. ring_matrix_map (ring_coset R Mx)
                     (ring_matrix_map chi (rT g))) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Tr:E ring`; `R:X ring`; `chi:E->X`; `mT:E->bool`;
                 `Mx:X->bool`; `rT:(B->B)->E^2^2`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = ring_quotient_lift Tr (mT:E->bool) (ring_coset R (Mx:X->bool) o
                                            (chi:E->X))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k,l) (h:A->B),
                       general_linear_group(quotient_ring Tr (mT:E->bool)))
      (\g. ring_matrix_map (ring_coset Tr mT) ((rT:(B->B)->E^2^2) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `Tr:E ring`;
                         `quotient_ring Tr (mT:E->bool)`;
                         `ring_coset Tr (mT:E->bool)`; `rT:(B->B)->E^2^2`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `quotient_ring R (Mx:X->bool)`;
    `\g. ring_matrix_map (f:(E->bool)->X->bool)
           (ring_matrix_map (ring_coset Tr (mT:E->bool))
              ((rT:(B->B)->E^2^2) g))`]
    GALOIS_REP_ORDINARY_AT_EQUIV) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
                         `quotient_ring Tr (mT:E->bool)`;
                         `quotient_ring R (Mx:X->bool)`;
                         `f:(E->bool)->X->bool`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_OF_EQ THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
                           `quotient_ring Tr (mT:E->bool)`;
                           `quotient_ring R (Mx:X->bool)`;
                           `f:(E->bool)->X->bool`]
        GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `ring_coset R (Mx:X->bool) o (chi:E->X)`;
                   `f:(E->bool)->X->bool`; `ring_coset Tr (mT:E->bool)`;
                   `(rT:(B->B)->E^2^2) g`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `ring_coset R (Mx:X->bool) o (chi:E->X)`;
                   `ring_coset R (Mx:X->bool)`; `chi:E->X`;
                   `(rT:(B->B)->E^2^2) g`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ASM_SIMP_TAC[o_THM];
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `quotient_ring Tr (mT:E->bool)`;
      `quotient_ring R (Mx:X->bool)`; `f:(E->bool)->X->bool`]
      GALOIS_REP_ORDINARY_AT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[]]);;

let GALOIS_REP_ORDINARY_AT_STABLE_LINE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^2^2) p v m.
        ~(ring_1 a = ring_0 a) /\ galois_rep_ordinary_at (k,l) h a r p /\
        valuation_lies_over l (v,m) p
        ==> ?w:R^2. ring_vector a w /\ ~(w = (lambda i. ring_0 a)) /\
                    !g. g IN group_carrier
                              (decomposition_group(k,l) h
                                (m INTER ring_carrier(ring_of_integers l)))
                        ==> ring_matrix_vector_mul a (r g) w IN
                            ring_vector_line a w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_ordinary_at] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(lambda i. (P:R^2^2)$i$1):R^2` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o check (fun th ->
      concl th = `ring_matrix (a:R ring) (P:R^2^2)`)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_unit a (ring_matrix_det a (P:R^2^2))` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_SUB_REFL] THEN
    ASM_REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10]]);;

let RESIDUE_MAP_RING_OF_NUM_KERNEL = prove
 (`!(Tr:E ring) (kf:K ring) (pT:E->K) lam.
        residue_map (Tr,kf) pT /\ prime lam /\ ring_of_num kf lam = ring_0 kf
        ==> !d. ring_of_num Tr d IN ring_kernel (Tr,kf) pT <=> lam divides d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(Tr:E ring,kf:K ring) pT` ASSUME_TAC THENL
   [ASM_MESON_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(kf:K ring) = lam` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_of_num (kf:K ring) lam = ring_0 kf` THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_char(kf:K ring) = 1)` MP_TAC THENL
     [REWRITE_TAC[RING_CHAR_EQ_1] THEN
      ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; RESIDUE_MAP_FIELD];
      ASM_MESON_TAC[prime]];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
    `ring_homomorphism(Tr:E ring,kf:K ring) pT`)] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism between DVRs of characteristic 0 with lam /= 0 in     *)
(* both maximal ideals is injective and reflects units. A nonzero kernel     *)
(* would be a power j^n of the maximal ideal and contain lam^n, which is     *)
(* not 0 in b. If x is a nonunit with hh x a unit, then (lam) = j^e and x^e  *)
(* = lam c, so lam would be a unit in b.                                     *)
(* ------------------------------------------------------------------------- *)

let DVR_HOMOMORPHISM_LAM_INJECTIVE_LOCAL = prove
 (`!(a:P ring) (b:C ring) j jb (hh:P->C) lam.
        DVR a /\ maximal_ideal a j /\ ring_char a = 0 /\
        ring_of_num a lam IN j /\
        DVR b /\ maximal_ideal b jb /\ ring_char b = 0 /\
        ring_of_num b lam IN jb /\
        ring_homomorphism(a,b) hh /\ ~(lam = 0)
        ==> (!x. x IN ring_carrier a /\ hh x = ring_0 b ==> x = ring_0 a) /\
            (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                 ==> ring_unit a x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_ring(a:P ring) /\ local_ring(b:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (a:P ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (hh:P->C)(ring_pow a (ring_of_num (a:P ring) lam) n) =
        ring_of_num (b:C ring) (lam EXP n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_num (a:P ring) lam`; `n:num`]
      (MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(a:P ring,b:C ring) hh`))) THEN
    REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_OF_NUM_EXP; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism(a:P ring,b:C ring) hh`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(ring_of_num (b:C ring) (lam EXP n) = ring_0 b)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(b:C ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ring_unit (b:C ring) (ring_of_num b lam)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:C ring`; `jb:C->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM
      `\s. ring_of_num (b:C ring) lam IN s`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:P` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `?n. ring_kernel(a:P ring,b:C ring) hh = ideal_pow a j n`
    (X_CHOOSE_TAC `n:num`) THENL
     [MATCH_MP_TAC DVR_IDEAL_MAXIMAL_POW THEN
      ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
      REWRITE_TAC[EXTENSION; IN_SING; ring_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:P`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow a (ring_of_num (a:P ring) lam) n IN
      ring_kernel(a,b:C ring) hh`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:P` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:P) IN j` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:P ring`; `j:P->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?e. ideal_generated (a:P ring) {ring_of_num a lam} = ideal_pow a j e`
    (X_CHOOSE_TAC `e:num`) THENL
     [MATCH_MP_TAC DVR_IDEAL_MAXIMAL_POW THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`a:P ring`; `{ring_of_num (a:P ring) lam}`;
                     `ring_of_num (a:P ring) lam`] IDEAL_GENERATED_INC) THEN
      ASM_REWRITE_TAC[IN_SING; SING_SUBSET; RING_OF_NUM] THEN
      UNDISCH_TAC `ring_char(a:P ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow a (x:P) e IN ideal_generated a {ring_of_num (a:P ring) lam}`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[IDEAL_GENERATED_SING; RING_OF_NUM; IN_ELIM_THM; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:P` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    SUBGOAL_THEN
     `ring_unit (b:C ring)
        (ring_mul b (ring_of_num b lam) ((hh:P->C) c))`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (b:C ring) (ring_of_num b lam) ((hh:P->C) c) =
        ring_pow b (hh x) e`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`x:P`; `e:num`] (MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(a:P ring,b:C ring) hh`))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[RING_OF_NUM;
          MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism(a:P ring,b:C ring) hh`);
          MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
            (ASSUME `ring_homomorphism(a:P ring,b:C ring) hh`)];
        ASM_SIMP_TAC[RING_UNIT_POW]];
      SUBGOAL_THEN `(hh:P->C) c IN ring_carrier b` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `a:P ring` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_UNIT_MUL_EQ; RING_OF_NUM]]]]);;

(* ------------------------------------------------------------------------- *)
(* ES2 at the points with the U_p dichotomy, both in the form of ES0 and on  *)
(* two algebras: the points live on HA (gamma0_hecke_algebra M S), Ulam in   *)
(* HA' (gamma0_hecke_algebra M (S DELETE lam)), with a ring homomorphism inc *)
(* : HA -> HA'. ES2 asks for                                                 *)
(* an extension chi' of the point to HA' with chi'(Ulam) a unit, and the     *)
(* first alternative of the dichotomy gives one along a homomorphism hh to a *)
(* complete DVR. POINTS_ES2_ORDINARY_AT: at each point the dichotomy gives   *)
(* such an extension, since its other alternative (no line stable under a    *)
(* decomposition group at lam) contradicts the ordinary residual, and hh is  *)
(* injective and reflects units (DVR_HOMOMORPHISM_LAM_INJECTIVE_LOCAL). ES2  *)
(* applies to the base change there, these points are still jointly          *)
(* injective, and GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC gives rT ordinary *)
(* at lam. Generic in the types P of the points, C of their extensions and D *)
(* of HA'. HECKE_LOCAL_ALGEBRA_DATUM_ORDINARY_AT: a datum over T_m with      *)
(* absolutely irreducible and ordinary residual is ordinary at lam when      *)
(* lam || M and lam <> 2 (with ES2 and the dichotomy at the points of        *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED, the cyclotomic      *)
(* determinant of HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC, and Qbar's       *)
(* inertia elements at lam as hypotheses).                                   *)
(* ------------------------------------------------------------------------- *)

let POINTS_ES2_ORDINARY_AT = prove
 (`!(k:Q ring) (O:B ring) (kf:K ring) (pl:B->K) (HA:A ring) (Tr:E ring)
    (pT:E->K) (pr:A->E) (Ttl:num->A) (HA':D ring) (inc:A->D) Ulam
    (rT:(Q->Q)->E^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        residue_map (O,kf) pl /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        residue_map (Tr,kf) pT /\ ring_homomorphism(HA,Tr) pr /\
        (!p. Ttl p IN ring_carrier HA) /\ ring_homomorphism(HA,HA') inc /\
        Ulam IN ring_carrier HA' /\
        galois_rep_adic (subfield_generated k {},k) I
          Tr (ring_kernel (Tr,kf) pT) rT /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring Tr (ring_kernel (Tr,kf) pT))
          (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                 (rT g)) /\
        galois_rep_ordinary_at (subfield_generated k {},k) I
          (quotient_ring Tr (ring_kernel (Tr,kf) pT))
          (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                 (rT g)) lam /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          Tr (ring_kernel (Tr,kf) pT) rT lam /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace Tr (rT f) = pr (Ttl p) /\
                ring_matrix_det Tr (rT f) = ring_of_num Tr p) /\
        (!v m. valuation_lies_over k (v,m) lam
               ==> ?g a. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                         (!x. x IN ring_carrier k /\
                              ring_pow k x lam = ring_1 k
                              ==> g x = ring_pow k x a) /\
                         ~((a == 1) (mod lam))) /\
        (?n (A:num->P ring) hA chi.
            (!i. i < n
                 ==> DVR(A i) /\
                     (?Mi. maximal_ideal (A i) Mi /\
                           adically_complete (A i) Mi /\
                           FINITE(ring_carrier(quotient_ring (A i) Mi))) /\
                     ring_char(A i) = 0 /\
                     ring_homomorphism(O,A i) (hA i) /\
                     (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                          ==> ring_unit O c) /\
                     ring_homomorphism(Tr,A i) (chi i) /\
                     (!x. x IN ring_carrier Tr /\ ring_unit (A i) (chi i x)
                          ==> ring_unit Tr x)) /\
            (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (A i))
                 ==> x = ring_0 Tr)) /\
        (!(a:P ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->P^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p) /\
                  lam divides M /\ ~(lam EXP 2 divides M) /\ ~(lam = 2)
                  ==> (?(b:C ring) hh jb chi'.
                         ring_homomorphism(a,b) hh /\
                         DVR b /\ maximal_ideal b jb /\
                         adically_complete b jb /\
                         FINITE(ring_carrier(quotient_ring b jb)) /\
                         ring_char b = 0 /\ ring_of_num b lam IN jb /\
                         ring_homomorphism(HA',b) chi' /\
                         (!t. t IN ring_carrier HA
                              ==> chi'(inc t) = hh(chi t)) /\
                         ring_unit b (chi' Ulam)) \/
                      (!v m. valuation_lies_over k (v,m) lam
                             ==> !w. ring_vector (quotient_ring a j) w /\
                                     ~(w = (lambda i.
                                             ring_0 (quotient_ring a j)))
                                     ==> ?g. g IN group_carrier
                                               (decomposition_group
                                                 (subfield_generated k {},k) I
                                                 (m INTER ring_carrier
                                                   (ring_of_integers k))) /\
                                             ~(ring_matrix_vector_mul
                                                 (quotient_ring a j)
                                                 (ring_matrix_map
                                                   (ring_coset a j) (rho g))
                                                 w IN
                                               ring_vector_line
                                                 (quotient_ring a j) w))) /\
        (!(b:C ring) jb al chi.
            DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
            FINITE(ring_carrier(quotient_ring b jb)) /\ ring_char b = 0 /\
            ring_of_num b lam IN jb /\
            ring_homomorphism(HA,b) chi /\ (!p. al p = chi(Ttl p)) /\
            (?chi'. ring_homomorphism(HA',b) chi' /\
                    (!t. t IN ring_carrier HA ==> chi'(inc t) = chi t) /\
                    ring_unit b (chi' Ulam))
            ==> !(rho:(Q->Q)->C^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    b jb rho /\
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring b jb)
                    (\g. ring_matrix_map (ring_coset b jb) (rho g)) /\
                  galois_rep_ordinary_at
                    (subfield_generated k {},k) I
                    (quotient_ring b jb)
                    (\g. ring_matrix_map (ring_coset b jb) (rho g)) lam /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace b (rho f) = al p /\
                          ring_matrix_det b (rho f) = ring_of_num b p) /\
                  lam divides M /\ ~(lam = 2)
                  ==> galois_rep_ordinary_at
                        (subfield_generated k {},k) I b rho lam) /\
        prime lam /\ ~(lam = 2) /\ lam divides M /\ ~(lam EXP 2 divides M)
        ==> galois_rep_ordinary_at (subfield_generated k {},k) I
              Tr rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Mx:num->P->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
      RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
      can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
  SUBGOAL_THEN `ring_homomorphism(Tr:E ring,kf:K ring) pT` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `local_ring(Tr:E ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ring_of_num Tr d IN ring_kernel (Tr:E ring,kf:K ring) pT <=>
        lam divides d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_RING_OF_NUM_KERNEL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism(O:B ring,kf:K ring) pl` ASSUME_TAC THENL
     [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf:K ring) pl` THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_homomorphism(Tr,(A:num->P ring) i) ((chi:num->E->P) i) /\
            local_ring (A i) /\ maximal_ideal (A i) ((Mx:num->P->bool) i) /\
            ring_ideal (A i) (Mx i) /\
            (!x. x IN ring_kernel (Tr:E ring,kf:K ring) pT
                 ==> chi i x IN Mx i) /\
            (!y. y IN Mx i <=>
                 y IN ring_carrier (A i) /\ ~ring_unit (A i) y) /\
            ring_of_num (A i) lam IN Mx i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    SUBGOAL_THEN `local_ring((A:num->P ring) i)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN (Mx:num->P->bool) i <=>
          y IN ring_carrier ((A:num->P ring) i) /\ ~ring_unit (A i) y`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(A:num->P ring) i`; `(Mx:num->P->bool) i`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `x:E` THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
      MP_TAC(ISPECL
         [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `x:E`] RESIDUE_MAP_UNIT) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    SUBGOAL_THEN
     `ring_of_num ((A:num->P ring) i) lam =
      (hA:num->B->P) i (ring_of_num O lam)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num O lam:B` o check (fun th ->
        can (find_term ((=) `hA:num->B->P`)) (concl th) &&
        can (find_term ((=) `ring_unit (O:B ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `ring_of_num O lam:B`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf) (pl:B->K)` THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `?v m. valuation_lies_over k (v:Q->bool,m) lam` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:Q->bool` (X_CHOOSE_TAC `m0:Q->bool`));
    REWRITE_TAC[galois_rep_ordinary_at] THEN ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group Tr) (rT:(Q->Q)->E^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?(b:C ring) hh jb (chi':D->C).
              ring_homomorphism((A:num->P ring) i,b) hh /\
              (!x. x IN ring_carrier (A i) /\ hh x = ring_0 b
                   ==> x = ring_0 (A i)) /\
              (!x. x IN ring_carrier (A i) /\ ring_unit b (hh x)
                   ==> ring_unit (A i) x) /\
              DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
              FINITE(ring_carrier(quotient_ring b jb)) /\ ring_char b = 0 /\
              ring_of_num b lam IN jb /\
              ring_homomorphism(HA',b) chi' /\
              (!t. t IN ring_carrier HA
                   ==> chi'((inc:A->D) t) =
                       hh((chi:num->E->P) i ((pr:A->E) t))) /\
              ring_unit b (chi' Ulam)`
  MP_TAC THENL
   [ X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `local_ring:(P)ring->bool`)) (concl th) &&
        not(can (find_term ((=) `hA:num->B->P`)) (concl th)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
       [`(A:num->P ring) i`; `(Mx:num->P->bool) i`;
         `\p. (chi:num->E->P) i ((pr:A->E) ((Ttl:num->A) p))`;
         `(chi:num->E->P) i o (pr:A->E)`] o
      check (fun th ->
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "decomposition_group")) (concl th))) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC
         `\g. ring_matrix_map ((chi:num->E->P) i)
                ((rT:(Q->Q)->E^2^2) g)`)] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL
           [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
             `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
             `(A:num->P ring) i`; `(Mx:num->P->bool) i`; `(chi:num->E->P) i`;
             `rT:(Q->Q)->E^2^2`] GALOIS_REP_ADIC_BASE_CHANGE) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
        ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_matrix (Tr:E ring) ((rT:(Q->Q)->E^2^2) f)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
        EXISTS_TAC
         `galois_group(subfield_generated (k:Q ring) {},k) I` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                          (f:Q->Q)` THEN
        SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ISPECL
         [`Tr:E ring`; `(A:num->P ring) i`; `(chi:num->E->P) i`]
        RING_MATRIX_TRACE_MAP;
        ISPECL
         [`Tr:E ring`; `(A:num->P ring) i`; `(chi:num->E->P) i`]
        RING_MATRIX_DET_MAP] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`;
           `f:Q->Q`] o check (fun th ->
          can (find_term ((=) `rT:(Q->Q)->E^2^2`)) (concl th) &&
          can (find_term ((=) `Ttl:num->A`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `b:C ring` (X_CHOOSE_THEN `hh:P->C`
        (X_CHOOSE_THEN `jb:C->bool` (X_CHOOSE_THEN `chi':D->C`
          STRIP_ASSUME_TAC)))) THEN
      MAP_EVERY EXISTS_TAC
       [`b:C ring`; `hh:P->C`; `jb:C->bool`; `chi':D->C`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DVR_HOMOMORPHISM_LAM_INJECTIVE_LOCAL THEN
      MAP_EVERY EXISTS_TAC
       [`(Mx:num->P->bool) i`; `jb:C->bool`; `lam:num`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SMT_TAC[PRIME_0];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`v0:Q->bool`; `m0:Q->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
         `quotient_ring ((A:num->P ring) i) ((Mx:num->P->bool) i)`;
         `\g. ring_matrix_map
                (ring_coset ((A:num->P ring) i) ((Mx:num->P->bool) i))
                (ring_matrix_map ((chi:num->E->P) i) ((rT:(Q->Q)->E^2^2) g))`;
         `lam:num`; `v0:Q->bool`; `m0:Q->bool`]
      GALOIS_REP_ORDINARY_AT_STABLE_LINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING];
        MATCH_MP_TAC(ISPECL
           [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
             `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
             `(A:num->P ring) i`; `(Mx:num->P->bool) i`; `(chi:num->E->P) i`;
             `rT:(Q->Q)->E^2^2`; `lam:num`]
          GALOIS_REP_RESIDUAL_ORDINARY_AT_BASE_CHANGE) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[] THEN SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num->C ring` (X_CHOOSE_THEN `H:num->P->C`
      (X_CHOOSE_THEN `J:num->C->bool` (X_CHOOSE_THEN `Cp:num->D->C`
        ASSUME_TAC)))) THEN
  MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
       `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
       `B:num->C ring`; `\i (x:E). (H:num->P->C) i ((chi:num->E->P) i x)`;
       `n:num`; `rT:(Q->Q)->E^2^2`; `lam:num`]
    GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `(A:num->P ring) i` THEN ASM_SIMP_TAC[ETA_AX];
    X_GEN_TAC `x:E` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        can (find_term ((=) `ring_0 (Tr:E ring)`)) (concl th) &&
        can (find_term ((=) `chi:num->E->P`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(chi:num->E->P) i x IN ring_carrier ((A:num->P ring) i)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`Tr:E ring`; `(A:num->P ring) i`;
           `(chi:num->E->P) i`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `H:num->P->C`)) (concl th) &&
        can (find_term ((=) `J:num->C->bool`)) (concl th))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `local_ring:(P)ring->bool`)) (concl th) &&
        not(can (find_term ((=) `hA:num->B->P`)) (concl th)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `H:num->P->C`)) (concl th) &&
        can (find_term ((=) `J:num->C->bool`)) (concl th))) THEN
    SUBGOAL_THEN
     `ring_homomorphism(Tr,(B:num->C ring) i)
        (\x. (H:num->P->C) i ((chi:num->E->P) i x))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
      EXISTS_TAC `(A:num->P ring) i` THEN ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `local_ring((B:num->C ring) i)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN (J:num->C->bool) i <=>
          y IN ring_carrier ((B:num->C ring) i) /\ ~ring_unit (B i) y`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(B:num->C ring) i`; `(J:num->C->bool) i`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_kernel (Tr:E ring,kf:K ring) pT
          ==> (H:num->P->C) i ((chi:num->E->P) i x) IN (J:num->C->bool) i`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(chi:num->E->P) i x IN (Mx:num->P->bool) i` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_forall(concl th) && is_eq(snd(dest_forall(concl th))) &&
        can (find_term ((=) `J:num->C->bool`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
       [`(B:num->C ring) i`; `(J:num->C->bool) i`;
         `\p. (H:num->P->C) i
                ((chi:num->E->P) i ((pr:A->E) ((Ttl:num->A) p)))`;
         `(\x. (H:num->P->C) i ((chi:num->E->P) i x)) o (pr:A->E)`] o
      check (fun th ->
        can (find_term ((=) `DVR:(C)ring->bool`)) (concl th) &&
        not(can (find_term ((=) `DVR:(P)ring->bool`)) (concl th)))) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `(Cp:num->D->C) i` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC
         `\g. ring_matrix_map (\x. (H:num->P->C) i ((chi:num->E->P) i x))
                ((rT:(Q->Q)->E^2^2) g)`) THEN
      REWRITE_TAC[]] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
         [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
           `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
           `(B:num->C ring) i`; `(J:num->C->bool) i`;
           `\x. (H:num->P->C) i ((chi:num->E->P) i x)`;
           `rT:(Q->Q)->E^2^2`] GALOIS_REP_ADIC_BASE_CHANGE) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      MATCH_MP_TAC(ISPECL
         [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
           `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
           `(B:num->C ring) i`; `(J:num->C->bool) i`;
           `\x. (H:num->P->C) i ((chi:num->E->P) i x)`;
           `rT:(Q->Q)->E^2^2`]
        GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC(ISPECL
         [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
           `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
           `(B:num->C ring) i`; `(J:num->C->bool) i`;
           `\x. (H:num->P->C) i ((chi:num->E->P) i x)`;
           `rT:(Q->Q)->E^2^2`; `lam:num`]
        GALOIS_REP_RESIDUAL_ORDINARY_AT_BASE_CHANGE) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix (Tr:E ring) ((rT:(Q->Q)->E^2^2) f)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
        EXISTS_TAC
         `galois_group(subfield_generated (k:Q ring) {},k) I` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                          (f:Q->Q)` THEN
        SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ISPECL
         [`Tr:E ring`; `(B:num->C ring) i`;
           `\x. (H:num->P->C) i ((chi:num->E->P) i x)`]
        RING_MATRIX_TRACE_MAP;
        ISPECL
         [`Tr:E ring`; `(B:num->C ring) i`;
           `\x. (H:num->P->C) i ((chi:num->E->P) i x)`]
        RING_MATRIX_DET_MAP] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`;
           `f:Q->Q`] o check (fun th ->
          can (find_term ((=) `rT:(Q->Q)->E^2^2`)) (concl th) &&
          can (find_term ((=) `Ttl:num->A`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]]]);;

let HECKE_LOCAL_ALGEBRA_DATUM_ORDINARY_AT = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A) (HA':D ring) (inc:A->D) Ulam
    (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        ring_homomorphism(HA,kf) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) mb w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA) /\
        (!p. Ttl p IN ring_carrier HA) /\ ring_homomorphism(HA,HA') inc /\
        Ulam IN ring_carrier HA' /\
        FINITE S /\
        galois_rep_adic (subfield_generated k {},k) I
          (hecke_local_algebra O HA kf pl theta)
          (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                       (hecke_local_residue O HA kf pl theta)) rT /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring (hecke_local_algebra O HA kf pl theta)
             (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                          (hecke_local_residue O HA kf pl theta)))
          (\g. ring_matrix_map
                 (ring_coset (hecke_local_algebra O HA kf pl theta)
                    (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                 (hecke_local_residue O HA kf pl theta)))
                 (rT g)) /\
        galois_rep_ordinary_at (subfield_generated k {},k) I
          (quotient_ring (hecke_local_algebra O HA kf pl theta)
             (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                          (hecke_local_residue O HA kf pl theta)))
          (\g. ring_matrix_map
                 (ring_coset (hecke_local_algebra O HA kf pl theta)
                    (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                 (hecke_local_residue O HA kf pl theta)))
                 (rT g)) lam /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                hecke_local_projection O HA kf pl theta (Ttl p) /\
                ring_matrix_det (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                ring_of_num (hecke_local_algebra O HA kf pl theta) p) /\
        (!v m. valuation_lies_over k (v,m) lam
               ==> ?g a. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                         (!x. x IN ring_carrier k /\
                              ring_pow k x lam = ring_1 k
                              ==> g x = ring_pow k x a) /\
                         ~((a == 1) (mod lam))) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->
                       (((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool)^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p) /\
                  lam divides M /\ ~(lam EXP 2 divides M) /\ ~(lam = 2)
                  ==> (?(b:C ring) hh jb chi'.
                         ring_homomorphism(a,b) hh /\
                         DVR b /\ maximal_ideal b jb /\
                         adically_complete b jb /\
                         FINITE(ring_carrier(quotient_ring b jb)) /\
                         ring_char b = 0 /\ ring_of_num b lam IN jb /\
                         ring_homomorphism(HA',b) chi' /\
                         (!t. t IN ring_carrier HA
                              ==> chi'(inc t) = hh(chi t)) /\
                         ring_unit b (chi' Ulam)) \/
                      (!v m. valuation_lies_over k (v,m) lam
                             ==> !w. ring_vector (quotient_ring a j) w /\
                                     ~(w = (lambda i.
                                             ring_0 (quotient_ring a j)))
                                     ==> ?g. g IN group_carrier
                                               (decomposition_group
                                                 (subfield_generated k {},k) I
                                                 (m INTER ring_carrier
                                                   (ring_of_integers k))) /\
                                             ~(ring_matrix_vector_mul
                                                 (quotient_ring a j)
                                                 (ring_matrix_map
                                                   (ring_coset a j) (rho g))
                                                 w IN
                                               ring_vector_line
                                                 (quotient_ring a j) w))) /\
        (!(b:C ring) jb al chi.
            DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
            FINITE(ring_carrier(quotient_ring b jb)) /\ ring_char b = 0 /\
            ring_of_num b lam IN jb /\
            ring_homomorphism(HA,b) chi /\ (!p. al p = chi(Ttl p)) /\
            (?chi'. ring_homomorphism(HA',b) chi' /\
                    (!t. t IN ring_carrier HA ==> chi'(inc t) = chi t) /\
                    ring_unit b (chi' Ulam))
            ==> !(rho:(Q->Q)->C^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    b jb rho /\
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring b jb)
                    (\g. ring_matrix_map (ring_coset b jb) (rho g)) /\
                  galois_rep_ordinary_at
                    (subfield_generated k {},k) I
                    (quotient_ring b jb)
                    (\g. ring_matrix_map (ring_coset b jb) (rho g)) lam /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace b (rho f) = al p /\
                          ring_matrix_det b (rho f) = ring_of_num b p) /\
                  lam divides M /\ ~(lam = 2)
                  ==> galois_rep_ordinary_at
                        (subfield_generated k {},k) I b rho lam) /\
        prime lam /\ ~(lam = 2) /\ lam divides M /\ ~(lam EXP 2 divides M)
        ==> galois_rep_ordinary_at (subfield_generated k {},k) I
              (hecke_local_algebra O HA kf pl theta) rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. FINITE b /\
        module_basis integer_ring
          (algebra_module (integer_ring,HA) (ring_of_int (HA:A ring))) b`
  ASSUME_TAC THENL
   [EXISTS_TAC `IMAGE (w:num->A) {i | i < mb}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC FREE_BASIS_IMP_MODULE_BASIS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
    `theta:A->K`;
    `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
    `S:num->bool`; `lam:num`] HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`;
                                  `f:Q->Q`] o check (fun th ->
      can (find_term ((=)
        `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`))
        (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_matrix_det")) (concl th))) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `HA:A ring`;
    `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `hecke_local_projection (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `Ttl:num->A`; `HA':D ring`; `inc:A->D`; `Ulam:D`;
    `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
    `M:num`; `S:num->bool`; `lam:num`]
   (INST_TYPE [`:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)`,
               `:P`]
     POINTS_ES2_ORDINARY_AT)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`; `mb:num`; `w:num->A`]
    HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  SIMP_TAC[] THEN MESON_TAC[]);;
