(* ========================================================================= *)
(* Modularity lifting, the R = T instances: THE TYPE                         *)
(* BRIDGE. The R = T theorems (twtowerh1.ml, ladderrt.ml,                    *)
(* ladderord.ml) ask of a representation rhoT of G_S over a complete local   *)
(* ring that at every level n the class of its reduction modulo the          *)
(* (n+1)-st power of the maximal ideal lies in deformations_cond .. (a       *)
(* fixed determinant, a family of local conditions restricted along res, an  *)
(* open kernel): the "type clause". The suppliers of representations         *)
(* (the Hecke ring, the Tate module of the curve) conclude predicates on a   *)
(* representation rho of ALL of GQ: galois_rep_adic, galois_rep_unramified_  *)
(* at, galois_rep_det_cyclotomic, galois_rep_flat_at,                        *)
(* galois_rep_strict_ordinary_at, galois_rep_unipotent_on_inertia_at.        *)
(* This file goes from the second to the first. No new constant.             *)
(*                                                                           *)
(* THE FRAME. (qb,Sp,G',top',res) the setting of the R = T theorems (GQ the  *)
(* Galois group of qb over its prime field, G' = G_S, res the restriction);  *)
(* pa : a -> k a residue map (a local, k its residue field), ha : l -> a;    *)
(* rho : GQ -> GL2(a) with the predicates; rhoS ANY function with rhoS (res  *)
(* f) = rho f on GQ.                                                         *)
(*                                                                           *)
(*   ML_TYPE_CLASS_GEN        the assembly: a                                *)
(*                            lift with the determinant, the family and the  *)
(*                            kernel condition has its class in the set      *)
(*   ML_TYPE_FACTOR_EXISTS    rhoS exists when rho is adic over a Noetherian *)
(*                            local ring and unramified outside Sp           *)
(*   ML_TYPE_FACTOR      TB0  rhoS is a homomorphism of G_S reducing to r;   *)
(*                            at every level a lift of r with open kernel    *)
(*   ML_TYPE_DET         TB1  det = (coset o ha) o delta' at every level,    *)
(*                            from galois_rep_det_cyclotomic                 *)
(*   ML_TYPE_FLAT        TB2  flat_condition and the kernel condition at p,  *)
(*                            from galois_rep_flat_at                        *)
(*   ML_TYPE_UNIPOTENT   TB3  unipotent_condition and the kernel condition   *)
(*                            at q, from galois_rep_unipotent_on_inertia_at  *)
(*   ML_TYPE_STRICT      TB4  strict_ordinary_condition and the kernel       *)
(*                            condition at p, from galois_rep_strict_        *)
(*                            ordinary_at                                    *)
(*   ML_TYPE_CLAUSE_FLAT, ML_TYPE_CLAUSE_STRICT                              *)
(*                            the type clause in the text of the R = T       *)
(*                            theorems                                       *)
(*                                                                           *)
(* HOW THE PROOFS GO. (1) Factorization: modulo every power of the maximal   *)
(* ideal the reduction of rho is at finite level and unramified outside Sp,  *)
(* so it takes one value on elements with the same restriction (twtower.ml:  *)
(* GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS); the ring is separated (Krull).    *)
(* res is an epimorphism of GQ onto G_S, so rhoS is a homomorphism of G_S.   *)
(* (2) Open kernels: the kernel of the reduction of rhoS is the image under  *)
(* res of the kernel of the reduction of rho, which is open in GQ; res is an *)
(* open map (compact groups). The kernel condition at a decomposition group  *)
(* follows by restriction along res, which is continuous. (3) Local          *)
(* conditions: the galois_rep_* predicates speak of every place over the     *)
(* prime and (for the flat one) of every finite quotient; they are           *)
(* specialized to the one place (Vq v,Mq v) and to the quotient by the       *)
(* (n+1)-st power of the maximal ideal (finite: k finite, a Noetherian), and *)
(* carried to the quotient ring by the base change theorems. On GQ the lift  *)
(* restricted along res is the matrix action of the reduction of rho, and    *)
(* the conditions of the families are read off the matrices: the             *)
(* characteristic polynomial for the unipotent one, the line through the     *)
(* first column of a matrix of unit determinant for the strictly ordinary    *)
(* one (the twin here of ORDINARY_CONDITION_OF_MATRIX_ORDINARY_LINE).        *)
(* For the strict condition p^(n+1) = 0 in the quotient turns the p-adic     *)
(* congruence between the two scalars into an equality.                      *)
(*                                                                           *)
(* The first section holds ten general lemmas. The file pins the numeral     *)
(* priorities after its needs lines and restores the interface at its end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

let ml_rt_type_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/twpresentationflat.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/complexconj.ml";;
needs "FLT/contduality.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/sunit_h3.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/gstail.ml";;
needs "FLT/poitoutate.ml";;
needs "FLT/gsselmer.ml";;
needs "FLT/levelbounds.ml";;
needs "FLT/tamepowers.ml";;
needs "FLT/flatrep_padic.ml";;
needs "FLT/flattangent.ml";;
needs "FLT/ordline.ml";;
needs "FLT/flatordline.ml";;
needs "FLT/ordinaryline_lemmas.ml";;
type_invention_error := false;;
needs "FLT/galrepdeform.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/flatrep.ml";;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := true;;

let ml_rt_type_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE ASSEMBLY. A lift that has the determinant, the family and the kernel  *)
(* condition has its class in deformations_cond of that problem. So a type   *)
(* clause of the R = T theorems comes down, at every level n, to four        *)
(* statements about the one lift: mlt0_type_reduce gives them as the exact   *)
(* antecedents, in the variables of the clause.                              *)
(* ========================================================================= *)

let ML_TYPE_CLASS_GEN = prove
 (`!(G:H group) n (k:K ring) (rb:H->(num->K)->num->K)
    (a:B ring) (h:L->B) (p:B->K) (delta:H->L) (U:W->bool) (res:E->H)
    (Q:W->(B ring#(L->B)#(B->K))->(E->(num->B)->num->B)->bool)
    (kers:(H->bool)->bool) (rho:H->(num->B)->num->B).
        deformation_lift G n k rb a p rho /\
        fixed_determinant G n delta (a,h,p) rho /\
        (!v. v IN U ==> Q v (a,h,p) (\f. rho (res f))) /\
        lift_kernel G n a rho IN kers
        ==> deformation_class G n k rb a p rho IN
            deformations_cond G n k rb (a,h,p)
              (\x rr. fixed_determinant G n delta x rr /\
                      family_condition U
                        (\v. restriction_condition res (Q v)) x rr /\
                      kernel_condition G n kers x rr)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[deformations_cond; IN_ELIM_THM] THEN
  EXISTS_TAC `rho:H->(num->B)->num->B` THEN
  ASM_REWRITE_TAC[family_condition; restriction_condition;
                  kernel_condition]);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A map that a homomorphism factors through along an epimorphism is a       *)
(* homomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_THROUGH_EPIMORPHISM = prove
 (`!(G:A group) (H:B group) (J:C group) (f:A->B) (r:A->C) (r':B->C).
        group_epimorphism (G,H) f /\ group_homomorphism (G,J) r /\
        (!x. x IN group_carrier G ==> r'(f x) = r x)
        ==> group_homomorphism (H,J) r'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_epimorphism] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `group_carrier (H:B group)`)) THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(r':B->C) (f (group_mul G (x:A) y))` THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(r:A->C) (group_mul G x y)` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the lift given by a matrix representation is the kernel of  *)
(* the representation.                                                       *)
(* ------------------------------------------------------------------------- *)

let LIFT_KERNEL_MATRIX_ACTION = prove
 (`!(G:H group) (a:A ring) (r:H->A^N^N).
        group_homomorphism (G,general_linear_group a) r
        ==> lift_kernel G (dimindex(:N)) a (matrix_action a r) =
            {x | x IN group_carrier G /\ r x = ring_matrix_1 a}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lift_kernel; EXTENSION; IN_ELIM_THM; matrix_action] THEN
  X_GEN_TAC `x:H` THEN
  ASM_CASES_TAC `(x:H) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
  EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The characteristic polynomial of the identity matrix is (X - 1)^N.        *)
(* So a lift that is given on a set N by matrices with the characteristic    *)
(* polynomial of the identity has unipotent.ml's unipotent_condition on N.   *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_CHARPOLY_1 = prove
 (`!(a:A ring).
        ring_matrix_charpoly a (ring_matrix_1 a:A^N^N) =
        poly_pow a (poly_sub a (poly_var a one) (poly_const a (ring_1 a)))
                 (dimindex(:N))`,
  GEN_TAC THEN REWRITE_TAC[ring_matrix_charpoly] THEN
  MP_TAC(ISPECL [`a:A ring`; `1..dimindex(:N)`] RING_CHARPOLY_ID) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_CHARPOLY_EQ THEN
  SIMP_TAC[IN_NUMSEG; ring_matrix_1; LAMBDA_BETA]);;

let UNIPOTENT_CONDITION_OF_MATRIX_CHARPOLY = prove
 (`!(b:B ring) (rho:E->(num->B)->num->B) (r:E->B^2^2) (N:E->bool)
    (hb:L->B) (pb:B->K).
        ~(ring_1 b = ring_0 b) /\
        (!x. x IN N
             ==> ring_matrix b (r x) /\ rho x = matrix_action b r x /\
                 ring_matrix_charpoly b (r x) =
                 ring_matrix_charpoly b (ring_matrix_1 b:B^2^2))
        ==> unipotent_condition 2 N (b,hb,pb) rho`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[unipotent_condition] THEN
  X_GEN_TAC `x:E` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:E`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`b:B ring`; `r:E->B^2^2`; `x:E`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_MATRIX_CHARPOLY_1; DIMINDEX_2]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism into a ring in which p^e = 0 turns a congruence       *)
(* modulo (p^e) to a natural number c into the equality with c.              *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_OF_NUM_CONG_NILPOTENT = prove
 (`!(l0:L ring) (b:B ring) (hh:L->B) y c p e.
        ring_homomorphism (l0,b) hh /\ y IN ring_carrier l0 /\
        ring_pow b (ring_of_num b p) e = ring_0 b /\
        ring_sub l0 y (ring_of_num l0 c) IN
        ideal_generated l0 {ring_of_num l0 (p EXP e)}
        ==> hh y = ring_of_num b c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub b ((hh:L->B) y) (ring_of_num b c) IN
    ideal_generated b {ring_of_num b (p EXP e)}`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_OF_NUM]) THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `l0:L ring` THEN ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) IN_IDEAL_GENERATED_SING_EQ o snd) THEN
    REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RING_OF_NUM_EXP; IDEAL_GENERATED_0; IN_SING] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The line through the first column of a 2 x 2 matrix P of unit determinant *)
(* over a local ring, in the free module of rank 2 (vectors indexed from 0): *)
(* the column is unimodular; a matrix that multiplies it by a scalar acts on *)
(* its image by that scalar; and "m v - z v lies on the line" is the         *)
(* condition "m acts by z modulo the line" of ordinary.ml. These are the     *)
(* steps of ladderord.ml's ORDINARY_CONDITION_OF_MATRIX_ORDINARY_LINE, made  *)
(* lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_COLUMN_UNIMODULAR_2 = prove
 (`!(b:B ring) (P:B^2^2).
        local_ring b /\ ring_matrix b P /\ ring_unit b (ring_matrix_det b P)
        ==> ring_vector b ((lambda i. P$i$1):B^2) /\
            unshift_vector ((lambda i. P$i$1):B^2) IN
            group_carrier(FST(free_module b {i:num | i < 2})) /\
            (ring_unit b (unshift_vector ((lambda i. P$i$1):B^2) 0) \/
             ring_unit b (unshift_vector ((lambda i. P$i$1):B^2) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `cl = (lambda i. (P:B^2^2)$i$1):B^2` THEN
  SUBGOAL_THEN `ring_vector (b:B ring) (cl:B^2)` ASSUME_TAC THENL
   [EXPAND_TAC "cl" THEN REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ring_matrix; DIMINDEX_2] o
                check (fun th ->
      concl th = `ring_matrix (b:B ring) (P:B^2^2)`)) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:B^2^2)$1$1 IN ring_carrier(b:B ring) /\ P$1$2 IN ring_carrier b /\
    P$2$1 IN ring_carrier b /\ P$2$2 IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ring_matrix; DIMINDEX_2] o
                check (fun th ->
      concl th = `ring_matrix (b:B ring) (P:B^2^2)`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL [`b:B ring`; `cl:B^2`]
      UNSHIFT_VECTOR_IN_FREE_MODULE)) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `unshift_vector (cl:B^2) 0 = (P:B^2^2)$1$1 /\
    unshift_vector cl 1 = P$2$1`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "cl" THEN
    REWRITE_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM; DIMINDEX_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[TAUT `p \/ q <=> ~(~p /\ ~q)`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
    `ring_unit (b:B ring) (ring_matrix_det b (P:B^2^2))`)) THEN
  SUBGOAL_THEN
   `ring_matrix_det (b:B ring) (P:B^2^2) =
    ring_sub b (ring_mul b (P$1$1) (P$2$2)) (ring_mul b (P$1$2) (P$2$1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    MATCH_MP_TAC(ISPECL [`b:B ring`; `\i j. (P:B^2^2)$i$j`]
      RING_DET_NUMSEG_2 |> BETA_RULE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LOCAL_RING_IDEAL_NONUNITS] o
    check (fun th -> concl th = `local_ring (b:B ring)`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub (b:B ring) (ring_mul b ((P:B^2^2)$1$1) (P$2$2))
                        (ring_mul b (P$1$2) (P$2$1)) IN
    {x | x IN ring_carrier b /\ ~ring_unit b x}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL; MATCH_MP_TAC IN_RING_IDEAL_LMUL] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

let MATRIX_ACTION_LINE_SCALAR_2 = prove
 (`!(b:B ring) (r:E->B^2^2) x (w:B^2) s.
        ring_matrix_vector_mul b (r x) w = (lambda i. ring_mul b s (w$i))
        ==> matrix_action b r x (unshift_vector w) =
            SND(free_module b {i:num | i < 2}) s (unshift_vector w)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FREE_MODULE; unshift_vector; FUN_EQ_THM; RESTRICTION;
              IN_ELIM_THM; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH_RULE
               `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`]);;

let MATRIX_ACTION_LINE_QUOTIENT_2 = prove
 (`!(b:B ring) (r:E->B^2^2) x (w:B^2) z v.
        ring_vector b w /\ z IN ring_carrier b /\
        v IN group_carrier(FST(free_module b {i:num | i < 2})) /\
        ((lambda i. ring_sub b
            (ring_matrix_vector_mul b (r x) (shift_vector v)$i)
            (ring_mul b z ((shift_vector v:B^2)$i))):B^2) IN
        ring_vector_line b w
        ==> ?c. c IN ring_carrier b /\
                matrix_action b r x v =
                group_mul (FST(free_module b {i | i < 2}))
                  (SND(free_module b {i | i < 2}) z v)
                  (SND(free_module b {i | i < 2}) c (unshift_vector w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_RING_VECTOR_LINE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i < 2 ==> (v:num->B) i IN ring_carrier (b:B ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
      `(v:num->B) IN group_carrier
       (FST (free_module (b:B ring) {i | i < 2}))`)) THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; IN_ELIM_THM;
                cartesian_product; RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[matrix_action; FREE_MODULE; SUM_GROUP_CLAUSES;
              RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[unshift_vector; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM;
              DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul (b:B ring) ((r:E->B^2^2) x)
      (shift_vector v:B^2)$(i + 1) IN ring_carrier b /\
    (w:B^2)$(i + 1) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`b:B ring`; `(r:E->B^2^2) x`; `shift_vector v:B^2`]
        RING_VECTOR_MATRIX_VECTOR_MUL);
      FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
        `ring_vector (b:B ring) (w:B^2)`))] THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o REWRITE_RULE[CART_EQ; DIMINDEX_2] o
    check (fun th ->
      is_eq(concl th) && can (find_term ((=) `c:B`)) (concl th) &&
      can (find_term ((=) "ring_sub" o name_of)) (concl th))) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH_RULE
               `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`] THEN
  ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT; DIMINDEX_2; ADD_SUB;
               ARITH_RULE `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`b:B ring`;
    `ring_matrix_vector_mul (b:B ring) ((r:E->B^2^2) x)
       (shift_vector v:B^2)$(i + 1)`;
    `ring_mul (b:B ring) z ((v:num->B) i)`;
    `ring_mul (b:B ring) c ((w:B^2)$(i + 1))`] RING_EQ_SUB_RADD) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL]);;

let MATRIX_ACTION_LINE_QUOTIENT_1_2 = prove
 (`!(b:B ring) (r:E->B^2^2) x (w:B^2) v.
        ring_vector b w /\
        v IN group_carrier(FST(free_module b {i:num | i < 2})) /\
        ((lambda i. ring_sub b
            (ring_matrix_vector_mul b (r x) (shift_vector v)$i)
            ((shift_vector v:B^2)$i)):B^2) IN
        ring_vector_line b w
        ==> ?c. c IN ring_carrier b /\
                matrix_action b r x v =
                group_mul (FST(free_module b {i | i < 2})) v
                  (SND(free_module b {i | i < 2}) c (unshift_vector w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_RING_VECTOR_LINE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i < 2 ==> (v:num->B) i IN ring_carrier (b:B ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
      `(v:num->B) IN group_carrier
       (FST (free_module (b:B ring) {i | i < 2}))`)) THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; IN_ELIM_THM;
                cartesian_product; RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[matrix_action; FREE_MODULE; SUM_GROUP_CLAUSES;
              RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[unshift_vector; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM;
              DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul (b:B ring) ((r:E->B^2^2) x)
      (shift_vector v:B^2)$(i + 1) IN ring_carrier b /\
    (w:B^2)$(i + 1) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`b:B ring`; `(r:E->B^2^2) x`; `shift_vector v:B^2`]
        RING_VECTOR_MATRIX_VECTOR_MUL);
      FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
        `ring_vector (b:B ring) (w:B^2)`))] THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o REWRITE_RULE[CART_EQ; DIMINDEX_2] o
    check (fun th ->
      is_eq(concl th) && can (find_term ((=) `c:B`)) (concl th) &&
      can (find_term ((=) "ring_sub" o name_of)) (concl th))) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH_RULE
               `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`] THEN
  ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT; DIMINDEX_2; ADD_SUB;
               ARITH_RULE `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`b:B ring`;
    `ring_matrix_vector_mul (b:B ring) ((r:E->B^2^2) x)
       (shift_vector v:B^2)$(i + 1)`;
    `(v:num->B) i`;
    `ring_mul (b:B ring) c ((w:B^2)$(i + 1))`] RING_EQ_SUB_RADD) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The strictly ordinary condition of ordinary.ml from the matrix line: the  *)
(* twin of ladderord.ml's ORDINARY_CONDITION_OF_MATRIX_ORDINARY_LINE.        *)
(* On D each element multiplies the first column of P by hb(psi x) z and     *)
(* acts by z modulo the line; N acts trivially modulo the line.              *)
(* ------------------------------------------------------------------------- *)

let STRICT_ORDINARY_CONDITION_OF_MATRIX_LINE = prove
 (`!(b:B ring) (rho:E->(num->B)->num->B) (r:E->B^2^2) (D:E->bool)
    (N:E->bool) (psi:E->L) (hb:L->B) (pb:B->K) (P:B^2^2).
        local_ring b /\ ring_matrix b P /\
        ring_unit b (ring_matrix_det b P) /\
        (!x. x IN D \/ x IN N
             ==> ring_matrix b (r x) /\
                 !v. v IN group_carrier(FST(free_module b {i:num | i < 2}))
                     ==> rho x v = matrix_action b r x v) /\
        (!x. x IN D
             ==> ?z. z IN ring_carrier b /\
                     ring_matrix_vector_mul b (r x) (lambda i. P$i$1) =
                     (lambda i. ring_mul b (ring_mul b (hb(psi x)) z)
                                           (P$i$1)) /\
                     !w. ring_vector b w
                         ==> ((lambda i. ring_sub b
                                (ring_matrix_vector_mul b (r x) w$i)
                                (ring_mul b z (w$i))):B^2) IN
                             ring_vector_line b (lambda i. P$i$1)) /\
        (!x w. x IN N /\ ring_vector b w
               ==> ((lambda i. ring_sub b
                       (ring_matrix_vector_mul b (r x) w$i) (w$i)):B^2) IN
                   ring_vector_line b (lambda i. P$i$1))
        ==> strict_ordinary_condition D N psi (b,hb,pb) rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "agr")
     (CONJUNCTS_THEN2 (LABEL_TAC "dpart") (LABEL_TAC "npart")))))) THEN
  MP_TAC(ISPECL [`b:B ring`; `P:B^2^2`] RING_MATRIX_COLUMN_UNIMODULAR_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `cl = (lambda i. (P:B^2^2)$i$1):B^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[strict_ordinary_condition] THEN
  EXISTS_TAC `unshift_vector(cl:B^2)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    USE_THEN "agr" (MP_TAC o SPEC `x:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "dpart" (MP_TAC o SPEC `x:E`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zq")))) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC MATRIX_ACTION_LINE_SCALAR_2 THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "cl" THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA];
      X_GEN_TAC `v:num->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC MATRIX_ACTION_LINE_QUOTIENT_2 THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "zq" MATCH_MP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL [`b:B ring`; `v:num->B`]
        (INST_TYPE [`:2`,`:N`] SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`x:E`; `v:num->B`] THEN STRIP_TAC THEN
    USE_THEN "agr" (MP_TAC o SPEC `x:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MATRIX_ACTION_LINE_QUOTIENT_1_2 THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "npart" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL [`b:B ring`; `v:num->B`]
      (INST_TYPE [`:2`,`:N`] SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE))) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE LEVELS. For a residue map pa : a -> k (a local, k its residue field)  *)
(* the ring of level n is a/(ker pa)^(n+1), with the structure maps of the   *)
(* type clauses of the R = T theorems (twtowerh1.ml): the coset map and      *)
(* ring_quotient_lift .. pa. It is local with residue map the lift of pa,    *)
(* nontrivial, and finite when a is Noetherian and k finite.                 *)
(* ========================================================================= *)

let ML_TYPE_LOCAL = prove
 (`!(a:B ring) (k:K ring) (pa:B->K).
        residue_map (a,k) pa
        ==> local_ring a /\ ring_homomorphism (a,k) pa /\
            maximal_ideal a (ring_kernel (a,k) pa) /\
            proper_ideal a (ring_kernel (a,k) pa) /\
            ring_ideal a (ring_kernel (a,k) pa)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[proper_ideal]);;

let ML_TYPE_LEVEL = prove
 (`!(a:B ring) (k:K ring) (pa:B->K) n.
        residue_map (a,k) pa
        ==> ring_ideal a (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) /\
            ring_homomorphism
              (a,quotient_ring a (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
              (ring_coset a (ideal_pow a (ring_kernel (a,k) pa) (SUC n))) /\
            residue_map
              (quotient_ring a (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
               k)
              (ring_quotient_lift a
                 (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa) /\
            ring_homomorphism
              (quotient_ring a (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
               k)
              (ring_quotient_lift a
                 (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa) /\
            (!x. x IN ring_carrier a
                 ==> ring_quotient_lift a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa
                       (ring_coset a
                          (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) x) =
                     pa x) /\
            local_ring
              (quotient_ring a
                 (ideal_pow a (ring_kernel (a,k) pa) (SUC n))) /\
            ~(ring_1 (quotient_ring a
                        (ideal_pow a (ring_kernel (a,k) pa) (SUC n))) =
              ring_0 (quotient_ring a
                        (ideal_pow a (ring_kernel (a,k) pa) (SUC n))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_TYPE_LOCAL) THEN
  SUBGOAL_THEN
   `ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC n) SUBSET
    ring_kernel (a,k) pa`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`;
                   `1`; `SUC n`] IDEAL_POW_ANTIMONO) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
      MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IDEAL_POW_1 THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `jn = ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC n)` THEN
  SUBGOAL_THEN `ring_ideal (a:B ring) jn` ASSUME_TAC THENL
   [EXPAND_TAC "jn" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `jn:B->bool`]
    RESIDUE_MAP_QUOTIENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `jn:B->bool`; `pa:B->K`]
    RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(jn:B->bool) SUBSET ring_kernel (a,k:K ring) pa` THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_IMP_LOCAL_RING THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `ring_quotient_lift (a:B ring) jn (pa:B->K)`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `residue_map (a:B ring,k:K ring) pa` THEN
  DISCH_THEN(MP_TAC o MATCH_MP FIELD_NONTRIVIAL o
             MATCH_MP RESIDUE_MAP_FIELD) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]);;

let ML_TYPE_LEVEL_FINITE = prove
 (`!(a:B ring) (k:K ring) (pa:B->K) n.
        residue_map (a,k) pa /\ noetherian_ring a /\ FINITE(ring_carrier k)
        ==> FINITE(ring_carrier(quotient_ring a
                     (ideal_pow a (ring_kernel (a,k) pa) n)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_TYPE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`]
    FIRST_RING_EPIMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE RESTRICTION res : GQ -> G_S (GQ the Galois group of Q-bar over its    *)
(* prime field, G_S that of the maximal extension unramified outside the set *)
(* Sp of primes; the setting of twtowerh1.ml). It is an epimorphism          *)
(* (maxunramified.ml), continuous (galrep.ml) and, both groups being compact *)
(* Hausdorff, open (twtower.ml's OPEN_MAP_COMPACT_GROUP_EPIMORPHISM).        *)
(* ========================================================================= *)

let ML_TYPE_RES = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x)
        ==> group_epimorphism
              (galois_group(subfield_generated qb {},qb) I,G') res /\
            continuous_map
              (krull_topology(subfield_generated qb {},qb) I,top') res /\
            open_map
              (krull_topology(subfield_generated qb {},qb) I,top') res /\
            topological_group G' top'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
                 `Sp:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`qb:A ring`; `{}:A->bool`; `Sp:(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EMPTY_SUBSET]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`galois_group(subfield_generated (qb:A ring) {},qb) I`;
    `krull_topology(subfield_generated (qb:A ring) {},qb) I`;
    `galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated qb {},qb) I
          (Sp:(A->bool)->bool))) I`;
    `krull_topology
      (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated qb {},qb) I
          (Sp:(A->bool)->bool))) I`;
    `\(f:A->A) x. if x IN maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (Sp:(A->bool)->bool)
                  then f x else x`]
    OPEN_MAP_COMPACT_GROUP_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`]
    PROFINITE_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
                 `Sp:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; profinite_group]);;

(* ========================================================================= *)
(* THE FACTORIZATION THROUGH G_S. An adic representation rho of GQ over a    *)
(* Noetherian local ring that is unramified at every prime outside Sp takes  *)
(* one value on elements with the same restriction: modulo every power of    *)
(* the maximal ideal this is twtower.ml's GALOIS_REP_UNRAMIFIED_OUTSIDE_     *)
(* FACTORS (the reduction is at finite level), and the ring is separated     *)
(* (Krull: galrepcond.ml's RING_COSET_IDEAL_POW_EQ). So there is rhoS with   *)
(* rhoS (res f) = rho f on GQ and rhoS f = rhoS (res f) for all f, the       *)
(* function of the frame of the statements below.                            *)
(* ========================================================================= *)

let ML_TYPE_FACTOR_UNIQUE = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (Vq:num->A->bool) (Mq:num->A->bool)
    (res:(A->A)->A->A) (k:K ring) (a:B ring) (pa:B->K)
    (rho:(A->A)->B^2^2).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,Mq q) q) /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!q. prime q /\
             ~(ideal_generated
                (ring_of_integers(subfield_generated qb {}))
                {ring_of_num qb q} IN Sp)
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rho q)
        ==> !f h. f IN group_carrier
                        (galois_group(subfield_generated qb {},qb) I) /\
                  h IN group_carrier
                        (galois_group(subfield_generated qb {},qb) I) /\
                  res f = res h
                  ==> rho f = rho h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unr")))))))) THEN
  BETA_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_TYPE_LOCAL) THEN
  SUBGOAL_THEN
   `!m f h.
        f IN group_carrier
              (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
        h IN group_carrier(galois_group(subfield_generated qb {},qb) I) /\
        (\x. if x IN maximal_unramified_outside
                 (subfield_generated qb {},qb) I (Sp:(A->bool)->bool)
             then f x else x) =
        (\x. if x IN maximal_unramified_outside
                 (subfield_generated qb {},qb) I Sp
             then h x else x)
        ==> ring_matrix_map
              (ring_coset (a:B ring)
                 (ideal_pow a (ring_kernel (a,k:K ring) pa) (m + 1)))
              ((rho:(A->A)->B^2^2) f) =
            ring_matrix_map
              (ring_coset a (ideal_pow a (ring_kernel (a,k) pa) (m + 1)))
              (rho h)`
  (LABEL_TAC "lev") THENL
   [X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `Sp:(A->bool)->bool`; `Vq:num->A->bool`;
      `Mq:num->A->bool`;
      `general_linear_group
        (quotient_ring (a:B ring)
           (ideal_pow a (ring_kernel (a,k:K ring) pa) (m + 1))):
       ((B->bool)^2^2)group`;
      `\f:A->A. ring_matrix_map
         (ring_coset (a:B ring)
            (ideal_pow a (ring_kernel (a,k:K ring) pa) (m + 1)))
         ((rho:(A->A)->B^2^2) f)`]
     GALOIS_REP_UNRAMIFIED_OUTSIDE_FACTORS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
      EXISTS_TAC `a:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW];
      FIRST_ASSUM(ACCEPT_TAC o SPEC `m + 1` o
        GEN_REWRITE_RULE I [galois_rep_adic_continuous]);
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      USE_THEN "unr" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
      DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`v:A->bool`; `m':A->bool`; `f:A->A`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m':A->bool`; `f:A->A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
      SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:A->A`; `h:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (a:B ring) ((rho:(A->A)->B^2^2) f) /\
    ring_matrix a (rho h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_COSET_IDEAL_POW_EQ THEN
  MAP_EVERY EXISTS_TAC [`a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ring_matrix];
    ASM_SMT_TAC[ring_matrix];
    X_GEN_TAC `m:num` THEN
    USE_THEN "lev" (MP_TAC o SPECL [`m:num`; `f:A->A`; `h:A->A`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `(\mm. mm$i$j):(B->bool)^2^2->(B->bool)`) THEN
    BETA_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]]);;

let ML_TYPE_FACTOR_EXISTS = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (Vq:num->A->bool) (Mq:num->A->bool)
    (res:(A->A)->A->A) (k:K ring) (a:B ring) (pa:B->K)
    (rho:(A->A)->B^2^2).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,Mq q) q) /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!q. prime q /\
             ~(ideal_generated
                (ring_of_integers(subfield_generated qb {}))
                {ring_of_num qb q} IN Sp)
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rho q)
        ==> ?rhoS:(A->A)->B^2^2.
                (!f. f IN group_carrier
                           (galois_group(subfield_generated qb {},qb) I)
                     ==> rhoS (res f) = rho f) /\
                (!f. rhoS f = rhoS (res f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP ML_TYPE_FACTOR_UNIQUE th) THEN
    MP_TAC(el 2 (CONJUNCTS th))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `!f:A->A. (res:(A->A)->A->A) (res f) = res f`
    ASSUME_TAC THENL
     [REWRITE_TAC[th; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  EXISTS_TAC
   `\f:A->A. (rho:(A->A)->B^2^2)
       (@h. h IN group_carrier
                  (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
            (res:(A->A)->A->A) h = res f)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE FRAME. In the statements below (qb, Sp, G', top', res) is the setting *)
(* of the R = T theorems, (a,pa) a local ring with its residue map to k, rho *)
(* a representation of GQ over a with the predicates as hypotheses, and rhoS *)
(* ANY function with rhoS (res f) = rho f on GQ (one exists by               *)
(* ML_TYPE_FACTOR_EXISTS). The conclusions speak of rhoS on G_S and of       *)
(* its reductions modulo the powers of the maximal ideal, in the terms of    *)
(* the type clauses.                                                         *)
(* ========================================================================= *)

(* Two tactics for the proofs: the defining equations of G', top', res are   *)
(* dropped once the lemmas that need them are instantiated (so that the      *)
(* assumption rewrites do not unfold the three variables), and the           *)
(* hypothesis "!f. r f = r (res f)" is kept in the terminating direction.    *)

let ML_TYPE_DROP_DEFS_TAC =
  MAP_EVERY (fun s ->
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = s)))
   ["G'"; "top'"; "res"];;

let ML_TYPE_FLIP_RES_TAC =
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_eq b && is_comb(rhs b) && is_comb(rand(rhs b)) &&
     (try fst(dest_var(rator(rand(rhs b)))) = "res"
      with Failure _ -> false))));;

let ML_TYPE_FACTOR_HOM = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) (a:B ring) j
    (rho:(A->A)->B^2^2) (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        galois_rep_adic (subfield_generated qb {},qb) I a j rho /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> group_homomorphism (G',general_linear_group a) rhoS`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
                 `top':(A->A)topology`; `res:(A->A)->A->A`] ML_TYPE_RES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MATCH_MP_TAC(ISPECL
   [`galois_group(subfield_generated (qb:A ring) {},qb) I`;
    `G':(A->A)group`; `general_linear_group (a:B ring):(B^2^2)group`;
    `res:(A->A)->A->A`; `rho:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`]
    GROUP_HOMOMORPHISM_THROUGH_EPIMORPHISM) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The reduction of rhoS modulo the (n+1)-st power of the maximal ideal is a *)
(* homomorphism of G_S, and the kernel of its lift is an open subgroup: it   *)
(* is the image under res of the kernel of the reduction of rho, which is    *)
(* open in GQ since rho is adically continuous, and res is an open map.      *)

let ML_TYPE_KERNEL_OPEN = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) (k:K ring) (a:B ring)
    (pa:B->K) (rho:(A->A)->B^2^2) (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        residue_map (a,k) pa /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> !n. group_homomorphism
                 (G',general_linear_group
                   (quotient_ring a
                     (ideal_pow a (ring_kernel (a,k) pa) (SUC n))))
                 (\f. ring_matrix_map
                        (ring_coset a
                          (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                        (rhoS f)) /\
                lift_kernel G' 2
                  (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                  (matrix_action
                    (quotient_ring a
                      (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                    (\f. ring_matrix_map
                           (ring_coset a
                             (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                           (rhoS f))) subgroup_of G' /\
                open_in top'
                 (lift_kernel G' 2
                   (quotient_ring a
                     (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                   (matrix_action
                     (quotient_ring a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                     (\f. ring_matrix_map
                            (ring_coset a
                              (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                            (rhoS f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
                 `top':(A->A)topology`; `res:(A->A)->A->A`] ML_TYPE_RES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `a:B ring`;
    `ring_kernel (a:B ring,k:K ring) pa`; `rho:(A->A)->B^2^2`;
    `rhoS:(A->A)->B^2^2`] ML_TYPE_FACTOR_HOM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  ML_TYPE_DROP_DEFS_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `n:num`]
    ML_TYPE_LEVEL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `jn = ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC n)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
      (G':(A->A)group,general_linear_group (quotient_ring (a:B ring) jn))
      (\f. ring_matrix_map (ring_coset a jn) ((rhoS:(A->A)->B^2^2) f)) /\
    group_homomorphism
      (galois_group(subfield_generated (qb:A ring) {},qb) I,
       general_linear_group (quotient_ring (a:B ring) jn))
      (\f. ring_matrix_map (ring_coset a jn) ((rho:(A->A)->B^2^2) f))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN
    MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2]
     (INST_TYPE [`:2`,`:N`] GROUP_MODULE_MATRIX_ACTION)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G':(A->A)group`; `quotient_ring (a:B ring) jn`;
    `\f:A->A. ring_matrix_map (ring_coset (a:B ring) jn)
                ((rhoS:(A->A)->B^2^2) f)`] LIFT_KERNEL_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier (G':(A->A)group) /\
         ring_matrix_map (ring_coset (a:B ring) jn)
           ((rhoS:(A->A)->B^2^2) x) = ring_matrix_1 (quotient_ring a jn)} =
    IMAGE (res:(A->A)->A->A)
     (group_kernel
       (galois_group(subfield_generated (qb:A ring) {},qb) I,
        general_linear_group (quotient_ring a jn))
       (\f. ring_matrix_map (ring_coset a jn) ((rho:(A->A)->B^2^2) f)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_kernel; IN_ELIM_THM;
                GENERAL_LINEAR_GROUP] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:A->A` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?f. f IN group_carrier
                  (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
            x = (res:(A->A)->A->A) f`
      MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_epimorphism]) THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:A->A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `f:A->A` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) "ring_matrix_1" o name_of)) (concl th))) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_epimorphism]) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [open_map]) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
    `general_linear_group (quotient_ring (a:B ring) jn):
     ((B->bool)^2^2)group`;
    `\f:A->A. ring_matrix_map (ring_coset (a:B ring) jn)
                ((rho:(A->A)->B^2^2) f)`] GALOIS_REP_FINITE_LEVEL_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "jn" THEN
  FIRST_ASSUM(ACCEPT_TAC o SPEC `SUC n` o
    GEN_REWRITE_RULE I [galois_rep_adic_continuous]));;

(* ------------------------------------------------------------------------- *)
(* TB0. rhoS is a homomorphism of G_S into GL2(a) that reduces to r (the     *)
(* antecedents A54, A55 of the R = T theorems), and at every level n its     *)
(* reduction is a lift of r with open kernel: the obligations (i) and (iv)   *)
(* of ML_TYPE_CLASS_GEN.                                                     *)
(* ------------------------------------------------------------------------- *)

let ML_TYPE_FACTOR = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) (k:K ring)
    (r:(A->A)->K^2^2) (a:B ring) (pa:B->K) (rho:(A->A)->B^2^2)
    (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        (!f. r f = r (res f)) /\
        residue_map (a,k) pa /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rho f) = r f) /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> group_homomorphism (G',general_linear_group a) rhoS /\
            (!x. x IN group_carrier G'
                 ==> ring_matrix_map pa (rhoS x) = r x) /\
            (!n. deformation_lift G' 2 k (matrix_action k r)
                   (quotient_ring a
                     (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                   (ring_quotient_lift a
                     (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                   (matrix_action
                     (quotient_ring a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                     (\f. ring_matrix_map
                            (ring_coset a
                              (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                            (rhoS f))) /\
                 lift_kernel G' 2
                   (quotient_ring a
                     (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                   (matrix_action
                     (quotient_ring a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                     (\f. ring_matrix_map
                            (ring_coset a
                              (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                            (rhoS f))) IN
                 {h | h subgroup_of G' /\ open_in top' h})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ML_TYPE_FLIP_RES_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
                 `top':(A->A)topology`; `res:(A->A)->A->A`] ML_TYPE_RES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `a:B ring`;
    `ring_kernel (a:B ring,k:K ring) pa`; `rho:(A->A)->B^2^2`;
    `rhoS:(A->A)->B^2^2`] ML_TYPE_FACTOR_HOM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`; `a:B ring`;
    `pa:B->K`; `rho:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`]
    ML_TYPE_KERNEL_OPEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ko")] THEN
  ML_TYPE_DROP_DEFS_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (G':(A->A)group)
        ==> ring_matrix_map (pa:B->K) ((rhoS:(A->A)->B^2^2) x) =
            (r:(A->A)->K^2^2) x`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  USE_THEN "ko" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `n:num`]
    ML_TYPE_LEVEL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `jn = ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC n)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2]
   (INST_TYPE [`:2`,`:N`] DEFORMATION_LIFT_MATRIX_ACTION)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`a:B ring`; `pa:B->K`; `ring_quotient_lift (a:B ring) jn (pa:B->K)`;
    `ring_coset (a:B ring) jn`; `(rhoS:(A->A)->B^2^2) x`]
    RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G':(A->A)group` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel condition at a decomposition group (the second half of every   *)
(* local condition of the families of the R = T theorems): the lift of       *)
(* level n, restricted along res to the decomposition group of any set m,    *)
(* has an open kernel in the subspace topology. From the open kernel on G_S  *)
(* by contmazur.ml's LIFT_KERNEL_RESTRICTION_OPEN; res is continuous.        *)
(* ------------------------------------------------------------------------- *)

let ML_TYPE_KERNEL_LOCAL = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) (k:K ring) (a:B ring)
    (ha:L->B) (pa:B->K) (rho:(A->A)->B^2^2) (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        residue_map (a,k) pa /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> !(m:A->bool) n.
              kernel_condition
               (decomposition_group (subfield_generated qb {},qb) I
                 (m INTER ring_carrier (ring_of_integers qb))) 2
               {h | h subgroup_of decomposition_group
                      (subfield_generated qb {},qb) I
                      (m INTER ring_carrier (ring_of_integers qb)) /\
                    open_in
                     (subtopology
                       (krull_topology (subfield_generated qb {},qb) I)
                       (group_carrier
                         (decomposition_group
                           (subfield_generated qb {},qb) I
                           (m INTER ring_carrier (ring_of_integers qb)))))
                     h}
               (quotient_ring a
                  (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                ring_coset a (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o
                ha,
                ring_quotient_lift a
                  (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
               (\f. matrix_action
                     (quotient_ring a
                       (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                     (\f. ring_matrix_map
                            (ring_coset a
                              (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                            (rhoS f))
                     (res f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
                 `top':(A->A)topology`; `res:(A->A)->A->A`] ML_TYPE_RES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`; `a:B ring`;
    `pa:B->K`; `rho:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`]
    ML_TYPE_KERNEL_OPEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ko")] THEN
  ML_TYPE_DROP_DEFS_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:A->bool`; `n:num`] THEN
  USE_THEN "ko" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[kernel_condition; IN_ELIM_THM] THEN
  MATCH_MP_TAC LIFT_KERNEL_RESTRICTION_OPEN THEN
  MAP_EVERY EXISTS_TAC [`G':(A->A)group`; `top':(A->A)topology`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; krull_topology;
                TOPSPACE_POINTWISE_TOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE
     `(t:(A->A)->bool) SUBSET s ==> s INTER t = t`) THEN
    REWRITE_TAC[decomposition_group;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* TB1. The determinant: obligation (ii). delta' is a character with values  *)
(* in l that is the p-adic cyclotomic character on GQ through res (the text  *)
(* of the antecedent of TAYLOR_WILES_R_EQ_T_QBAR_ORDP_CAPPED, ladderord.ml); *)
(* rho has galois_rep_det_cyclotomic. Then at every level det = (coset o ha) *)
(* o delta' on G_S: galrepdeform.ml's                                        *)
(* GALOIS_REP_DET_CYCLOTOMIC_FIXED_DETERMINANT_QUOTIENTS on GQ, carried to   *)
(* G_S along res.                                                            *)
(* ------------------------------------------------------------------------- *)

let ML_TYPE_DET = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) p (k:K ring) (l:L ring)
    (delta':(A->A)->L) (a:B ring) (ha:L->B) (pa:B->K)
    (rho:(A->A)->B^2^2) (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        prime p /\
        (!f. f IN group_carrier G' ==> delta' f IN ring_carrier l) /\
        (!f e c.
           f IN group_carrier
                 (galois_group(subfield_generated qb {},qb) I) /\
           (!z. z IN ring_carrier qb /\ ring_pow qb z (p EXP e) = ring_1 qb
                ==> f z = ring_pow qb z c)
           ==> ring_sub l (delta'(res f)) (ring_of_num l c) IN
               ideal_generated l {ring_of_num l (p EXP e)}) /\
        residue_map (a,k) pa /\ ring_homomorphism (l,a) ha /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho p /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> !n. fixed_determinant G' 2 delta'
                 (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                  ring_coset a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o ha,
                  ring_quotient_lift a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                 (matrix_action
                   (quotient_ring a
                     (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                   (\f. ring_matrix_map
                          (ring_coset a
                            (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                          (rhoS f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "cyc" o check (fun th ->
    can (find_term ((=) "ideal_generated" o name_of)) (concl th))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
                 `top':(A->A)topology`; `res:(A->A)->A->A`] ML_TYPE_RES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`; `a:B ring`;
    `pa:B->K`; `rho:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`]
    ML_TYPE_KERNEL_OPEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ko")] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  ML_TYPE_DROP_DEFS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_TYPE_LOCAL) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (galois_group(subfield_generated (qb:A ring) {},qb) I)
        ==> (res:(A->A)->A->A) f IN group_carrier (G':(A->A)group)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ?z. z IN ring_carrier (qb:A ring) /\ ring_order qb z = p EXP m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP m`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if concl th = `ring_char(qb:A ring) = 0`
        then REWRITE_TAC[th] else NO_TAC) THEN
      REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
      FIRST_ASSUM(fun th ->
        if concl th = `prime p`
        then MP_TAC(MATCH_MP PRIME_IMP_NZ th) else NO_TAC) THEN
      SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  USE_THEN "ko" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `n:num`]
    ML_TYPE_LEVEL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
      (galois_group(subfield_generated (qb:A ring) {},qb) I,
       general_linear_group
        (quotient_ring (a:B ring)
          (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n))))
      (\f. ring_matrix_map
             (ring_coset a (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
             ((rho:(A->A)->B^2^2) f))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `l:L ring`;
    `\f:A->A. (delta':(A->A)->L) ((res:(A->A)->A->A) f)`;
    `a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`; `ha:L->B`;
    `ring_quotient_lift (a:B ring)
       (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n)) (pa:B->K)`;
    `rho:(A->A)->B^2^2`; `p:num`]
   GALOIS_REP_DET_CYCLOTOMIC_FIXED_DETERMINANT_QUOTIENTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN
      MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`e:num`; `f:A->A`; `c:num`] THEN STRIP_TAC THEN
      BETA_TAC THEN USE_THEN "cyc" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MP_TAC o SPEC `n:num`)] THEN
  REWRITE_TAC[GSYM ADD1] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated (qb:A ring) {},qb) I`;
    `\f:A->A. (delta':(A->A)->L) ((res:(A->A)->A->A) f)`;
    `quotient_ring (a:B ring)
       (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n))`;
    `ring_coset (a:B ring)
       (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n)) o (ha:L->B)`;
    `ring_quotient_lift (a:B ring)
       (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n)) (pa:B->K)`;
    `\f:A->A. ring_matrix_map
       (ring_coset (a:B ring)
          (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n)))
       ((rho:(A->A)->B^2^2) f)`] FIXED_DETERMINANT_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G':(A->A)group`; `delta':(A->A)->L`;
    `quotient_ring (a:B ring)
       (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n))`;
    `ring_coset (a:B ring)
       (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n)) o (ha:L->B)`;
    `ring_quotient_lift (a:B ring)
       (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n)) (pa:B->K)`;
    `\f:A->A. ring_matrix_map
       (ring_coset (a:B ring)
          (ideal_pow a (ring_kernel (a,k:K ring) pa) (SUC n)))
       ((rhoS:(A->A)->B^2^2) f)`] FIXED_DETERMINANT_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Elements of inertia and decomposition groups are elements of the Galois   *)
(* group; a flat Galois module depends on the action on the Galois group     *)
(* only (the lemma FLAT_GALOIS_MODULE_ACTION_CONG of datumstrict.ml, which   *)
(* is outside the files this one loads).                                     *)
(* ------------------------------------------------------------------------- *)

let ML_TYPE_INERTIA_IN_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (b:B ring) (m:B->bool) f.
        f IN group_carrier(inertia_group(k,l) h b m)
        ==> f IN group_carrier(galois_group(k,l) h)`,
  REWRITE_TAC[inertia_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let ML_TYPE_DECOMPOSITION_IN_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (m:B->bool) f.
        f IN group_carrier(decomposition_group(k,l) h m)
        ==> f IN group_carrier(galois_group(k,l) h)`,
  REWRITE_TAC[decomposition_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let ML_TYPE_FLAT_ACTION_CONG = prove
 (`!(r:A ring) (w:D ring) (u:A->D) (M:V group) m1 m2.
        (!x. x IN group_carrier(galois_group(r,w) u) ==> m1 x = m2 x)
        ==> (flat_galois_module (r,w) u M m1 <=>
             flat_galois_module (r,w) u M m2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_galois_module] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* TB2. The flat condition at p: the branch v = p of the flat family         *)
(* (twtowerh1.ml). galois_rep_flat_at gives, at the finite quotient a/(ker   *)
(* pa)^(n+1), a flat Galois module over the localization of Z at p for the   *)
(* action of all of GQ; on GQ this action is the lift restricted along res;  *)
(* ladderord.ml's FLAT_GALOIS_MODULE_PLACE_OF_RAT_LOCALIZED passes to the    *)
(* valuation ring of the decomposition field.                                *)
(* ------------------------------------------------------------------------- *)

let ML_TYPE_FLAT = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) p (Vq:num->A->bool)
    (Mq:num->A->bool) (k:K ring) (a:B ring) (ha:L->B) (pa:B->K)
    (rho:(A->A)->B^2^2) (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        prime p /\ valuation_lies_over qb (Vq p,Mq p) p /\
        FINITE(ring_carrier k) /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        galois_rep_flat_at (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho p /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> !n. flat_condition
                 (subring_generated qb
                   (Vq p INTER fixed_field qb
                     (group_carrier
                       (decomposition_group (subfield_generated qb {},qb) I
                         (Mq p INTER ring_carrier (ring_of_integers qb))))),
                  qb) I 2
                 (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                  ring_coset a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o ha,
                  ring_quotient_lift a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                 (\f. matrix_action
                       (quotient_ring a
                         (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                       (\f. ring_matrix_map
                              (ring_coset a
                                (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                              (rhoS f))
                       (res f)) /\
                kernel_condition
                 (decomposition_group (subfield_generated qb {},qb) I
                   (Mq p INTER ring_carrier (ring_of_integers qb))) 2
                 {h | h subgroup_of decomposition_group
                        (subfield_generated qb {},qb) I
                        (Mq p INTER ring_carrier (ring_of_integers qb)) /\
                      open_in
                       (subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                         (group_carrier
                           (decomposition_group
                             (subfield_generated qb {},qb) I
                             (Mq p INTER
                              ring_carrier (ring_of_integers qb)))))
                       h}
                 (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                  ring_coset a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o ha,
                  ring_quotient_lift a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                 (\f. matrix_action
                       (quotient_ring a
                         (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                       (\f. ring_matrix_map
                              (ring_coset a
                                (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                              (rhoS f))
                       (res f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`; `a:B ring`;
    `ha:L->B`; `pa:B->K`; `rho:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`]
    ML_TYPE_KERNEL_LOCAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "kl")] THEN
  ML_TYPE_DROP_DEFS_TAC THEN X_GEN_TAC `n:num` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "kl" (ACCEPT_TAC o SPECL [`(Mq:num->A->bool) p`; `n:num`])] THEN
  REWRITE_TAC[flat_condition] THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_PLACE_OF_RAT_LOCALIZED THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `jn = ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC n)` THEN
  MP_TAC(ISPECL
   [`subring_generated (qb:A ring) (rat_localized_at qb p)`; `qb:A ring`;
    `\x:A. x`;
    `FST(free_module (quotient_ring (a:B ring) jn) {i:num | i < 2})`;
    `matrix_action (quotient_ring (a:B ring) jn)
       (\f:A->A. ring_matrix_map (ring_coset a jn)
                   ((rho:(A->A)->B^2^2) f))`;
    `\f:A->A. matrix_action (quotient_ring (a:B ring) jn)
       (\f:A->A. ring_matrix_map (ring_coset a jn)
                   ((rhoS:(A->A)->B^2^2) f))
       ((res:(A->A)->A->A) f)`] ML_TYPE_FLAT_ACTION_CONG) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `jn:B->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [galois_rep_flat_at]) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXPAND_TAC "jn" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MATCH_MP_TAC ML_TYPE_LEVEL_FINITE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* TB3. The unipotent condition at a prime q: the branch v <> p of the       *)
(* families (twtowerh1.ml). galois_rep_unipotent_on_inertia_at says that     *)
(* every inertia element at every place over q has the characteristic        *)
(* polynomial of the identity; this passes to the quotient ring, and at      *)
(* the chosen place (Vq q,Mq q) it is unipotent_condition for the lift of    *)
(* level n restricted along res.                                             *)
(* ------------------------------------------------------------------------- *)

let ML_TYPE_UNIPOTENT = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) q (Vq:num->A->bool)
    (Mq:num->A->bool) (k:K ring) (a:B ring) (ha:L->B) (pa:B->K)
    (rho:(A->A)->B^2^2) (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        valuation_lies_over qb (Vq q,Mq q) q /\
        residue_map (a,k) pa /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        galois_rep_unipotent_on_inertia_at (subfield_generated qb {},qb) I
          a rho q /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> !n. unipotent_condition 2
                 (group_carrier
                   (inertia_group (subfield_generated qb {},qb) I
                     (subring_generated qb (Vq q)) (Mq q)))
                 (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                  ring_coset a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o ha,
                  ring_quotient_lift a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                 (\f. matrix_action
                       (quotient_ring a
                         (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                       (\f. ring_matrix_map
                              (ring_coset a
                                (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                              (rhoS f))
                       (res f)) /\
                kernel_condition
                 (decomposition_group (subfield_generated qb {},qb) I
                   (Mq q INTER ring_carrier (ring_of_integers qb))) 2
                 {h | h subgroup_of decomposition_group
                        (subfield_generated qb {},qb) I
                        (Mq q INTER ring_carrier (ring_of_integers qb)) /\
                      open_in
                       (subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                         (group_carrier
                           (decomposition_group
                             (subfield_generated qb {},qb) I
                             (Mq q INTER
                              ring_carrier (ring_of_integers qb)))))
                       h}
                 (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                  ring_coset a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o ha,
                  ring_quotient_lift a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                 (\f. matrix_action
                       (quotient_ring a
                         (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                       (\f. ring_matrix_map
                              (ring_coset a
                                (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                              (rhoS f))
                       (res f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`; `a:B ring`;
    `ha:L->B`; `pa:B->K`; `rho:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`]
    ML_TYPE_KERNEL_LOCAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "kl")] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  ML_TYPE_DROP_DEFS_TAC THEN X_GEN_TAC `n:num` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "kl" (ACCEPT_TAC o SPECL [`(Mq:num->A->bool) q`; `n:num`])] THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `n:num`]
    ML_TYPE_LEVEL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `jn = ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC n)` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC UNIPOTENT_CONDITION_OF_MATRIX_CHARPOLY THEN
  EXISTS_TAC
   `\f:A->A. ring_matrix_map (ring_coset (a:B ring) jn)
               ((rho:(A->A)->B^2^2) f)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ML_TYPE_INERTIA_IN_GALOIS) THEN
  SUBGOAL_THEN `ring_matrix (a:B ring) ((rho:(A->A)->B^2^2) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:B ring` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`a:B ring`; `quotient_ring (a:B ring) jn`; `ring_coset (a:B ring) jn`;
      `(rho:(A->A)->B^2^2) f`] RING_MATRIX_CHARPOLY_MAP) THEN
    MP_TAC(ISPECL
     [`a:B ring`; `quotient_ring (a:B ring) jn`; `ring_coset (a:B ring) jn`;
      `ring_matrix_1 (a:B ring):B^2^2`] RING_MATRIX_CHARPOLY_MAP) THEN
    MP_TAC(ISPECL
     [`a:B ring`; `quotient_ring (a:B ring) jn`; `ring_coset (a:B ring) jn`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_1)) THEN
    ASM_REWRITE_TAC[RING_MATRIX_1] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      GEN_REWRITE_RULE I [galois_rep_unipotent_on_inertia_at]) THEN
    MAP_EVERY EXISTS_TAC
     [`(Vq:num->A->bool) q`; `(Mq:num->A->bool) q`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* TB4. The strictly ordinary condition at p: the branch v = p of the strict *)
(* family (twtowerh1.ml). chi is a function with values in l on the          *)
(* decomposition group at p that is the p-adic cyclotomic character there (a *)
(* congruence modulo p^e for every e). galois_rep_strict_ordinary_at passes  *)
(* to the quotient ring a_n; there p^(n+1) = 0, so the congruence            *)
(* "x - c z in (p^e)" between the scalar x on the line and the scalar z on   *)
(* the quotient becomes x = c z with c the exponent of the element on the    *)
(* p^(n+1)-th roots of unity, and c = (coset o ha)(chi f) in a_n.            *)
(* ------------------------------------------------------------------------- *)

let ML_TYPE_STRICT = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group)
    (top':(A->A)topology) (res:(A->A)->A->A) p (Vq:num->A->bool)
    (Mq:num->A->bool) (k:K ring) (l:L ring) (chi:(A->A)->L) (a:B ring)
    (ha:L->B) (pa:B->K) (rho:(A->A)->B^2^2) (rhoS:(A->A)->B^2^2).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        top' = krull_topology
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        prime p /\ valuation_lies_over qb (Vq p,Mq p) p /\
        (!f. f IN group_carrier
                   (decomposition_group (subfield_generated qb {},qb) I
                     (Mq p INTER ring_carrier (ring_of_integers qb)))
             ==> chi f IN ring_carrier l) /\
        (!f e c.
           f IN group_carrier
                 (decomposition_group (subfield_generated qb {},qb) I
                   (Mq p INTER ring_carrier (ring_of_integers qb))) /\
           (!z. z IN ring_carrier qb /\ ring_pow qb z (p EXP e) = ring_1 qb
                ==> f z = ring_pow qb z c)
           ==> ring_sub l (chi f) (ring_of_num l c) IN
               ideal_generated l {ring_of_num l (p EXP e)}) /\
        residue_map (a,k) pa /\ ring_homomorphism (l,a) ha /\
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho p /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I)
             ==> rhoS (res f) = rho f)
        ==> !n. strict_ordinary_condition
                 (group_carrier
                   (decomposition_group (subfield_generated qb {},qb) I
                     (Mq p INTER ring_carrier (ring_of_integers qb))))
                 (group_carrier
                   (inertia_group (subfield_generated qb {},qb) I
                     (subring_generated qb (Vq p)) (Mq p))) chi
                 (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                  ring_coset a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o ha,
                  ring_quotient_lift a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                 (\f. matrix_action
                       (quotient_ring a
                         (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                       (\f. ring_matrix_map
                              (ring_coset a
                                (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                              (rhoS f))
                       (res f)) /\
                kernel_condition
                 (decomposition_group (subfield_generated qb {},qb) I
                   (Mq p INTER ring_carrier (ring_of_integers qb))) 2
                 {h | h subgroup_of decomposition_group
                        (subfield_generated qb {},qb) I
                        (Mq p INTER ring_carrier (ring_of_integers qb)) /\
                      open_in
                       (subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                         (group_carrier
                           (decomposition_group
                             (subfield_generated qb {},qb) I
                             (Mq p INTER
                              ring_carrier (ring_of_integers qb)))))
                       h}
                 (quotient_ring a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)),
                  ring_coset a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) o ha,
                  ring_quotient_lift a
                    (ideal_pow a (ring_kernel (a,k) pa) (SUC n)) pa)
                 (\f. matrix_action
                       (quotient_ring a
                         (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                       (\f. ring_matrix_map
                              (ring_coset a
                                (ideal_pow a (ring_kernel (a,k) pa) (SUC n)))
                              (rhoS f))
                       (res f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "cyc" o check (fun th ->
    can (find_term ((=) "ideal_generated" o name_of)) (concl th))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `G':(A->A)group`;
    `top':(A->A)topology`; `res:(A->A)->A->A`; `k:K ring`; `a:B ring`;
    `ha:L->B`; `pa:B->K`; `rho:(A->A)->B^2^2`; `rhoS:(A->A)->B^2^2`]
    ML_TYPE_KERNEL_LOCAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "kl")] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  ML_TYPE_DROP_DEFS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_TYPE_LOCAL) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ?z. z IN ring_carrier (qb:A ring) /\ ring_order qb z = p EXP m`
  (LABEL_TAC "roots") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP m`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if concl th = `ring_char(qb:A ring) = 0`
        then REWRITE_TAC[th] else NO_TAC) THEN
      REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
      FIRST_ASSUM(fun th ->
        if concl th = `prime p`
        then MP_TAC(MATCH_MP PRIME_IMP_NZ th) else NO_TAC) THEN
      SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "kl" (ACCEPT_TAC o SPECL [`(Mq:num->A->bool) p`; `n:num`])] THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `n:num`]
    ML_TYPE_LEVEL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `jn = ideal_pow (a:B ring) (ring_kernel (a,k:K ring) pa) (SUC n)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (quotient_ring (a:B ring) jn)
      (ring_of_num (quotient_ring a jn) p) (SUC n) =
    ring_0 (quotient_ring a jn)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
      `ring_homomorphism (a:B ring,quotient_ring a jn)
         (ring_coset a jn)`))] THEN
    SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
      `ring_homomorphism (a:B ring,quotient_ring a jn)
         (ring_coset a jn)`)); RING_OF_NUM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_POW;
                 RING_OF_NUM] THEN
    EXPAND_TAC "jn" THEN MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [galois_rep_strict_ordinary_at]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `a:B ring`;
    `ring_kernel (a:B ring,k:K ring) pa`; `quotient_ring (a:B ring) jn`;
    `IMAGE (ring_coset (a:B ring) jn) (ring_kernel (a,k:K ring) pa)`;
    `ring_coset (a:B ring) jn`; `rho:(A->A)->B^2^2`; `p:num`]
   GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(Vq:num->A->bool) p`; `(Mq:num->A->bool) p`] o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(B->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "sn")
       (LABEL_TAC "sx")))))) THEN
  MATCH_MP_TAC STRICT_ORDINARY_CONDITION_OF_MATRIX_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`\f:A->A. ring_matrix_map (ring_coset (a:B ring) jn)
                ((rho:(A->A)->B^2^2) f)`;
    `P:(B->bool)^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    BETA_TAC THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN group_carrier
        (galois_group(subfield_generated (qb:A ring) {},qb) I)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
       [MATCH_ACCEPT_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS;
        MATCH_ACCEPT_TAC ML_TYPE_INERTIA_IN_GALOIS];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:B ring` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb) I` THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[matrix_action] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC;
    BETA_TAC THEN USE_THEN "sn" ACCEPT_TAC] THEN
  BETA_TAC THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ML_TYPE_DECOMPOSITION_IN_GALOIS) THEN
  USE_THEN "sx" (MP_TAC o SPEC `f:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B->bool` (X_CHOOSE_THEN `z:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "cg"))))))) THEN
  SUBGOAL_THEN
   `?c0. !y. y IN ring_carrier (qb:A ring) /\
             ring_pow qb y (p EXP (SUC n)) = ring_1 qb
             ==> (f:A->A) y = ring_pow qb y c0`
  (X_CHOOSE_TAC `c0:num`) THENL
   [USE_THEN "roots" (X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o
      SPEC `SUC n`) THEN
    EXISTS_TAC
     `num_of_int(cyclotomic_character (qb:A ring) (p EXP (SUC n))
                   (f:A->A))` THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP (SUC n)`; `z0:A`; `f:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
        ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B->bool) =
    ring_mul (quotient_ring (a:B ring) jn)
      ((ring_coset a jn o (ha:L->B)) ((chi:(A->A)->L) f)) z`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL
     [`l:L ring`; `quotient_ring (a:B ring) jn`;
      `ring_coset (a:B ring) jn o (ha:L->B)`; `(chi:(A->A)->L) f`;
      `c0:num`; `p:num`; `SUC n`]
     RING_HOMOMORPHISM_OF_NUM_CONG_NILPOTENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cyc" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cg" (MP_TAC o SPECL [`SUC n`; `c0:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EXP; IDEAL_GENERATED_0; IN_SING] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  EXISTS_TAC `z:B->bool` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* THE TYPE CLAUSES. The two corollaries: the type clause of the R = T       *)
(* theorems in their own text, for rhoS over (a,ha,pa) in place of rhoT      *)
(* over (Th,hT,pT), with the family written out (QbT v replaced by the       *)
(* right side of its defining antecedent). At every level n the four         *)
(* obligations of ML_TYPE_CLASS_GEN are TB0 (lift and open kernel), TB1      *)
(* (determinant), and for a place v of the family TB2 / TB4 at v = p and     *)
(* TB3 at v <> p.                                                            *)
(* ========================================================================= *)

the_interface := ml_rt_type_saved_interface;;
type_invention_error := ml_rt_type_saved_tie;;
