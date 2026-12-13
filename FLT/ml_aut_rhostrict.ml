(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE REPRESENTATION OVER THE     *)
(* HECKE RING AT A LEVEL THAT THE RESIDUE CHARACTERISTIC DIVIDES EXACTLY     *)
(* ONCE, strictly ordinary there without a hypothesis on the residual        *)
(* representation at that prime; and: a curve that is not residually modular *)
(* of any level prime to p has no congruent newform of such a level.         *)
(*                                                                           *)
(* Notation: O a complete discrete valuation ring with residue map pl onto   *)
(* the finite field kf of characteristic lam; HA = gamma0_hecke_algebra N    *)
(* sp; theta : HA -> kf; Th = hecke_local_algebra O HA kf pl theta, the      *)
(* local Hecke algebra; rbar the residual representation with the system     *)
(* theta; k an algebraic closure of Q.                                       *)
(*                                                                           *)
(*   ML_T1_RHO_STRICT_NEWP   if lam divides N exactly once and every         *)
(*        newform of a point of Th (a homomorphism into a complete discrete  *)
(*        valuation ring over O) is new at lam, then there is rT over Th     *)
(*        with the nine clauses of ML_T1_RHO_STRICT (FLT/ml_aut_t1b.ml:      *)
(*        adic, it reduces to rbar, the traces T_p, unramified outside       *)
(*        N lam, cyclotomic determinant, unipotent at the primes that divide *)
(*        N once, strictly ordinary at lam, the strict ordinary condition,   *)
(*        one trace at the Frobenius elements of an unramified prime). The   *)
(*        antecedents are those of ML_T1_RHO (FLT/ml_aut_t1.ml) without      *)
(*        its six antecedents at lam and its two texts on the points of the  *)
(*        Hecke algebra, and qbar_setting k. Nothing is asked                *)
(*        of rbar at lam (ML_T1_RHO_STRICT asks that it is not flat there).  *)
(*   ML_T1_NOLOW_OF_RM       for a curve with irreducible mod p              *)
(*        representation that is not residually modular of any level prime   *)
(*        to p without cubes, a level Lv without cubes and a finite set spv  *)
(*        with p, the primes of Lv and the bad primes: no normalized newform *)
(*        of a level M0 dividing Lv prime to p has its coefficients          *)
(*        congruent to the a_l of the curve at all primes l outside spv, in  *)
(*        any complete discrete valuation ring over a discrete valuation     *)
(*        ring l with residue characteristic p.                              *)
(*   MLJS_RHO_DATUM          the datum without the clause at lam (six        *)
(*        clauses), from the three theorems for it.                          *)
(*   MLJS_RHO_STRICT_AT      a datum is strictly ordinary at lam if          *)
(*        every newform of a point is new at lam.                            *)
(*   ML_AUT_RM_OF_IA         a system that occurs in the localized module of *)
(*        level M and is the system of a curve outside sp, not Eisenstein,   *)
(*        makes the curve residually modular of level M outside sp.          *)
(*                                                                           *)
(* ML_T1_RHO_STRICT_NEWP and MLJS_RHO_STRICT_AT rest on ML_ATP_SPLIT_STRICT  *)
(* of FLT/ml_p_split.ml at the type of the rings of the points of Th,        *)
(* ML_T1_NOLOW_OF_RM on ML_RM_EXC of FLT/ml_frame_resrep.ml.                 *)
(*                                                                           *)
(* HOW THE PROOFS GO.                                                        *)
(*  (1) The datum: HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD, HECKE_LOCAL_    *)
(*      ALGEBRA_DATUM_DET_CYCLOTOMIC, HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_   *)
(*      ON_INERTIA_AT at HA and the family of the T_p; HA has a finite basis *)
(*      over the integers and is reduced.                                    *)
(*  (2) Strictness: Th has finitely many jointly injective points into       *)
(*      complete discrete valuation rings; each is a local homomorphism,     *)
(*      its residual representation is a base change of rbar, and it         *)
(*      carries the traces of a newform of a level dividing N, which lam     *)
(*      divides by the hypothesis; ML_ATP_SPLIT_STRICT glues.                *)
(*  (3) ML_T1_NOLOW_OF_RM, by contradiction: the residues of the             *)
(*      eigenvalues of the newform in the residue field of the point are a   *)
(*      system for which the localized module of level M0 is not zero        *)
(*      (ML_T1_BASE_MODULAR); it is the system of the curve outside spv,     *)
(*      which is not Eisenstein (ML_AUT_NE); ML_AUT_RM_OF_IA and ML_RM_EXC   *)
(*      make the curve residually modular of level M0.                       *)
(*                                                                           *)
(* The statements of the first part are computed from ML_T1_RHO and          *)
(* ML_T1_RHO_STRICT, so that they are their texts at the instance. The first *)
(* section holds general lemmas. No new constant; two type abbreviations are *)
(* made and removed. The file pins the numeral priorities after its needs    *)
(* lines and restores the interface at its end.                              *)
(*                                                                           *)
(* The needs lines, each with what the text cites from it. In this order,    *)
(* with the calls of prioritize between them, every file of the closure is   *)
(* read in a fresh load under the numeral priorities under which a fresh     *)
(* load of the line that brings it reads it (or the same with the complex    *)
(* numbers last, where that load has none); the lines marked "order" are     *)
(* there for this order only, the line marked "no file" adds no file.        *)
(* ========================================================================= *)

let ml_aut_rhostrict_saved_tie = !type_invention_error;;

(* ml_inputs.ml: (order) the first line, kept for the order of the load. *)
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
(* ml_p_split.ml: ML_ATP_SPLIT_STRICT; it brings FLT/ml_p_points.ml
   (MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL). *)
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_p_split.ml";;
(* ml_frame_resrep.ml: ML_RM_EXC, QUOTIENT_RING_CHAR_PRIME; it brings
   FLT/mf_newformnotions.ml (NORMNEW_GAMMA0_NORMALIZED_EIGENFORM). *)
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
(* ml_p_refine_trace.ml: GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS,
   MLRF_FROBENIUS_IN_GALOIS_GROUP. *)
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/ml_p_refine_trace.ml";;
(* perfect.ml: (order) a file of the closure of the next line, read here as a
   fresh load of that line reads it. *)
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
(* ml_aut_dict.ml: ML_AUT_NE, ML_AUT_DICT_DOWN; it brings FLT/
   ml_aut_modular_defs.ml (the constant ml_res_modular). *)
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_dict.ml";;
(* ml_aut_lift.ml: (no file) ML_AUT_EIGEN. *)
type_invention_error := false;;
needs "FLT/ml_aut_lift.ml";;
(* ml_aut_t1b.ml: ML_T1_RHO_STRICT, MLT1B_POINT_NEWFORM, MLT1B_HA_BASIS_
   REDUCED; it brings FLT/ml_aut_t1.ml (ML_T1_RHO, mlt1_ttl, MLT1_TTL,
   MLT1_TTL_CARRIER) and the datum files (datumodd.ml,
   datumlocal.ml, datumfrob.ml, datumcond.ml, datumflat.ml, datumord.ml). *)
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_t1b.ml";;
(* cohleveldiamond.ml: (order) a file of the closure of FLT/
   ml_rt_chain_base.ml. *)
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
(* ml_p_refine_coh.ml: (order) a file of the closure of FLT/
   ml_rt_chain_base.ml. *)
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_p_refine_coh.ml";;
(* ml_rt_chain_base.ml: ML_T1_BASE_MODULAR. *)
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_chain_base.ml";;
(* mg_es0_of_g1.ml: MG_ES0_OF_G1_LEVEL. *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;
(* mg_es4_unipotent.ml: MG_ES4_UNIPOTENT_ON_INERTIA_AT. *)
type_invention_error := false;;
needs "FLT/mg_es4_unipotent.ml";;

let ml_aut_rhostrict_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The quotient of a local ring by its maximal ideal: the coset map is a     *)
(* residue map onto a field, and the maximal ideal holds every nonunit.      *)
(* ------------------------------------------------------------------------- *)

let MLJS_LOCAL_RING_QUOTIENT = prove
 (`!(r:A ring) m.
        local_ring r /\ maximal_ideal r m
        ==> residue_map (r,quotient_ring r m) (ring_coset r m) /\
            field (quotient_ring r m) /\
            (!y. y IN ring_carrier r /\ ~ring_unit r y ==> y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[residue_map] THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_KERNEL_RING_COSET] THEN
    ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING];
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The residue field of a residue map whose kernel contains the prime lam    *)
(* has characteristic lam.                                                   *)
(* ------------------------------------------------------------------------- *)

let MLJS_RESIDUE_CHAR = prove
 (`!(O:B ring) (kf:K ring) (pl:B->K) lam.
        residue_map (O,kf) pl /\ prime lam /\
        ring_of_num O lam IN ring_kernel (O,kf) pl
        ==> ring_char kf = lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(O:B ring,kf:K ring) pl` ASSUME_TAC THENL
   [ASM_MESON_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  UNDISCH_TAC `ring_of_num (O:B ring) lam IN ring_kernel (O,kf:K ring) pl` THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
    `ring_homomorphism(O:B ring,kf:K ring) pl`)] THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_char(kf:K ring) = 1)` MP_TAC THENL
   [REWRITE_TAC[RING_CHAR_EQ_1] THEN
    ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; RESIDUE_MAP_FIELD];
    ASM_MESON_TAC[prime]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients a_q(f) at the primes q not dividing M outside a set sp:  *)
(* a prime p that divides M may be taken out of sp without changing the set. *)
(* (The statements of FLT/ml_inputs.ml and FLT/ml_p_split.ml have            *)
(* the set with sp DIFF {p}, the points of a Hecke algebra the set with sp.) *)
(* ------------------------------------------------------------------------- *)

let MLJS_COEFF_SET = prove
 (`!(f:complex->complex) M (sp:num->bool) p.
        p divides M
        ==> {qcoefficient (&1) f q | q |
             prime q /\ ~(q divides M) /\ ~(q IN sp DIFF {p})} =
            {qcoefficient (&1) f l | l |
             prime l /\ ~(l divides M) /\ ~(l IN sp)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_SING] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function on num + int with given values at the two summands: a system   *)
(* of eigenvalues th (INL l the value at the prime l, INR d the value at the *)
(* diamond of d) with the values a l at the primes l outside spv, 1 or -1 at *)
(* the primes t that divide M0 exactly once as the coefficient a_t(f0) is 1  *)
(* or -1, 0 at the other primes and 1 at the diamonds. All primes of M0 lie  *)
(* in spv. (The system of the hypotheses of ML_T1_BASE_MODULAR.)             *)
(* ------------------------------------------------------------------------- *)

let MLJS_NOLOW_SYSTEM = prove
 (`!(kp:K ring) M0 (spv:num->bool) (f0:complex->complex) (a:num->K).
        (!l1. prime l1 /\ ~(l1 IN spv) ==> a l1 IN ring_carrier kp) /\
        (!q. prime q /\ q divides M0 ==> q IN spv)
        ==> ?th:num+int->K.
              (!t. th t IN ring_carrier kp) /\
              (!l1. prime l1 /\ ~(l1 IN spv) /\ ~(l1 divides M0)
                    ==> th (INL l1) = a l1) /\
              (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
                   qcoefficient (&1) f0 t = Cx(&1)
                   ==> th (INL t) = ring_1 kp) /\
              (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
                   qcoefficient (&1) f0 t = --Cx(&1)
                   ==> th (INL t) = ring_neg kp (ring_1 kp)) /\
              (!t. prime t /\ t EXP 2 divides M0
                   ==> th (INL t) = ring_0 kp) /\
              (!d. th (INR d) = ring_1 kp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(--Cx(&1) = Cx(&1))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\l1:num. if prime l1 /\ ~(l1 IN (spv:num->bool)) then (a:num->K) l1
              else if l1 divides M0 /\ ~(l1 EXP 2 divides M0) /\
                      qcoefficient (&1) (f0:complex->complex) l1 = Cx(&1)
              then ring_1 (kp:K ring)
              else if l1 divides M0 /\ ~(l1 EXP 2 divides M0) /\
                      qcoefficient (&1) f0 l1 = --Cx(&1)
              then ring_neg kp (ring_1 kp)
              else ring_0 kp`;
    `\d:int. ring_1 (kp:K ring)`] sum_RECURSION) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `th:num+int->K` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "L") (LABEL_TAC "R")) THEN
  SUBGOAL_THEN `!t. prime t /\ t EXP 2 divides M0 ==> t divides M0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC sum_INDUCT THEN ASM_REWRITE_TAC[RING_1] THEN
    X_GEN_TAC `l1:num` THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1; RING_NEG]);
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:num) IN spv` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:num) IN spv` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:num) divides M0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:num) IN spv` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE REPRESENTATION OVER THE LOCAL HECKE ALGEBRA, STRICTLY ORDINARY AT     *)
(* lam.                                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two type abbreviations for the quotations of this part (removed at the    *)
(* end of the file): the type of the elements of the local Hecke algebra     *)
(* over O : B ring, and the type of the rings of its points (the points      *)
(* theorem of FLT/dvrpointsconductor.ml).                                    *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("mljs_th",
  hd(snd(dest_type(type_of
   `hecke_local_algebra (O:B ring) (gamma0_hecke_algebra N sp) (kf:K ring)
      pl theta`))));;
new_type_abbrev("mljs_pt",`:(mljs_th->bool)#(mljs_th->bool)->bool`);;

(* The local Hecke algebra, its residue map and its maximal ideal as terms.  *)

let mljs_th_tm =
 `hecke_local_algebra (O:B ring) (gamma0_hecke_algebra N sp) (kf:K ring)
    pl theta`;;
let mljs_pr_tm =
 `hecke_local_residue (O:B ring) (gamma0_hecke_algebra N sp) (kf:K ring)
    pl theta`;;
let mljs_mt_tm =
 `ring_kernel
   (hecke_local_algebra (O:B ring) (gamma0_hecke_algebra N sp) (kf:K ring)
      pl theta,kf)
   (hecke_local_residue O (gamma0_hecke_algebra N sp) kf pl theta)`;;

(* ------------------------------------------------------------------------- *)
(* The pieces of the statements, taken from ML_T1_RHO and ML_T1_RHO_STRICT   *)
(* (FLT/ml_aut_t1.ml, ml_aut_t1b.ml: the datum theorems at the Hecke         *)
(* algebra gamma0_hecke_algebra N sp), so that the statements below are      *)
(* their texts: the variables N sp k O kf pl theta rbar lam cc; the 32       *)
(* antecedents of ML_T1_RHO, numbered from 0; the representation rT and the  *)
(* nine clauses of ML_T1_RHO_STRICT. The antecedents that are kept: all but  *)
(* 10, 11 (the algebra HA' with U_lam), 24 (rbar ordinary at lam), 26 and 28 *)
(* (the representations of the points of the Hecke algebra exist and are     *)
(* unipotent on inertia: theorems), 29 (flat at lam), 30 and 31 (the two     *)
(* schemas at lam).                                                          *)
(* ------------------------------------------------------------------------- *)

let mljs_vars,mljs_ants,mljs_rt,mljs_cls =
  let vs,b = strip_forall(concl ML_T1_RHO) in
  let rT,cb = dest_exists(rand(snd(strip_forall(concl ML_T1_RHO_STRICT)))) in
  filter (fun x -> not(mem (fst(dest_var x)) ["HA'"; "inc"; "Ulam"])) vs,
  conjuncts(lhand b),rT,conjuncts cb;;

if not(length mljs_vars = 10 && length mljs_ants = 32 &&
       length mljs_cls = 9 &&
       type_of mljs_rt = `:(Q->Q)->mljs_th^2^2`)
then failwith "ml_aut_rhostrict: the shape of ML_T1_RHO, ML_T1_RHO_STRICT"
else ();;

let mljs_cc = find (fun v -> fst(dest_var v) = "cc") mljs_vars;;
let mljs_ant (l:int list) = map (fun i -> el i mljs_ants) l;;
let mljs_cl (l:int list) = map (fun i -> el i mljs_cls) l;;
let mljs_keep =
  filter (fun i -> not(mem i [10; 11; 24; 26; 28; 29; 30; 31])) (0--31);;

(* The new antecedents: k is an algebraic closure of Q; lam divides N.       *)

let mljs_qbs = `qbar_setting (k:Q ring)`;;
let mljs_lamn = `(lam:num) divides N`;;

(* "Every newform of a point of the local Hecke algebra is new at lam": for  *)
(* a point (Ap,hAp,chp) of the algebra into a complete discrete valuation    *)
(* ring over O and a normalized newform f0 of a level M0 dividing N whose    *)
(* coefficients at the primes outside sp are the values of the point at the  *)
(* T_l, the prime lam divides M0.                                            *)

let mljs_newpt =
 `!(Ap:mljs_pt ring) hAp chp M0 f0 e0.
      prime lam /\ lam divides N /\ ~(lam EXP 2 divides N) /\
      DVR Ap /\
      (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
            FINITE(ring_carrier(quotient_ring Ap mp))) /\
      ring_char Ap = 0 /\
      ring_homomorphism ((O:B ring),Ap) hAp /\ finite_algebra (O,Ap) hAp /\
      (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
      ring_homomorphism
       (hecke_local_algebra O (gamma0_hecke_algebra N sp) (kf:K ring) pl
          theta,Ap) chp /\
      (!c. c IN ring_carrier O
           ==> chp (hecke_local_structure O (gamma0_hecke_algebra N sp) kf
                      pl theta c) = hAp c) /\
      (!x. x IN ring_carrier
                 (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl
                    theta) /\
           ring_unit Ap (chp x)
           ==> ring_unit (hecke_local_algebra O (gamma0_hecke_algebra N sp)
                            kf pl theta) x) /\
      M0 divides N /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
      gamma0_normalized_eigenform M0 2 f0 /\
      ring_monomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
          ~(l IN sp)},
        Ap) e0 /\
      (!l. prime l /\ ~(l IN sp)
           ==> e0 (qcoefficient (&1) f0 l) =
               chp (hecke_local_projection O (gamma0_hecke_algebra N sp) kf
                      pl theta (heckerest N (hecke l 2))))
      ==> lam divides M0`;;

(* ------------------------------------------------------------------------- *)
(* The local Hecke algebra is a noetherian local ring with residue field kf  *)
(* (HECKE_LOCAL_ALGEBRA_STRUCTURE of FLT/heckelocal.ml at the Hecke          *)
(* algebra of level N, which has a finite basis over the integers).          *)
(* ------------------------------------------------------------------------- *)

let MLJS_LOCAL_ALGEBRA_FACTS = prove
 (`!N (sp:num->bool) (O:B ring) (kf:K ring) (pl:B->K)
    (theta:((complex->complex)->complex->complex)->K).
        ~(N = 0) /\ residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        ring_homomorphism (gamma0_hecke_algebra N sp,kf) theta
        ==> residue_map
             (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl theta,
              kf)
             (hecke_local_residue O (gamma0_hecke_algebra N sp) kf pl theta) /\
            local_ring
             (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl theta) /\
            noetherian_ring
             (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl theta) /\
            maximal_ideal
             (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl theta)
             (ring_kernel
               (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl
                  theta,kf)
               (hecke_local_residue O (gamma0_hecke_algebra N sp) kf pl
                  theta)) /\
            proper_ideal
             (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl theta)
             (ring_kernel
               (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl
                  theta,kf)
               (hecke_local_residue O (gamma0_hecke_algebra N sp) kf pl
                  theta)) /\
            noetherian_ring O`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:B ring)` THEN
    SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `gamma0_hecke_algebra N sp`; `kf:K ring`; `pl:B->K`;
    `theta:((complex->complex)->complex->complex)->K`]
   HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING; RESIDUE_MAP_MAXIMAL_IDEAL;
                MAXIMAL_IMP_PROPER_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The datum without the clause at lam: the representation rT over the local *)
(* Hecke algebra with the first six clauses of ML_T1_RHO_STRICT (adic; it    *)
(* reduces to rbar; traces T_p and determinants p at the Frobenius elements  *)
(* outside sp; unramified outside N lam; cyclotomic determinant; unipotent   *)
(* on inertia at the primes that divide N exactly once), from the kept       *)
(* antecedents of ML_T1_RHO other than the inertia element at lam (27). The  *)
(* three theorems: HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD                  *)
(* (FLT/datumodd.ml), HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC and           *)
(* HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_ON_INERTIA_AT (datumlocal.ml).        *)
(* ------------------------------------------------------------------------- *)

let MLJS_RHO_DATUM = prove
 (list_mk_forall(mljs_vars,
    mk_imp(list_mk_conj(mljs_ant((0--9) @ (12--23) @ [25; 26; 28])),
           mk_exists(mljs_rt,list_mk_conj(mljs_cl(0--5))))),
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(N:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(lam EXP 2 divides (N:num))` THEN
    ASM_REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `sp:num->bool`] MLT1B_HA_BASIS_REDUCED) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mb:num` (X_CHOOSE_THEN
    `w:num->(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!p. mlt1_ttl N sp p IN ring_carrier(gamma0_hecke_algebra N sp)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MLT1_TTL_CARRIER THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN finite_galois_subfields(subfield_generated (k:Q ring) {},k) I
        ==> frobenius_density(subfield_generated k e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (kf:K ring) = 2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `lam:num`]
      MLJS_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `gamma0_hecke_algebra N sp`; `kf:K ring`;
    `pl:B->K`; `theta:((complex->complex)->complex->complex)->K`;
    `mb:num`; `w:num->(complex->complex)->complex->complex`;
    `mlt1_ttl N sp`; `rbar:(Q->Q)->K^2^2`; `N:num`; `sp:num->bool`;
    `lam:num`; mljs_cc]
   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mljs_rt (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  EXISTS_TAC mljs_rt THEN
  SUBGOAL_THEN (el 4 mljs_cls) ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:Q ring`; `O:B ring`; `gamma0_hecke_algebra N sp`; `kf:K ring`;
      `pl:B->K`; `theta:((complex->complex)->complex->complex)->K`;
      mljs_rt; `sp:num->bool`; `lam:num`]
     HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `DVR (O:B ring)` THEN
      SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING] THEN NO_TAC;
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_THEN(fun h -> FIRST_ASSUM(fun th ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP th h))))];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 5 mljs_cls) ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:Q ring`; `O:B ring`; `gamma0_hecke_algebra N sp`; `kf:K ring`;
      `pl:B->K`; `theta:((complex->complex)->complex->complex)->K`;
      `mb:num`; `w:num->(complex->complex)->complex->complex`;
      `mlt1_ttl N sp`; mljs_rt; `N:num`; `sp:num->bool`; `lam:num`]
     HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_ON_INERTIA_AT) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Strictness from the points. A representation rT over the local Hecke      *)
(* algebra with the clauses 0, 1, 2, 4 (adic, it reduces to rbar, the traces *)
(* and determinants, cyclotomic determinant) is strictly ordinary at lam     *)
(* when lam divides N exactly once and every newform of a point is new at    *)
(* lam: ML_ATP_SPLIT_STRICT of FLT/ml_p_split.ml at the                      *)
(* points of GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS (FLT/ml_p_refine_             *)
(* trace.ml). At a point: it maps the maximal ideal into the maximal ideal   *)
(* (MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL of FLT/ml_p_points.ml);            *)
(* its residual representation is absolutely irreducible (the base change    *)
(* of rbar); its newform is that of MLT1B_POINT_NEWFORM, new at lam.         *)
(* ------------------------------------------------------------------------- *)

let MLJS_RHO_STRICT_AT = prove
 (list_mk_forall
   (filter (fun v -> not(fst(dest_var v) = "cc")) mljs_vars @ [mljs_rt],
    mk_imp(list_mk_conj
      ([mljs_qbs] @
       mljs_ant [3; 4; 5; 6; 7; 8; 9; 12; 13; 14; 15; 17; 21; 22; 23] @
       [mljs_lamn; mljs_newpt] @ mljs_cl [0; 1; 2; 4]),
      el 6 mljs_cls)),
  LABEL_TAC "g3"
   (INST_TYPE [`:Q`,`:A`; `:mljs_pt`,`:X`] ML_ATP_SPLIT_STRICT) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `~(N:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(lam EXP 2 divides (N:num))` THEN
    ASM_REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:B ring`; `kf:K ring`; `pl:B->K`;
    `theta:((complex->complex)->complex->complex)->K`]
   MLJS_LOCAL_ALGEBRA_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!d. ring_of_num
         (hecke_local_algebra (O:B ring) (gamma0_hecke_algebra N sp)
            (kf:K ring) pl theta) d IN
        ring_kernel
         (hecke_local_algebra O (gamma0_hecke_algebra N sp) kf pl theta,kf)
         (hecke_local_residue O (gamma0_hecke_algebra N sp) kf pl theta) <=>
        lam divides d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_RING_OF_NUM_KERNEL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `lam:num`]
      MLJS_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`; mljs_th_tm;
    `kf:K ring`; mljs_pr_tm; mljs_rt; `rbar:(Q->Q)->K^2^2`]
   GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `kf:K ring`; `pl:B->K`; `N:num`; `sp:num->bool`;
    `theta:((complex->complex)->complex->complex)->K`]
   GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `np:num` (X_CHOOSE_THEN `pa:num->mljs_pt ring`
   (X_CHOOSE_THEN `ha:num->B->mljs_pt`
    (X_CHOOSE_THEN `chi:num->mljs_th->mljs_pt`
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `jm:num->mljs_pt->bool` (LABEL_TAC "pts") o
        REWRITE_RULE[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
                     RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
       (LABEL_TAC "inj" o CONJUNCT1)))))) THEN
  REMOVE_THEN "g3" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`pa:num->mljs_pt ring`; `jm:num->mljs_pt->bool`;
    `chi:num->mljs_th->mljs_pt`; `np:num`; `sp:num->bool`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `local_ring ((pa:num->mljs_pt ring) i)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR ((pa:num->mljs_pt ring) i)` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mljs_th_tm; `(pa:num->mljs_pt ring) i`;
    `(chi:num->mljs_th->mljs_pt) i`; mljs_mt_tm;
    `(jm:num->mljs_pt->bool) i`]
   MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] th)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`; mljs_th_tm;
      mljs_mt_tm; `(pa:num->mljs_pt ring) i`; `(jm:num->mljs_pt->bool) i`;
      `(chi:num->mljs_th->mljs_pt) i`; mljs_rt]
     GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the newform of the point: new at lam *)
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:B ring`; `kf:K ring`; `pl:B->K`;
    `theta:((complex->complex)->complex->complex)->K`;
    `(pa:num->mljs_pt ring) i`; `(chi:num->mljs_th->mljs_pt) i`]
   MLT1B_POINT_NEWFORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `DVR ((pa:num->mljs_pt ring) i)` THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `e:complex->mljs_pt` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(pa:num->mljs_pt ring) i`; `(ha:num->B->mljs_pt) i`;
    `(chi:num->mljs_th->mljs_pt) i`; `M0:num`; `f0:complex->complex`;
    `e:complex->mljs_pt`] o
   check (fun th -> aconv (concl th) mljs_newpt)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    EXISTS_TAC `(jm:num->mljs_pt->bool) i` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(M0:num) divides N` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(lam EXP 2 divides M0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(lam EXP 2 divides (N:num))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `M0:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides M0 ==> q IN (sp:num->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `!q. prime q /\ q divides N ==> q IN (sp:num->bool)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`M0:num`; `f0:complex->complex`; `e:complex->mljs_pt`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL
     [`f0:complex->complex`; `M0:num`; `sp:num->bool`; `lam:num`]
     MLJS_COEFF_SET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the traces and determinants of the point *)
  MAP_EVERY X_GEN_TAC [`q:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (mk_comb(mk_icomb(`ring_matrix:A ring->A^2^2->bool`,
    mljs_th_tm),mk_comb(mljs_rt,`sg:Q->Q`))) ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:Q ring) {},k) I` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
    MAP_EVERY EXISTS_TAC [`v:Q->bool`; `m:Q->bool`; `q:num`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mljs_th_tm; `(pa:num->mljs_pt ring) i`;
    `(chi:num->mljs_th->mljs_pt) i`; mk_comb(mljs_rt,`sg:Q->Q`)]
   RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL
   [mljs_th_tm; `(pa:num->mljs_pt ring) i`;
    `(chi:num->mljs_th->mljs_pt) i`; mk_comb(mljs_rt,`sg:Q->Q`)]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`q:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] o
    check (fun th -> aconv (concl th) (el 2 mljs_cls))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `sp:num->bool`; `q:num`] MLT1_TTL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && free_in `e:complex->mljs_pt` (concl th))) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [mljs_th_tm; `(pa:num->mljs_pt ring) i`;
      `(chi:num->mljs_th->mljs_pt) i`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])]]);;

(* ------------------------------------------------------------------------- *)
(* ML_T1_RHO_STRICT_NEWP. For N, sp, k, O, kf, pl, theta, rbar, lam,         *)
(* cc: if k is an algebraic closure of Q, the kept antecedents of ML_T1_RHO  *)
(* hold, lam divides N, and every newform of a point of the local Hecke      *)
(* algebra is new at lam, then there is a representation rT over the local   *)
(* Hecke algebra with the nine clauses of ML_T1_RHO_STRICT. Clauses 0 to 5:  *)
(* MLJS_RHO_DATUM; clause 6 (strictly ordinary at lam): MLJS_RHO_STRICT_AT;  *)
(* clause 7 (galois_rep_strict_ordinary_condition) is clauses 4, 6 and "rT   *)
(* is unramified outside sp" (clause 3: a prime outside sp does not divide   *)
(* N and is not lam); clause 8 (one trace at the Frobenius elements at a     *)
(* prime q not dividing N lam): GALOIS_REP_FROBENIUS_TRACE_DET_UNRAMIFIED of *)
(* FLT/datumfrob.ml.                                                         *)
(* ------------------------------------------------------------------------- *)

let ML_T1_RHO_STRICT_NEWP = prove
 (list_mk_forall(mljs_vars,
    mk_imp(list_mk_conj
      ([mljs_qbs] @ mljs_ant mljs_keep @ [mljs_lamn; mljs_newpt]),
      mk_exists(mljs_rt,list_mk_conj mljs_cls))),
  LABEL_TAC "st" MLJS_RHO_STRICT_AT THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let pool = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (pool @
      [mlt1_point_from MG_ES0_OF_G1_LEVEL pool (el 26 mljs_ants);
       mlt1_point_from MG_ES4_UNIPOTENT_ON_INERTIA_AT pool
         (el 28 mljs_ants)])) THEN
  MP_TAC(SPECL mljs_vars
   (INST_TYPE (mlt1_text_tyin (el 26 mljs_ants)) MLJS_RHO_DATUM)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mljs_rt (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  EXISTS_TAC mljs_rt THEN
  SUBGOAL_THEN (el 6 mljs_cls) ASSUME_TAC THENL
   [REMOVE_THEN "st" MATCH_MP_TAC THEN
    EXISTS_TAC `rbar:(Q->Q)->K^2^2` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(lam EXP 2 divides (N:num))` THEN
    ASM_REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:B ring`; `kf:K ring`; `pl:B->K`;
    `theta:((complex->complex)->complex->complex)->K`]
   MLJS_LOCAL_ALGEBRA_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [GEN_REWRITE_TAC I [galois_rep_strict_ordinary_condition] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    UNDISCH_TAC (el 3 mljs_cls) THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(q IN (sp:num->bool))` THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC `!q. prime q /\ q divides N ==> q IN (sp:num->bool)` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(lam IN (sp:num->bool))` THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:Q ring`; mljs_th_tm; mljs_mt_tm; mljs_rt; `lam:num`; `q:num`]
     GALOIS_REP_FROBENIUS_TRACE_DET_UNRAMIFIED) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC (el 3 mljs_cls) THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* NO NEWFORM OF A LEVEL PRIME TO p CARRIES THE RESIDUAL SYSTEM OF A CURVE   *)
(* THAT IS NOT RESIDUALLY MODULAR OF ANY SUCH LEVEL.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_AUT_RM_OF_IA (the dictionary, downward): if the localized module of    *)
(* the level M at a system th is not zero (ia_modular_level), th has the     *)
(* values a_l of the curve w at the primes outside sp not dividing M, and    *)
(* the system of the curve is not Eisenstein, then the system of the curve   *)
(* is residually modular of level M outside sp. The module has an            *)
(* eigenvector with the system th (ML_AUT_EIGEN of FLT/ml_aut_lift.ml),      *)
(* which is one for the system of the curve; then ML_AUT_DICT_DOWN of        *)
(* FLT/ml_aut_dict.ml.                                                       *)
(* ------------------------------------------------------------------------- *)

let ML_AUT_RM_OF_IA = prove
 (`!(ro:R ring) M (sp:num->bool) (k:K ring) (pl:R->K) (th:num+int->K) p w.
     DVR ro /\ residue_map (ro,k) pl /\ ~(M = 0) /\ prime p /\
     field k /\ ring_char k = p /\
     (!t. th t IN ring_carrier k) /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
          ==> th(INL l) = ring_of_int k (ec_ap w l)) /\
     ml_non_eisenstein k sp (ml_theta_int k (ec_ap w)) /\
     ia_modular_level ro M sp k pl th
     ==> ml_res_modular p M sp (ec_ap w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ML_AUT_DICT_DOWN THEN EXISTS_TAC `k:K ring` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL ML_AUT_EIGEN) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ml_h1_eigen] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_AND THEN
         CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC]) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `l:num` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ml_theta_int] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[OUTL]; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ML_T1_NOLOW_OF_RM. The curve (A1,A2,A3,A4,A6), with irreducible mod p     *)
(* representation, is not residually modular of any level prime to p without *)
(* cubes; Lv is such a level, spv a finite set with p, the primes of Lv and  *)
(* the bad primes; thetabar is the system a_l of the curve in the residue    *)
(* field k of l, of characteristic p. Then no normalized newform f0 of a     *)
(* level M0 dividing Lv prime to p has a homomorphism e0 of its coefficients *)
(* into a complete discrete valuation ring Ap over l with e0(a_l1(f0))       *)
(* congruent to thetabar at every prime l1 outside spv: for some such prime  *)
(* the difference with the image of a lift is a unit of Ap. Proof by         *)
(* contradiction: the residue field kp of Ap has characteristic p; the       *)
(* residues of the eigenvalues of f0 form a system th with ia_modular_level  *)
(* Ap M0 spv kp th (ML_T1_BASE_MODULAR of FLT/ml_rt_chain_base.ml), th       *)
(* is the system of the curve outside spv, which is not Eisenstein           *)
(* (ML_AUT_NE), so the curve is residually modular of level M0 outside spv   *)
(* (ML_AUT_RM_OF_IA), hence in the sense of ec_residually_modular_of_level   *)
(* (ML_RM_EXC of FLT/ml_frame_resrep.ml).                                    *)
(* ------------------------------------------------------------------------- *)

let ML_T1_NOLOW_OF_RM = prove
 (`!(qb:A ring) p A1 A2 A3 A4 A6 Lv (spv:num->bool) (l:L ring) (k:K ring)
    (pl:L->K) (thetabar:num+int->K).
         qbar_setting qb /\ prime p /\ ~(p = 2) /\
         ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
         ec_semistable_model (A1,A2,A3,A4,A6) /\
         ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
         ~(?N'. ~(N' = 0) /\ ~(p divides N') /\
                (!q. prime q ==> ~(q EXP 3 divides N')) /\
                ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N') /\
         ~(Lv = 0) /\ (!q. prime q ==> ~(q EXP 3 divides Lv)) /\
         FINITE spv /\ p IN spv /\
         (!q. prime q /\ q divides Lv ==> q IN spv) /\
         (!q. prime q /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q
              ==> q IN spv) /\
         DVR l /\ residue_map (l,k) pl /\
         ~ring_unit l (ring_of_num l p) /\
         (!l1. prime l1 /\ ~(l1 IN spv)
               ==> thetabar (INL l1) =
                   ring_of_int k (ec_ap (A1,A2,A3,A4,A6) l1))
         ==> !(Ap:P ring) (hAp:L->P) M0 (f0:complex->complex)
              (e0:complex->P).
               M0 divides Lv /\ ~(p divides M0) /\ newform M0 2 f0 /\
               qcoefficient (&1) f0 1 = Cx(&1) /\ DVR Ap /\
               (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
                     FINITE(ring_carrier(quotient_ring Ap mp))) /\
               ring_char Ap = 0 /\ ring_homomorphism (l,Ap) hAp /\
               finite_algebra (l,Ap) hAp /\
               (!c. c IN ring_carrier l /\ ring_unit Ap (hAp c)
                    ==> ring_unit l c) /\
               ring_homomorphism
                (subring_generated complex_ring
                  {qcoefficient (&1) f0 l1 | l1 |
                   prime l1 /\ ~(l1 divides M0) /\ ~(l1 IN spv)},Ap) e0
               ==> ?l1 c. prime l1 /\ ~(l1 IN spv) /\
                          c IN ring_carrier l /\
                          pl c = thetabar (INL l1) /\
                          ring_unit Ap
                           (ring_sub Ap (e0 (qcoefficient (&1) f0 l1))
                            (hAp c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `mp:P->bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN `local_ring (Ap:P ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (Ap:P ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; `mp:P->bool`] MLJS_LOCAL_RING_QUOTIENT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "nonunit"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,k:K ring) pl` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l:L ring,k:K ring) pl` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(M0:num) divides Lv` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides M0 ==> q IN (spv:num->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `!q. prime q /\ q divides Lv ==> q IN (spv:num->bool)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* p lies in the maximal ideal of Ap: the residue field has               *)
  (* characteristic p                                                       *)
  SUBGOAL_THEN `ring_of_num (Ap:P ring) p IN mp` ASSUME_TAC THENL
   [USE_THEN "nonunit" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit (l:L ring) (ring_of_num l p)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!c. c IN ring_carrier (l:L ring) /\ ring_unit (Ap:P ring) (hAp c)
          ==> ring_unit l c` THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL [`l:L ring`; `Ap:P ring`; `hAp:L->P`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (quotient_ring (Ap:P ring) mp) = p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QUOTIENT_RING_CHAR_PRIME THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* by contradiction: every coefficient is congruent to the curve's        *)
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "neg" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!l1. prime l1 /\ ~(l1 IN spv)
         ==> ring_coset (Ap:P ring) mp
              ((e0:complex->P) (qcoefficient (&1) f0 l1)) =
             ring_of_int (quotient_ring Ap mp)
              (ec_ap (A1,A2,A3,A4,A6) l1)`
  (LABEL_TAC "cong") THENL
   [X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(e0:complex->P) (qcoefficient (&1) f0 l1) IN ring_carrier Ap`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
      EXISTS_TAC `l1:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(l1 IN (spv:num->bool))` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `!q. prime q /\ q divides M0 ==> q IN (spv:num->bool)` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(pl:L->K) (ring_of_int l (ec_ap (A1,A2,A3,A4,A6) l1)) =
      (thetabar:num+int->K) (INL l1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~ring_unit (Ap:P ring)
        (ring_sub Ap ((e0:complex->P) (qcoefficient (&1) f0 l1))
           ((hAp:L->P) (ring_of_int l (ec_ap (A1,A2,A3,A4,A6) l1))))`
    MP_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "neg" (MP_TAC o SPECL
       [`l1:num`; `ring_of_int (l:L ring) (ec_ap (A1,A2,A3,A4,A6) l1)`]) THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `Ap:P ring`; `hAp:L->P`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub (Ap:P ring) ((e0:complex->P) (qcoefficient (&1) f0 l1))
        (ring_of_int Ap (ec_ap (A1,A2,A3,A4,A6) l1)) IN mp`
    ASSUME_TAC THENL
     [USE_THEN "nonunit" MATCH_MP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`Ap:P ring`; `mp:P->bool`; `(e0:complex->P) (qcoefficient (&1) f0 l1)`;
      `ring_of_int (Ap:P ring) (ec_ap (A1,A2,A3,A4,A6) l1)`]
     RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`Ap:P ring`; `quotient_ring (Ap:P ring) mp`;
      `ring_coset (Ap:P ring) mp`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  (* the system th of the residues of the eigenvalues of f0 *)
  MP_TAC(BETA_RULE(ISPECL
   [`quotient_ring (Ap:P ring) mp`; `M0:num`; `spv:num->bool`;
    `f0:complex->complex`;
    `\l1:num. ring_coset (Ap:P ring) mp
               ((e0:complex->P) (qcoefficient (&1) f0 l1))`]
   MLJS_NOLOW_SYSTEM)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "cong" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:num+int->P->bool` (fun t ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["t1"; "t2"; "t3"; "t4"; "t5"; "t6"] (CONJUNCTS t)))) THEN
  SUBGOAL_THEN `gamma0_normalized_eigenform M0 2 f0` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMNEW_GAMMA0_NORMALIZED_EIGENFORM THEN
    ASM_REWRITE_TAC[normnew; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M0:num`; `spv:num->bool`; `Ap:P ring`; `quotient_ring (Ap:P ring) mp`;
    `ring_coset (Ap:P ring) mp`; `f0:complex->complex`; `e0:complex->P`;
    `th:num+int->P->bool`] ML_T1_BASE_MODULAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `(A1:int,A2:int,A3:int,A4:int,A6:int)`; `p:num`;
    `quotient_ring (Ap:P ring) mp`; `spv:num->bool`] ML_AUT_NE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the curve is residually modular of level M0 outside spv *)
  MP_TAC(ISPECL
   [`Ap:P ring`; `M0:num`; `spv:num->bool`; `quotient_ring (Ap:P ring) mp`;
    `ring_coset (Ap:P ring) mp`; `th:num+int->P->bool`; `p:num`;
    `(A1:int,A2:int,A3:int,A4:int,A6:int)`] ML_AUT_RM_OF_IA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "t2" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cong" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ml_res_modular]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rm")))))) THEN
  (* in the sense of ec_residually_modular_of_level: ML_RM_EXC *)
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M0:num`; `fm:complex->complex`; `mi:complex->bool`; `spv:num->bool`]
   ML_RM_EXC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "rm" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  (* against the hypothesis on the curve *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_exists(rand(concl th)))) THEN
  REWRITE_TAC[] THEN EXISTS_TAC `M0:num` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `!q. prime q ==> ~(q EXP 3 divides Lv)` THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Remove the two type abbreviations; restore the interface of the parser    *)
(* and the type invention flag.                                              *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mljs_th";;
remove_type_abbrev "mljs_pt";;
the_interface := ml_aut_rhostrict_saved_interface;;
type_invention_error := ml_aut_rhostrict_saved_tie;;
