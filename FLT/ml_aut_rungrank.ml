(* ========================================================================= *)
(* The Hecke operator at a prime that does not divide the level, on a corner *)
(* of the localized cohomology of Gamma_0(N) (modularity lifting, the        *)
(* automorphic side).                                                        *)
(*                                                                           *)
(* Setting: N the level, sp a set of primes that contains the primes of N,   *)
(* O a complete discrete valuation ring of characteristic 0 with residue map *)
(* pl onto k, theta a character of gamma0_hecke_algebra N sp with values in  *)
(* k, Th = hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta, Mo  *)
(* = the localized cohomology cohcarrier_ml_at O N top sp k pl thetabar, and *)
(* a corner realization (eT, bT, n, es, ms, i0, pik, e) of it: an action eT  *)
(* of Th on Mo and an O-linear isomorphism e of Mo onto the corner es i0     *)
(* (H^1(Gamma_0(N), O)), which consists of parabolic classes, with           *)
(* e (eT (T_l) x) = T_l (e x) for the primes l outside sp.                   *)
(*                                                                           *)
(* A prime q of sp that does not divide N is not a generator of the Hecke    *)
(* algebra away from sp, but the operator T_q = cohcarrier_hecke_t N top q   *)
(* acts on the corner.                                                       *)
(*                                                                           *)
(* Section 1.                                                                *)
(*   MLRK_POINT_EIGENVECTOR: an element x of a module over an O-algebra Tr   *)
(*   that is killed by the kernel of a point piT : Tr -> O is an eigenvector *)
(*   of every t in Tr with eigenvalue piT t (seen through an O-linear map).  *)
(*   MLRK_EIGENSPACE_NONTRIVIAL: an eigenspace that is not {0} has a         *)
(*   nonzero element.                                                        *)
(*   MLRK_TRACE_AT_UNRAMIFIED: a representation of the Galois group that is  *)
(*   unramified at q has one trace at all Frobenius elements at q.           *)
(*   MLRK_EIGENCLASS_HECKE_SQ_NE: the eigenvalue a of T_q (q a prime not     *)
(*   dividing N) on a nonzero parabolic class over an integral domain of     *)
(*   characteristic 0 that is an eigenclass of the T_l, l outside sp, has    *)
(*   a^2 <> (q + 1)^2. (The class is an eigenclass of all T_l, l outside sp  *)
(*   DELETE q; ML_DICT_P gives a normalized newform f0 of a level M0         *)
(*   dividing N and a ring monomorphism e1 with e1 (a_q(f0)) = a; the bound  *)
(*   norm (a_q(f0)) < q + 1 gives a_q(f0)^2 <> (q + 1)^2.)                   *)
(*                                                                           *)
(* Section 2. ML_T1_HECKE_AT_Q_NE: for an element tq of Th that acts on Mo   *)
(* as T_q (e (eT tq x) = T_q (e x)) and a point piT of Th over O whose       *)
(* eigenspace in Mo is not 0:                                                *)
(*      (q - 1) * ((piT tq)^2 - (q + 1)^2) <> 0   in O.                      *)
(* (A nonzero x of the eigenspace gives the class e x: an eigenclass of the  *)
(* T_l with the eigenvalues piT (T_l) and of T_q with the eigenvalue piT tq, *)
(* by MLRK_POINT_EIGENVECTOR; then MLRK_EIGENCLASS_HECKE_SQ_NE; O has        *)
(* characteristic 0 and q <> 1.)                                             *)
(*                                                                           *)
(* The needs lines, with the reason for each, follow.                        *)
(* ========================================================================= *)

let ml_aut_rungrank_saved_tie = !type_invention_error;;

(* cusp_form_bfam0 (in the statement of section 2).                          *)
type_invention_error := false;;
needs "FLT/mf_bfam.ml";;
(* CUSP_FORM_QCOEFF_SQ_NE_ONE_ADD_SQ_OF_IS_NORMALIZED_EIGENFORM.             *)
type_invention_error := false;;
needs "FLT/mf_eigenbound.ml";;
(* ML_T1_RING, MLT1_PARABOLIC_FACTS, MLT1_TTL, MLT1_TTL_CARRIER; the         *)
(* constants of a corner realization (cohcarrier_ml_at, hecke_local_algebra, *)
(* ihara_idempotent_splitting, ia_modular_level).                            *)
type_invention_error := false;;
needs "FLT/ml_aut_t1.ml";;
(* ML_DICT_P.                                                                *)
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
(* GALOIS_REP_FROBENIUS_CONJUGATE, IS_FROBENIUS_AT_RING_OF_INTEGERS.         *)
type_invention_error := false;;
needs "FLT/galrep.ml";;

let ml_aut_rungrank_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A term given as a string, read with the types of the free variables of    *)
(* the goal and of its assumptions (the terms of this file are long, and     *)
(* their variables have long types).                                         *)
(* ------------------------------------------------------------------------- *)

let mlrk_parse_ctx (fvs:term list) (s:string) =
  let ptm,l = (parse_preterm o lex o explode) s in
  if l <> [] then failwith "mlrk_parse_ctx: unparsed input" else
  let env = map (fun v -> let n,ty = dest_var v in n,pretype_of_type ty)
                fvs in
  term_of_preterm(retypecheck env ptm);;

let MLRK_CTX_TAC (ss:string list) (ttac:term list -> tactic) : tactic =
  fun (asl,w) ->
    let fvs = freesl (w::map (concl o snd) asl) in
    ttac (map (mlrk_parse_ctx fvs) ss) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* A representation of the Galois group of an algebraic closure of Q that is *)
(* unramified at a prime q has ONE trace at all Frobenius elements at q (at  *)
(* all places over q): they are conjugate, and the trace is invariant under  *)
(* conjugation. (The first half of                                           *)
(* GALOIS_REP_FROBENIUS_TRACE_DET_UNRAMIFIED, without the hypotheses on the  *)
(* determinant.)                                                             *)
(* ------------------------------------------------------------------------- *)

let MLRK_TRACE_AT_UNRAMIFIED = prove
 (`!(k:Q ring) (Tr:E ring) (rT:(Q->Q)->E^N^N) q.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group Tr) rT /\
        galois_rep_unramified_at (subfield_generated k {},k) I
          (general_linear_group Tr) rT q /\
        prime q
        ==> ?t. t IN ring_carrier Tr /\
                !v m f. valuation_lies_over k (v,m) q /\
                        is_frobenius_at (subfield_generated k {},k) I
                          (v,m) q f
                        ==> ring_matrix_trace Tr (rT f) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v m f. valuation_lies_over (k:Q ring) (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q f
            ==> f IN group_carrier
                       (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:Q ring`; `q:num`; `v:Q->bool`; `m:Q->bool`; `q:num`;
                   `f:Q->Q`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?v0 m0 f0. valuation_lies_over (k:Q ring) (v0,m0) q /\
               is_frobenius_at (subfield_generated k {},k) I
                 (v0,m0) q f0` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:Q->bool` (X_CHOOSE_THEN `m0:Q->bool`
      (X_CHOOSE_THEN `f0:Q->Q` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `ring_matrix_trace Tr ((rT:(Q->Q)->E^N^N) f0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:Q ring`;
                   `general_linear_group(Tr:E ring):(E^N^N)group`;
                   `rT:(Q->Q)->E^N^N`; `q:num`; `v0:Q->bool`; `m0:Q->bool`;
                   `v:Q->bool`; `m:Q->bool`; `f0:Q->Q`; `f:Q->Q`]
      GALOIS_REP_FROBENIUS_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:Q->Q` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(f0:Q->Q) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `inverse(h:Q->Q) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group(subfield_generated (k:Q ring) {},k) I`;
        `h:Q->Q`] GROUP_INV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f0:Q->Q) o inverse h IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group(subfield_generated (k:Q ring) {},k) I`;
        `f0:Q->Q`; `inverse(h:Q->Q)`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!sg. sg IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> ring_matrix Tr ((rT:(Q->Q)->E^N^N) sg) /\
              ring_unit Tr (ring_matrix_det Tr (rT sg))`
    ASSUME_TAC THENL
     [X_GEN_TAC `sg:Q->Q` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `group_homomorphism
         (galois_group(subfield_generated (k:Q ring) {},k) I,
          general_linear_group Tr) (rT:(Q->Q)->E^N^N)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `sg:Q->Q` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:Q ring) {},k) I`;
      `general_linear_group(Tr:E ring):(E^N^N)group`;
      `rT:(Q->Q)->E^N^N`] GROUP_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:Q ring) {},k) I`;
      `general_linear_group(Tr:E ring):(E^N^N)group`;
      `rT:(Q->Q)->E^N^N`] GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_TRACE_CONJUGATE THEN ASM_SIMP_TAC[];
    EXISTS_TAC `ring_0 Tr:E` THEN REWRITE_TAC[RING_0] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A point piT of an O-algebra Tr, a module (Mg,eT) over Tr and an O-linear  *)
(* map e out of it: on an element killed by the kernel of piT every t acts,  *)
(* through e, as the scalar piT t.                                           *)
(* ------------------------------------------------------------------------- *)

let MLRK_POINT_EIGENVECTOR = prove
 (`!(O:R ring) (Tr:X ring) (hT:R->X) (piT:X->R) (Mg:Z group) (eT:X->Z->Z)
    (Hg:W group) (he:R->W->W) (e:Z->W) t x.
        ring_homomorphism (O,Tr) hT /\ ring_homomorphism (Tr,O) piT /\
        (!c. c IN ring_carrier O ==> piT (hT c) = c) /\
        module Tr (Mg,eT) /\
        module_homomorphism O ((Mg,(\c x. eT (hT c) x)),Hg,he) e /\
        t IN ring_carrier Tr /\ x IN group_carrier Mg /\
        (!u. u IN ring_kernel (Tr,O) piT ==> eT u x = group_id Mg)
        ==> e (eT t x) = he (piT t) (e x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(piT:X->R) t IN ring_carrier O` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(hT:R->X) (piT (t:X)) IN ring_carrier Tr` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(eT:X->Z->Z) t x = eT (hT ((piT:X->R) t)) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`Mg:Z group`; `(eT:X->Z->Z) t x`;
                   `(eT:X->Z->Z) (hT ((piT:X->R) t)) x`] GROUP_DIV_EQ_ID) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SUB_SMUL th)]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`Tr:X ring`; `O:R ring`; `piT:X->R`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_SUB_REFL]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  DISCH_THEN(MP_TAC o SPECL [`(piT:X->R) t`; `x:Z`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An eigenspace of a point that is not {0} has a nonzero element.           *)
(* ------------------------------------------------------------------------- *)

let MLRK_EIGENSPACE_NONTRIVIAL = prove
 (`!(Tr:X ring) (O:R ring) (piT:X->R) (Mg:Z group) (eT:X->Z->Z).
        module Tr (Mg,eT) /\ ring_homomorphism (Tr,O) piT /\
        ~({x | x IN group_carrier Mg /\
               (!u. u IN ring_kernel (Tr,O) piT ==> eT u x = group_id Mg)} =
          {group_id Mg})
        ==> ?x. x IN group_carrier Mg /\ ~(x = group_id Mg) /\
                (!u. u IN ring_kernel (Tr,O) piT ==> eT u x = group_id Mg)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:Z` THEN EQ_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    X_GEN_TAC `u:X` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th])]);;

(* ------------------------------------------------------------------------- *)
(* The eigenvalue of T_q, q a prime not dividing N, on a nonzero parabolic   *)
(* eigenclass of the T_l (l outside sp) over an integral domain of           *)
(* characteristic 0: its square is not (q + 1)^2.                            *)
(* ------------------------------------------------------------------------- *)

let MLRK_EIGENCLASS_HECKE_SQ_NE = prove
 (`!N (sp:num->bool) (O:R ring) (z:int^2^2->R) (c:num->R) q b.
        ~(N = 0) /\ (!r. prime r /\ r divides N ==> r IN sp) /\
        integral_domain O /\ ring_char O = 0 /\
        z IN period_parabolic_homs
              (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))))
              (ring_module O) /\
        ~(z = group_id(FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module O)))) /\
        (!l. prime l /\ ~(l IN sp)
             ==> c l IN ring_carrier O /\
                 cohcarrier_hecke_t N
                  (group_carrier(unit_group(integer_mod_ring N))) l
                  (ring_module O) z =
                 SND(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)) (c l) z) /\
        prime q /\ ~(q divides N) /\ b IN ring_carrier O /\
        cohcarrier_hecke_t N
         (group_carrier(unit_group(integer_mod_ring N))) q
         (ring_module O) z =
        SND(cohcarrier_h1 N
             (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O)) b z
        ==> ~(ring_pow O b 2 =
              ring_pow O (ring_add O (ring_of_num O q) (ring_1 O)) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `(sp:num->bool) DELETE q`; `O:R ring`; `z:int^2^2->R`;
    `\l:num. if l = q then (b:R) else c l`] ML_DICT_P) THEN
  REWRITE_TAC[IN_DELETE] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `r:num` THEN STRIP_TAC THEN ASM_MESON_TAC[];
      X_GEN_TAC `l:num` THEN ASM_CASES_TAC `l:num = q` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `ec:complex->R` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "inj") o
           GEN_REWRITE_RULE I [ring_monomorphism])
        (LABEL_TAC "val"))))))))) THEN
  SUBGOAL_THEN `~(q divides M0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  USE_THEN "val" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  USE_THEN "hom" (fun th ->
    let r0 = lhand(lhand(concl th)) in
    ABBREV_TAC(mk_eq(mk_var("rr0",type_of r0),r0))) THEN
  SUBGOAL_THEN `qcoefficient (&1) f0 q IN ring_carrier (rr0:complex ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "rr0" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`M0:num`; `q:num`; `f0:complex->complex`]
    CUSP_FORM_QCOEFF_SQ_NE_ONE_ADD_SQ_OF_IS_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (rr0:complex ring) (qcoefficient (&1) f0 q) 2 =
    ring_pow rr0 (ring_of_num rr0 (q + 1)) 2`
  MP_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
    USE_THEN "hom" (fun th -> ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_POW th; RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1];
    EXPAND_TAC "rr0" THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                COMPLEX_RING_POW; COMPLEX_RING_OF_NUM] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* Section 2. The value at a point of an element that acts as T_q.           *)
(* ========================================================================= *)

let ML_T1_HECKE_AT_Q_NE = prove
 (`
 !N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
  (theta:((complex->complex)->complex->complex)->K)
  (thetabar:num+int->K) l0 p q eT bT n es ms i0 pik e tq piT.
  ~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
  DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
  adically_complete O (ring_kernel (O,k) pl) /\
  ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
  (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
  (!l. prime l /\ ~(l IN sp)
       ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
  prime l0 /\ ~(l0 IN sp) /\
  (!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
  ~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
  ia_modular_level O N sp k pl thetabar /\
  prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
  prime q /\ ~(q divides N) /\ q IN sp /\ ~(q = p) /\
  module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar),eT) /\
  (?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s)
    /\
  (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
           theta) c) x = SND (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
           ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x)
           /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x =
             SND (cohcarrier_ml_at O N
               (group_carrier(unit_group(integer_mod_ring N))) sp k pl
               thetabar) ((cohcarrier_ml_at_frac O N sp k pl thetabar)
               (poly_var O (INL l))) x) /\
  ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms
    /\
  i0 < n /\
  ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
    i0),k) pik /\
  (!c. c IN ring_carrier O
       ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
         (cohcarrier_gens N sp) (cohcarrier_op_family N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
         i0)
                 (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)))) (SND (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)) c))) = pl c) /\
  (!gn. gn IN cohcarrier_gens N sp
        ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
          N (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
          (cohcarrier_gens N sp) (cohcarrier_op_family N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
          i0)
                  (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)))) ((cohcarrier_op_family N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)) gn))) = thetabar gn) /\
  IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
    (period_parabolic_homs (cohcarrier_gamma_h N
    (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
  module_isomorphism O
   ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
     sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
     N sp) k pl theta c) x)),
    (subgroup_generated (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
      (es i0) (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module O)))) e /\
  (!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar)))
          ==> e (SND (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
            ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
            (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
            N))) (ring_module O)) gn (e x)) /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x) =
             cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) l (ring_module O) (e x)) /\
  (!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (bT x)) /\
  (!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (\x. bT x y)) /\
  (!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
    k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           ==> bT (eT a x) y = bT x (eT a y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
    y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT
    x y = ring_0 O)
       ==> x = group_id (FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
  (!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
    x)),ring_module O) h
       ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
         !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = h y) /\
  tq IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
    theta) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> e (eT tq x) =
           cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
             q (ring_module O) (e x)) /\
  ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
    theta),O) piT /\
  (!c. c IN ring_carrier O ==> piT ((hecke_local_structure O
    (gamma0_hecke_algebra N sp) k pl theta) c) = c) /\
  ~({x | x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!a.
    a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
    theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))} =
    {group_id (FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))})
  ==> ~(ring_mul O (ring_sub O (ring_of_num O q) (ring_1 O))
           (ring_sub O (ring_pow O (piT tq) 2)
             (ring_pow O (ring_add O (ring_of_num O q) (ring_1 O)) 2)) =
         ring_0 O)
`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (O:R ring)` (LABEL_TAC "idom") THENL
   [UNDISCH_TAC `DVR (O:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `theta:((complex->complex)->complex->complex)->K`;
    `thetabar:num+int->K`; `l0:num`] ML_T1_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 6 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `?x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
  (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl thetabar)))
  /\ ~(x = group_id (FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
        (!u. u IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
          sp) k pl theta),O) piT
             ==> eT u x = group_id (FST (cohcarrier_ml_at O N
               (group_carrier(unit_group(integer_mod_ring N))) sp k pl
               thetabar)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC MLRK_EIGENSPACE_NONTRIVIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "ecar"
    (REWRITE_RULE[FST] (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))) (IMAGE (es (i0:num)) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))))
    SUBSET (period_parabolic_homs (cohcarrier_gamma_h N
      (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O))`
  (LABEL_TAC "sgpar") THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[MLT1_PARABOLIC_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
  (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl thetabar)))
  /\ e x IN (period_parabolic_homs (cohcarrier_gamma_h N
  (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\ ~(e x =
  group_id (FST (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
  N))) (ring_module O))))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "sgpar" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      USE_THEN "ecar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `~(x = group_id (FST (cohcarrier_ml_at (O:R ring) N
  (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl thetabar)))`
    THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [module_isomorphism]) THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
      REWRITE_TAC[GROUP_MONOMORPHISM_ALT;
                  CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["!t. t IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp) \
     k pl theta) ==> e (eT t x) = SND (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)) (piT t) \
     (e x)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "eig")) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLRK_POINT_EIGENVECTOR THEN
    MAP_EVERY EXISTS_TAC
     [`O:R ring`; `(hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp)
       (k:K ring) pl
  theta)`; `(hecke_local_structure (O:R ring) (gamma0_hecke_algebra N sp) (k:K
    ring) pl
  theta)`; `FST (cohcarrier_ml_at (O:R ring) N
    (group_carrier(unit_group(integer_mod_ring
  N))) sp (k:K ring) pl thetabar)`;
      `subgroup_generated (FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring))))
  (IMAGE (es (i0:num)) (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["e x"; "\\l:num. piT ((hecke_local_projection O (gamma0_hecke_algebra N \
     sp) k pl theta) (heckerest N (hecke l 2)))"; "piT tq"]
   (fun tms -> MP_TAC(ISPECL
     [`N:num`; `sp:num->bool`; `O:R ring`; el 0 tms; el 1 tms; `q:num`;
      el 2 tms] MLRK_EIGENCLASS_HECKE_SQ_NE)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(hecke_local_projection (O:R ring) (gamma0_hecke_algebra N
        sp) (k:K ring) pl
  theta) (heckerest N (hecke l 2)) IN ring_carrier (hecke_local_algebra O
  (gamma0_hecke_algebra N sp) k pl theta)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `(gamma0_hecke_algebra N sp)` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`] MLT1_TTL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC MLT1_TTL_CARRIER THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `(hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp)
          (k:K ring) pl
  theta)` THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(fun pth -> USE_THEN "eig" (fun th ->
          SUBST1_TAC(SYM(MATCH_MP th pth)))) THEN
        CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `(hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp)
          (k:K ring) pl
  theta)` THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(fun pth -> USE_THEN "eig" (fun th ->
          SUBST1_TAC(SYM(MATCH_MP th pth)))) THEN
        CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN
  MLRK_CTX_TAC ["piT tq IN ring_carrier O"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "pin")) THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `(hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp)
      (k:K ring) pl
  theta)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (O:R ring) q = ring_1 O)`
  (LABEL_TAC "qne") THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[CONG_MOD_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_1];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["ring_sub O (ring_of_num O q) (ring_1 O) IN ring_carrier O /\\ ring_pow O \
     (piT tq) 2 IN ring_carrier O /\\ ring_pow O (ring_add O (ring_of_num O \
     q) (ring_1 O)) 2 IN ring_carrier O"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "mem")) THENL
   [USE_THEN "pin" (fun pin -> SIMP_TAC
     [pin; RING_SUB; RING_POW; RING_ADD; RING_OF_NUM; RING_1]);
    ALL_TAC] THEN
  USE_THEN "idom" (fun idom -> USE_THEN "mem" (fun mem ->
    USE_THEN "qne" (fun qne -> SIMP_TAC
     [INTEGRAL_DOMAIN_MUL_EQ_0; idom; mem; qne; RING_SUB; RING_OF_NUM;
      RING_1; RING_SUB_EQ_0]))));;

the_interface := ml_aut_rungrank_saved_interface;;
type_invention_error := ml_aut_rungrank_saved_tie;;
