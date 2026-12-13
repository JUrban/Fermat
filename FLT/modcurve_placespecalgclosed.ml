(* ========================================================================= *)
(* The residue field k of a place specialization at a level N prime to the   *)
(* residue characteristic is algebraically closed (no new definitions).      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Algebra/integral.ml";;
needs "100/perfect.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/green.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "Elliptic/ecweil.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/curvegenus.ml";;
needs "FLT/curvelinsys.ml";;
needs "FLT/ecffield.ml";;
needs "FLT/modcurve_x0degree.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_x0constants.ml";;
needs "FLT/modcurve_ssuniformiser.ml";;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := true;;

let modcurve_placespecalgclosed_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A root from a common zero: if x - h a and p(x) both have positive order   *)
(* at a place w of a function field, then p(a) = 0 (general lemma).          *)
(* ------------------------------------------------------------------------- *)
let CURVE_PLACE_POLY_EXTEND_ORD_POS_ROOT = prove
 (`!k l (h:A->B) w x a p.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN ring_carrier l /\ a IN ring_carrier k /\
        p IN ring_carrier(poly_ring k (:1)) /\
        &0 < curve_ord l w (ring_sub l x (h a)) /\
        &0 < curve_ord l w (poly_extend (k,l) h (\u:1. x) p)
        ==> poly_eval k p a = ring_0 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o
    MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `curve_place (k,l) (h:A->B) w` THEN
    SIMP_TAC[curve_place];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l /\ &0 < curve_ord l w y ==> (y:B) IN w /\ y IN m`
  (fun th -> MP_TAC(SPEC `ring_sub l x ((h:A->B) a)` th) THEN
             MP_TAC(SPEC `poly_extend (k,l) (h:A->B) (\u:1. x) p` th)) THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[INT_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `y:B`] CURVE_PLACE_IDEAL_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; POLY_EXTEND] THEN
  ABBREV_TAC `e = poly_extend (k,l) (h:A->B) (\u:1. x)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring k (:1),l) (e:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `ring_sub l x ((h:A->B) a)`;
                   `(h:A->B) a`] IN_SUBRING_ADD) THEN
    ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `p:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_A) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:(1->num)->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(e:((1->num)->A)->B) g IN w` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN MATCH_MP_TAC POLY_EXTEND_IN_SUBRING THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `mm:1->num` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    UNDISCH_TAC `g IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
             ring_powerseries];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `e:((1->num)->A)->B` o
    check (is_eq o concl)) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
                 `e:((1->num)->A)->B`] RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
                 `e:((1->num)->A)->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `poly_const k (a:A) IN ring_carrier(poly_ring k (:1)) /\
                poly_var k (one:1) IN ring_carrier(poly_ring k (:1)) /\
                poly_const k (poly_eval k p a) IN
                ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_VAR; IN_UNIV; POLY_RING_CLAUSES; IN_ELIM_THM;
                RING_POLYNOMIAL_CONST; POLY_VARS_CONST; EMPTY_SUBSET] THEN
    ASM_REWRITE_TAC[POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:((1->num)->A)->B) (poly_const k (poly_eval k p a)) =
    h (poly_eval k p a) /\
    e (poly_const k a) = h a /\ e (poly_var k one) = x`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EVAL] THEN
    EXPAND_TAC "e" THEN MATCH_MP_TAC POLY_EXTEND_VAR THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) (poly_eval k p a) IN ring_carrier l /\
                (e:((1->num)->A)->B) p IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `k:A ring`; EXISTS_TAC `poly_ring (k:A ring) (:1)`] THEN
    ASM_REWRITE_TAC[POLY_EVAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `m:B->bool`] CURVE_PLACE_IDEAL_CONST) THEN
  ASM_REWRITE_TAC[POLY_EVAL] THEN
  SUBGOAL_THEN
   `(h:A->B) (poly_eval k p a) =
    ring_sub (subring_generated l w) ((e:((1->num)->A)->B) p)
      (ring_mul (subring_generated l w) (ring_sub l x (h a)) (e g))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
    UNDISCH_TAC
     `ring_sub l ((e:((1->num)->A)->B) p) (h (poly_eval k p a)) =
      ring_mul l (ring_sub l x (h a)) (e g)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub (r:B ring) x (ring_sub r x y) = y`];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Proof: j has a pole w0, so p(j) has a pole there (CURVE_ORD_POLY_AT_POLE) *)
(* and hence a zero w1 (CURVE_OVER_ZERO_EXISTS); w1 = sp w (law d4); if j -  *)
(* a has positive order at w for some a in v, the law d0_j gives a common    *)
(* zero of j - red a and p(j), so p(red a) = 0; otherwise the law d0_j_pole  *)
(* makes j, hence p(j), have a pole at w1.                                   *)
(* ------------------------------------------------------------------------- *)
let PLACE_SPECIALIZATION_ALGEBRAICALLY_CLOSED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic.
        field k /\ ring_char k = q /\ ~(q divides N) /\
        valuation_subring k0 v /\
        ring_homomorphism (subring_generated k0 v,k) red /\
        place_specialization k k0 hq N q v m red sp sppic
        ==> algebraically_closed_field k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[place_specialization; place_spec_d0_j; place_spec_d0_j_pole;
              place_spec_d4] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) N = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_CHAR_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    MODULAR_JQN_SEPARABLE_OF_RING_OF_NUM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_CURVE_OVER_SEPARABLE) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_FINITE_SEPARABLE_OVER_JQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`; `modular_jq (k:A ring)`]
    CURVE_PLACE_POLE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[algebraically_closed_field] THEN
  X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(poly_deg k (ring_0(poly_ring (k:A ring) (:1))) = 0)` THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = poly_extend (k,x0_function_field k N) (laurent_const k)
          (\u:1. modular_jq (k:A ring)) p` THEN
  SUBGOAL_THEN
   `!w. curve_place (k,x0_function_field k N) (laurent_const k) w /\
        curve_ord (x0_function_field k N) w (modular_jq (k:A ring)) < &0
        ==> ~(y = ring_0(x0_function_field k N)) /\
            curve_ord (x0_function_field k N) w y < &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `modular_jq (k:A ring)`; `p:(1->num)->A`]
      CURVE_ORD_POLY_AT_POLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `&0 < (x:int) * --y ==> x * y < &0`) THEN
    MATCH_MP_TAC INT_LT_MUL THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(y = ring_0(x0_function_field (k:A ring) N)) /\
    curve_ord (x0_function_field k N) w0 y < &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      SPEC `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `y:((1->num)->A)#((1->num)->A)->bool`]
    CURVE_OVER_ZERO_EXISTS) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:(((1->num)->A)#((1->num)->A)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w1:(((1->num)->A)#((1->num)->A)->bool)->bool` o
    check (fun th -> let c = concl th in is_forall c &&
             (let b = snd(strip_forall c) in
              is_imp b && is_exists(rand b)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  ASM_CASES_TAC
   `?a. a IN v /\
        &0 < curve_ord (modular_function_field_bar k0 hq N) w
               (ring_sub (modular_function_field_bar k0 hq N)
                  (modular_jbar k0 hq) (laurent_const (k0:B ring) a))`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(red:B->A) a` THEN
    SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated (k0:B ring) v` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
       [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           ((((1->num)->A)#((1->num)->A)->bool)->bool)) w`;
      `modular_jq (k:A ring)`] CURVE_PLACE_POLY_EXTEND_ORD_POS_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` o
      check (fun th -> let c = concl th in is_forall c &&
               free_in `modular_jbar (k0:B ring) hq` c &&
               not (free_in `red:B->A` c))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM;
                                  INT_NOT_LT]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)) w` o
      check (fun th -> let c = concl th in is_forall c &&
               free_in `y:((1->num)->A)#((1->num)->A)->bool` c)) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

the_interface := modcurve_placespecalgclosed_saved_interface;;
