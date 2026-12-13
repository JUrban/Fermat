(* ========================================================================= *)
(* Places of a function field that hold a transcendental element x: a place  *)
(* is the ring of fractions, at its centre, of the ring of the functions     *)
(* that lie in all places holding x.                                         *)
(*                                                                           *)
(* For fields k, l with h : k -> l, x transcendental over k and l finite     *)
(* over k(x), let yp be a place of l over k that holds x. S3E_CLOC: for      *)
(* every ph in yp there is bt, a unit of yp, such that bt and ph bt lie in   *)
(* every place that holds x. The functions that lie in every place holding   *)
(* x are the elements integral over k[x] (CURVE_INTEGRAL_ADJOIN_OF_PLACES,   *)
(* CURVE_PLACE_INTEGRAL_ADJOIN of FLT/curveplace.ml), so this says that      *)
(* yp is the localization of the integral closure of k[x] in l at the centre *)
(* of yp (CURVE_PLACE_ADJOIN_LOCALIZATION). Neither perfectness of k nor     *)
(* separability of l over k(x) is asked.                                     *)
(*                                                                           *)
(* The proof. The centre of yp on k[x] is not zero                           *)
(* (CURVE_PLACE_ADJOIN_CENTRE_NONZERO: else yp would hold k(x), over which l *)
(* is algebraic); let p0 be a nonzero element of it and ts the finite set of *)
(* the places where p0 is not a unit. By the approximation theorem there is  *)
(* u, a unit of yp, with u and ph u in every place of ts                     *)
(* (CURVE_PLACES_UNIT_MULTIPLIER). The places off ts that hold x and where u *)
(* or ph u has a pole are finitely many; their centres on k[x] differ from   *)
(* the centre of yp, and k[x] is a principal ideal domain, so each of them   *)
(* holds an element of k[x] that is a nonunit there and a unit of yp         *)
(* (CURVE_PLACE_ADJOIN_CENTRE_SEPARATE); a product f of powers of these      *)
(* removes the poles (CURVE_PLACE_ADJOIN_MULTIPLIER), and bt = u f.          *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

let mg_g6_s3_curve_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The files that this file needs, in the order of a fresh load. The four   *)
(* files before the calls of prioritize are those that                      *)
(* FLT/curveholomorphy.ml needs; the calls give that file the order of      *)
(* the numeral priorities under which the files of the tree that need it    *)
(* read it.                                                                 *)
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
needs "FLT/curveintmodel.ml";;
type_invention_error := false;;
needs "FLT/curvekahler.ml";;
type_invention_error := false;;
needs "FLT/curveweil.ml";;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveholomorphy.ml";;

let mg_g6_s3_curve_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The nonunits of a place by its order function                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_NONUNITS_ORD = prove
 (`!k l (h:A->B) w y.
        curve_place (k,l) h w
        ==> (y IN valuation_nonunits l w <=>
             y IN w /\ (y = ring_0 l \/ &0 < curve_ord l w y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(y:B) IN w` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_PLACE_NONUNIT_ORD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);;

let CURVE_PLACE_NOT_NONUNITS_ORD = prove
 (`!k l (h:A->B) w y.
        curve_place (k,l) h w /\ y IN w
        ==> (~(y IN valuation_nonunits l w) <=>
             ~(y = ring_0 l) /\ curve_ord l w y = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_PLACE_NONUNITS_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> DISCH_THEN SUBST1_TAC THEN MP_TAC th) THEN
  ASM_CASES_TAC `y:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* The order of a product with a power *)
let CURVE_ORD_MUL_POW = prove
 (`!k l (h:A->B) w a b n.
        curve_place (k,l) h w /\
        a IN ring_carrier l /\ ~(a = ring_0 l) /\
        b IN ring_carrier l /\ ~(b = ring_0 l)
        ==> ring_mul l a (ring_pow l b n) IN ring_carrier l /\
            ~(ring_mul l a (ring_pow l b n) = ring_0 l) /\
            curve_ord l w (ring_mul l a (ring_pow l b n)) =
            curve_ord l w a + &n * curve_ord l w b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `ring_pow l b n IN ring_carrier l /\ ~(ring_pow l (b:B) n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`;
                 `ring_pow l (b:B) n`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `b:B`;
                 `n:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

(* An element that is 1 modulo the nonunits is a unit *)
let CURVE_PLACE_NEAR_ONE_UNIT = prove
 (`!k l (h:A->B) w u.
        curve_place (k,l) h w /\ u IN ring_carrier l /\
        (ring_sub l u (ring_1 l) = ring_0 l \/
         &1 <= curve_ord l w (ring_sub l u (ring_1 l)))
        ==> ~(u = ring_0 l) /\ curve_ord l w u = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(ring_1 l:B = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_sub l u (ring_1 l):B = ring_0 l` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `u:B = ring_1 l` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_SUB_EQ_0; RING_1]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "LD") THEN
  SUBGOAL_THEN `ring_sub l u (ring_1 l):B IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "LD" MP_TAC THEN
    SIMP_TAC[RING_SUB_LZERO; RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_1 l:B`] CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u:B = ring_add l (ring_1 l) (ring_sub l u (ring_1 l))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(u:B) IN ring_carrier l` THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_1 l:B`; `ring_sub l u (ring_1 l):B`]
    CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  REMOVE_THEN "LD" MP_TAC THEN INT_ARITH_TAC);;

(* A multiple by an element whose order bounds the pole is in the place *)
let CURVE_PLACE_MUL_MEM_BOUND = prove
 (`!k l (h:A->B) w a f.
        curve_place (k,l) h w /\ a IN ring_carrier l /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        abs(curve_ord l w a) <= curve_ord l w f
        ==> ring_mul l a f IN w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "BD"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `a:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_mul l a f:B`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`;
                 `f:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "BD" MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The centre on k[x] of a place that holds x                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_ADJOIN_SUBSET = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN w
        ==> ring_carrier
             (subring_generated l (x INSERT IMAGE h (ring_carrier k)))
            SUBSET w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[]);;

(* The centre is not zero: a place does not hold k(x) *)
let CURVE_PLACE_ADJOIN_CENTRE_NONZERO = prove
 (`!k l (h:A->B) w x.
        field_extension (k,l) h /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ x IN w
        ==> ?c. c IN ring_carrier
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k))) /\
                ~(c = ring_0 l) /\ c IN valuation_nonunits l w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gs = x INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "SUB") THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "ALL" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b /\ c) <=> a /\ c ==> b`]) THEN
  SUBGOAL_THEN
   `!c:B. c IN ring_carrier (subfield_generated l gs) ==> c IN w`
  (LABEL_TAC "KX") THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `gs:B->bool`]
      FIELD_OF_FRACTIONS_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(MP_TAC o SPEC `c:B` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[I_THM; CONJUNCT2 SUBRING_GENERATED;
                    CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:B) IN w /\ (b:B) IN w` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REMOVE_THEN "SUB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (b:B) IN w` ASSUME_TAC THENL
     [REMOVE_THEN "ALL" (MP_TAC o SPEC `b:B`) THEN
      ASM_REWRITE_TAC[valuation_nonunits; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:B) IN ring_carrier l /\ (c:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `c:B = ring_mul l (ring_inv l b) a` SUBST1_TAC THENL
     [UNDISCH_THEN `ring_mul l b c:B = a` (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_LID];
      ASM_SMT_TAC[subring_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN `w = ring_carrier (l:B ring)` MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (l:B ring) gs`; `l:B ring`;
                 `I:B->B`; `w:B->bool`; `y:B`]
    VALUATION_SUBRING_ALGEBRAIC_IN) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  REWRITE_TAC[algebraic_extension] THEN ASM_MESON_TAC[]);;

(* The centre is a prime ideal of k[x] *)
let CURVE_PLACE_ADJOIN_CENTRE_PRIME = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN w
        ==> prime_ideal
             (subring_generated l (x INSERT IMAGE h (ring_carrier k)))
             {a | a IN ring_carrier
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k))) /\
                  a IN valuation_nonunits l w}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gs = x INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated (l:B ring) gs`;
                 `subring_generated (l:B ring) w`; `\y:B. y`;
                 `valuation_nonunits (l:B ring) w`]
    PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; IMAGE_ID];
    MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN
    REWRITE_TAC[valuation_nonunits] THEN
    MATCH_MP_TAC CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]]);;

(* Two places that hold x with different centres on k[x] are separated by   *)
(* an element of k[x]: the centres are maximal ideals                       *)
let CURVE_PLACE_ADJOIN_CENTRE_SEPARATE = prove
 (`!k l (h:A->B) x yp yq c.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h yp /\ x IN yp /\
        curve_place (k,l) h yq /\ x IN yq /\
        c IN ring_carrier
              (subring_generated l (x INSERT IMAGE h (ring_carrier k))) /\
        c IN valuation_nonunits l yp /\ ~(c IN valuation_nonunits l yq)
        ==> ?f. f IN ring_carrier
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k))) /\
                ~(f = ring_0 l) /\ curve_ord l yp f = &0 /\
                &1 <= curve_ord l yq f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    SUBRING_ADJOIN_TRANSCENDENTAL_PID) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yq:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_CENTRE_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yq:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_CENTRE_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_CENTRE_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yq:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_SUBSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gs = x INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  ABBREV_TAC
   `cp = {a:B | a IN ring_carrier (subring_generated l gs) /\
                a IN valuation_nonunits l yp}` THEN
  ABBREV_TAC
   `cq = {a:B | a IN ring_carrier (subring_generated l gs) /\
                a IN valuation_nonunits l yq}` THEN
  REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(LABEL_TAC "SP") THEN DISCH_THEN(LABEL_TAC "SQ") THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated (l:B ring) gs) cq`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (l:B ring) gs`; `cq:B->bool`]
      PID_MAXIMAL_EQ_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "cq" THEN
    DISCH_THEN(MP_TAC o SPEC `c0:B` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[maximal_ideal] THEN
  DISCH_THEN(MP_TAC o SPEC `cp:B->bool` o
    GEN_REWRITE_RULE I [NOT_EXISTS_THM] o CONJUNCT2) THEN
  SUBGOAL_THEN `proper_ideal (subring_generated (l:B ring) gs) cp`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_SMT_TAC[prime_ideal]; ALL_TAC] THEN
  EXPAND_TAC "cp" THEN EXPAND_TAC "cq" THEN
  REWRITE_TAC[PSUBSET; SUBSET; EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?f:B. f IN ring_carrier (subring_generated l gs) /\
          f IN valuation_nonunits l yq /\
          ~(f IN valuation_nonunits l yp)`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(f:B) IN yp /\ f IN yq` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `f:B`]
    CURVE_PLACE_NOT_NONUNITS_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yq:B->bool`; `f:B`]
    CURVE_PLACE_NONUNITS_ORD) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* An element of k[x] has no pole at a place that holds x *)
let CURVE_PLACE_ADJOIN_ORD_NONNEG = prove
 (`!k l (h:A->B) w x f.
        curve_place (k,l) h w /\ x IN w /\
        f IN ring_carrier
              (subring_generated l (x INSERT IMAGE h (ring_carrier k)))
        ==> &0 <= curve_ord l w f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* Two inequalities for the induction below *)
let S3C_INT_LE_ADD_MUL1 = prove
 (`!m (a:int) b. &0 <= a /\ &1 <= b ==> &m <= a + &m * b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `&0 <= a /\ m <= mb ==> m <= a + mb:int`) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_RID] THEN
  MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_POS]);;

let S3C_INT_LE_ADD_MUL2 = prove
 (`!m n (a:int) b. &n <= a /\ &0 <= b ==> &n <= a + &m * b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `n <= a /\ &0 <= mb ==> n <= a + mb:int`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS]);;

(* For finitely many places that hold x, with centres on k[x] other than     *)
(* the centre of yp, there is an element of k[x] that is a unit of yp and   *)
(* has zeros of prescribed orders at them                                   *)
let CURVE_PLACE_ADJOIN_MULTIPLIER = prove
 (`!k l (h:A->B) x yp s.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h yp /\ x IN yp /\ FINITE s /\
        (!w. w IN s
             ==> curve_place (k,l) h w /\ x IN w /\
                 ?c. c IN ring_carrier
                           (subring_generated l
                             (x INSERT IMAGE h (ring_carrier k))) /\
                     c IN valuation_nonunits l yp /\
                     ~(c IN valuation_nonunits l w))
        ==> !n. ?f. f IN ring_carrier
                          (subring_generated l
                            (x INSERT IMAGE h (ring_carrier k))) /\
                    ~(f = ring_0 l) /\ curve_ord l yp f = &0 /\
                    !w. w IN s ==> &(n w) <= curve_ord l w f`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `gs = x INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:(B->bool)->bool`,`s:(B->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
    EXISTS_TAC `ring_1 l:B` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `subring_generated (l:B ring) gs` RING_1) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MATCH_MP_TAC CURVE_ORD_1 THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w0:B->bool`; `s:(B->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)))
   (LABEL_TAC "HS")) THEN
  X_GEN_TAC `n:(B->bool)->num` THEN
  USE_THEN "IH" (fun ih -> USE_THEN "HS" (fun hs ->
    MP_TAC(SPEC `n:(B->bool)->num` (MP ih hs)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "FS"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `yp:B->bool`;
                 `w0:B->bool`; `c:B`] CURVE_PLACE_ADJOIN_CENTRE_SEPARATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul l f (ring_pow l f0 (n (w0:B->bool))):B` THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l /\ (f0:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (l:B ring) gs`; `f:B`;
      `ring_pow (subring_generated (l:B ring) gs) f0 (n (w0:B->bool))`]
     RING_MUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `f:B`;
                 `f0:B`; `(n:(B->bool)->num) w0`] CURVE_ORD_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; INT_MUL_RZERO; INT_ADD_LID]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`; `f:B`;
                   `f0:B`; `(n:(B->bool)->num) w0`] CURVE_ORD_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC S3C_INT_LE_ADD_MUL1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_ADJOIN_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `x:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "HS" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `f0:B`; `(n:(B->bool)->num) w0`] CURVE_ORD_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC S3C_INT_LE_ADD_MUL2 THEN CONJ_TAC THENL
   [REMOVE_THEN "FS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PLACE_ADJOIN_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `x:B`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A unit of one place that carries a given element of it into finitely      *)
(* many others                                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACES_UNIT_MULTIPLIER = prove
 (`!k l (h:A->B) s yp ph.
        field_extension (k,l) h /\ FINITE s /\
        (!w. w IN s ==> curve_place (k,l) h w) /\
        yp IN s /\ ph IN yp
        ==> ?u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
                curve_ord l yp u = &0 /\
                !w. w IN s ==> u IN w /\ ring_mul l ph u IN w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) yp` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(ph:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:(B->bool)->bool`;
                 `\w:B->bool. if w = yp then ring_1 l else ring_0 (l:B ring)`;
                 `\w:B->bool. --(&1 + abs(curve_ord (l:B ring) w ph))`]
        CURVE_PLACES_APPROX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[INT_NEG_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "AP"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `u:B`]
        CURVE_PLACE_NEAR_ONE_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "AP" (MP_TAC o SPEC `yp:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
     (fun th -> DISJ2_TAC THEN MP_TAC th THEN INT_ARITH_TAC));
    STRIP_TAC] THEN
  EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `w:B->bool = yp` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(u:B) IN yp` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`;
                     `u:B`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      ASM_SMT_TAC[subring_of]];
    ALL_TAC] THEN
  REMOVE_THEN "AP" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN DISCH_THEN(LABEL_TAC "LW") THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "LW" MP_TAC THEN INT_ARITH_TAC;
    MATCH_MP_TAC CURVE_PLACE_MUL_MEM_BOUND THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "LW" MP_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A place that holds x is the ring of fractions of the ring of the          *)
(* functions that lie in all places holding x                                *)
(* ------------------------------------------------------------------------- *)

let S3E_CLOC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x yp ph.
     field_extension (k,l) h /\ transcendental_over (k,l) h x /\
     finite_extension
      (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
     curve_place (k,l) h yp /\ x IN yp /\ ph IN yp
     ==> ?bt. bt IN ring_carrier l /\
              ~(bt IN valuation_nonunits l yp) /\
              (!yq. curve_place (k,l) h yq /\ x IN yq
                    ==> bt IN yq /\ ring_mul l ph bt IN yq)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(ph:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `x:B`]
    CURVE_PLACE_ADJOIN_CENTRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `gs = x INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  SUBGOAL_THEN `(p0:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = {w | curve_place (k,l) (h:A->B) w /\
              ~(curve_ord l w (p0:B) = &0)}` THEN
  SUBGOAL_THEN `FINITE (ts:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ts" THEN
    MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(yp:B->bool) IN ts` ASSUME_TAC THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `p0:B`]
      CURVE_PLACE_NONUNITS_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ts:(B->bool)->bool`;
                 `yp:B->bool`; `ph:B`] CURVE_PLACES_UNIT_MULTIPLIER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "ts" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "UT"))))) THEN
  ABBREV_TAC
   `s2 = {w | curve_place (k,l) (h:A->B) w /\ x IN w /\ ~(w IN ts) /\
              (~(curve_ord l w (u:B) = &0) \/
               ~(curve_ord l w (ring_mul l ph u) = &0))}` THEN
  SUBGOAL_THEN `FINITE (s2:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{w | curve_place (k,l) (h:A->B) w /\ ~(curve_ord l w (u:B) = &0)}
      UNION
      {w | curve_place (k,l) (h:A->B) w /\
           ~(curve_ord l w (ring_mul l ph u:B) = &0)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
      MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_MUL];
      EXPAND_TAC "s2" THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `yp:B->bool`;
                 `s2:(B->bool)->bool`] CURVE_PLACE_ADJOIN_MULTIPLIER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "s2" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
      MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `p0:B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `p0:B`]
      CURVE_PLACE_NOT_NONUNITS_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_ADJOIN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\w:B->bool. num_of_int(abs(curve_ord l w (u:B)) +
                           abs(curve_ord l w (ring_mul l ph u)))`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w:B->bool.
        &(num_of_int(abs(curve_ord l w (u:B)) +
                     abs(curve_ord l w (ring_mul l ph u)))) =
        abs(curve_ord l w u) + abs(curve_ord l w (ring_mul l ph u))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "FM"))))) THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul l u f:B` THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`; `u:B`;
                   `f:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`;
                   `ring_mul l u f:B`] CURVE_PLACE_NOT_NONUNITS_ORD) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yp:B->bool`;
                   `ring_mul l u f:B`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL; INT_LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `yq:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l ph (ring_mul l u f):B = ring_mul l (ring_mul l ph u) f`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN yq` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yq:B->bool`; `x:B`]
      CURVE_PLACE_ADJOIN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(yq:B->bool) IN s2` THENL
   [REMOVE_THEN "FM" (MP_TAC o SPEC `yq:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "BD") THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_MUL_MEM_BOUND THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REMOVE_THEN "BD" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN yq /\ ring_mul l ph u IN yq` STRIP_ASSUME_TAC
  THENL
   [ASM_CASES_TAC `(yq:B->bool) IN ts` THENL
     [REMOVE_THEN "UT" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~((yq:B->bool) IN s2)` THEN EXPAND_TAC "s2" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
    STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_MUL; INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `yq:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

the_interface := mg_g6_s3_curve_saved_interface;;
type_invention_error := mg_g6_s3_curve_saved_tie;;
