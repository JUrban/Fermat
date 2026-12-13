(* ========================================================================= *)
(* The specialization of a two-component covering, for the predicate         *)
(* curve_two_component_covering of FLT/mg_cover_defs.ml (base field k        *)
(* with valuation ring v and absolute value abv, function field l, ONE       *)
(* residue curve fb, two charts, m nodes with their annuli). Nothing is      *)
(* special to modular curves.                                                *)
(*                                                                           *)
(* CURVE_COVER_SP: on the class of an admissible divisor d the               *)
(*      specialization curve_cover_sp is the class of the gluing datum       *)
(*      curve_cover_glue d in the glued Pic0 of the residue curve; it does   *)
(*      not depend on d (CURVE_COVER_GLUE_PRINCIPAL: an admissible           *)
(*      principal divisor has a glued principal gluing datum).               *)
(* CURVE_COVER_TORSION_PRINCIPAL (divisors) and CURVE_COVER_SP_TORSION       *)
(*      (classes): a good class x with x^n = 1, n not 0 in the residue       *)
(*      field, and with trivial specialization is trivial. By general        *)
(*      position on the residue curve (CURVE_COVER_GENERAL_POSITION, from    *)
(*      the genus equation), a section f of d + ez                           *)
(*      (CURVE_COVER_SECTION), a function gf with divisor n (de - ez) and    *)
(*      gf(R) = 1 (CURVE_COVER_NORMALIZED_FUNCTION), and THE SIMPLE POLE     *)
(*      STEP (REGULAR_PROLONGATION_SIMPLE_POLE, COMPONENT_CHART_SIMPLE_POLE, *)
(*      COMPONENT_CHART_SIMPLE_POLE_DIVISOR), which gives gf = 1             *)
(*      (CURVE_COVER_FUNCTION_ONE).                                          *)
(*                                                                           *)
(* The laws of the tree that are used apply as stated: (A) COMPONENT_CHART_  *)
(* ORD_RESIDUE_FIBRE_SUM, (A') COMPONENT_CHART_DIVISOR_MASS, (B) CURVE_      *)
(* ANNULUS_ATTACHED_TWO_END_SUMS, (C) CURVE_ANNULUS_ATTACHED_ORD_RESIDUE_    *)
(* NONNEG_EVAL_EQ, (C') CURVE_ANNULUS_ATTACHED_RESIDUE_EVAL_EQ, the          *)
(* constancy lemma CURVE_CONSTANT_OF_VALUE_PAIRS_GENERAL_POSITION of         *)
(* FLT/curveintcriteria.ml, Riemann-Roch (CURVE_RR_GENUS_ALGCLOSED,          *)
(* CURVE_RR_INFINITE_POINTS_ELL_ZERO).                                       *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS (29, none uses a definition of                   *)
(* mg_cover_defs.ml); 1 consequences of the covering; 2 the reduction of a   *)
(* divisor on one chart; 3 the laws of an annulus; 4 CURVE_COVER_SP; 5       *)
(* CURVE_COVER_TORSION_PRINCIPAL.                                            *)
(*                                                                           *)
(* THE GENERAL LEMMAS: ISUM_PROPORTIONAL_ZERO, ISUM_NONNEG_EQ_1;             *)
(* ABSOLUTE_VALUE_ROOT_NONUNIT;                                              *)
(* CURVE_ORD_ADD_STRICT_NONZERO, CURVE_ORD_MUL_BOUNDS; CURVE_EVAL_NEAR,      *)
(* CURVE_EVAL_OF_NEAR; CURVE_LSPACE_SING_DIMENSION,                          *)
(* CURVE_LSPACE_DIMENSION_0_SING, CURVE_LSPACE_NONZERO_EXISTS,               *)
(* CURVE_GENERAL_POSITION_PAIR, CURVE_GENERAL_POSITION_PAIR_ORD,             *)
(* CURVE_RIEMANN_NONZERO_SECTION; REGULAR_PROLONGATION_HOM_FACTS,            *)
(* _SCALING_EXISTS, _SCALING_UNIT, _UNIT_SCALING, _SCALING_ABV,              *)
(* _SCALING_ORD, _POW_DIFFERENCE, _POW_DIFFERENCE_ORD, _NO_CANCELLATION,     *)
(* _SIMPLE_POLE; COMPONENT_CHART_IMP,                                        *)
(* COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG,                                 *)
(* COMPONENT_CHART_FIBRE_COORDINATE; CURVE_ANNULUS_IMP,                      *)
(* CURVE_ANNULUS_TWO_DEPTHS, CURVE_ANNULUS_PLACE.                            *)
(*                                                                           *)
(* NEEDS AND PRIORITIES. The needs lines read the two cited files under the  *)
(* numeral priorities of their own fresh loads                               *)
(* (FLT/curveintcriteria.ml: real, num, int). The text of this file is       *)
(* priority-robust: it is read with num on top, then real, then int, and     *)
(* the interface and type_invention_error are restored at the end.           *)
(* ========================================================================= *)
(* Pruned for this repository: 76 of the 78 theorems of this file are kept.  *)

let mg_cover_sp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curveintcriteria.ml";;
type_invention_error := true;;

let mg_cover_sp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Integers b e with b e * ll e = lam for positive reals ll e, and with sum  *)
(* zero, are all zero.                                                       *)
(* ------------------------------------------------------------------------- *)

let ISUM_PROPORTIONAL_ZERO = prove
 (`!(m:num) (b:num->int) (ll:num->real) lam.
        0 < m /\
        (!e. e < m ==> &0 < ll e /\ real_of_int(b e) * ll e = lam) /\
        isum {e | e < m} b = &0
        ==> lam = &0 /\ !e. e < m ==> b e = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `~(&0 < lam) /\ ~(lam < &0) ==> lam = &0`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `isum {e:num | e < m} (\e. &0:int) < isum {e | e < m} b`
      MP_TAC THENL
       [MATCH_MP_TAC ISUM_LT_ALL THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN REWRITE_TAC[int_lt; int_of_num_th] THEN
        UNDISCH_TAC `&0 < lam` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[REAL_LT_MUL_EQ];
        ASM_REWRITE_TAC[ISUM_0; INT_LT_REFL]];
      SUBGOAL_THEN
       `isum {e:num | e < m} b < isum {e | e < m} (\e. &0:int)`
      MP_TAC THENL
       [MATCH_MP_TAC ISUM_LT_ALL THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN REWRITE_TAC[int_lt; int_of_num_th] THEN
        UNDISCH_TAC `lam < &0` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ONCE_REWRITE_TAC[REAL_ARITH `x < &0 <=> &0 < --x`] THEN
        REWRITE_TAC[GSYM REAL_MUL_LNEG] THEN ASM_SIMP_TAC[REAL_LT_MUL_EQ];
        ASM_REWRITE_TAC[ISUM_0; INT_LT_REFL]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; int_eq; int_of_num_th] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The value of a function at a rational place in the form of the glued      *)
(* principal triples.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_NEAR = prove
 (`!k l (h:A->B) w x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ x IN w
        ==> h(curve_eval (k,l) h w x) = x \/
            ~(ring_inv l (ring_sub l (h(curve_eval (k,l) h w x)) x) IN w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mm:B->bool`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `mm:B->bool`; `x:B`; `curve_eval (k,l) (h:A->B) w x`]
    CURVE_EVAL_COND) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_IN_IDEAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The simple clauses of a component chart.                                  *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_IMP = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm)
        ==> regular_prolongation (k,l) h v (fb,s) (w,r) /\
            (!P. P IN dom ==> curve_place (k,l) h P) /\
            FINITE nodes /\
            (!x. x IN nodes
                 ==> curve_place (subfield_generated fb (IMAGE s v),fb) I x) /\
            (!P. curve_place (k,l) h P
                 ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                                 (pm P)) /\
            (!P. P IN dom ==> ~(pm P IN nodes))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every nonzero function has a scaling: a constant c with (h c) f integral  *)
(* of nonzero residue.                                                       *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SCALING_EXISTS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f.
        field_extension (k,l) h /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                ring_mul l (h c) f IN w /\
                ~(r(ring_mul l (h c) f) = ring_0 fb)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:B` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [regular_prolongation]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`; `c:A`]
    REGULAR_PROLONGATION_SCALED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A scaling of an integral function of nonzero residue is a unit of v, and  *)
(* the residue is multiplied by its residue.                                 *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SCALING_UNIT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f c.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        f IN w /\ ~(r f = ring_0 fb) /\ c IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb)
        ==> c IN v /\ ~(c = ring_0 k) /\ ring_inv k c IN v /\
            r(ring_mul l (h c) f) = ring_mul fb (s c) (r f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`; `c:A`]
    REGULAR_PROLONGATION_SCALED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ASM_CASES_TAC `(c:A) IN v` THENL
   [SUBGOAL_THEN
     `(r:B->C)(ring_mul l (h(c:A)) f) = ring_mul fb (s c) (r f)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((s:A->C) c = ring_0 fb)` MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((r:B->C)(ring_mul l (h(c:A)) f) = ring_0 fb)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (c:A) IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (c:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->C)(ring_inv k c) = ring_0 fb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `f = ring_mul l (h(ring_inv k (c:A))) (ring_mul l (h c) (f:B))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\
                  h(ring_inv k c) IN ring_carrier l /\
                  ring_mul l (h(ring_inv k c)) (h c) = ring_1 l`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV];
        ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1; RING_INV;
                      RING_MUL_LINV]];
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) f = ring_0 fb` (fun th -> ASM_SMT_TAC[th]) THEN
  UNDISCH_THEN
   `f = ring_mul l (h(ring_inv k (c:A))) (ring_mul l (h c) (f:B))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The simple clauses of an annulus; an annulus over an algebraically        *)
(* closed field has two places of different depth (the second is the local   *)
(* lemma md2_wide of curvemultidegree.ml).                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_ANNULUS_IMP = prove
 (`!k l (h:A->B) v dom t q.
        curve_annulus (k,l) h v (dom,t,q)
        ==> (!P. P IN dom ==> curve_place (k,l) h P) /\
            t IN ring_carrier l /\ q IN v /\
            (q = ring_0 k \/ ~(ring_inv k q IN v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_annulus] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
                CONJUNCT1(CONJUNCT2(CONJUNCT2 th));
                CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]));;

let CURVE_ANNULUS_TWO_DEPTHS = prove
 (`!k l (h:A->B) v (abv:A->real) dom t q.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k)
        ==> ?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                    ~(abv(curve_eval (k,l) h Q1 t) =
                      abv(curve_eval (k,l) h Q2 t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `dom:(B->bool)->bool`; `t:B`; `q:A`]
    CURVE_ANNULUS_PARAM_EVAL_SQUARE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `P1:B->bool`
   (X_CHOOSE_THEN `P2:B->bool` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`P1:B->bool`; `P2:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field (k:A ring) /\ (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `c:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  MP_TAC(REAL_RING
   `~((abv:A->real) c = &0) /\ abv c = abv c * abv c ==> abv c = &1`) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A unit of v scales an integral function of nonzero residue to another     *)
(* one.                                                                      *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_UNIT_SCALING = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f u.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        f IN w /\ ~(r f = ring_0 fb) /\
        u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v
        ==> ring_mul l (h u) f IN w /\
            r(ring_mul l (h u) f) = ring_mul fb (s u) (r f) /\
            ~(r(ring_mul l (h u) f) = ring_0 fb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((s:A->C) u = ring_0 fb)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Two scalings of one function on one chart with equal absolute values.     *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SCALING_ABV = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r f c c'.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        field fb /\ regular_prolongation (k,l) h v (fb,s) (w,r) /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb) /\
        c' IN ring_carrier k /\ abv c' = abv c
        ==> ring_mul l (h c') f IN w /\
            ~(r(ring_mul l (h c') f) = ring_0 fb)`,
  let lemma = prove
   (`!(r:B ring) a b c f.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        f IN ring_carrier r /\ ring_mul r b c = ring_1 r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c f) = ring_mul r a f`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`; `c:A`]
    REGULAR_PROLONGATION_SCALED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (abv:A->real) c` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c':A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < (abv:A->real) c` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (c:A) IN ring_carrier k /\ ~(ring_inv k c = ring_0 k) /\
    ring_mul k (ring_inv k c) c = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC; ASM_SIMP_TAC[FIELD_MUL_LINV]] THEN
    DISCH_TAC THEN MP_TAC(ISPECL [`k:A ring`; `c:A`] FIELD_MUL_LINV) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul k c' (ring_inv k (c:A))` THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ ~(u = ring_0 k) /\ (abv:A->real) u = &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_INV] THEN
    MATCH_MP_TAC REAL_MUL_RINV THEN UNDISCH_TAC `&0 < (abv:A->real) c` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `u:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`;
                 `ring_mul l ((h:A->B) c) f`; `u:A`]
    REGULAR_PROLONGATION_UNIT_SCALING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) u) (ring_mul l (h c) f) = ring_mul l (h c') f`
  SUBST1_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  EXPAND_TAC "u" THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_mul k c' (ring_inv k c)) =
    ring_mul l (h c') (h(ring_inv k c))`
  SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL;
                RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* The places of an annulus.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_ANNULUS_PLACE = prove
 (`!k l (h:A->B) v dom t q P.
        curve_annulus (k,l) h v (dom,t,q) /\ P IN dom
        ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
            t IN P /\ curve_eval (k,l) h P t IN v /\
            ~(ring_inv k (curve_eval (k,l) h P t) IN v) /\
            ~(curve_eval (k,l) h P t = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_annulus] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `P:B->bool` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `P:B->bool` (el 4 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* L(d) is trivial exactly when ell(d) = 0.                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_SING_DIMENSION = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\ curve_lspace (k,l) h d = {ring_0 l}
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d)`] MODULE_DIMENSION_TRIVIAL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[field_extension];
    MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CURVE_LSPACE_SUBMODULE_GENERATED th]) THEN
    ASM_REWRITE_TAC[FST] THEN
    MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET_REFL]]);;

let CURVE_LSPACE_DIMENSION_0_SING = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d)) /\
        module_dimension k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d)) = 0
        ==> curve_lspace (k,l) h d = {ring_0 l}`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                   `x:B`] CURVE_LSPACE_DIMENSION_POS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    ASM_MESON_TAC[field_extension; RING_0]]);;

let CURVE_LSPACE_NONZERO_EXISTS = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\
        ~(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d)) = 0)
        ==> ?x. x IN curve_lspace (k,l) h d /\ ~(x = ring_0 l)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?x:B. x IN curve_lspace (k,l) (h:A->B) d /\ ~(x = ring_0 l)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  REWRITE_TAC[TAUT `~(a /\ ~b) <=> a ==> b`] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h d)) = 0)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_LSPACE_SING_DIMENSION THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    ASM_MESON_TAC[field_extension; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* GENERAL POSITION on a curve of genus g over an algebraically closed       *)
(* field. For a nonempty finite set nd of places and finite sets b1, b2 to   *)
(* avoid there are g + #nd - 1 places t1 off b1 with L(t1 - nd) = 0 and g    *)
(* places t2 off b2 with L(t2) = the constants.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_GENERAL_POSITION_PAIR = prove
 (`!k l (h:A->B) nd b1 b2.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        FINITE nd /\ ~(nd = {}) /\ (!x. x IN nd ==> curve_place (k,l) h x) /\
        FINITE b1 /\ FINITE b2
        ==> ?t1 t2.
              FINITE t1 /\ FINITE t2 /\
              (!y. y IN t1 ==> curve_place (k,l) h y /\ ~(y IN b1)) /\
              (!y. y IN t2 ==> curve_place (k,l) h y /\ ~(y IN b2)) /\
              CARD t1 + 1 = curve_genus (k,l) h + CARD nd /\
              CARD t2 = curve_genus (k,l) h /\
              curve_lspace (k,l) h
                (frag_sub (iterate frag_add t1 frag_of)
                          (iterate frag_add nd frag_of)) = {ring_0 l} /\
              curve_lspace (k,l) h (iterate frag_add t2 frag_of) =
              IMAGE h (ring_carrier k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
   (X_CHOOSE_THEN `kc:(B->bool)frag`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rr")))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gn = curve_genus (k,l) (h:A->B)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_LSPACE_ZERO_FINITE_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_LSPACE_ZERO_DIMENSION_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`
  (LABEL_TAC "fin") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CURVE_LSPACE_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC `free_abelian_group {w | curve_place (k,l) (h:A->B) w}`
          CARRIER_SUBGROUP_OF)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `gn:num`] CURVE_RR_HYPOTHESIS_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PLACES_INFINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE] THEN
    ASM_MESON_TAC[MEMBER_NOT_EMPTY];
    DISCH_TAC] THEN
  ABBREV_TAC `nn1:(B->bool)frag = iterate frag_add nd frag_of` THEN
  SUBGOAL_THEN
   `nn1 IN group_carrier
            (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h nn1 = &(CARD(nd:(B->bool)->bool)) /\
    1 <= CARD nd`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nn1" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
      ASM_SIMP_TAC[CARD_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `gn:num`; `frag_add kc (nn1:(B->bool)frag)`]
    CURVE_RR_HYPOTHESIS_ELL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN
    UNDISCH_TAC `1 <= CARD(nd:(B->bool)->bool)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN
    DISCH_THEN(LABEL_TAC "el1")] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `gn:num`; `frag_add kc (nn1:(B->bool)frag)`;
                 `{w | curve_place (k,l) (h:A->B) w} DIFF b1`]
    CURVE_RR_INFINITE_POINTS_ELL_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_DIFF; INFINITE_DIFF_FINITE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ct1") (LABEL_TAC "z1"))))) THEN
  ABBREV_TAC `tt1:(B->bool)frag = iterate frag_add t1 frag_of` THEN
  SUBGOAL_THEN
   `!y. y IN t1 ==> curve_place (k,l) (h:A->B) y /\ ~(y IN b1)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tt1 IN group_carrier
            (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h tt1 = &(CARD(t1:(B->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt1" THEN CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "rr" (MP_TAC o SPEC `frag_sub tt1 (nn1:(B->bool)frag)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub kc (frag_sub tt1 nn1) =
    frag_sub (frag_add kc nn1) (tt1:(B->bool)frag)`
  SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
  DISCH_THEN(LABEL_TAC "rr1") THEN
  SUBGOAL_THEN
   `CARD(t1:(B->bool)->bool) + 1 = gn + CARD(nd:(B->bool)->bool)`
  ASSUME_TAC THENL
   [USE_THEN "el1" MP_TAC THEN USE_THEN "ct1" (SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `1 <= CARD(nd:(B->bool)->bool)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_lspace (k,l) (h:A->B) (frag_sub tt1 nn1) = {ring_0 l}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0_SING THEN ASM_SIMP_TAC[] THEN
    USE_THEN "rr1" MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SPEC_TAC
     (`module_dimension k
        (submodule_generated k (algebra_module (k,l) (h:A->B))
          (curve_lspace (k,l) h (frag_sub tt1 nn1)))`,`x:num`) THEN
    GEN_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "rr" (MP_TAC o C MP (ASSUME
   `kc IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`) o
   SPEC `kc:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:(B->bool)frag) x = frag_0`] THEN
  DISCH_THEN(LABEL_TAC "ekc") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `gn:num`; `kc:(B->bool)frag`;
                 `{w | curve_place (k,l) (h:A->B) w} DIFF b2`]
    CURVE_RR_INFINITE_POINTS_ELL_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_DIFF; INFINITE_DIFF_FINITE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ct2") (LABEL_TAC "z2"))))) THEN
  ABBREV_TAC `tt2:(B->bool)frag = iterate frag_add t2 frag_of` THEN
  SUBGOAL_THEN
   `!y. y IN t2 ==> curve_place (k,l) (h:A->B) y /\ ~(y IN b2)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tt2 IN group_carrier
            (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h tt2 = &(CARD(t2:(B->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt2" THEN CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(t2:(B->bool)->bool) = gn` ASSUME_TAC THENL
   [USE_THEN "ekc" MP_TAC THEN USE_THEN "ct2" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ct2" (K ALL_TAC) THEN
  USE_THEN "rr" (MP_TAC o C MP (ASSUME
   `tt2 IN group_carrier
            (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`) o
   SPEC `tt2:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rr2") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_0:(B->bool)frag`; `tt2:(B->bool)frag`]
    CURVE_LSPACE_MONO) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "tt2" THEN
    ASM_SIMP_TAC[DEST_FRAG_0; DEST_FRAG_ITERATE_FRAG_OF] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_0:(B->bool)frag`; `tt2:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_MONO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "rr2" MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SPEC_TAC
     (`module_dimension k
        (submodule_generated k (algebra_module (k,l) (h:A->B))
          (curve_lspace (k,l) h tt2))`,`x:num`) THEN
    GEN_TAC THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`t1:(B->bool)->bool`; `t2:(B->bool)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Riemann's inequality in the form used: a divisor of degree at least the   *)
(* genus has a nonzero section.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_RIEMANN_NONZERO_SECTION = prove
 (`!k l (h:A->B) d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        &(curve_genus (k,l) h) <= curve_divisor_degree (k,l) h d
        ==> ?x. x IN curve_lspace (k,l) h d /\ ~(x = ring_0 l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `d:(B->bool)frag`)) o
   CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_LSPACE_NONZERO_EXISTS THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  POP_ASSUM(fun th0 -> POP_ASSUM(MP_TAC o REWRITE_RULE[th0])) THEN
  UNDISCH_TAC
   `&(curve_genus (k,l) (h:A->B)) <= curve_divisor_degree (k,l) h d` THEN
  MP_TAC(SPEC
   `module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub kc d)))` INT_POS) THEN
  SPEC_TAC
   (`module_dimension k
      (submodule_generated k (algebra_module (k,l) (h:A->B))
        (curve_lspace (k,l) h (frag_sub kc d)))`,`y:num`) THEN
  GEN_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The residue map of a regular prolongation as a ring homomorphism on       *)
(* its integers.                                                             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_HOM_FACTS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
        regular_prolongation (k,l) h v (fb,s) (w,r)
        ==> (!x. x IN w ==> x IN ring_carrier l) /\
            ring_0 l IN w /\ ring_1 l IN w /\
            (!x. x IN w ==> r x IN ring_carrier fb) /\
            r(ring_0 l) = ring_0 fb /\ r(ring_1 l) = ring_1 fb /\
            (!x y. x IN w /\ y IN w
                   ==> ring_add l x y IN w /\
                       r(ring_add l x y) = ring_add fb (r x) (r y)) /\
            (!x y. x IN w /\ y IN w
                   ==> ring_sub l x y IN w /\
                       r(ring_sub l x y) = ring_sub fb (r x) (r y)) /\
            (!x y. x IN w /\ y IN w
                   ==> ring_mul l x y IN w /\
                       r(ring_mul l x y) = ring_mul fb (r x) (r y)) /\
            (!x n. x IN w
                   ==> ring_pow l x n IN w /\
                       r(ring_pow l x n) = ring_pow fb (r x) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [regular_prolongation]) THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN
   `(!x:B. x IN w ==> (r:B->C) x IN ring_carrier fb) /\
    r(ring_0 l) = ring_0 fb /\ r(ring_1 l) = ring_1 fb /\
    (!x y. x IN w /\ y IN w
           ==> r(ring_add l x y) = ring_add fb (r x) (r y) /\
               r(ring_mul l x y) = ring_mul fb (r x) (r y)) /\
    (!x. x IN w ==> r(ring_neg l x) = ring_neg fb (r x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated l w,fb) (r:B->C)` THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN w
          ==> ring_pow l x n IN w /\
              (r:B->C)(ring_pow l x n) = ring_pow fb (r x) n`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN INDUCT_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ring_pow];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_sub] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The difference of two (n+1)-st powers whose bases differ by an element c  *)
(* of residue 0                                                              *)
(* is c times an integral element of residue (n+1) (r x)^n (by induction,    *)
(* without sums: b' = (x + c) b + x^(n+1)).                                  *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_POW_DIFFERENCE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x c.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\ c IN w /\ r c = ring_0 fb
        ==> !n. ?b. b IN w /\
                    ring_sub l (ring_pow l (ring_add l x c) (SUC n))
                               (ring_pow l x (SUC n)) = ring_mul l c b /\
                    r b = ring_mul fb (ring_of_num fb (SUC n))
                                      (ring_pow fb (r x) n)`,
  let lemma1 = prove
   (`!(r:B ring) x c b p q.
        x IN ring_carrier r /\ c IN ring_carrier r /\ b IN ring_carrier r /\
        p IN ring_carrier r /\ q IN ring_carrier r /\
        ring_sub r p q = ring_mul r c b
        ==> ring_sub r (ring_mul r (ring_add r x c) p) (ring_mul r x q) =
            ring_mul r c (ring_add r (ring_mul r (ring_add r x c) b) q)`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC)
  and lemma2 = prove
   (`!(r:C ring) u nn un.
        u IN ring_carrier r /\ nn IN ring_carrier r /\ un IN ring_carrier r
        ==> ring_add r
             (ring_mul r (ring_add r u (ring_0 r)) (ring_mul r nn un))
             (ring_mul r u un) =
            ring_mul r (ring_add r nn (ring_1 r)) (ring_mul r u un)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `ring_1 l:B` THEN
    ASM_SIMP_TAC[ring_pow; ring_of_num; RING_ADD_LZERO; RING_MUL_LID;
                 RING_MUL_RID; RING_1; RING_ADD] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ c IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_add l (ring_mul l (ring_add l x c) b)
                 (ring_pow l (x:B) (SUC n))` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [ring_pow] THEN
      MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[];
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [ring_of_num] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ring_pow] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ring_pow] THEN
      MATCH_MP_TAC lemma2 THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_POW]]]);;

(* ------------------------------------------------------------------------- *)
(* Law (A) on one fibre: a function without pole on the fibre of y has a     *)
(* residue that is regular at y.                                             *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm f y.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        f IN w /\ ~(r f = ring_0 fb) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        (!P. P IN dom /\ pm P = y ==> &0 <= curve_ord l P f)
        ==> &0 <= curve_ord fb y (r f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
                 `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `f:B`;
                 `y:C->bool`] COMPONENT_CHART_ORD_RESIDUE_FIBRE_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ISUM_POS_LE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scalings and orders of residues: two scalings of                          *)
(* one function have residues of the same order at every place of the        *)
(* residue curve.                                                            *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SCALING_ORD = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y f c.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        f IN w /\ ~(r f = ring_0 fb) /\ c IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb)
        ==> curve_ord fb y (r(ring_mul l (h c) f)) = curve_ord fb y (r f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`; `c:A`]
    REGULAR_PROLONGATION_SCALING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  SUBGOAL_THEN `~((s:A->C) c = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((r:B->C)(ring_mul l (h(c:A)) f) = ring_0 fb)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `(s:A->C) c`; `(r:B->C) f`] CURVE_ORD_SMUL) THEN
  ASM_SIMP_TAC[I_THM; FUN_IN_IMAGE; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)]);;

(* ------------------------------------------------------------------------- *)
(* A sum of two nonzero functions of different orders at a place is not      *)
(* zero and has the smaller order.                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_ADD_STRICT_NONZERO = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        curve_ord l w x < curve_ord l w y
        ==> ~(ring_add l x y = ring_0 l) /\
            curve_ord l w (ring_add l x y) = curve_ord l w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_ord l w (x:B) < curve_ord l w y` THEN INT_ARITH_TAC;
    MATCH_MP_TAC CURVE_ORD_ADD_STRICT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* NO CANCELLATION: if fx and fz are integral with nonzero residues of       *)
(* DIFFERENT orders at a place y of the residue curve, ord_y (r fz) < ord_y  *)
(* (r fx), then every combination al fx                                      *)
(* + be fz (al, be nonzero constants) that is integral with nonzero residue  *)
(* has a residue of order at least ord_y (r fz) at y.                        *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_NO_CANCELLATION = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r y fx fz al be.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        fx IN w /\ ~(r fx = ring_0 fb) /\ fz IN w /\ ~(r fz = ring_0 fb) /\
        curve_ord fb y (r fz) < curve_ord fb y (r fx) /\
        al IN ring_carrier k /\ ~(al = ring_0 k) /\
        be IN ring_carrier k /\ ~(be = ring_0 k) /\
        ring_add l (ring_mul l (h al) fx) (ring_mul l (h be) fz) IN w /\
        ~(r(ring_add l (ring_mul l (h al) fx) (ring_mul l (h be) fz)) =
          ring_0 fb)
        ==> curve_ord fb y (r fz) <=
            curve_ord fb y
             (r(ring_add l (ring_mul l (h al) fx) (ring_mul l (h be) fz)))`,
  let lemma1 = prove
   (`!(r:A ring) a b. field r /\ a IN ring_carrier r /\
                      b IN ring_carrier r /\ ~(b = ring_0 r)
                      ==> ring_mul r b (ring_mul r a (ring_inv r b)) = a`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `b:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv r (b:A) IN ring_carrier r` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv r (b:A)`,`c:A`) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC)
  and lemma2 = prove
   (`!(r:B ring) hb hu ha x b.
        hb IN ring_carrier r /\ hu IN ring_carrier r /\
        x IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r hb hu = ha
        ==> ring_add r (ring_mul r ha x) (ring_mul r hb b) =
            ring_mul r hb (ring_add r (ring_mul r hu x) b)`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC)
  and lemma3 = prove
   (`!(r:B ring) ha hu hb x b.
        ha IN ring_carrier r /\ hu IN ring_carrier r /\
        x IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r ha hu = hb
        ==> ring_add r (ring_mul r ha x) (ring_mul r hb b) =
            ring_mul r ha (ring_add r x (ring_mul r hu b))`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (ASSUME `field_extension (k,l) (h:A->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th)))] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) al /\ &0 < abv be` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) al IN ring_carrier l /\ h be IN ring_carrier l /\
    ring_inv k al IN ring_carrier k /\ ring_inv k be IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH
   `(abv:A->real) al <= abv be \/ abv be < abv al`) THENL
   [ABBREV_TAC `u = ring_mul k al (ring_inv k (be:A))` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k /\ u IN v` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_MUL]; DISCH_TAC] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
      REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l ((h:A->B) be) (h u) = h al` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`] lemma1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    ABBREV_TAC `cmb = ring_add l (ring_mul l ((h:A->B) u) fx) fz` THEN
    SUBGOAL_THEN
     `ring_add l (ring_mul l ((h:A->B) al) fx) (ring_mul l (h be) fz) =
      ring_mul l (h be) cmb`
    SUBST_ALL_TAC THENL
     [EXPAND_TAC "cmb" THEN MATCH_MP_TAC lemma2 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cmb IN w /\
      (r:B->C) cmb = ring_add fb (r fz) (ring_mul fb (s(u:A)) (r fx))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "cmb" THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((r:B->C) cmb = ring_0 fb) /\
      curve_ord fb y (r cmb) = curve_ord fb y ((r:B->C) fz)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(s:A->C) u = ring_0 fb` THENL
       [ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y:C->bool`; `(r:B->C) fz`;
        `ring_mul fb ((s:A->C) u) ((r:B->C) fx)`]
       CURVE_ORD_ADD_STRICT_NONZERO) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y:C->bool`; `(s:A->C) u`; `(r:B->C) fx`] CURVE_ORD_SMUL) THEN
      ASM_SIMP_TAC[I_THM; FUN_IN_IMAGE; RING_MUL; FIELD_MUL_EQ_0;
                   CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `y:C->bool`; `cmb:B`; `be:A`]
     REGULAR_PROLONGATION_SCALING_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul k be (ring_inv k (al:A))` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) u /\ abv u < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:A = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < (abv:A->real) u` THEN
    MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `u:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->C) u = ring_0 fb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) al) (h u) = h be` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`k:A ring`; `be:A`; `al:A`] lemma1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `cmb = ring_add l fx (ring_mul l ((h:A->B) u) fz)` THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l ((h:A->B) al) fx) (ring_mul l (h be) fz) =
    ring_mul l (h al) cmb`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "cmb" THEN MATCH_MP_TAC lemma3 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cmb IN w /\ (r:B->C) cmb = r fx` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cmb" THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `cmb:B`; `al:A`]
   REGULAR_PROLONGATION_SCALING_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC INT_LT_IMP_LE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coordinate of a fibre at one of its places. Let z be integral with a  *)
(* residue of order 1 at y = pm Q, regular on the fibre of y, with a value   *)
(* at Q in the maximal ideal of v. Then z - z(Q) has the residue of z, a     *)
(* simple zero at Q and no other zero or pole on the fibre.                  *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_COORDINATE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm z Q.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        z IN w /\ ~(r z = ring_0 fb) /\ Q IN dom /\
        curve_ord fb (pm Q) (r z) = &1 /\
        (!P. P IN dom /\ pm P = pm Q ==> z IN P) /\
        curve_eval (k,l) h Q z IN v /\
        (curve_eval (k,l) h Q z = ring_0 k \/
         ~(ring_inv k (curve_eval (k,l) h Q z) IN v))
        ==> ring_sub l z (h(curve_eval (k,l) h Q z)) IN w /\
            r(ring_sub l z (h(curve_eval (k,l) h Q z))) = r z /\
            ~(ring_sub l z (h(curve_eval (k,l) h Q z)) = ring_0 l) /\
            curve_ord l Q (ring_sub l z (h(curve_eval (k,l) h Q z))) = &1 /\
            (!P. P IN dom /\ pm P = pm Q /\ ~(P = Q)
                 ==> curve_ord l P
                       (ring_sub l z (h(curve_eval (k,l) h Q z))) = &0)`,
  INTRO_TAC "!k l h v fb s w r dom nodes pm z Q;
             fe vs ch pd deg zw rz qd oz fib av amax" THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) Q z` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`] COMPONENT_CHART_IMP) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "rp dpl c3 c4 c5 c6" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "vk s1 s2 sz" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "m1 m2 hv" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_HOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "wl w0 w1 r0 r1 ad sb pw" THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (s:A->C) a = ring_0 fb /\
    (h:A->B) a IN w /\ (r:B->C)(h a) = ring_0 fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) a) IN w /\ (r:B->C)(ring_sub l z (h a)) = r z`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l z ((h:A->B) a) = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `r:B->C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ (h:A->B) a IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = (h:A->B) a)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `z:B`; `(h:A->B) a`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < curve_ord l Q (ring_sub l z ((h:A->B) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `z:B`;
                   `a:A`] CURVE_EVAL_EQ_CONST) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `ring_sub l z ((h:A->B) a)`; `Q:B->bool`]
   COMPONENT_CHART_ORD_EQ_ONE_OF_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The power difference at a place of the residue curve: if the residue of   *)
(* x has order 1 at y and n is not 0 in the residue field, then (x + c)^n -  *)
(* x^n = c b with b integral and ord_y (r b) = n - 1.                        *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_POW_DIFFERENCE_ORD = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y x c n.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        x IN w /\ ~(r x = ring_0 fb) /\ curve_ord fb y (r x) = &1 /\
        c IN w /\ r c = ring_0 fb /\
        ~(ring_of_num fb n = ring_0 fb)
        ==> ?b. b IN w /\ ~(r b = ring_0 fb) /\
                ring_sub l (ring_pow l (ring_add l x c) n) (ring_pow l x n) =
                ring_mul l c b /\
                curve_ord fb y (r b) + &1 = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(n:num) = 0` THENL
   [UNDISCH_TAC `~(ring_of_num fb n = ring_0 (fb:C ring))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `x:B`; `c:B`]
   REGULAR_PROLONGATION_POW_DIFFERENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n0:num`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow fb ((r:B->C) x) n0 IN ring_carrier fb /\
    ~(ring_pow fb (r x) n0 = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `ring_of_num (fb:C ring) (SUC n0)`;
    `ring_pow fb ((r:B->C) x) n0`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `SUC n0`] CURVE_ORD_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `(r:B->C) x`; `n0:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE SIMPLE POLE STEP, algebraic core. za and zb = za + c are integral     *)
(* with the same residue, of order 1 at y (c a nonzero constant of the       *)
(* maximal ideal of v), n is not 0 in the residue field, wf zb^n = gf        *)
(* za^n, and wf = 1 or the scalings of wf - 1 with nonzero residue have a    *)
(* residue regular at y.                                                     *)
(* Then every scaling of gf - 1 with nonzero residue has a residue with at   *)
(* most a simple pole at y.                                                  *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SIMPLE_POLE = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r y za zb cab n gf wf ce.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        za IN w /\ ~(r za = ring_0 fb) /\ curve_ord fb y (r za) = &1 /\
        cab IN v /\ ~(cab = ring_0 k) /\ s cab = ring_0 fb /\
        ring_add l za (h cab) = zb /\
        ~(ring_of_num fb n = ring_0 fb) /\
        gf IN w /\ wf IN ring_carrier l /\
        ring_mul l wf (ring_pow l zb n) = ring_mul l gf (ring_pow l za n) /\
        (wf = ring_1 l \/
         !c. c IN ring_carrier k /\
             ring_mul l (h c) (ring_sub l wf (ring_1 l)) IN w /\
             ~(r(ring_mul l (h c) (ring_sub l wf (ring_1 l))) = ring_0 fb)
             ==> &0 <= curve_ord fb y
                        (r(ring_mul l (h c) (ring_sub l wf (ring_1 l))))) /\
        ce IN ring_carrier k /\
        ring_mul l (h ce) (ring_sub l gf (ring_1 l)) IN w /\
        ~(r(ring_mul l (h ce) (ring_sub l gf (ring_1 l))) = ring_0 fb)
        ==> -- &1 <= curve_ord fb y
                       (r(ring_mul l (h ce) (ring_sub l gf (ring_1 l))))`,
  let lemma1 = prove
   (`!(r:B ring) zan zbn gf wf hc bf.
        zan IN ring_carrier r /\ zbn IN ring_carrier r /\
        gf IN ring_carrier r /\ wf IN ring_carrier r /\
        hc IN ring_carrier r /\ bf IN ring_carrier r /\
        ring_mul r wf zbn = ring_mul r gf zan /\
        ring_sub r zbn zan = ring_mul r hc bf
        ==> ring_mul r zan (ring_sub r gf (ring_1 r)) =
            ring_add r (ring_mul r (ring_sub r wf (ring_1 r)) zbn)
                       (ring_mul r hc bf)`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    RING_TAC)
  and lemma2 = prove
   (`!(r:B ring) zan zbn gm1 hce hc bf.
        zan IN ring_carrier r /\ zbn IN ring_carrier r /\
        gm1 IN ring_carrier r /\ hce IN ring_carrier r /\
        hc IN ring_carrier r /\ bf IN ring_carrier r /\
        ring_mul r zan gm1 =
        ring_add r (ring_mul r (ring_sub r (ring_1 r) (ring_1 r)) zbn)
                   (ring_mul r hc bf)
        ==> ring_mul r (ring_mul r hce hc) bf =
            ring_mul r zan (ring_mul r hce gm1)`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    RING_TAC)
  and lemma3 = prove
   (`!(r:A ring) a b.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r)
        ==> ring_mul r (ring_mul r a (ring_inv r b)) b = a`,
    FIELD_TAC)
  and lemma4 = prove
   (`!(r:B ring) zan zbn gm1 wm1 hce hc bf hal hcz hbe.
        zan IN ring_carrier r /\ zbn IN ring_carrier r /\
        gm1 IN ring_carrier r /\ wm1 IN ring_carrier r /\
        hce IN ring_carrier r /\ hc IN ring_carrier r /\
        bf IN ring_carrier r /\ hal IN ring_carrier r /\
        hcz IN ring_carrier r /\ hbe IN ring_carrier r /\
        ring_mul r zan gm1 =
        ring_add r (ring_mul r wm1 zbn) (ring_mul r hc bf) /\
        ring_mul r hal hcz = hce /\ ring_mul r hce hc = hbe
        ==> ring_add r (ring_mul r hal (ring_mul r (ring_mul r hcz wm1) zbn))
                       (ring_mul r hbe bf) =
            ring_mul r zan (ring_mul r hce gm1)`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    RING_TAC) in
  INTRO_TAC "!k l h v abv fb s w r y za zb cab n gf wf ce;
             fe vs av ub rp ff fef kb py zaw rza oza cv c0 sc zbd nn gw
             wl id alt cek ew re" THEN
  MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (ASSUME `field_extension (k,l) (h:A->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `(cab:A) IN ring_carrier k /\ (h:A->B) cab IN w /\
    (r:B->C)(h cab) = ring_0 fb /\ h cab IN ring_carrier l /\
    h ce IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `zb IN w /\ (r:B->C) zb = r za` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zb" THEN ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `za:B`; `(h:A->B) cab`; `n:num`]
   REGULAR_PROLONGATION_POW_DIFFERENCE_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:B` (STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `zan = ring_pow l (za:B) n` THEN
  ABBREV_TAC `zbn = ring_pow l (zb:B) n` THEN
  ABBREV_TAC `gm1 = ring_sub l (gf:B) (ring_1 l)` THEN
  SUBGOAL_THEN
   `zan IN w /\ zbn IN w /\ (r:B->C) zan = ring_pow fb (r za) n /\
    r zbn = ring_pow fb (r za) n /\ gm1 IN w`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["zan"; "zbn"; "gm1"] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l zan gm1 =
    ring_add l (ring_mul l (ring_sub l wf (ring_1 l)) zbn)
               (ring_mul l ((h:A->B) cab) bf)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gm1" THEN MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `eps = ring_mul l ((h:A->B) ce) gm1` THEN
  SUBGOAL_THEN
   `ring_mul l zan eps IN w /\
    (r:B->C)(ring_mul l zan eps) =
    ring_mul fb (ring_pow fb (r za) n) (r eps) /\
    ring_pow fb ((r:B->C) za) n IN ring_carrier fb /\
    ~(ring_pow fb (r za) n = ring_0 fb) /\ r eps IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord fb y ((r:B->C) bf) <= curve_ord fb y (r(ring_mul l zan eps))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_pow fb ((r:B->C) za) n`; `(r:B->C) eps`]
     CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) za`; `n:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `curve_ord fb y ((r:B->C) bf) + &1 = &n` THEN
    INT_ARITH_TAC] THEN
  ASM_CASES_TAC `wf = ring_1 (l:B ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) (ring_mul k ce cab)) bf = ring_mul l zan eps`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(h:A->B)(ring_mul k ce cab) = ring_mul l (h ce) (h cab)`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "eps" THEN MATCH_MP_TAC lemma2 THEN
      EXISTS_TAC `zbn:B` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `y:C->bool`; `bf:B`; `ring_mul k ce cab:A`]
     REGULAR_PROLONGATION_SCALING_ORD) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "alt" (DISJ_CASES_THEN2
   (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[]) (LABEL_TAC "alt")) THEN
  ABBREV_TAC `wm1 = ring_sub l (wf:B) (ring_1 l)` THEN
  SUBGOAL_THEN `(wm1:B) IN ring_carrier l /\ ~(wm1 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "wm1" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `wm1:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cz:A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "alt" (MP_TAC o SPEC `cz:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC `wsc = ring_mul l ((h:A->B) cz) wm1` THEN
  ABBREV_TAC `xf = ring_mul l (wsc:B) zbn` THEN
  SUBGOAL_THEN
   `xf IN w /\ ~((r:B->C) xf = ring_0 fb) /\
    curve_ord fb y (r bf) < curve_ord fb y (r xf)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(r:B->C) wsc IN ring_carrier fb` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "xf" THEN ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) wsc`; `ring_pow fb ((r:B->C) za) n`]
     CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) za`; `n:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `curve_ord fb y ((r:B->C) bf) + &1 = &n` THEN
    UNDISCH_TAC `&0 <= curve_ord fb y ((r:B->C) wsc)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ce = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((r:B->C) eps = ring_0 fb)` THEN EXPAND_TAC "eps" THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  ABBREV_TAC `al = ring_mul k ce (ring_inv k (cz:A))` THEN
  ABBREV_TAC `be = ring_mul k (ce:A) cab` THEN
  SUBGOAL_THEN
   `(al:A) IN ring_carrier k /\ ~(al = ring_0 k) /\
    be IN ring_carrier k /\ ~(be = ring_0 k) /\ ring_mul k al cz = ce`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0] THEN
    EXPAND_TAC "al" THEN MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) al IN ring_carrier l /\ h cz IN ring_carrier l /\
    h be IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) al) (h cz) = h ce /\
    ring_mul l (h ce) (h cab) = h be`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l ((h:A->B) al) xf) (ring_mul l (h be) bf) =
    ring_mul l zan eps`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["eps"; "xf"; "wsc"] THEN
    MATCH_MP_TAC lemma4 THEN EXISTS_TAC `(h:A->B) cab` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `y:C->bool`; `xf:B`;
    `bf:B`; `al:A`; `be:A`] REGULAR_PROLONGATION_NO_CANCELLATION) THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The value of a function at a place from the form of the glued principal   *)
(* triples (the converse of CURVE_EVAL_NEAR).                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_OF_NEAR = prove
 (`!k l (h:A->B) w x c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN w /\ c IN ring_carrier k /\
        (h c = x \/ ~(ring_inv l (ring_sub l (h c) x) IN w))
        ==> curve_eval (k,l) h w x = c`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe pl xw ck near" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `mm:B->bool`) THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN EXISTS_TAC `mm:B->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `mm:B->bool`; `x:B`; `c:A`] CURVE_EVAL_COND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum of nonnegative integers that is 1 has exactly one term 1.    *)
(* ------------------------------------------------------------------------- *)

let ISUM_NONNEG_EQ_1 = prove
 (`!(f:K->int) s.
        FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ isum s f = &1
        ==> ?a. a IN s /\ f a = &1 /\ !x. x IN s /\ ~(x = a) ==> f x = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin pos sum" THEN
  ASM_CASES_TAC `?a:K. a IN s /\ ~((f:K->int) a = &0)` THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    REWRITE_TAC[TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISUM_EQ_0) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:K->int`; `s:K->bool`; `a:K`] ISUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:K->int`; `s DELETE (a:K)`] (GEN_ALL ISUM_POS_LE)) THEN
  ASM_SIMP_TAC[IN_DELETE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (f:K->int) a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:K->int) a = &1` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&0 <= &1 - (f:K->int) a`; `~((f:K->int) a = &0)`;
      `&0 <= (f:K->int) a`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:K->int`; `s DELETE (a:K)`] ISUM_POS_EQ_0) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; INT_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* General position in the order form of the constancy lemma of              *)
(* FLT/curveintcriteria.ml.                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_GENERAL_POSITION_PAIR_ORD = prove
 (`!k l (h:A->B) nd b1 b2.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        FINITE nd /\ ~(nd = {}) /\ (!x. x IN nd ==> curve_place (k,l) h x) /\
        FINITE b1 /\ FINITE b2 /\ nd SUBSET b1
        ==> ?t1 t2.
              FINITE t1 /\ FINITE t2 /\
              (!y. y IN t1 ==> curve_place (k,l) h y /\ ~(y IN b1)) /\
              (!y. y IN t2 ==> curve_place (k,l) h y /\ ~(y IN b2)) /\
              CARD t1 + 1 = curve_genus (k,l) h + CARD nd /\
              CARD t2 = curve_genus (k,l) h /\
              (!x. x IN ring_carrier l /\
                   (!w. curve_place (k,l) h w /\ ~(w IN t1)
                        ==> &0 <= curve_ord l w x) /\
                   (!w. w IN t1 ==> -- &1 <= curve_ord l w x) /\
                   (!w. w IN nd ==> &0 < curve_ord l w x)
                   ==> x = ring_0 l) /\
              (!x. x IN ring_carrier l /\
                   (!w. curve_place (k,l) h w /\ ~(w IN t2)
                        ==> &0 <= curve_ord l w x) /\
                   (!w. w IN t2 ==> -- &1 <= curve_ord l w x)
                   ==> ?c. c IN ring_carrier k /\ x = h c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac fe co fg fn ne pn fb1 fb2 sub" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nd:(B->bool)->bool`;
    `b1:(B->bool)->bool`; `b2:(B->bool)->bool`]
   CURVE_GENERAL_POSITION_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t1:(B->bool)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t2:(B->bool)->bool` THEN
  INTRO_TAC "f1 f2 p1 p2 c1 c2 l1 l2" THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `x:B` THENL
   [INTRO_TAC "xc reg pol zer" THEN
    SUBGOAL_THEN
     `(x:B) IN curve_lspace (k,l) (h:A->B)
        (frag_sub (iterate frag_add t1 frag_of)
                  (iterate frag_add nd frag_of))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
    REMOVE_THEN "l1" (K ALL_TAC) THEN
    ASM_SIMP_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_SUB;
                 DEST_FRAG_ITERATE_FRAG_OF] THEN
    DISJ2_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(w:B->bool) IN nd` THENL
     [SUBGOAL_THEN `~((w:B->bool) IN t1)` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      REMOVE_THEN "zer" (MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(w:B->bool) IN t1` THENL
     [REMOVE_THEN "pol" (MP_TAC o SPEC `w:B->bool`);
      REMOVE_THEN "reg" (MP_TAC o SPEC `w:B->bool`)] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    INTRO_TAC "xc reg pol" THEN
    SUBGOAL_THEN
     `(x:B) IN curve_lspace (k,l) (h:A->B) (iterate frag_add t2 frag_of)`
    MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]] THEN
    REMOVE_THEN "l2" (K ALL_TAC) THEN
    ASM_SIMP_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_ITERATE_FRAG_OF] THEN
    DISJ2_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(w:B->bool) IN t2` THENL
     [REMOVE_THEN "pol" (MP_TAC o SPEC `w:B->bool`);
      REMOVE_THEN "reg" (MP_TAC o SPEC `w:B->bool`)] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Order bounds for a product rf gg on a curve: gg has order 0 at the        *)
(* places of nd, rf is regular there, and off nd the divisor of rf gg is at  *)
(* least minus the sum of the places of u (u disjoint from nd).              *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_MUL_BOUNDS = prove
 (`!k l (h:A->B) nd u rf gg.
        rf IN ring_carrier l /\ gg IN ring_carrier l /\ ~(gg = ring_0 l) /\
        (!y. y IN u ==> curve_place (k,l) h y /\ ~(y IN nd)) /\
        (!x. x IN nd
             ==> curve_ord l x gg = &0 /\
                 (~(rf = ring_0 l) ==> &0 <= curve_ord l x rf)) /\
        (~(rf = ring_0 l)
         ==> !y. curve_place (k,l) h y /\ ~(y IN nd)
                 ==> &0 <= curve_ord l y rf + curve_ord l y gg +
                           (if y IN u then &1 else &0))
        ==> (!y. curve_place (k,l) h y /\ ~(y IN u)
                 ==> &0 <= curve_ord l y (ring_mul l rf gg)) /\
            (!y. y IN u ==> -- &1 <= curve_ord l y (ring_mul l rf gg))`,
  REPEAT GEN_TAC THEN INTRO_TAC "rc gc g0 pu pn off" THEN
  ASM_CASES_TAC `rf = ring_0 (l:B ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; CURVE_ORD_0] THEN
    REPEAT STRIP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "off" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "off") THEN
  SUBGOAL_THEN
   `!y. curve_place (k,l) (h:A->B) y
        ==> curve_ord l y (ring_mul l rf gg) =
            curve_ord l y rf + curve_ord l y gg`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_ORD_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `y:B->bool` THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_CASES_TAC `(y:B->bool) IN nd` THENL
     [REMOVE_THEN "pn" (MP_TAC o SPEC `y:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REMOVE_THEN "off" (MP_TAC o SPEC `y:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    REMOVE_THEN "pu" (MP_TAC o SPEC `y:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "off" (MP_TAC o SPEC `y:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* 1. CONSEQUENCES OF THE COVERING.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The facts that are not clauses: fields, principal divisors, places of     *)
(* degree 1 on l and on the residue curve, the two regular prolongations,    *)
(* the constants of the residue curve.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> field k /\ field l /\ ring_homomorphism (k,l) h /\
         curve_has_principal_divisors (k,l) h /\
         (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
         regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
         regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
         field fb /\
         field_extension (subfield_generated fb (IMAGE s v),fb) I /\
         algebraically_closed_field (subfield_generated fb (IMAGE s v)) /\
         ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
         curve_has_principal_divisors
          (subfield_generated fb (IMAGE s v),fb) I /\
         (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
              ==> curve_place_degree
                   (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
         (!a. a IN v ==> a IN ring_carrier k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE) THEN
  UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_extension] th) THEN
    ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w1,r1) /\
    regular_prolongation (k,l) h v (fb,s) (w2,r2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w1,r1)
                     (dom1,nodes1,pm1)`;
      UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w2,r2)
                     (dom2,nodes2,pm2)`] THEN
    REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The nodes as images of the index set; the places of an annulus; a good    *)
(* divisor has no place on an annulus; the moduli.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_NODES_IMAGE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> nodes1 = IMAGE xs {e | e < m} /\ nodes2 = IMAGE xt {e | e < m}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:C->bool` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `?e. e < m /\ (xs:num->C->bool) e = y` MP_TAC THENL
     [ASM_SIMP_TAC[]; MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `?e. e < m /\ (xt:num->C->bool) e = y` MP_TAC THENL
     [ASM_SIMP_TAC[]; MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[]]);;

let CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e P. e < m /\ P IN adom e
               ==> curve_place (k,l) h P /\ ~(P IN dom1) /\ ~(P IN dom2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[curve_annulus] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d e P. curve_cover_good_divisor (dom1,dom2) d /\
                 e < m /\ P IN adom e
                 ==> dest_frag d P = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  REWRITE_TAC[curve_cover_good_divisor; SUBSET; frag_support; IN_ELIM_THM;
              IN_UNION] THEN
  ASM_SMT_TAC[]);;

let CURVE_TWO_COMPONENT_COVERING_MODULUS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e. e < m
             ==> q e IN ring_carrier k /\ ~(q e = ring_0 k) /\
                 &0 < abv(q e) /\ abv(q e) < &1 /\ log(abv(q e)) < &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_annulus] THEN
  DISCH_THEN(fun th ->
    let th1 = CONJUNCT1 th and th2 = CONJUNCT2(CONJUNCT2 th) in
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th1))) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th1)))) THEN
    ASSUME_TAC(CONJUNCT1 th2)) THEN
  SUBGOAL_THEN `(q:num->A) e IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `(q:num->A) e`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(abv:A->real) (q (e:num)) < &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(abv:A->real) (q (e:num))`; `&1`] LOG_MONO_LT_IMP) THEN
  ASM_REWRITE_TAC[LOG_1]);;

(* ========================================================================= *)
(* 2. ONE CHART: THE REDUCTION OF THE DIVISOR OF A FUNCTION.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A reduction is a divisor of the residue curve, without nodes.             *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_REDUCTION_IN_DIVISORS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm d.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P})
        ==> curve_chart_reduction (dom,pm) d IN
            group_carrier
             (free_abelian_group
               {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y})`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; curve_chart_reduction] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPONENT_CHART_IMP) THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (pm:(B->bool)->(C->bool))
     (frag_support
       (frag_extend (\P:B->bool. if P IN dom then frag_of P else frag_0)
         d))` THEN
  REWRITE_TAC[FRAG_SUPPORT_EXTEND_OF_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; frag_support;
              DEST_FRAG_EXTEND_FILTER] THEN
  X_GEN_TAC `P:B->bool` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` MP_TAC THENL
   [UNDISCH_TAC
     `frag_support (d:(B->bool)frag) SUBSET
      {P | curve_place (k,l) (h:A->B) P}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let COMPONENT_CHART_REDUCTION_AT_NODE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm (d:(B->bool)frag) x.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        x IN nodes
        ==> dest_frag (curve_chart_reduction (dom,pm) d) x = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPONENT_CHART_IMP) THEN
  REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  SUBGOAL_THEN
   `{P | P IN frag_support (d:(B->bool)frag) /\ P IN dom /\
         (pm:(B->bool)->(C->bool)) P = x} = {}`
   (fun th -> REWRITE_TAC[th; ISUM_CLAUSES]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `P:B->bool` THEN REPEAT STRIP_TAC THEN
  UNDISCH_THEN `(pm:(B->bool)->(C->bool)) P = x` (SUBST_ALL_TAC o SYM) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Law (A): off the nodes the reduction of a divisor that agrees on dom      *)
(* with the divisor of F is the divisor of the residue of F.                 *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_REDUCTION_ORD_RESIDUE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm (d:(B->bool)frag) f y.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        f IN w /\ ~(r f = ring_0 fb) /\
        (!P. P IN dom ==> dest_frag d P = curve_ord l P f) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes)
        ==> dest_frag (curve_chart_reduction (dom,pm) d) y =
            curve_ord fb y (r f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
                 `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `f:B`;
                 `y:C->bool`] COMPONENT_CHART_ORD_RESIDUE_FIBRE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  MATCH_MP_TAC(MESON[]
   `!(u:(B->bool)->bool) u' (a:(B->bool)->int) a'.
        u = u' /\ isum u' a = isum u' a' ==> isum u a = isum u' a'`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:B->bool` THEN ASM_CASES_TAC `(P:B->bool) IN dom` THEN
    ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Law (A'): the degree of the reduction is minus the sum of the orders of   *)
(* the residue at the nodes (the mass law of curvemultidegree.ml).           *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_REDUCTION_DEGREE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm (d:(B->bool)frag) f.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors
         (subfield_generated fb (IMAGE s v),fb) I /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
        f IN w /\ ~(r f = ring_0 fb) /\
        (!P. P IN dom ==> dest_frag d P = curve_ord l P f)
        ==> curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
              (curve_chart_reduction (dom,pm) d) =
            --(isum nodes (\x. curve_ord fb x (r f)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPONENT_CHART_IMP) THEN
  ABBREV_TAC
   `dfl = frag_extend (\P:B->bool. if P IN dom then frag_of P else frag_0)
                     (d:(B->bool)frag)` THEN
  SUBGOAL_THEN
   `dfl IN group_carrier
           (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [EXPAND_TAC "dfl" THEN
    MATCH_MP_TAC FRAG_EXTEND_FILTER_IN_FREE_ABELIAN_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_chart_reduction (dom,pm) d =
    frag_extend (\P. frag_of ((pm:(B->bool)->(C->bool)) P))
                (dfl:(B->bool)frag)`
  SUBST1_TAC THENL
   [EXPAND_TAC "dfl" THEN REWRITE_TAC[curve_chart_reduction; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `subfield_generated fb (IMAGE (s:A->C) v)`;
    `fb:C ring`; `h:A->B`; `I:C->C`; `pm:(B->bool)->(C->bool)`;
    `dfl:(B->bool)frag`] CURVE_DIVISOR_DEGREE_LIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `f:B`; `dfl:(B->bool)frag`]
   COMPONENT_CHART_DIVISOR_MASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "dfl" THEN
    REWRITE_TAC[DEST_FRAG_EXTEND_FILTER] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[curve_divisor_degree] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) P = 1`
   (fun th -> REWRITE_TAC[th; INT_MUL_RID]) THEN
  UNDISCH_TAC
   `dfl IN group_carrier
           (free_abelian_group {P | curve_place (k,l) (h:A->B) P})` THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* 3. THE LAWS OF AN ANNULUS OF THE COVERING.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Law (B): the two end sums of an annulus of the covering (the form of      *)
(* CURVE_ANNULUS_ATTACHED_TWO_END_SUMS of curvemultidegree.ml).              *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e f ca cb (ps:(B->bool)->bool).
           e < m /\ f IN ring_carrier l /\
           ca IN ring_carrier k /\ cb IN ring_carrier k /\
           ring_mul l (h ca) f IN w1 /\
           ~(r1(ring_mul l (h ca) f) = ring_0 fb) /\
           ring_mul l (h cb) f IN w2 /\
           ~(r2(ring_mul l (h cb) f) = ring_0 fb) /\
           FINITE ps /\ ps SUBSET adom e /\
           (!P. P IN adom e /\ ~(P IN ps) ==> curve_ord l P f = &0)
           ==> isum ps (\P. curve_ord l P f) =
               curve_ord fb (xs e) (r1(ring_mul l (h ca) f)) +
               curve_ord fb (xt e) (r2(ring_mul l (h cb) f)) /\
               sum ps (\P. real_of_int(curve_ord l P f) *
                           log(abv(curve_eval (k,l) h P (t1 e)))) =
               (log(abv ca) - log(abv cb)) +
               real_of_int(curve_ord fb (xt e) (r2(ring_mul l (h cb) f))) *
               log(abv(q e))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t2:num->B) e IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_ANNULUS_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(t2:num->B) e`;
    `(q:num->A) e`; `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `(xs:num->C->bool) e`;
    `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `(xt:num->C->bool) e`;
    `f:B`; `ca:A`; `cb:A`; `ps:(B->bool)->bool`]
   CURVE_ANNULUS_ATTACHED_TWO_END_SUMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Law (C): a function that is integral on both charts and has no pole on    *)
(* the annulus e has residues that are regular at the two ends of e, with a  *)
(* common value (the form of CURVE_ANNULUS_ATTACHED_ORD_RESIDUE_NONNEG_      *)
(* EVAL_EQ of curveannulusresidue.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_NODE_VALUES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e f. e < m /\ f IN w1 /\ f IN w2 /\
               (!P. P IN adom e ==> &0 <= curve_ord l P f)
               ==> (~(r1 f = ring_0 fb)
                    ==> &0 <= curve_ord fb (xs e) (r1 f)) /\
                   (~(r2 f = ring_0 fb)
                    ==> &0 <= curve_ord fb (xt e) (r2 f)) /\
                   ?a. a IN v /\
                       s a = curve_eval
                              (subfield_generated fb (IMAGE s v),fb) I
                              (xs e) (r1 f) /\
                       s a = curve_eval
                              (subfield_generated fb (IMAGE s v),fb) I
                              (xt e) (r2 f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I (xs (e:num)) /\
    curve_place (subfield_generated fb (IMAGE s v),fb) I (xt e)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
    `(adom:num->(B->bool)->bool) e`; `(t2:num->B) e`; `(q:num->A) e`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `(xs:num->C->bool) e`;
    `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `(xt:num->C->bool) e`; `f:B`]
   CURVE_ANNULUS_ATTACHED_ORD_RESIDUE_NONNEG_EVAL_EQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Law (C'): when both residues are not zero, the value of the function at   *)
(* EVERY place of the annulus reduces to the value of the residue at the     *)
(* node (the form of CURVE_ANNULUS_ATTACHED_RESIDUE_EVAL_EQ of               *)
(* curveattached.ml, with the constant 1).                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_NODE_EVAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e f R. e < m /\ f IN w1 /\ ~(r1 f = ring_0 fb) /\
                 f IN w2 /\ ~(r2 f = ring_0 fb) /\
                 (!P. P IN adom e ==> &0 <= curve_ord l P f) /\
                 R IN adom e
                 ==> curve_eval (k,l) h R f IN v /\
                     s(curve_eval (k,l) h R f) =
                     curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                (xs e) (r1 f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I (xs (e:num))`
  ASSUME_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`]
   CURVE_ANNULUS_TWO_DEPTHS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`; `f:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul l (ring_inv l ((h:A->B)(ring_1 k))) f = f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_INV_1; RING_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(t2:num->B) e`;
    `(q:num->A) e`; `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `(xs:num->C->bool) e`;
    `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `(xt:num->C->bool) e`;
    `f:B`; `ring_1 k:A`]
   CURVE_ANNULUS_ATTACHED_RESIDUE_EVAL_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* 4. THE SPECIALIZATION IS WELL DEFINED ON GOOD CLASSES.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A good divisor is a divisor; the gluing datum of an admissible divisor    *)
(* is an admissible triple of the glued curve.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_good_divisor (dom1,dom2) d
             ==> d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  REWRITE_TAC[curve_cover_good_divisor; FREE_ABELIAN_GROUP; IN_ELIM_THM;
              SUBSET; IN_UNION] THEN
  ASM_SMT_TAC[COMPONENT_CHART_IMP]);;

let CURVE_COVER_GLUE_IN_ADMISSIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt)) d IN
                 curve_glued_admissible
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
  REWRITE_TAC[curve_cover_admissible] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:(B->bool)frag` o MATCH_MP
    CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_unit (subfield_generated fb (IMAGE (s:A->C) v)) (ring_1 fb)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `subfield_generated fb (IMAGE (s:A->C) v)` RING_UNIT_1) THEN
    REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> dest_frag (curve_chart_reduction (dom1,pm1) (d:(B->bool)frag))
                      ((xs:num->C->bool) e) = &0 /\
            dest_frag (curve_chart_reduction (dom2,pm2) d)
                      ((xt:num->C->bool) e) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPONENT_CHART_REDUCTION_AT_NODE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
        `w1:B->bool`; `r1:B->C`; `nodes1:(C->bool)->bool`];
      MATCH_MP_TAC COMPONENT_CHART_REDUCTION_AT_NODE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
        `w2:B->bool`; `r2:B->C`; `nodes2:(C->bool)->bool`]] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_cover_glue;
              curve_gluing_group; PROD_GROUP; IN_CROSS; PRODUCT_GROUP;
              RESTRICTION_IN_CARTESIAN_PRODUCT; UNIT_GROUP;
              FORALL_IN_CURVE_COVER_NODES] THEN
  ASM_SIMP_TAC[]);;

let CURVE_COVER_GLUE_SUB = prove
 (`!(fb:C ring) (s:A->C) v (dom1:(B->bool)->bool) pm1 dom2 pm2 gs d d'.
        curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs (frag_sub d d') =
        group_div
         (curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I gs)
         (curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs d)
         (curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs d')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_div; cgp_gluing_ops; curve_cover_glue;
              CURVE_CHART_REDUCTION_SUB; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE; CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:(C->bool)#(C->bool)` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  SUBGOAL_THEN
   `ring_1 fb = ring_1 (subfield_generated fb (IMAGE (s:A->C) v))`
  SUBST1_TAC THENL [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  REWRITE_TAC[RING_INV_1] THEN SIMP_TAC[RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the nodes of a chart as sums over the index set.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_ISUM_NODES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> (!a:(C->bool)->int.
            isum nodes1 a = isum {e | e < m} (\e. a(xs e))) /\
         (!a:(C->bool)->int.
            isum nodes2 a = isum {e | e < m} (\e. a(xt e)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES_IMAGE th]) THEN
  CONJ_TAC THEN GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o lhand o snd) THEN
  REWRITE_TAC[IN_ELIM_THM; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The analysis: a function f whose divisor is admissible has ONE scaling    *)
(* for both charts, and its two residues have order 0 at all nodes.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_PRINCIPAL_SCALING = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d f. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               (!P. curve_place (k,l) h P
                    ==> dest_frag d P = curve_ord l P f)
               ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                       ring_mul l (h c) f IN w1 /\
                       ~(r1(ring_mul l (h c) f) = ring_0 fb) /\
                       ring_mul l (h c) f IN w2 /\
                       ~(r2(ring_mul l (h c) f) = ring_0 fb) /\
                       (!e. e < m
                            ==> curve_ord fb (xs e)
                                  (r1(ring_mul l (h c) f)) = &0 /\
                                curve_ord fb (xt e)
                                  (r2(ring_mul l (h c) f)) = &0)`,
  let rz = prove
   (`!a b lq:real. lq < &0 /\ &0 = a + b /\ &0 = b * lq
                   ==> a = &0 /\ b = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `b = &0` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_ENTIRE; REAL_LT_IMP_NE]; ASM_REAL_ARITH_TAC]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `f:B`] THEN
  REWRITE_TAC[curve_cover_admissible] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  FIRST_ASSUM(LABEL_TAC "mod" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_MODULUS) THEN
  FIRST_ASSUM(LABEL_TAC "tes" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
  FIRST_ASSUM(LABEL_TAC "ann" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  FIRST_ASSUM(LABEL_TAC "apl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ISUM_NODES) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:(B->bool)frag` o MATCH_MP
    CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> curve_ord l P (f:B) = &0`
  (LABEL_TAC "az") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "apl" (STRIP_ASSUME_TAC o C MP
     (CONJ (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`)) o
     SPECL [`e:num`; `P:B->bool`]) THEN
    USE_THEN "ann" (MP_TAC o SPECL
     [`d:(B->bool)frag`; `e:num`; `P:B->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w2:B->bool`; `r2:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c P. c IN ring_carrier k /\ ~(c = ring_0 k) /\
          curve_place (k,l) (h:A->B) P
          ==> curve_ord l P (ring_mul l (h c) f) = dest_frag d P`
  (LABEL_TAC "sm") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum {e | e < m}
         (\e. curve_ord fb ((xs:num->C->bool) e)
                ((r1:B->C)(ring_mul l (h(c1:A)) f))) = &0 /\
    isum {e | e < m}
         (\e. curve_ord fb ((xt:num->C->bool) e)
                ((r2:B->C)(ring_mul l (h(c2:A)) f))) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `ring_mul l ((h:A->B) c1) f`]
       COMPONENT_CHART_REDUCTION_DEGREE);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `ring_mul l ((h:A->B) c2) f`]
       COMPONENT_CHART_REDUCTION_DEGREE)] THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[COMPONENT_CHART_IMP];
       ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[INT_NEG_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> &0 < --log((abv:A->real)(q e)) /\
            real_of_int(curve_ord fb ((xt:num->C->bool) e)
                          ((r2:B->C)(ring_mul l (h(c2:A)) f))) *
            --log(abv(q e)) = log(abv c1) - log(abv c2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "tes" (MP_TAC o SPECL
     [`e:num`; `f:B`; `c1:A`; `c2:A`; `{}:(B->bool)->bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[ISUM_CLAUSES; SUM_CLAUSES]] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    USE_THEN "mod" (MP_TAC o last o CONJUNCTS o C MP (ASSUME `(e:num) < m`) o
                    SPEC `e:num`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`;
    `\e:num. curve_ord fb ((xt:num->C->bool) e)
               ((r2:B->C)(ring_mul l (h(c2:A)) f))`;
    `\e:num. --log((abv:A->real)(q e))`;
    `log((abv:A->real) c1) - log(abv c2)`] ISUM_PROPORTIONAL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(abv:A->real) c1 = abv c2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(abv:A->real) c1`; `(abv:A->real) c2`] LOG_INJ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    UNDISCH_TAC `log((abv:A->real) c1) - log(abv c2) = &0` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`; `f:B`; `c2:A`; `c1:A`]
   REGULAR_PROLONGATION_SCALING_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `c1:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "tes" (MP_TAC o SPECL
   [`e:num`; `f:B`; `c1:A`; `c1:A`; `{}:(B->bool)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[ISUM_CLAUSES; SUM_CLAUSES; REAL_SUB_REFL; REAL_ADD_LID]] THEN
  USE_THEN "mod" (MP_TAC o last o CONJUNCTS o C MP (ASSUME `(e:num) < m`) o
                  SPEC `e:num`) THEN
  REWRITE_TAC[int_eq; int_add_th; int_of_num_th] THEN
  MESON_TAC[rz]);;

(* ------------------------------------------------------------------------- *)
(* The two residues of such a function have the divisors reduction 1         *)
(* and reduction 2, at ALL places of the residue curve.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_DIVISORS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d f. f IN w1 /\ ~(r1 f = ring_0 fb) /\
               f IN w2 /\ ~(r2 f = ring_0 fb) /\
               (!P. curve_place (k,l) h P
                    ==> dest_frag d P = curve_ord l P f) /\
               (!e. e < m ==> curve_ord fb (xs e) (r1 f) = &0 /\
                              curve_ord fb (xt e) (r2 f) = &0)
               ==> (!y. curve_place
                         (subfield_generated fb (IMAGE s v),fb) I y
                        ==> dest_frag
                             (curve_chart_reduction (dom1,pm1) d) y =
                            curve_ord fb y (r1 f)) /\
                   (!y. curve_place
                         (subfield_generated fb (IMAGE s v),fb) I y
                        ==> dest_frag
                             (curve_chart_reduction (dom2,pm2) d) y =
                            curve_ord fb y (r2 f))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `f:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THENL
   [ASM_CASES_TAC `(y:C->bool) IN nodes1` THENL
     [SUBGOAL_THEN `?e. e < m /\ (xs:num->C->bool) e = y`
       (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_THEN `(xs:num->C->bool) e = y` (SUBST_ALL_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `(xs:num->C->bool) e`]
       COMPONENT_CHART_REDUCTION_AT_NODE) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC COMPONENT_CHART_REDUCTION_ORD_RESIDUE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `s:A->C`;
        `w1:B->bool`; `nodes1:(C->bool)->bool`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[COMPONENT_CHART_IMP]];
    ASM_CASES_TAC `(y:C->bool) IN nodes2` THENL
     [SUBGOAL_THEN `?e. e < m /\ (xt:num->C->bool) e = y`
       (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_THEN `(xt:num->C->bool) e = y` (SUBST_ALL_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `(xt:num->C->bool) e`]
       COMPONENT_CHART_REDUCTION_AT_NODE) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC COMPONENT_CHART_REDUCTION_ORD_RESIDUE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `s:A->C`;
        `w2:B->bool`; `nodes2:(C->bool)->bool`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[COMPONENT_CHART_IMP]]]);;

(* ------------------------------------------------------------------------- *)
(* The gluing datum of an admissible PRINCIPAL divisor is glued              *)
(* principal.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_PRINCIPAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
             d IN curve_principal_divisors (k,l) h
             ==> curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt)) d IN
                 curve_glued_principal
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  FIRST_ASSUM(LABEL_TAC "nv" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
  FIRST_ASSUM(LABEL_TAC "ann" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  FIRST_ASSUM(LABEL_TAC "apl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`d:(B->bool)frag`; `f:B`] o MATCH_MP
    CURVE_COVER_ADMISSIBLE_PRINCIPAL_SCALING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag d P = curve_ord l P (ring_mul l (h(c:A)) f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`;
                   `f:B`] CURVE_ORD_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> dest_frag d w = curve_ord l w f`
   (K ALL_TAC) THEN
  ABBREV_TAC `fa = ring_mul l ((h:A->B) c) f` THEN
  FIRST_ASSUM(MP_TAC o SPECL [`d:(B->bool)frag`; `fa:B`] o MATCH_MP
    CURVE_COVER_RESIDUE_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:(B->bool)frag` o MATCH_MP
    CURVE_COVER_GLUE_IN_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w2:B->bool`; `r2:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> ?a. a IN v /\ ~((s:A->C) a = ring_0 fb) /\
                curve_eval (subfield_generated fb (IMAGE s v),fb) I
                           ((xs:num->C->bool) e) ((r1:B->C) fa) = s a /\
                curve_eval (subfield_generated fb (IMAGE s v),fb) I
                           ((xt:num->C->bool) e) ((r2:B->C) fa) = s a`
  MP_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "nv" (MP_TAC o SPECL [`e:num`; `fa:B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "apl" (STRIP_ASSUME_TAC o C MP
       (CONJ (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`)) o
       SPECL [`e:num`; `P:B->bool`]) THEN
      USE_THEN "ann" (MP_TAC o SPECL
       [`d:(B->bool)frag`; `e:num`; `P:B->bool`]) THEN
      UNDISCH_TAC
       `curve_cover_admissible (v:A->bool) (fb:C ring,s)
          (dom1:(B->bool)->bool,pm1) (dom2,pm2) d` THEN
      REWRITE_TAC[curve_cover_admissible] THEN STRIP_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT2 o
               CONJUNCT2) THEN
    EXISTS_TAC `a:A` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && free_in `xs:num->C->bool` (rand(concl th)))) THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e)`
    ASSUME_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `(r1:B->C) fa`] CURVE_EVAL_NONZERO) THEN
    ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `av:num->A`) THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> (@e'. e' < m /\
                  ((xs:num->C->bool) e,(xt:num->C->bool) e) =
                  (xs e',xt e')) = e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    REWRITE_TAC[PAIR_EQ] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (subfield_generated fb (IMAGE (s:A->C) v))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> ring_unit (subfield_generated fb (IMAGE (s:A->C) v))
                      (s((av:num->A) e))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_glued_principal; IN_ELIM_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `curve_cover_glue (fb:C ring) (dom1:(B->bool)->bool,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) d IN
      curve_glued_admissible
        (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        (curve_cover_nodes m (xs,xt))` THEN
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(r1:B->C) fa`; `(r2:B->C) fa`;
    `\p:(C->bool)#(C->bool).
        (s:A->C)(av(@e'. e' < m /\
                         p = ((xs:num->C->bool) e',(xt:num->C->bool) e')))`;
    `\p:(C->bool)#(C->bool).
        (s:A->C)(av(@e'. e' < m /\
                         p = ((xs:num->C->bool) e',(xt:num->C->bool) e')))`]
  THEN
  REWRITE_TAC[curve_cover_glue; FORALL_IN_CURVE_COVER_NODES; I_THM] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; IN_CURVE_COVER_NODES; ring_div;
               RING_MUL_RINV; CONJUNCT1(CONJUNCT2(CONJUNCT2
                 SUBFIELD_GENERATED))] THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e) /\
    curve_place (subfield_generated fb (IMAGE s v),fb) I
                ((xt:num->C->bool) e)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `(r1:B->C) fa IN (xs:num->C->bool) e /\
                (r2:B->C) fa IN (xt:num->C->bool) e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(xs:num->C->bool) e`; `(r1:B->C) fa`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG);
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(xt:num->C->bool) e`; `(r2:B->C) fa`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG)] THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xs:num->C->bool) e`; `(r1:B->C) fa`] CURVE_EVAL_NEAR) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xt:num->C->bool) e`; `(r2:B->C) fa`] CURVE_EVAL_NEAR) THEN
  ASM_SIMP_TAC[I_THM] THEN REPEAT(DISCH_THEN(K ALL_TAC)) THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_CURVE_COVER_NODES] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The node pairs are pairs of places of degree 1 of the residue curve.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODES_PLACES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> (!p. p IN curve_cover_nodes m (xs,xt)
              ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                              (FST p) /\
                  curve_place (subfield_generated fb (IMAGE s v),fb) I
                              (SND p)) /\
         (!p. p IN curve_cover_nodes m (xs,xt)
              ==> curve_place_degree
                    (subfield_generated fb (IMAGE s v),fb) I (FST p) = 1 /\
                  curve_place_degree
                    (subfield_generated fb (IMAGE s v),fb) I (SND p) = 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  REWRITE_TAC[FORALL_IN_CURVE_COVER_NODES] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION OF THE CLASS OF AN ADMISSIBLE DIVISOR d IS THE         *)
(* CLASS OF THE GLUING DATUM OF d, whichever admissible divisor of the       *)
(* class is taken.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0}) d) =
                 right_coset
                  (curve_gluing_group
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))
                  (curve_glued_principal
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)) INTER
                   curve_glued_admissible
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))
                  (curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
  DISCH_TAC THEN REWRITE_TAC[curve_cover_sp] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_COVER_NODES_PLACES) THEN
  ABBREV_TAC
   `d' = @d'. curve_cover_admissible (v:A->bool) (fb:C ring,s)
                (dom1:(B->bool)->bool,pm1) (dom2,pm2) d' /\
              right_coset
               (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d =
              right_coset
               (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d'` THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) (fb:C ring,s)
      (dom1:(B->bool)->bool,pm1) (dom2,pm2) d' /\
    right_coset
     (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     (curve_principal_divisors (k,l) h INTER
      {c | curve_divisor_degree (k,l) h c = &0}) d =
    right_coset
     (free_abelian_group {w | curve_place (k,l) h w})
     (curve_principal_divisors (k,l) h INTER
      {c | curve_divisor_degree (k,l) h c = &0}) d'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d'" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d IN group_carrier
          (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    d' IN group_carrier
          (free_abelian_group {w | curve_place (k,l) h w})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
    ASM_SMT_TAC[curve_cover_admissible];
    ALL_TAC] THEN
  SUBGOAL_THEN `frag_sub d' d IN curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {c | curve_divisor_degree (k,l) h c = &0}`;
      `d':(B->bool)frag`; `d:(B->bool)frag`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add x (frag_neg y):(B->bool)frag = frag_sub x y`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) (fb:C ring,s)
      (dom1:(B->bool)->bool,pm1) (dom2,pm2) (frag_sub d' d)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CURVE_COVER_ADMISSIBLE_SUB]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `frag_sub d' (d:(B->bool)frag)` o MATCH_MP
    CURVE_COVER_GLUE_PRINCIPAL) THEN
  FIRST_ASSUM(MP_TAC o SPEC `frag_sub d' (d:(B->bool)frag)` o MATCH_MP
    CURVE_COVER_GLUE_IN_ADMISSIBLE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:(B->bool)frag` o MATCH_MP
    CURVE_COVER_GLUE_IN_ADMISSIBLE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d':(B->bool)frag` o MATCH_MP
    CURVE_COVER_GLUE_IN_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`curve_gluing_group (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m ((xs:num->C->bool),xt))`;
    `curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m ((xs:num->C->bool),xt)) INTER
     curve_glued_admissible (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt))`;
    `curve_cover_glue (fb:C ring) (dom1:(B->bool)->bool,pm1) (dom2,pm2)
       (curve_cover_nodes m ((xs:num->C->bool),xt)) d'`;
    `curve_cover_glue (fb:C ring) (dom1:(B->bool)->bool,pm1) (dom2,pm2)
       (curve_cover_nodes m ((xs:num->C->bool),xt)) d`]
   RIGHT_COSET_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      REWRITE_TAC[cgp_admissible_subgroup] THEN
      MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `curve_cover_glue (fb:C ring) (dom1:(B->bool)->bool,pm1) (dom2,pm2)
          (curve_cover_nodes m ((xs:num->C->bool),xt)) d' IN
        curve_glued_admissible (subfield_generated fb (IMAGE (s:A->C) v),fb)
          I (curve_cover_nodes m (xs,xt))` THEN
      REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM] THEN SIMP_TAC[];
      UNDISCH_TAC
       `curve_cover_glue (fb:C ring) (dom1:(B->bool)->bool,pm1) (dom2,pm2)
          (curve_cover_nodes m ((xs:num->C->bool),xt)) d IN
        curve_glued_admissible (subfield_generated fb (IMAGE (s:A->C) v),fb)
          I (curve_cover_nodes m (xs,xt))` THEN
      REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CURVE_COVER_GLUE_SUB; IN_INTER] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a divisor that lives on the domain of the chart, or off  *)
(* it (continues section 2).                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_OFF_DOM = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d.
        (!P. P IN frag_support d ==> ~(P IN dom))
        ==> curve_chart_reduction (dom,pm) d = frag_0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_chart_reduction] THEN
  SUBGOAL_THEN
   `frag_extend (\P:B->bool. if P IN dom then frag_of P else frag_0) d =
    frag_0`
   (fun th -> REWRITE_TAC[th; FRAG_EXTEND_0]) THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN ASM_SIMP_TAC[]);;

let COMPONENT_CHART_REDUCTION_DEGREE_ON_DOM = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm (d:(B->bool)frag).
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
        frag_support d SUBSET dom
        ==> curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
              (curve_chart_reduction (dom,pm) d) =
            curve_divisor_degree (k,l) h d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPONENT_CHART_IMP) THEN
  SUBGOAL_THEN
   `curve_chart_reduction (dom,pm) d =
    frag_extend (\P. frag_of ((pm:(B->bool)->(C->bool)) P))
                (d:(B->bool)frag)`
  SUBST1_TAC THENL
   [REWRITE_TAC[curve_chart_reduction; o_DEF] THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(P:B->bool) IN dom` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_DIVISOR_DEGREE_LIFT THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 5. A GOOD CLASS OF ORDER PRIME TO THE RESIDUE CHARACTERISTIC WITH         *)
(* SPECIALIZATION 0 IS 0.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two places Q, Q' of one fibre of a chart with discs: coordinates za at Q  *)
(* and zb at Q' that differ by a nonzero constant of the maximal ideal.      *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_COORDINATE_PAIR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm y Q Q'.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        Q IN dom /\ pm Q = y /\ Q' IN dom /\ pm Q' = y /\ ~(Q = Q')
        ==> ?za zb cab.
              za IN w /\ ~(r za = ring_0 fb) /\ curve_ord fb y (r za) = &1 /\
              zb IN w /\ ~(za = ring_0 l) /\ ~(zb = ring_0 l) /\
              cab IN v /\ ~(cab = ring_0 k) /\ s cab = ring_0 fb /\
              ring_add l za (h cab) = zb /\
              curve_ord l Q za = &1 /\ curve_ord l Q' zb = &1 /\
              (!P. P IN dom /\ pm P = y /\ ~(P = Q)
                   ==> curve_ord l P za = &0) /\
              (!P. P IN dom /\ pm P = y /\ ~(P = Q')
                   ==> curve_ord l P zb = &0)`,
  let lemma1 = prove
   (`!(r:B ring) z x y.
        z IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r (ring_sub r z x) (ring_sub r x y) = ring_sub r z y`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  INTRO_TAC "!k l h v fb s w r dom nodes pm y Q Q';
             fe vs ch dsc pd deg py yn qd pq qd' pq' qq" THEN
  USE_THEN "dsc" (MP_TAC o SPEC `y:C->bool` o
    GEN_REWRITE_RULE I [component_chart_discs]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fib") (LABEL_TAC "uni")))))) THEN
  USE_THEN "fib" (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) o
   C MP (CONJ (ASSUME `(Q:B->bool) IN dom`)
              (ASSUME `(pm:(B->bool)->(C->bool)) Q = y`)) o
   SPEC `Q:B->bool`) THEN
  USE_THEN "fib" (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) o
   C MP (CONJ (ASSUME `(Q':B->bool) IN dom`)
              (ASSUME `(pm:(B->bool)->(C->bool)) Q' = y`)) o
   SPEC `Q':B->bool`) THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) Q z` THEN
  ABBREV_TAC `a' = curve_eval (k,l) (h:A->B) Q' z` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `z:B`; `Q:B->bool`]
   COMPONENT_CHART_FIBRE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `z:B`; `Q':B->bool`]
   COMPONENT_CHART_FIBRE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP COMPONENT_CHART_IMP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "vk s1 s2 sz" THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ a' IN ring_carrier k /\
    (s:A->C) a = ring_0 fb /\ s a' = ring_0 fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "sz" (K ALL_TAC) THEN
  SUBGOAL_THEN `~(a:A = a')` ASSUME_TAC THENL
   [DISCH_TAC THEN
    REMOVE_THEN "uni" (MP_TAC o SPEC `a:A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`Q:B->bool`; `Q':B->bool`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub l z ((h:A->B) a)`; `ring_sub l z ((h:A->B) a')`;
    `ring_sub k (a:A) a'`] THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB_EQ_0; RING_SUB_REFL; RING_0] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  MATCH_MP_TAC lemma1 THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* THE SIMPLE POLE STEP on a chart with discs. gf is integral, with a pole   *)
(* of order n at Q, a zero of order n at Q' and no other zero or pole on     *)
(* the fibre of y (off the nodes), where n is not 0 in the residue field.    *)
(* Then every scaling of gf - 1 with nonzero residue has a residue with at   *)
(* most a simple pole at y.                                                  *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_SIMPLE_POLE = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r dom nodes pm y n gf
    Q Q' ce.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        ~(ring_of_num fb n = ring_0 fb) /\
        gf IN w /\
        Q IN dom /\ pm Q = y /\ Q' IN dom /\ pm Q' = y /\ ~(Q = Q') /\
        curve_ord l Q gf = -- &n /\ curve_ord l Q' gf = &n /\
        (!P. P IN dom /\ pm P = y /\ ~(P = Q) /\ ~(P = Q')
             ==> curve_ord l P gf = &0) /\
        ce IN ring_carrier k /\
        ring_mul l (h ce) (ring_sub l gf (ring_1 l)) IN w /\
        ~(r(ring_mul l (h ce) (ring_sub l gf (ring_1 l))) = ring_0 fb)
        ==> -- &1 <= curve_ord fb y
                       (r(ring_mul l (h ce) (ring_sub l gf (ring_1 l))))`,
  let lemma1 = prove
   (`!(r:B ring) a b.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r)
        ==> ring_mul r (ring_mul r a (ring_inv r b)) b = a`,
    FIELD_TAC) in
  INTRO_TAC "!k l h v abv fb s w r dom nodes pm y n gf Q Q' ce;
             fe vs av ub ch dsc pd deg ff fef kb py yn nn gw qd pq qd' pq'
             qq oq oq' oth cek ew re" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `y:C->bool`; `Q:B->bool`; `Q':B->bool`]
   COMPONENT_CHART_FIBRE_COORDINATE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `za:B` (X_CHOOSE_THEN `zb:B`
   (X_CHOOSE_THEN `cab:A` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPONENT_CHART_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num fb 0 = ring_0 (fb:C ring))` THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(gf = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `curve_ord l Q' (ring_0 (l:B ring)) = &n` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `zan = ring_pow l (za:B) n` THEN
  ABBREV_TAC `zbn = ring_pow l (zb:B) n` THEN
  SUBGOAL_THEN
   `(gf:B) IN ring_carrier l /\ za IN ring_carrier l /\
    zb IN ring_carrier l /\ zan IN ring_carrier l /\
    zbn IN ring_carrier l /\ ~(zan = ring_0 l) /\ ~(zbn = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["zan"; "zbn"] THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN dom /\ (pm:(B->bool)->(C->bool)) P = y
        ==> curve_ord l P
             (ring_mul l (ring_mul l gf zan) (ring_inv l (zbn:B))) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
      `ring_mul l gf (zan:B)`; `ring_inv l (zbn:B)`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`; `zan:B`]
     CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `zbn:B`]
     CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `za:B`; `n:num`]
     CURVE_ORD_POW) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `zb:B`; `n:num`]
     CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_CASES_TAC `P:B->bool = Q` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `P:B->bool = Q'` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `wf = ring_mul l (ring_mul l gf zan) (ring_inv l (zbn:B))` THEN
  SUBGOAL_THEN
   `(wf:B) IN ring_carrier l /\ ring_mul l wf zbn = ring_mul l gf zan`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN EXPAND_TAC "wf" THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k /\
        ring_mul l ((h:A->B) c) (ring_sub l wf (ring_1 l)) IN w /\
        ~((r:B->C)(ring_mul l (h c) (ring_sub l wf (ring_1 l))) = ring_0 fb)
        ==> &0 <= curve_ord fb y
                   (r(ring_mul l (h c) (ring_sub l wf (ring_1 l))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`;
      `ring_mul l ((h:A->B) c) (ring_sub l wf (ring_1 l))`; `y:C->bool`]
     COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
      `ring_mul l ((h:A->B) c) (ring_sub l wf (ring_1 l))`]
     CURVE_PLACE_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `wf:B`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `y:C->bool`; `za:B`;
    `zb:B`; `cab:A`; `n:num`; `gf:B`; `wf:B`; `ce:A`]
   REGULAR_PROLONGATION_SIMPLE_POLE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of an effective divisor on a chart is effective.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_NONNEG = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d.
        (!P. P IN dom ==> &0 <= dest_frag d P)
        ==> !y. &0 <= dest_frag (curve_chart_reduction (dom,pm) d) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  MATCH_MP_TAC ISUM_POS_LE THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* An effective divisor whose reduction vanishes at y vanishes on the fibre  *)
(* of y.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_FIBRE_ZERO = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d y.
        (!P. P IN dom ==> &0 <= dest_frag d P) /\
        dest_frag (curve_chart_reduction (dom,pm) d) y = &0
        ==> !P. P IN dom /\ pm P = y ==> dest_frag d P = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(P:B->bool) IN frag_support d` THENL
   [ALL_TAC;
    POP_ASSUM MP_TAC THEN REWRITE_TAC[frag_support; IN_ELIM_THM]] THEN
  MP_TAC(ISPECL
   [`dest_frag (d:(B->bool)frag)`;
    `{P | P IN frag_support d /\ P IN dom /\
          (pm:(B->bool)->(C->bool)) P = y}`] ISUM_POS_EQ_0) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN SET_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An effective divisor whose reduction has the coefficient 1 at y has       *)
(* exactly one place on the fibre of y, with the coefficient 1.              *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_FIBRE_ONE = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d y.
        (!P. P IN dom ==> &0 <= dest_frag d P) /\
        dest_frag (curve_chart_reduction (dom,pm) d) y = &1
        ==> ?Q. Q IN dom /\ pm Q = y /\ dest_frag d Q = &1 /\
                !P. P IN dom /\ pm P = y /\ ~(P = Q) ==> dest_frag d P = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`dest_frag (d:(B->bool)frag)`;
    `{P | P IN frag_support d /\ P IN dom /\
          (pm:(B->bool)->(C->bool)) P = y}`] ISUM_NONNEG_EQ_1) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(P:B->bool) IN frag_support d` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    POP_ASSUM MP_TAC THEN REWRITE_TAC[frag_support; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* A chart with discs has a place over every place off the nodes.            *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_DISCS_LIFT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm y.
        valuation_subring k v /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes)
        ==> ?P. P IN dom /\ pm P = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart_discs] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B`
   (MP_TAC o SPEC `ring_0 k:A` o last o CONJUNCTS)) THEN
  SUBGOAL_THEN `ring_0 k IN (v:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring; IN_SUBRING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The divisor of the lifts of a finite set U of places of the residue       *)
(* curve: a sum of distinct places of the chart with the reduction sum U     *)
(* (after the local lemma dd_k0e of FLT/curvegluedtwistdiv.ml).              *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_LIFT_DIVISOR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm U
    (lf:(C->bool)->(B->bool)).
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        FINITE U /\ (!y. y IN U ==> lf y IN dom /\ pm (lf y) = y)
        ==> iterate frag_add (IMAGE lf U) frag_of IN
            group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. dest_frag (iterate frag_add (IMAGE lf U) frag_of) P =
                 if P IN IMAGE lf U then &1 else &0) /\
            curve_chart_reduction (dom,pm)
             (iterate frag_add (IMAGE lf U) frag_of) =
            iterate frag_add U frag_of /\
            curve_divisor_degree (k,l) h
             (iterate frag_add (IMAGE lf U) frag_of) = &(CARD U)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ch deg fu lift" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPONENT_CHART_IMP) THEN
  SUBGOAL_THEN `FINITE (IMAGE (lf:(C->bool)->(B->bool)) U)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y'. y IN U /\ y' IN U /\ (lf:(C->bool)->(B->bool)) y = lf y'
           ==> y = y'`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF];
    REWRITE_TAC[curve_chart_reduction] THEN
    ASM_SIMP_TAC[FRAG_EXTEND_SUM] THEN
    W(MP_TAC o PART_MATCH (lhs o rand)
      (MATCH_MP ITERATE_IMAGE MONOIDAL_FRAG_ADD) o lhs o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    ASM_SIMP_TAC[o_THM; FRAG_EXTEND_OF];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `IMAGE (lf:(C->bool)->(B->bool)) U`]
     CURVE_DIVISOR_DEGREE_ITERATE_SET) THEN
    ASM_SIMP_TAC[FORALL_IN_IMAGE] THEN DISCH_THEN(K ALL_TAC) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The covering level of CURVE_COVER_TORSION_PRINCIPAL. The number of nodes. *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_NODES_CARD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> CARD nodes1 = m /\ CARD nodes2 = m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES_IMAGE th]) THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) CARD_IMAGE_INJ o lhs o snd) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* General position on the residue curve with lifts to the two charts: sets  *)
(* u1, u2 of places off the nodes with #u1 + #u2 = genus (by the genus       *)
(* equation), the vanishing and the constancy statements, and a place of     *)
(* dom_i over every place of u_i.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENERAL_POSITION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> ?u1 u2 lf1 lf2.
           FINITE u1 /\ FINITE u2 /\
           (!y. y IN u1
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes1) /\ lf1 y IN dom1 /\ pm1 (lf1 y) = y) /\
           (!y. y IN u2
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes2) /\ lf2 y IN dom2 /\ pm2 (lf2 y) = y) /\
           CARD u1 + CARD u2 = curve_genus (k,l) h /\
           (!x. x IN ring_carrier fb /\
                (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                     ~(y IN u1) ==> &0 <= curve_ord fb y x) /\
                (!y. y IN u1 ==> -- &1 <= curve_ord fb y x) /\
                (!e. e < m ==> &0 < curve_ord fb (xs e) x)
                ==> x = ring_0 fb) /\
           (!x. x IN ring_carrier fb /\
                (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                     ~(y IN u2) ==> &0 <= curve_ord fb y x) /\
                (!y. y IN u2 ==> -- &1 <= curve_ord fb y x)
                ==> x IN IMAGE s v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISCS) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 5 ths]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES_CARD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_TWO_COMPONENT_COVERING_GENUS) THEN
  STRIP_ASSUME_TAC(MATCH_MP COMPONENT_CHART_IMP (ASSUME
   `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w1,r1)
      (dom1,nodes1,pm1)`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP COMPONENT_CHART_IMP (ASSUME
   `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w2,r2)
      (dom2,nodes2,pm2)`)) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `nodes1:(C->bool)->bool`; `nodes1:(C->bool)->bool`;
    `nodes2:(C->bool)->bool`] CURVE_GENERAL_POSITION_PAIR_ORD) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `(xs:num->C->bool) 0` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(C->bool)->bool`
   (X_CHOOSE_THEN `u2:(C->bool)->bool` MP_TAC)) THEN
  INTRO_TAC "f1 f2 p1 p2 c1 c2 g1 g2" THEN
  SUBGOAL_THEN
   `(?lf1:(C->bool)->(B->bool).
        !y. y IN u1 ==> lf1 y IN dom1 /\ pm1 (lf1 y) = y) /\
    (?lf2:(C->bool)->(B->bool).
        !y. y IN u2 ==> lf2 y IN dom2 /\ pm2 (lf2 y) = y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `y:C->bool`]
       COMPONENT_CHART_DISCS_LIFT);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`; `y:C->bool`]
       COMPONENT_CHART_DISCS_LIFT)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`;
    `lf1:(C->bool)->(B->bool)`; `lf2:(C->bool)->(B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "p1" (MP_TAC o SPEC `y:C->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:C->bool` o
      check (free_in `lf1:(C->bool)->(B->bool)` o concl)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "p2" (MP_TAC o SPEC `y:C->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:C->bool` o
      check (free_in `lf2:(C->bool)->(B->bool)` o concl)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REMOVE_THEN "c1" MP_TAC THEN REMOVE_THEN "c2" MP_TAC THEN
    UNDISCH_TAC
     `curve_genus (k,l) (h:A->B) + 1 =
      2 * curve_genus (subfield_generated fb (IMAGE (s:A->C) v),fb) I + m`
    THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    REMOVE_THEN "g1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!x. x IN nodes1 ==> ?e. e < m /\ (xs:num->C->bool) e = x` THEN
    DISCH_THEN(MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    REMOVE_THEN "g2" (MP_TAC o SPEC `x:C`) THEN
    ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The divisor of the lifts: good, effective, a sum of distinct places,      *)
(* with the reductions sum u1 and sum u2.                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_LIFT_DIVISOR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u1 u2
    (lf1:(C->bool)->(B->bool)) (lf2:(C->bool)->(B->bool)).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     FINITE u1 /\ FINITE u2 /\
     (!y. y IN u1 ==> lf1 y IN dom1 /\ pm1 (lf1 y) = y) /\
     (!y. y IN u2 ==> lf2 y IN dom2 /\ pm2 (lf2 y) = y)
     ==> ?ez. ez IN group_carrier
                 (free_abelian_group {P | curve_place (k,l) h P}) /\
              curve_cover_good_divisor (dom1,dom2) ez /\
              (!P. &0 <= dest_frag ez P) /\
              (!P. P IN dom1
                   ==> dest_frag ez P =
                       if P IN IMAGE lf1 u1 then &1 else &0) /\
              (!P. P IN dom2
                   ==> dest_frag ez P =
                       if P IN IMAGE lf2 u2 then &1 else &0) /\
              curve_chart_reduction (dom1,pm1) ez =
              iterate frag_add u1 frag_of /\
              curve_chart_reduction (dom2,pm2) ez =
              iterate frag_add u2 frag_of /\
              curve_divisor_degree (k,l) h ez = &(CARD u1) + &(CARD u2)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov f1 f2 l1 l2" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (ASSUME_TAC o el 4 o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `u1:(C->bool)->bool`; `lf1:(C->bool)->(B->bool)`]
   COMPONENT_CHART_LIFT_DIVISOR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `u2:(C->bool)->bool`; `lf2:(C->bool)->(B->bool)`]
   COMPONENT_CHART_LIFT_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ea = iterate frag_add (IMAGE (lf1:(C->bool)->(B->bool)) u1) frag_of` THEN
  ABBREV_TAC
   `eb = iterate frag_add (IMAGE (lf2:(C->bool)->(B->bool)) u2) frag_of` THEN
  INTRO_TAC "a2 b2 c2 d2" THEN INTRO_TAC "a1 b1 c1 d1" THEN
  SUBGOAL_THEN
   `(!P. P IN IMAGE (lf1:(C->bool)->(B->bool)) u1 ==> P IN dom1) /\
    (!P. P IN IMAGE (lf2:(C->bool)->(B->bool)) u2 ==> P IN dom2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN dom1 ==> ~(P IN dom2)` ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
    REMOVE_THEN "pl" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor (dom1,dom2) (frag_add ea (eb:(B->bool)frag))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_ADD THEN
    ASM_REWRITE_TAC[curve_cover_good_divisor; SUBSET; frag_support;
                    IN_ELIM_THM; IN_UNION] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN dom2 ==> ~(P IN dom1)` ASSUME_TAC THENL
   [UNDISCH_TAC `!P:B->bool. P IN dom1 ==> ~(P IN dom2)` THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `frag_add ea (eb:(B->bool)frag)` THEN
  ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_ADD; CURVE_DIVISOR_DEGREE_ADD;
                  DEST_FRAG_ADD] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN INT_ARITH_TAC;
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((P:B->bool) IN IMAGE (lf2:(C->bool)->(B->bool)) u2)`
     (fun th -> REWRITE_TAC[th; INT_ADD_RID]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `!P:B->bool. P IN dom1 ==> ~(P IN dom2)` THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((P:B->bool) IN IMAGE (lf1:(C->bool)->(B->bool)) u1)`
     (fun th -> REWRITE_TAC[th; INT_ADD_LID]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `!P:B->bool. P IN dom2 ==> ~(P IN dom1)` THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `curve_chart_reduction (dom1,(pm1:(B->bool)->(C->bool)))
        (eb:(B->bool)frag) = frag_0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CURVE_CHART_REDUCTION_OFF_DOM THEN
      ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      CONV_TAC FRAG_MODULE];
    SUBGOAL_THEN
     `curve_chart_reduction (dom2,(pm2:(B->bool)->(C->bool)))
        (ea:(B->bool)frag) = frag_0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CURVE_CHART_REDUCTION_OFF_DOM THEN
      ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      CONV_TAC FRAG_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* Constancy in general position: functions g1, g2 on the residue curve with *)
(* at most simple poles on u1 and on u2 and with equal values at the two     *)
(* ends of every node are one and the same constant.                         *)
(* This is CURVE_CONSTANT_OF_VALUE_PAIRS_GENERAL_POSITION of FLT/            *)
(* curveintcriteria.ml in the vocabulary of the covering.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CONSTANT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u1 u2 g1 g2.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     FINITE u1 /\ FINITE u2 /\
     (!y. y IN u1
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
              ~(y IN nodes1)) /\
     (!y. y IN u2
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
              ~(y IN nodes2)) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u1) ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u1 ==> -- &1 <= curve_ord fb y x) /\
          (!e. e < m ==> &0 < curve_ord fb (xs e) x)
          ==> x = ring_0 fb) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u2) ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u2 ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     g1 IN ring_carrier fb /\ g2 IN ring_carrier fb /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
          ~(y IN u1) ==> &0 <= curve_ord fb y g1) /\
     (!y. y IN u1 ==> -- &1 <= curve_ord fb y g1) /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
          ~(y IN u2) ==> &0 <= curve_ord fb y g2) /\
     (!y. y IN u2 ==> -- &1 <= curve_ord fb y g2) /\
     (!e. e < m
          ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) g1 =
              curve_eval (subfield_generated fb (IMAGE s v),fb) I (xt e) g2)
     ==> ?c. c IN IMAGE s v /\ g1 = c /\ g2 = c`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov f1 f2 p1 p2 gp1 gp2 c1 c2 r1 q1 r2 q2 ev" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 8 ths; el 10 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    ASSUME_TAC(el 5 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    MAP_EVERY (fun c ->
      ASSUME_TAC(el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c)))) [c1; c2])
  THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                        ((xs:num->C->bool) e) /\
            curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                        ((xt:num->C->bool) e) /\
            (g1:C) IN xs e /\ (g2:C) IN xt e`
  (LABEL_TAC "nd") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (fun th ->
      free_in `nodes1:(C->bool)->bool` (concl th) &&
      free_in `xt:num->C->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e) /\
      curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xt:num->C->bool) e)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((xs:num->C->bool) e IN u1) /\ ~((xt:num->C->bool) e IN u2)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(xs:num->C->bool) e`; `g1:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG);
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(xt:num->C->bool) e`; `g2:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `curve_cover_nodes m ((xs:num->C->bool),(xt:num->C->bool))`;
    `u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `g1:C`; `g2:C`]
   CURVE_CONSTANT_OF_VALUE_PAIRS_GENERAL_POSITION) THEN
  ASM_REWRITE_TAC[FINITE_CURVE_COVER_NODES; FORALL_IN_CURVE_COVER_NODES;
                  I_THM; FST; SND;
                  CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(fun th ->
      USE_THEN "nd" (fun n -> REWRITE_TAC[MATCH_MP n th]));
    GEN_TAC THEN DISCH_THEN(fun th ->
      USE_THEN "p1" (fun n -> REWRITE_TAC[MATCH_MP n th]));
    GEN_TAC THEN DISCH_THEN(fun th ->
      USE_THEN "p2" (fun n -> REWRITE_TAC[MATCH_MP n th]));
    X_GEN_TAC `gx:C` THEN STRIP_TAC THEN
    ASM_CASES_TAC `gx = ring_0 (fb:C ring)` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "gp1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check
     (free_in `ring_sub fb (gx:C) (ring_0 fb)` o concl)) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    X_GEN_TAC `gx:C` THEN STRIP_TAC THEN EXISTS_TAC `gx:C` THEN
    REWRITE_TAC[] THEN REMOVE_THEN "gp2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `e:num` THEN DISCH_THEN(fun th ->
      ASSUME_TAC th THEN
      USE_THEN "nd" (STRIP_ASSUME_TAC o C MATCH_MP th) THEN
      USE_THEN "ev" (ASSUME_TAC o SYM o C MATCH_MP th)) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `g1:C`] CURVE_EVAL_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `c = curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                     ((xs:num->C->bool) e) (g1:C)` THEN
    DISCH_TAC THEN EXISTS_TAC `c:C` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "gp1" (K ALL_TAC) THEN CONJ_TAC THENL
     [ASM_CASES_TAC `(g1:C) = c` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(xs:num->C->bool) e`; `g1:C`; `c:C`] CURVE_EVAL_EQ_CONST);
      ASM_CASES_TAC `(g2:C) = c` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(xt:num->C->bool) e`; `g2:C`; `c:C`] CURVE_EVAL_EQ_CONST)] THEN
    ASM_SIMP_TAC[I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Law (A) for a divisor de that is the divisor of f plus two divisors on    *)
(* the chart: the reduction of de off the nodes.                             *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_REDUCTION_ORD_RESIDUE_SUM = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm
    (de:(B->bool)frag) dq dz f y.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        f IN w /\ ~(r f = ring_0 fb) /\
        (!P. P IN dom
             ==> dest_frag de P =
                 curve_ord l P f + dest_frag dq P + dest_frag dz P) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes)
        ==> dest_frag (curve_chart_reduction (dom,pm) de) y =
            curve_ord fb y (r f) +
            dest_frag (curve_chart_reduction (dom,pm) dq) y +
            dest_frag (curve_chart_reduction (dom,pm) dz) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`;
    `frag_sub (frag_sub de dq) (dz:(B->bool)frag)`; `f:B`; `y:C->bool`]
   COMPONENT_CHART_REDUCTION_ORD_RESIDUE) THEN
  ASM_SIMP_TAC[DEST_FRAG_SUB; CURVE_CHART_REDUCTION_SUB] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The functions of a glued principal gluing datum glue d: their divisors    *)
(* are the reductions of d, they have order 0 and equal values at the two    *)
(* ends of every node.                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_PRINCIPAL_FUNCTIONS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_glue fb (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) d IN
     curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt))
     ==> ?gg1 gg2.
           gg1 IN ring_carrier fb /\ ~(gg1 = ring_0 fb) /\
           gg2 IN ring_carrier fb /\ ~(gg2 = ring_0 fb) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                ==> dest_frag (curve_chart_reduction (dom1,pm1) d) y =
                    curve_ord fb y gg1 /\
                    dest_frag (curve_chart_reduction (dom2,pm2) d) y =
                    curve_ord fb y gg2) /\
           (!e. e < m
                ==> curve_ord fb (xs e) gg1 = &0 /\
                    curve_ord fb (xt e) gg2 = &0 /\
                    curve_eval (subfield_generated fb (IMAGE s v),fb) I
                               (xs e) gg1 =
                    curve_eval (subfield_generated fb (IMAGE s v),fb) I
                               (xt e) gg2)`,
  let lemma1 = prove
   (`!(r:C ring) a b.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r) /\ ring_div r a b = ring_1 r
        ==> a = b`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov gp" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 8 ths)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    ASSUME_TAC(el 5 ths)) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    MAP_EVERY (fun c ->
      ASSUME_TAC(el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c)))) [c1; c2])
  THEN
  REMOVE_THEN "gp" (MP_TAC o CONJUNCT2 o REWRITE_RULE
   [curve_glued_principal; IN_ELIM_THM; curve_cover_glue; FST; SND;
    FORALL_IN_CURVE_COVER_NODES; I_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `gg1:C` (X_CHOOSE_THEN `gg2:C`
   (X_CHOOSE_THEN `a:(C->bool)#(C->bool)->C`
     (X_CHOOSE_THEN `b:(C->bool)#(C->bool)->C` MP_TAC)))) THEN
  INTRO_TAC "a1 a2 a3 a4 dv nd" THEN
  MAP_EVERY EXISTS_TAC [`gg1:C`; `gg2:C`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (fun th ->
    free_in `nodes1:(C->bool)->bool` (concl th) &&
    free_in `xt:num->C->bool` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e) /\
    curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xt:num->C->bool) e)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "dv" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    ((xs:num->C->bool) e)`))]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
      `d:(B->bool)frag`; `(xs:num->C->bool) e`]
     COMPONENT_CHART_REDUCTION_AT_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "dv" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    ((xt:num->C->bool) e)`))]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
      `d:(B->bool)frag`; `(xt:num->C->bool) e`]
     COMPONENT_CHART_REDUCTION_AT_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "nd" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `RESTRICTION (curve_cover_nodes m ((xs:num->C->bool),(xt:num->C->bool)))
                (\x. ring_1 (fb:C ring)) (xs e,xt e) = ring_1 fb`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `((xs:num->C->bool) e,(xt:num->C->bool) e) IN
      curve_cover_nodes m (xs,xt)`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_CURVE_COVER_NODES] THEN EXISTS_TAC `e:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ae = (a:(C->bool)#(C->bool)->C) (xs (e:num),xt e)` THEN
  ABBREV_TAC `be = (b:(C->bool)#(C->bool)->C) (xs (e:num),xt e)` THEN
  INTRO_TAC "ua ub m1 n1 m2 n2 dq" THEN
  MP_TAC(ASSUME
   `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb)
                    (I:C->C)`) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  USE_THEN "ua" (ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  USE_THEN "ub" (STRIP_ASSUME_TAC o REWRITE_RULE
   [MATCH_MP FIELD_UNIT
     (ASSUME `field (subfield_generated fb (IMAGE (s:A->C) v))`)]) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xs:num->C->bool) e`; `gg1:C`; `ae:C`] CURVE_EVAL_OF_NEAR) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xt:num->C->bool) e`; `gg2:C`; `be:C`] CURVE_EVAL_OF_NEAR) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC lemma1 THEN
  EXISTS_TAC `subfield_generated fb (IMAGE (s:A->C) v)` THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 SUBFIELD_GENERATED))]);;

(* ------------------------------------------------------------------------- *)
(* General position as one predicate: sets u1, u2 of places of the residue   *)
(* curve off the nodes such that a function with at most simple poles on u1  *)
(* that vanishes at the nodes xs e is 0, and a function with at most simple  *)
(* poles on u2 is a constant.                                                *)
(* ------------------------------------------------------------------------- *)

let curve_cover_general_position = new_definition
 `curve_cover_general_position (fb:C ring,s:A->C) (v:A->bool)
     (m:num,xs:num->C->bool)
     (nodes1:(C->bool)->bool,nodes2:(C->bool)->bool) (u1,u2) <=>
   FINITE u1 /\ FINITE u2 /\
   (!y. y IN u1
        ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
            ~(y IN nodes1)) /\
   (!y. y IN u2
        ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
            ~(y IN nodes2)) /\
   (!x. x IN ring_carrier fb /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
             ~(y IN u1) ==> &0 <= curve_ord fb y x) /\
        (!y. y IN u1 ==> -- &1 <= curve_ord fb y x) /\
        (!e. e < m ==> &0 < curve_ord fb (xs e) x)
        ==> x = ring_0 fb) /\
   (!x. x IN ring_carrier fb /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
             ~(y IN u2) ==> &0 <= curve_ord fb y x) /\
        (!y. y IN u2 ==> -- &1 <= curve_ord fb y x)
        ==> x IN IMAGE s v)`;;

(* ------------------------------------------------------------------------- *)
(* The data in one statement: general position u1, u2, the lifts, and the    *)
(* divisor ez of the lifts (good, effective, of degree the genus, with the   *)
(* reductions sum u1 and sum u2).                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENERAL_POSITION_DIVISOR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> ?u1 u2 lf1 lf2 ez.
           curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
             (u1,u2) /\
           (!y. y IN u1 ==> lf1 y IN dom1 /\ pm1 (lf1 y) = y) /\
           (!y. y IN u2 ==> lf2 y IN dom2 /\ pm2 (lf2 y) = y) /\
           ez IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
           curve_cover_good_divisor (dom1,dom2) ez /\
           (!P. &0 <= dest_frag ez P) /\
           (!P. P IN dom1
                ==> dest_frag ez P =
                    if P IN IMAGE lf1 u1 then &1 else &0) /\
           (!P. P IN dom2
                ==> dest_frag ez P =
                    if P IN IMAGE lf2 u2 then &1 else &0) /\
           curve_chart_reduction (dom1,pm1) ez =
           iterate frag_add u1 frag_of /\
           curve_chart_reduction (dom2,pm2) ez =
           iterate frag_add u2 frag_of /\
           curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_COVER_GENERAL_POSITION) THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(C->bool)->bool`
   (X_CHOOSE_THEN `u2:(C->bool)->bool`
     (X_CHOOSE_THEN `lf1:(C->bool)->(B->bool)`
       (X_CHOOSE_THEN `lf2:(C->bool)->(B->bool)` MP_TAC)))) THEN
  INTRO_TAC "f1 f2 p1 p2 cd gp1 gp2" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `lf1:(C->bool)->(B->bool)`;
    `lf2:(C->bool)->(B->bool)`] CURVE_COVER_LIFT_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_THEN(fun th ->
      REPEAT(FIRST_X_ASSUM(fun a -> REWRITE_TAC[MATCH_MP a th])));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ez:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`;
    `lf1:(C->bool)->(B->bool)`; `lf2:(C->bool)->(B->bool)`;
    `ez:(B->bool)frag`] THEN
  ASM_REWRITE_TAC[curve_cover_general_position; INT_OF_NUM_ADD] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_THEN(fun th ->
    REPEAT(FIRST_X_ASSUM(fun a -> REWRITE_TAC[MATCH_MP a th]))));;

(* ------------------------------------------------------------------------- *)
(* The residues of a function fz that is integral on both charts and has no  *)
(* pole on the annuli, multiplied by functions gg1, gg2 with order 0 and     *)
(* equal values at the nodes: if off the nodes the divisor of r_i fz gg_i    *)
(* is at least minus the sum of u_i (where r_i fz is not 0), then the two    *)
(* products are one and the same constant.                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUES_CONSTANT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u1 u2 fz gg1 gg2.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2) (u1,u2) /\
     fz IN w1 /\ fz IN w2 /\
     (!e P. e < m /\ P IN adom e ==> &0 <= curve_ord l P fz) /\
     gg1 IN ring_carrier fb /\ ~(gg1 = ring_0 fb) /\
     gg2 IN ring_carrier fb /\ ~(gg2 = ring_0 fb) /\
     (!e. e < m
          ==> curve_ord fb (xs e) gg1 = &0 /\
              curve_ord fb (xt e) gg2 = &0 /\
              curve_eval (subfield_generated fb (IMAGE s v),fb) I
                         (xs e) gg1 =
              curve_eval (subfield_generated fb (IMAGE s v),fb) I
                         (xt e) gg2) /\
     (~(r1 fz = ring_0 fb)
      ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
              ~(y IN nodes1)
              ==> &0 <= curve_ord fb y (r1 fz) + curve_ord fb y gg1 +
                        (if y IN u1 then &1 else &0)) /\
     (~(r2 fz = ring_0 fb)
      ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
              ~(y IN nodes2)
              ==> &0 <= curve_ord fb y (r2 fz) + curve_ord fb y gg2 +
                        (if y IN u2 then &1 else &0))
     ==> ?c. c IN IMAGE s v /\
             ring_mul fb (r1 fz) gg1 = c /\ ring_mul fb (r2 fz) gg2 = c`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov gpos fw1 fw2 ann a1 a2 a3 a4 gl o1 o2" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 8 ths; el 12 ths] THEN
    MAP_EVERY (fun rp -> ASSUME_TAC
      (el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp))))
     [el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 2 ths; el 5 ths]) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    MAP_EVERY (fun c ->
      ASSUME_TAC(el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c)))) [c1; c2])
  THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    LABEL_TAC "p1" (el 2 ths) THEN LABEL_TAC "p2" (el 3 ths)) THEN
  SUBGOAL_THEN
   `(r1:B->C) fz IN ring_carrier fb /\ (r2:B->C) fz IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                        ((xs:num->C->bool) e) /\
            curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                        ((xt:num->C->bool) e) /\
            &0 <= curve_ord fb (xs e) ((r1:B->C) fz) /\
            &0 <= curve_ord fb (xt e) ((r2:B->C) fz) /\
            curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (xs e) (r1 fz) =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (xt e) (r2 fz)`
  (LABEL_TAC "nf") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (fun th ->
      free_in `nodes1:(C->bool)->bool` (concl th) &&
      free_in `xt:num->C->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e) /\
      curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xt:num->C->bool) e)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "cov" (MP_TAC o SPECL [`e:num`; `fz:B`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n1")
     (CONJUNCTS_THEN2 (LABEL_TAC "n2")
       (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
    REPEAT CONJ_TAC THENL
     [ASM_CASES_TAC `(r1:B->C) fz = ring_0 fb` THENL
       [ASM_REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL];
        REMOVE_THEN "n1" MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_CASES_TAC `(r2:B->C) fz = ring_0 fb` THENL
       [ASM_REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL];
        REMOVE_THEN "n2" MP_TAC THEN ASM_REWRITE_TAC[]];
      REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && free_in `(s:A->C) a` (concl th)))) THEN
      REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `nodes1:(C->bool)->bool`; `u1:(C->bool)->bool`; `(r1:B->C) fz`;
    `gg1:C`] CURVE_ORD_MUL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!x. x IN nodes1 ==> ?e. e < m /\ (xs:num->C->bool) e = x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "gl" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)]) THEN
    USE_THEN "nf" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)]);
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `nodes2:(C->bool)->bool`; `u2:(C->bool)->bool`; `(r2:B->C) fz`;
    `gg2:C`] CURVE_ORD_MUL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!x. x IN nodes2 ==> ?e. e < m /\ (xt:num->C->bool) e = x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "gl" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)]) THEN
    USE_THEN "nf" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)]);
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `ring_mul fb ((r1:B->C) fz) gg1`;
    `ring_mul fb ((r2:B->C) fz) gg2`] CURVE_COVER_CONSTANT) THEN
  USE_THEN "gpos" (STRIP_ASSUME_TAC o
    REWRITE_RULE[curve_cover_general_position]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "nf" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  USE_THEN "gl" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  MAP_EVERY (fun (w,x) ->
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      w; x] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC)
   [`(xs:num->C->bool) e`,`(r1:B->C) fz`; `(xs:num->C->bool) e`,`gg1:C`;
    `(xt:num->C->bool) e`,`(r2:B->C) fz`; `(xt:num->C->bool) e`,`gg2:C`]
  THEN
  SUBGOAL_THEN
   `curve_place_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                       ((xs:num->C->bool) e) = 1 /\
    curve_place_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                       ((xt:num->C->bool) e) = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xs:num->C->bool) e`; `(r1:B->C) fz`; `gg1:C`] CURVE_EVAL_MUL) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xt:num->C->bool) e`; `(r2:B->C) fz`; `gg2:C`] CURVE_EVAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero f with div f + d + ez effective, for a good divisor d of        *)
(* degree 0 and a good divisor ez of degree the genus (Riemann's             *)
(* inequality), together with its divisor df.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SECTION_EXISTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d ez.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_good_divisor (dom1,dom2) d /\
     curve_divisor_degree (k,l) h d = &0 /\
     curve_cover_good_divisor (dom1,dom2) ez /\
     curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h)
     ==> ?f df.
           f IN ring_carrier l /\ ~(f = ring_0 l) /\
           df IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
           (!P. curve_place (k,l) h P
                ==> dest_frag df P = curve_ord l P f) /\
           (!P. curve_place (k,l) h P
                ==> &0 <= curve_ord l P f + dest_frag d P + dest_frag ez P)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov gd dd gz dz" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "pd" (el 3 ths)) THEN
  SUBGOAL_THEN
   `frag_add d (ez:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_add d (ez:(B->bool)frag)`]
   CURVE_RIEMANN_NONZERO_SECTION) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID; INT_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[DEST_FRAG_ADD] THEN STRIP_TAC THEN
  REMOVE_THEN "pd" (MP_TAC o SPEC `f:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`f:B`; `df:(B->bool)frag`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A scaling F = c f of the section f that is integral on both charts with   *)
(* BOTH residues nonzero, and div (r_i F) =                                  *)
(* - red_i d on the residue curve.                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SECTION_RESIDUES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u1 u2 d ez f df.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2) (u1,u2) /\
     curve_cover_good_divisor (dom1,dom2) d /\
     curve_cover_glue fb (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) d IN
     curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt)) /\
     curve_cover_good_divisor (dom1,dom2) ez /\
     curve_chart_reduction (dom1,pm1) ez = iterate frag_add u1 frag_of /\
     curve_chart_reduction (dom2,pm2) ez = iterate frag_add u2 frag_of /\
     f IN ring_carrier l /\ ~(f = ring_0 l) /\
     (!P. curve_place (k,l) h P ==> dest_frag df P = curve_ord l P f) /\
     (!P. curve_place (k,l) h P
          ==> &0 <= curve_ord l P f + dest_frag d P + dest_frag ez P)
     ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
             ring_mul l (h c) f IN w1 /\ ring_mul l (h c) f IN w2 /\
             ~(r1(ring_mul l (h c) f) = ring_0 fb) /\
             ~(r2(ring_mul l (h c) f) = ring_0 fb) /\
             (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                  ==> curve_ord fb y (r1(ring_mul l (h c) f)) +
                      dest_frag (curve_chart_reduction (dom1,pm1) d) y =
                      &0) /\
             (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                  ==> curve_ord fb y (r2(ring_mul l (h c) f)) +
                      dest_frag (curve_chart_reduction (dom2,pm2) d) y =
                      &0)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov gpos gd gp gz z1 z2 fc f0 dfp eff" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 4 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 3 ths; el 5 ths; el 6 ths; el 7 ths; el 8 ths; el 10 ths]) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    MAP_EVERY (fun c ->
      ASSUME_TAC(el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c)))) [c1; c2])
  THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "cov" (fun th -> USE_THEN "gp" (fun gp ->
    MP_TAC(MATCH_MP CURVE_COVER_GLUE_PRINCIPAL_FUNCTIONS (CONJ th gp)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `gg1:C` (X_CHOOSE_THEN `gg2:C` MP_TAC)) THEN
  INTRO_TAC "g1c g10 g2c g20 gdv gnd" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `w2:B->bool`;
    `r2:B->C`; `f:B`]
   REGULAR_PROLONGATIONS_EXISTS_SCALE_IN_RESIDUE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  INTRO_TAC "cc c0 fw1 fw2 nz" THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fz = ring_mul l ((h:A->B) c) f` THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P fz = curve_ord l P f`
  (LABEL_TAC "ofz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "fz" THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `de = frag_add df (frag_add d (ez:(B->bool)frag))` THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> dest_frag de P =
             curve_ord l P fz + dest_frag d P + dest_frag ez P) /\
    (!P. curve_place (k,l) (h:A->B) P ==> &0 <= dest_frag de P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dep") (LABEL_TAC "de0")) THENL
   [EXPAND_TAC "de" THEN REWRITE_TAC[DEST_FRAG_ADD] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> &0 <= curve_ord l P (fz:B)`
  (LABEL_TAC "ann") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "anp" (MP_TAC o SPECL [`e:num`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "gan" (fun th ->
      MP_TAC(SPECL [`d:(B->bool)frag`; `e:num`; `P:B->bool`] th) THEN
      MP_TAC(SPECL [`ez:(B->bool)frag`; `e:num`; `P:B->bool`] th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REMOVE_THEN "eff" (MP_TAC o SPEC `P:B->bool`) THEN
    REMOVE_THEN "ofz" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(~((r1:B->C) fz = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             ~(y IN nodes1)
             ==> &0 <= curve_ord fb y (r1 fz) + curve_ord fb y gg1 +
                       (if y IN u1 then &1 else &0)) /\
    (~((r2:B->C) fz = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             ~(y IN nodes2)
             ==> &0 <= curve_ord fb y (r2 fz) + curve_ord fb y gg2 +
                       (if y IN u2 then &1 else &0))`
  (CONJUNCTS_THEN2 (LABEL_TAC "o1") (LABEL_TAC "o2")) THENL
   [USE_THEN "gpos" (fun th ->
      let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
      ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths)) THEN
    CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`] CURVE_CHART_REDUCTION_NONNEG) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SPEC `y:C->bool`)] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`; `d:(B->bool)frag`; `ez:(B->bool)frag`;
        `fz:B`; `y:C->bool`] COMPONENT_CHART_REDUCTION_ORD_RESIDUE_SUM);
      MP_TAC(ISPECL
       [`dom2:(B->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`] CURVE_CHART_REDUCTION_NONNEG) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SPEC `y:C->bool`)] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`; `d:(B->bool)frag`; `ez:(B->bool)frag`;
        `fz:B`; `y:C->bool`] COMPONENT_CHART_REDUCTION_ORD_RESIDUE_SUM)] THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    USE_THEN "gdv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  (y:C->bool)`)]) THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `fz:B`; `gg1:C`; `gg2:C`]
   CURVE_COVER_RESIDUES_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(r1:B->C) fz IN ring_carrier fb /\ (r2:B->C) fz IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `fz:B` (el 3 (CONJUNCTS(MATCH_MP
        REGULAR_PROLONGATION_HOM_FACTS (ASSUME
         `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s)
                               (w1,r1)`)))));
      MP_TAC(SPEC `fz:B` (el 3 (CONJUNCTS(MATCH_MP
        REGULAR_PROLONGATION_HOM_FACTS (ASSUME
         `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s)
                               (w2,r2)`)))))] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c0 = ring_0 (fb:C ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nz" MP_TAC THEN
    MP_TAC(ISPECL [`fb:C ring`; `(r1:B->C) fz`; `gg1:C`] FIELD_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`fb:C ring`; `(r2:B->C) fz`; `gg2:C`] FIELD_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r1:B->C) fz = ring_0 fb) /\ ~((r2:B->C) fz = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(c0 = ring_0 (fb:C ring))` THENL
     [UNDISCH_TAC `ring_mul fb ((r1:B->C) fz) gg1 = c0`;
      UNDISCH_TAC `ring_mul fb ((r2:B->C) fz) gg2 = c0`] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN
  DISCH_TAC THEN
  USE_THEN "gdv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                (y:C->bool)`)]) THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r1:B->C) fz`; `gg1:C`] CURVE_ORD_MUL);
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r2:B->C) fz`; `gg2:C`] CURVE_ORD_MUL)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `c0:C`] CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[I_THM]);;

(* ------------------------------------------------------------------------- *)
(* A function without pole on an annulus whose scaling has residues of       *)
(* order 0 at the two ends of the node has no zero on the annulus (law (B):  *)
(* the number of zeros is the sum of the two orders).                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_NO_ZEROS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt f c e.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     f IN ring_carrier l /\ ~(f = ring_0 l) /\ c IN ring_carrier k /\
     ring_mul l (h c) f IN w1 /\
     ~(r1(ring_mul l (h c) f) = ring_0 fb) /\
     ring_mul l (h c) f IN w2 /\
     ~(r2(ring_mul l (h c) f) = ring_0 fb) /\
     e < m /\
     curve_ord fb (xs e) (r1(ring_mul l (h c) f)) = &0 /\
     curve_ord fb (xt e) (r2(ring_mul l (h c) f)) = &0 /\
     (!P. P IN adom e ==> &0 <= curve_ord l P f)
     ==> !P. P IN adom e ==> curve_ord l P f = &0`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov fc f0 cc fw1 n1 fw2 n2 em o1 o2 pos" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MP_TAC(SPEC `f:B` (REWRITE_RULE[curve_has_principal_divisors]
     (el 3 ths)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  SUBGOAL_THEN
   `FINITE {P | P IN (adom:num->(B->bool)->bool) e /\
                ~(curve_ord l P (f:B) = &0)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (df:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "anp" (MP_TAC o SPECL [`e:num`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`e:num`; `f:B`; `c:A`; `c:A`;
    `{P | P IN (adom:num->(B->bool)->bool) e /\
          ~(curve_ord l P (f:B) = &0)}`] o
   MATCH_MP CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[INT_ADD_LID] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool. curve_ord l P (f:B)`;
    `{P | P IN (adom:num->(B->bool)->bool) e /\
          ~(curve_ord l P (f:B) = &0)}`] ISUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [USE_THEN "pos" (fun th -> SIMP_TAC[th]); MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For an admissible divisor d of degree 0 with glued principal gluing       *)
(* datum there are a nonzero f and the effective GOOD divisor de = div f +   *)
(* d + ez, whose reduction on chart i has the coefficient 1 at the places    *)
(* of u_i and 0 at the other places off the nodes, and the degree #u_i.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SECTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u1 u2 d ez.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2) (u1,u2) /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
     curve_divisor_degree (k,l) h d = &0 /\
     curve_cover_glue fb (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) d IN
     curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt)) /\
     curve_cover_good_divisor (dom1,dom2) ez /\
     curve_chart_reduction (dom1,pm1) ez = iterate frag_add u1 frag_of /\
     curve_chart_reduction (dom2,pm2) ez = iterate frag_add u2 frag_of /\
     curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h)
     ==> ?f de.
           f IN ring_carrier l /\ ~(f = ring_0 l) /\
           curve_cover_good_divisor (dom1,dom2) de /\
           (!P. curve_place (k,l) h P
                ==> dest_frag de P =
                    curve_ord l P f + dest_frag d P + dest_frag ez P) /\
           (!P. curve_place (k,l) h P ==> &0 <= dest_frag de P) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN nodes1)
                ==> dest_frag (curve_chart_reduction (dom1,pm1) de) y =
                    if y IN u1 then &1 else &0) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN nodes2)
                ==> dest_frag (curve_chart_reduction (dom2,pm2) de) y =
                    if y IN u2 then &1 else &0) /\
           curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
            (curve_chart_reduction (dom1,pm1) de) = &(CARD u1) /\
           curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
            (curve_chart_reduction (dom2,pm2) de) = &(CARD u2)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov gpos adm dd gp gz z1 z2 dz" THEN
  USE_THEN "adm" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_admissible] th) in
    LABEL_TAC "gd" (el 0 ths) THEN LABEL_TAC "rd1" (el 1 ths) THEN
    LABEL_TAC "rd2" (el 2 ths)) THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPECL
    [`d:(B->bool)frag`; `ez:(B->bool)frag`]
    (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      (REWRITE_RULE[RIGHT_FORALL_IMP_THM; GSYM CONJ_ASSOC]
        CURVE_COVER_SECTION_EXISTS)) th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B`
   (X_CHOOSE_THEN `df:(B->bool)frag` MP_TAC)) THEN
  INTRO_TAC "fc f0 dfc dfp eff" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `d:(B->bool)frag`; `ez:(B->bool)frag`; `f:B`;
    `df:(B->bool)frag`] CURVE_COVER_SECTION_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  INTRO_TAC "cc c0 fw1 fw2 n1 n2 dv1 dv2" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    ASSUME_TAC(el 0 ths)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 3 ths; el 4 ths; el 11 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    ASSUME_TAC(el 5 ths)) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    MAP_EVERY (fun c ->
      let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c) in
      ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 3 ths)) [c1; c2]) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "p1" (el 2 ths) THEN LABEL_TAC "p2" (el 3 ths)) THEN
  MAP_EVERY EXISTS_TAC
   [`f:B`; `frag_add df (frag_add d (ez:(B->bool)frag))`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fz = ring_mul l ((h:A->B) c) f` THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P fz = curve_ord l P f`
  (LABEL_TAC "ofz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "fz" THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `de = frag_add df (frag_add d (ez:(B->bool)frag))` THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> dest_frag de P =
             curve_ord l P f + dest_frag d P + dest_frag ez P) /\
    (!P. curve_place (k,l) (h:A->B) P ==> &0 <= dest_frag de P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dep") (LABEL_TAC "de0")) THENL
   [EXPAND_TAC "de" THEN REWRITE_TAC[DEST_FRAG_ADD] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> curve_place (k,l) (h:A->B) P /\
              dest_frag de P = curve_ord l P (f:B) /\
              &0 <= curve_ord l P f`
  (LABEL_TAC "anf") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "anp" (MP_TAC o SPECL [`e:num`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "gan" (fun th ->
      MP_TAC(SPECL [`d:(B->bool)frag`; `e:num`; `P:B->bool`] th) THEN
      MP_TAC(SPECL [`ez:(B->bool)frag`; `e:num`; `P:B->bool`] th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REMOVE_THEN "dep" (MP_TAC o SPEC `P:B->bool`) THEN
    REMOVE_THEN "de0" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> curve_ord l P (f:B) = &0`
  (LABEL_TAC "noz") THENL
   [X_GEN_TAC `e:num` THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (fun th ->
      free_in `nodes1:(C->bool)->bool` (concl th) &&
      free_in `xt:num->C->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e) /\
      curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xt:num->C->bool) e)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
      `d:(B->bool)frag`; `(xs:num->C->bool) e`]
     COMPONENT_CHART_REDUCTION_AT_NODE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
      `d:(B->bool)frag`; `(xt:num->C->bool) e`]
     COMPONENT_CHART_REDUCTION_AT_NODE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    USE_THEN "dv1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e)`))) THEN
    USE_THEN "dv2" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xt:num->C->bool) e)`))) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`; `f:B`; `c:A`; `e:num`]
     CURVE_COVER_ANNULUS_NO_ZEROS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "anf" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(e:num) < m`)
             (ASSUME `(Q:B->bool) IN (adom:num->(B->bool)->bool) e`))]);
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!P. P IN frag_support (de:(B->bool)frag)
          ==> P IN frag_support df \/ P IN dom1 \/ P IN dom2`
    (LABEL_TAC "sup") THENL
     [USE_THEN "gd" (MP_TAC o REWRITE_RULE[curve_cover_good_divisor]) THEN
      USE_THEN "gz" (MP_TAC o REWRITE_RULE[curve_cover_good_divisor]) THEN
      MP_TAC(ISPECL [`d:(B->bool)frag`; `ez:(B->bool)frag`]
        FRAG_SUPPORT_ADD) THEN
      MP_TAC(ISPECL [`df:(B->bool)frag`; `frag_add d (ez:(B->bool)frag)`]
        FRAG_SUPPORT_ADD) THEN
      ASM_REWRITE_TAC[SUBSET; IN_UNION] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[curve_cover_good_divisor; SUBSET; IN_UNION] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "sup" (MP_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN frag_support de`)) THEN
    MATCH_MP_TAC(TAUT `(a ==> c) ==> (a \/ c ==> c)`) THEN DISCH_TAC THEN
    USE_THEN "dfc" (MP_TAC o SPEC `P:B->bool` o
      REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "pl" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(P:B->bool) IN frag_support de` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    USE_THEN "anf" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(e:num) < m`)
           (ASSUME `(P:B->bool) IN (adom:num->(B->bool)->bool) e`))]) THEN
    USE_THEN "noz" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(e:num) < m`)
           (ASSUME `(P:B->bool) IN (adom:num->(B->bool)->bool) e`))]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P. P IN dom1
         ==> dest_frag de P =
             curve_ord l P (fz:B) + dest_frag d P + dest_frag ez P) /\
    (!P. P IN dom2
         ==> dest_frag de P =
             curve_ord l P (fz:B) + dest_frag d P + dest_frag ez P) /\
    (!P. P IN dom1 ==> dest_frag df P = curve_ord l P (fz:B)) /\
    (!P. P IN dom2 ==> dest_frag df P = curve_ord l P (fz:B))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
      `de:(B->bool)frag`; `d:(B->bool)frag`; `ez:(B->bool)frag`;
      `fz:B`; `y:C->bool`] COMPONENT_CHART_REDUCTION_ORD_RESIDUE_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF] THEN
    USE_THEN "dv1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  (y:C->bool)`))) THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
      `de:(B->bool)frag`; `d:(B->bool)frag`; `ez:(B->bool)frag`;
      `fz:B`; `y:C->bool`] COMPONENT_CHART_REDUCTION_ORD_RESIDUE_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF] THEN
    USE_THEN "dv2" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  (y:C->bool)`))) THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN EXPAND_TAC "de" THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_ADD; CURVE_DIVISOR_DEGREE_ADD] THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
      `df:(B->bool)frag`; `fz:B`] COMPONENT_CHART_REDUCTION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `isum nodes1 (\x. curve_ord fb x ((r1:B->C) fz)) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (x:C->bool)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `x:C->bool`]
       COMPONENT_CHART_REDUCTION_AT_NODE) THEN
      USE_THEN "dv1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (x:C->bool)`))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `u1:(C->bool)->bool`] CURVE_DIVISOR_DEGREE_ITERATE_SET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      USE_THEN "p1" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(w:C->bool) IN u1`)]);
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
      `df:(B->bool)frag`; `fz:B`] COMPONENT_CHART_REDUCTION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `isum nodes2 (\x. curve_ord fb x ((r2:B->C) fz)) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (x:C->bool)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `x:C->bool`]
       COMPONENT_CHART_REDUCTION_AT_NODE) THEN
      USE_THEN "dv2" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (x:C->bool)`))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `u2:(C->bool)->bool`] CURVE_DIVISOR_DEGREE_ITERATE_SET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      USE_THEN "p2" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(w:C->bool) IN u2`)]);
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* An admissible divisor dg that is the divisor of g0 is the divisor of a    *)
(* function gf that is integral on both charts and has the value 1 at a      *)
(* place R of the annulus of the node 0.                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NORMALIZED_FUNCTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt dg g0.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) dg /\
     g0 IN ring_carrier l /\ ~(g0 = ring_0 l) /\
     (!P. curve_place (k,l) h P ==> dest_frag dg P = curve_ord l P g0)
     ==> ?gf R. gf IN w1 /\ gf IN w2 /\ ~(gf = ring_0 l) /\
                (!P. curve_place (k,l) h P
                     ==> curve_ord l P gf = dest_frag dg P) /\
                R IN adom 0 /\ gf IN R /\
                curve_eval (k,l) h R gf = ring_1 k`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov adm gc g00 dgp" THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPECL [`dg:(B->bool)frag`; `g0:B`]
    (MATCH_MP CURVE_COVER_ADMISSIBLE_PRINCIPAL_SCALING th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  INTRO_TAC "cc c0 gw1 n1 gw2 n2 nod" THEN
  ABBREV_TAC `g1 = ring_mul l ((h:A->B) c) g0` THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 4 ths; el 5 ths] THEN
    LABEL_TAC "ub" (el 6 ths)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 4 ths; el 5 ths; el 6 ths; el 7 ths; el 8 ths;
      el 12 ths] THEN
    (let hs = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 5 ths)) in
     MAP_EVERY ASSUME_TAC [el 0 hs; el 3 hs; el 4 hs])) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 5 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    ASSUME_TAC(el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)))) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[curve_cover_admissible]) THEN
  SUBGOAL_THEN `(g1:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P g1 = dest_frag dg P`
  (LABEL_TAC "og1") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "g1" THEN
    USE_THEN "dgp" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPEC `0` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) 0`; `(t1:num->B) 0`; `(q:num->A) 0`]
     CURVE_ANNULUS_TWO_DEPTHS) THEN
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:B->bool` (X_CHOOSE_THEN `R':B->bool`
   (ASSUME_TAC o CONJUNCT1))) THEN
  REMOVE_THEN "ub" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!P. P IN (adom:num->(B->bool)->bool) 0
        ==> curve_place (k,l) (h:A->B) P /\ curve_ord l P (g1:B) = &0`
  (LABEL_TAC "a0") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "anp" (MP_TAC o SPECL [`0`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "og1" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    REMOVE_THEN "gan" (MP_TAC o
      SPECL [`dg:(B->bool)frag`; `0`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL [`0`; `g1:B`; `R:B->bool`] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_THEN(fun th ->
      USE_THEN "a0" (fun a -> REWRITE_TAC[MATCH_MP a th; INT_LE_REFL]));
    ALL_TAC] THEN
  ABBREV_TAC `bv = curve_eval (k,l) (h:A->B) R g1` THEN
  INTRO_TAC "bvv sb" THEN
  USE_THEN "nod" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `0 < m`) o
    SPEC `0`) THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `0 < m`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN `~((s:A->C) bv = ring_0 fb)` ASSUME_TAC THENL
   [REMOVE_THEN "sb" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) 0`; `(r1:B->C) g1`] CURVE_EVAL_NONZERO) THEN
    ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
    ALL_TAC] THEN
  REMOVE_THEN "sb" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `bv:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(bv:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "bv" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `bv:A`] FIELD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (bv:A) IN ring_carrier k /\ ~(ring_inv k bv = ring_0 k) /\
    ring_inv k bv IN v /\ ring_inv k (ring_inv k bv) IN v /\
    ring_mul k (ring_inv k bv) bv = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RING_INV_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `g1:B`; `ring_inv k (bv:A)`]
   REGULAR_PROLONGATION_UNIT_SCALING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `g1:B`; `ring_inv k (bv:A)`]
   REGULAR_PROLONGATION_UNIT_SCALING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gf = ring_mul l ((h:A->B) (ring_inv k bv)) g1` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY EXISTS_TAC [`gf:B`; `R:B->bool`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "a0" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(R:B->bool) IN (adom:num->(B->bool)->bool) 0`)) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((r1:B->C) (ring_0 l) = ring_0 fb)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "gf" THEN
    USE_THEN "og1" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g1:B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
  (SUBGOAL_THEN `(h:A->B) (ring_inv k bv) IN R` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THENL
   [EXPAND_TAC "gf" THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
      `(h:A->B) (ring_inv k bv)`; `g1:B`] CURVE_EVAL_MUL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `ring_inv k (bv:A)`]
     CURVE_EVAL_CONST) THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) R = 1` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The simple pole step in divisor form on one chart: gf has the divisor n   *)
(* (de - ez) on the chart, where ez is the sum of the lifts lf y of the      *)
(* places y of u and de is effective with a reduction that is 1 on u and 0   *)
(* at the other places off the nodes. Then the residue of a scaling of gf    *)
(* - 1 has at most simple poles at the places of u and no other pole off     *)
(* the nodes.                                                                *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_SIMPLE_POLE_DIVISOR = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r dom nodes pm u
    (lf:(C->bool)->(B->bool)) (de:(B->bool)frag) ez n gf ce.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        (!y. y IN u ==> lf y IN dom /\ pm (lf y) = y) /\
        (!P. P IN dom
             ==> dest_frag ez P = if P IN IMAGE lf u then &1 else &0) /\
        (!P. P IN dom ==> &0 <= dest_frag de P) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
             ~(y IN nodes)
             ==> dest_frag (curve_chart_reduction (dom,pm) de) y =
                 if y IN u then &1 else &0) /\
        ~(ring_of_num fb n = ring_0 fb) /\
        gf IN w /\ ~(gf = ring_0 l) /\
        (!P. P IN dom
             ==> curve_ord l P gf =
                 &n * (dest_frag de P - dest_frag ez P)) /\
        ce IN ring_carrier k /\
        ring_mul l (h ce) (ring_sub l gf (ring_1 l)) IN w /\
        ~(r(ring_mul l (h ce) (ring_sub l gf (ring_1 l))) = ring_0 fb)
        ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN nodes)
                ==> &0 <= curve_ord fb y
                           (r(ring_mul l (h ce) (ring_sub l gf (ring_1 l)))) +
                          (if y IN u then &1 else &0)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub ch dsc pd deg ff fef kb lift ezf de0 fib nn gw
             g0 og cek ew re" THEN
  X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "dpl" (el 1 ths) THEN
    ASSUME_TAC(el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
      (el 0 ths))))) THEN
  SUBGOAL_THEN `(gf:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN dom /\ curve_ord l P (gf:B) = &0
        ==> &0 <= curve_ord l P
                   (ring_mul l ((h:A->B) ce) (ring_sub l gf (ring_1 l)))`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "dpl" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN dom`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
      `ring_mul l ((h:A->B) ce) (ring_sub l gf (ring_1 l))`]
     CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(y:C->bool) IN u` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "fib" (MP_TAC o SPEC `y:C->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[INT_ADD_RID] THEN
    MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `de:(B->bool)frag`; `y:C->bool`] CURVE_CHART_REDUCTION_FIBRE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dez") THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`;
      `ring_mul l ((h:A->B) ce) (ring_sub l gf (ring_1 l))`; `y:C->bool`]
     COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "og" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom`)]) THEN
    USE_THEN "dez" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(P:B->bool) IN dom`)
           (ASSUME `(pm:(B->bool)->(C->bool)) P = y`))]) THEN
    USE_THEN "ezf" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom`)]) THEN
    SUBGOAL_THEN `~((P:B->bool) IN IMAGE (lf:(C->bool)->(B->bool)) u)`
     (fun th -> REWRITE_TAC[th] THEN INT_ARITH_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':C->bool`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    USE_THEN "lift" (MP_TAC o C MATCH_MP (ASSUME `(y':C->bool) IN u`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `~((y:C->bool) IN u)` THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
    `de:(B->bool)frag`; `y:C->bool`] CURVE_CHART_REDUCTION_FIBRE_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Q':B->bool` MP_TAC) THEN
  INTRO_TAC "q'd q'y deq deo" THEN
  USE_THEN "lift" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(y:C->bool) IN u`)) THEN
  ABBREV_TAC `Q = (lf:(C->bool)->(B->bool)) y` THEN
  SUBGOAL_THEN
   `!P. P IN dom /\ (pm:(B->bool)->(C->bool)) P = y
        ==> dest_frag (ez:(B->bool)frag) P = if P = Q then &1 else &0`
  (LABEL_TAC "ezq") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "ezf" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom`)]) THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y':C->bool`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      USE_THEN "lift" (MP_TAC o C MATCH_MP
       (ASSUME `(y':C->bool) IN u`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `y:C->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `Q':B->bool = Q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= x ==> &0 <= (x:int) + &1`) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`;
      `ring_mul l ((h:A->B) ce) (ring_sub l gf (ring_1 l))`; `y:C->bool`]
     COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "og" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom`)]) THEN
    USE_THEN "ezq" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(P:B->bool) IN dom`)
           (ASSUME `(pm:(B->bool)->(C->bool)) P = y`))]) THEN
    ASM_CASES_TAC `P:B->bool = Q` THENL
     [ASM_REWRITE_TAC[INT_SUB_REFL; INT_MUL_RZERO];
      USE_THEN "deo" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(P:B->bool) IN dom`)
         (CONJ (ASSUME `(pm:(B->bool)->(C->bool)) P = y`)
               (ASSUME `~(P:B->bool = Q)`)))]) THEN
      ASM_REWRITE_TAC[INT_SUB_REFL; INT_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Q:B->bool = Q')` ASSUME_TAC THENL
   [UNDISCH_TAC `~(Q':B->bool = Q)` THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
    `n:num`; `gf:B`; `Q:B->bool`; `Q':B->bool`; `ce:A`]
   COMPONENT_CHART_SIMPLE_POLE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "og" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(Q:B->bool) IN dom`)]) THEN
    USE_THEN "ezq" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(Q:B->bool) IN dom`)
           (ASSUME `(pm:(B->bool)->(C->bool)) Q = y`))]) THEN
    USE_THEN "deo" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(Q:B->bool) IN dom`)
       (CONJ (ASSUME `(pm:(B->bool)->(C->bool)) Q = y`)
             (ASSUME `~(Q:B->bool = Q')`)))]) THEN
    INT_ARITH_TAC;
    USE_THEN "og" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(Q':B->bool) IN dom`)]) THEN
    USE_THEN "ezq" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(Q':B->bool) IN dom`)
           (ASSUME `(pm:(B->bool)->(C->bool)) Q' = y`))]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "og" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom`)]) THEN
    USE_THEN "ezq" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(P:B->bool) IN dom`)
           (ASSUME `(pm:(B->bool)->(C->bool)) P = y`))]) THEN
    USE_THEN "deo" (fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(P:B->bool) IN dom`)
       (CONJ (ASSUME `(pm:(B->bool)->(C->bool)) P = y`)
             (ASSUME `~(P:B->bool = Q')`)))]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A function gf that is integral on both charts, has the divisor n (de -    *)
(* ez) (de effective and good with the reductions of ez off the nodes, ez    *)
(* the divisor of the lifts) and the value 1 at a place R of the annulus     *)
(* of the node 0, is 1, provided n is not 0 in the residue field.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FUNCTION_ONE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u1 u2
    (lf1:(C->bool)->(B->bool)) (lf2:(C->bool)->(B->bool)) ez de n gf R.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2) (u1,u2) /\
     (!y. y IN u1 ==> lf1 y IN dom1 /\ pm1 (lf1 y) = y) /\
     (!y. y IN u2 ==> lf2 y IN dom2 /\ pm2 (lf2 y) = y) /\
     curve_cover_good_divisor (dom1,dom2) ez /\
     (!P. P IN dom1
          ==> dest_frag ez P = if P IN IMAGE lf1 u1 then &1 else &0) /\
     (!P. P IN dom2
          ==> dest_frag ez P = if P IN IMAGE lf2 u2 then &1 else &0) /\
     curve_cover_good_divisor (dom1,dom2) de /\
     (!P. curve_place (k,l) h P ==> &0 <= dest_frag de P) /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
          ~(y IN nodes1)
          ==> dest_frag (curve_chart_reduction (dom1,pm1) de) y =
              if y IN u1 then &1 else &0) /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
          ~(y IN nodes2)
          ==> dest_frag (curve_chart_reduction (dom2,pm2) de) y =
              if y IN u2 then &1 else &0) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     gf IN w1 /\ gf IN w2 /\ ~(gf = ring_0 l) /\
     (!P. curve_place (k,l) h P
          ==> curve_ord l P gf = &n * (dest_frag de P - dest_frag ez P)) /\
     R IN adom 0 /\ gf IN R /\ curve_eval (k,l) h R gf = ring_1 k
     ==> gf = ring_1 l`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov gpos l1 l2 gz ez1 ez2 gde de0 fb1 fb2 nn gw1 gw2 g0 og
             ra gr ev" THEN
  ASM_CASES_TAC `gf = ring_1 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 4 ths; el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 2 ths; el 3 ths; el 4 ths; el 5 ths; el 6 ths;
      el 7 ths; el 8 ths; el 10 ths] THEN
    (let h1 = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 5 ths))
     and h2 = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 6 ths)) in
     MAP_EVERY ASSUME_TAC [el 0 h1; el 3 h1; el 3 h2])) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISCS) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 5 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)
    and i2 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2) in
    LABEL_TAC "dp1" (el 1 i1) THEN LABEL_TAC "dp2" (el 1 i2) THEN
    ASSUME_TAC(el 3 i1) THEN ASSUME_TAC(el 3 i2)) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  SUBGOAL_THEN `(gf:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `gm1 = ring_sub l (gf:B) (ring_1 l)` THEN
  SUBGOAL_THEN `(gm1:B) IN ring_carrier l /\ ~(gm1 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gm1" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `w2:B->bool`;
    `r2:B->C`; `gm1:B`]
   REGULAR_PROLONGATIONS_EXISTS_SCALE_IN_RESIDUE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ce:A` MP_TAC) THEN
  INTRO_TAC "cek ce0 ew1 ew2 nz" THEN
  ABBREV_TAC `eps = ring_mul l ((h:A->B) ce) gm1` THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> &0 <= curve_ord l P (eps:B)`
  (LABEL_TAC "ann") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "anp" (STRIP_ASSUME_TAC o C MATCH_MP
     (CONJ (ASSUME `(e:num) < m`)
           (ASSUME `(P:B->bool) IN (adom:num->(B->bool)->bool) e`)) o
     SPECL [`e:num`; `P:B->bool`]) THEN
    USE_THEN "gan" (fun th ->
      ASSUME_TAC(MATCH_MP
       (SPECL [`de:(B->bool)frag`; `e:num`; `P:B->bool`] th)
       (CONJ (ASSUME `curve_cover_good_divisor
                       ((dom1:(B->bool)->bool),dom2) de`)
         (CONJ (ASSUME `(e:num) < m`)
           (ASSUME `(P:B->bool) IN (adom:num->(B->bool)->bool) e`)))) THEN
      ASSUME_TAC(MATCH_MP
       (SPECL [`ez:(B->bool)frag`; `e:num`; `P:B->bool`] th)
       (CONJ (ASSUME `curve_cover_good_divisor
                       ((dom1:(B->bool)->bool),dom2) ez`)
         (CONJ (ASSUME `(e:num) < m`)
           (ASSUME `(P:B->bool) IN (adom:num->(B->bool)->bool) e`))))) THEN
    USE_THEN "og" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    ASM_REWRITE_TAC[INT_SUB_REFL; INT_MUL_RZERO] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `eps:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "eps" THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "gm1" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(~((r1:B->C) eps = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             ~(y IN nodes1)
             ==> &0 <= curve_ord fb y (r1 eps) +
                       curve_ord fb y (ring_1 fb) +
                       (if y IN u1 then &1 else &0)) /\
    (~((r2:B->C) eps = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             ~(y IN nodes2)
             ==> &0 <= curve_ord fb y (r2 eps) +
                       curve_ord fb y (ring_1 fb) +
                       (if y IN u2 then &1 else &0))`
  (CONJUNCTS_THEN2 (LABEL_TAC "o1") (LABEL_TAC "o2")) THENL
   [CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`] CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ADD_LID] THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
        `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
        `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
        `pm1:(B->bool)->(C->bool)`; `u1:(C->bool)->bool`;
        `lf1:(C->bool)->(B->bool)`; `de:(B->bool)frag`;
        `ez:(B->bool)frag`; `n:num`; `gf:B`; `ce:A`]
       COMPONENT_CHART_SIMPLE_POLE_DIVISOR) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
         [USE_THEN "de0" MATCH_MP_TAC; USE_THEN "og" MATCH_MP_TAC] THEN
        USE_THEN "dp1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
        `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`;
        `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
        `pm2:(B->bool)->(C->bool)`; `u2:(C->bool)->bool`;
        `lf2:(C->bool)->(B->bool)`; `de:(B->bool)frag`;
        `ez:(B->bool)frag`; `n:num`; `gf:B`; `ce:A`]
       COMPONENT_CHART_SIMPLE_POLE_DIVISOR) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
         [USE_THEN "de0" MATCH_MP_TAC; USE_THEN "og" MATCH_MP_TAC] THEN
        USE_THEN "dp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_ord fb ((xs:num->C->bool) e) (ring_1 fb) = &0 /\
            curve_ord fb ((xt:num->C->bool) e) (ring_1 fb) = &0 /\
            curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                       (xs e) (ring_1 fb) =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (xt e) (ring_1 fb)`
  (LABEL_TAC "gl1") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (fun th ->
      free_in `nodes1:(C->bool)->bool` (concl th) &&
      free_in `xt:num->C->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e) /\
      curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xt:num->C->bool) e)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun w ->
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; w] CURVE_ORD_1) THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; w] CURVE_EVAL_1))
     [`(xs:num->C->bool) e`; `(xt:num->C->bool) e`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 fb = ring_0 (fb:C ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:B->C) eps IN ring_carrier fb /\ (r2:B->C) eps IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `eps:B`; `ring_1 (fb:C ring)`;
    `ring_1 (fb:C ring)`] CURVE_COVER_RESIDUES_CONSTANT) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  REWRITE_TAC
   [MATCH_MP RING_MUL_RID (ASSUME `(r1:B->C) eps IN ring_carrier fb`);
    MATCH_MP RING_MUL_RID (ASSUME `(r2:B->C) eps IN ring_carrier fb`)] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(c0 = ring_0 (fb:C ring))` ASSUME_TAC THENL
   [REMOVE_THEN "nz" MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL [`0`; `eps:B`; `R:B->bool`] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_EVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ev1") (LABEL_TAC "ev2"))] THEN
  USE_THEN "anp" (STRIP_ASSUME_TAC o C MATCH_MP
   (CONJ (ASSUME `0 < m`)
         (ASSUME `(R:B->bool) IN (adom:num->(B->bool)->bool) 0`)) o
   SPECL [`0`; `R:B->bool`]) THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) R = 1` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R eps = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `gf:B`;
      `ring_1 k:A`] CURVE_EVAL_EQ_CONST) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `ce:A`; `gm1:B`]
     CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(eps:B) IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(eps = ring_0 (l:B ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `curve_ord l R (ring_0 l) = curve_ord l R (gm1:B)` THEN
      REWRITE_TAC[CURVE_ORD_0] THEN
      UNDISCH_TAC `&0 < curve_ord l R (gm1:B)` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `eps:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `&0 < curve_ord l R (gm1:B)` THEN INT_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `eps:B`]
      CURVE_EVAL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l R (gm1:B)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
               ((xs:num->C->bool) 0) (c0:C) = c0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) 0`; `c0:C`] CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC(ASSUME
     `!x. x IN nodes1
          ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                          x`) THEN
    UNDISCH_TAC
     `!e. e < m ==> (xs:num->C->bool) e IN nodes1 /\
                    (xt:num->C->bool) e IN nodes2` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ev1" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0 k:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "ev2" MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Divisor form: an admissible divisor d with glued principal gluing datum   *)
(* and with n d principal, n not 0 in the residue field, is principal.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORSION_PRINCIPAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
     curve_cover_glue fb (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) d IN
     curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt)) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     frag_cmul (&n) d IN curve_principal_divisors (k,l) h
     ==> d IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov adm gp nn np" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 3 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    ASSUME_TAC(el 0 ths)) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num fb 0 = ring_0 (fb:C ring))` THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) d = &0`
  (LABEL_TAC "dd") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `frag_cmul (&n) (d:(B->bool)frag)`]
     CURVE_PRINCIPAL_DIVISOR_DEGREE) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o
    MATCH_MP CURVE_COVER_GENERAL_POSITION_DIVISOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(C->bool)->bool`
   (X_CHOOSE_THEN `u2:(C->bool)->bool`
     (X_CHOOSE_THEN `lf1:(C->bool)->(B->bool)`
       (X_CHOOSE_THEN `lf2:(C->bool)->(B->bool)`
         (X_CHOOSE_THEN `ez:(B->bool)frag` MP_TAC))))) THEN
  INTRO_TAC "gpos l1 l2 ezc gz ez0 ez1 ez2 z1 z2 dz" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `d:(B->bool)frag`; `ez:(B->bool)frag`]
   CURVE_COVER_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B`
   (X_CHOOSE_THEN `de:(B->bool)frag` MP_TAC)) THEN
  INTRO_TAC "fc f0 gde dep de0 fb1 fb2 dg1 dg2" THEN
  USE_THEN "np" (MP_TAC o CONJUNCT2 o REWRITE_RULE
   [curve_principal_divisors; IN_ELIM_THM; DEST_FRAG_CMUL]) THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:B` MP_TAC) THEN INTRO_TAC "hc h0 hd" THEN
  SUBGOAL_THEN
   `ring_pow l (f:B) n IN ring_carrier l /\ ~(ring_pow l f n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `g0 = ring_mul l hh (ring_pow l (f:B) n)` THEN
  SUBGOAL_THEN `(g0:B) IN ring_carrier l /\ ~(g0 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g0" THEN ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag (frag_cmul (&n) (frag_sub de ez)) P =
            curve_ord l P (g0:B)`
  (LABEL_TAC "dgp") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_SUB] THEN
    USE_THEN "dep" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `hh:B`;
      `ring_pow l (f:B) n`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`; `n:num`]
     CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "hd" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     (iterate frag_add u1 frag_of) = &(CARD u1) /\
    curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     (iterate frag_add u2 frag_of) = &(CARD u2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "gpos" (fun th ->
      let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
      MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths] THEN
      LABEL_TAC "p1" (el 2 ths) THEN LABEL_TAC "p2" (el 3 ths)) THEN
    CONJ_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THENL
     [USE_THEN "p1" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(w:C->bool) IN u1`)]);
      USE_THEN "p2" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(w:C->bool) IN u2`)])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible v ((fb:C ring),(s:A->C)) (dom1,pm1) (dom2,pm2)
      (frag_cmul (&n) (frag_sub de (ez:(B->bool)frag)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_cover_admissible; CURVE_CHART_REDUCTION_CMUL;
                CURVE_CHART_REDUCTION_SUB; CURVE_DIVISOR_DEGREE_CMUL;
                CURVE_DIVISOR_DEGREE_SUB] THEN
    ASM_REWRITE_TAC[INT_SUB_REFL; INT_MUL_RZERO] THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_CMUL THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `frag_cmul (&n) (frag_sub de (ez:(B->bool)frag))`; `g0:B`]
   CURVE_COVER_NORMALIZED_FUNCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` (X_CHOOSE_THEN `R:B->bool` MP_TAC)) THEN
  REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_SUB] THEN
  INTRO_TAC "gw1 gw2 g0n og ra gr ev" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `lf1:(C->bool)->(B->bool)`;
    `lf2:(C->bool)->(B->bool)`; `ez:(B->bool)frag`; `de:(B->bool)frag`;
    `n:num`; `gf:B`; `R:B->bool`] CURVE_COVER_FUNCTION_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag d P = curve_ord l P (ring_inv l (f:B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "og" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "dep" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[INT_ARITH `(a + b + c) - c:int = a + b`; INT_ENTIRE;
                INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    USE_THEN "adm" (ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[curve_cover_admissible]);
    EXISTS_TAC `ring_inv l (f:B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* An admissible divisor has degree 0: the good classes lie in Pic0.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_DEGREE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
     ==> curve_divisor_degree (k,l) h d = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov adm" THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o
    REWRITE_RULE[curve_cover_admissible; curve_chart_reduction]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    ASSUME_TAC(el 0 ths)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 4 ths; el 8 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)
    and i2 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2) in
    LABEL_TAC "dp1" (el 1 i1) THEN
    ASSUME_TAC(el 4 i1) THEN ASSUME_TAC(el 4 i2)) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  SUBGOAL_THEN `!P:B->bool. P IN dom1 ==> ~(P IN dom2)` ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "dp1" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN dom1`)) THEN
    REMOVE_THEN "pl" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `subfield_generated fb (IMAGE (s:A->C) v)`;
    `fb:C ring`; `h:A->B`; `I:C->C`; `pm1:(B->bool)->(C->bool)`;
    `pm2:(B->bool)->(C->bool)`; `\P:B->bool. P IN dom1`;
    `\P:B->bool. P IN dom2`; `d:(B->bool)frag`]
   CURVE_DIVISOR_DEGREE_SPLIT_FILTER) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[INT_ADD_LID] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `curve_cover_good_divisor ((dom1:(B->bool)->bool),dom2) d`
    THEN REWRITE_TAC[curve_cover_good_divisor; SUBSET; IN_UNION];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Class form: a good class x with x^n = 1 in Pic0, n not 0 in the residue   *)
(* field, and with trivial specialization in the glued Pic0 of the residue   *)
(* curve, is trivial.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_TORSION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt x n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x /\
     ~(ring_of_num fb n = ring_0 fb) /\
     group_pow (curve_pic0 (k,l) h) x n = group_id (curve_pic0 (k,l) h) /\
     curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) x =
     group_id (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                (curve_cover_nodes m (xs,xt)))
     ==> x = group_id (curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov gc nn pw sp" THEN
  USE_THEN "gc" (MP_TAC o REWRITE_RULE[curve_cover_good_class]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "adm") SUBST_ALL_TAC)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 8 ths]) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o MATCH_MP CURVE_COVER_NODES_PLACES) THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
    ASSUME_TAC(MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ th a)) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE
     [curve_glued_admissible; IN_ELIM_THM]
     (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th) a))))) THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[curve_cover_admissible]) THEN
  SUBGOAL_THEN
   `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (d:(B->bool)frag) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`; `n:num`]
     CURVE_PIC0_POW_EQ_ID_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM; DEST_FRAG_CMUL] THEN
    CONJ_TAC THENL
     [USE_THEN "cov" (fun th -> MATCH_MP_TAC
       (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
      MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_CMUL THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `f:B` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt)) INTER
     curve_glued_admissible (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt))) subgroup_of
    curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I
      (curve_cover_nodes m (xs,xt))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[cgp_admissible_subgroup] THEN
    MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_glue fb (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt)) (d:(B->bool)frag) IN
    curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (curve_cover_nodes m (xs,xt))`
  ASSUME_TAC THENL
   [REMOVE_THEN "sp" MP_TAC THEN
    USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
      REWRITE_TAC[MATCH_MP (MATCH_MP CURVE_COVER_SP th) a])) THEN
    REWRITE_TAC[curve_glued_pic0] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; cgp_principal_admissible_subgroup] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; IN_INTER] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `d:(B->bool)frag`; `n:num`]
   CURVE_COVER_TORSION_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_PIC0_EQ_ID) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_sp_saved_interface;;
type_invention_error := mg_cover_sp_saved_tie;;
