(* ========================================================================= *)
(* Every class of order p^e of Pic0 of the Igusa curve is the Kummer         *)
(* residue of a good class of J_1(M) (the statement (YL) of the dictionary   *)
(* of the geometry at q).                                                    *)
(*                                                                           *)
(* G6D_GAUSS_Q_BASE_FACTS: the parts of a base at q that the proofs use.     *)
(* G6D_PRIME_POWER_UNIT: p^e is a unit of the ring of a base at q, for a     *)
(* prime p other than q.                                                     *)
(* VALUATION_UNIT_ONE_PLUS_NONUNIT, VALUATION_UNIT_FACTOR: units of a        *)
(* valuation ring (1 plus a nonunit; a factor of a unit by a unit).          *)
(* G6D_X1_GAUSS_RESIDUE_FACTS: on the Gauss ring of the function field of    *)
(* X_1(M) the residue is a ring homomorphism with kernel the nonunits.       *)
(* G6D_YL_VERTICAL: the function u with u g1 a unit of the special fibre     *)
(* is a unit at every vertical valuation and trivial at the vertical         *)
(* valuations other than the Gauss ring (ct = u g1, ps = 1).                 *)
(* G6D_YL_RESIDUE_CONST: the residue at the Gauss ring of a function of the  *)
(* special fibre is a constant, where the residues lie in the function       *)
(* field of the Igusa curve.                                                 *)
(* PIC0_KUMMER_REP_CONST_MUL: a constant multiple of a Kummer function of a  *)
(* class is a Kummer function of that class.                                 *)
(* G6_YL: the statement.                                                     *)
(*                                                                           *)
(* The file rests on the bundle statement G6_S3 of FLT/mg_g6_s3.ml.          *)
(* ========================================================================= *)

let mg_g6_dict_yl_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_yldata.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_dict_glue.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_kr.ml";;
type_invention_error := false;;
needs "FLT/mg_lift_bundle7.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_ig.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_s3.ml";;
type_invention_error := mg_g6_dict_yl_saved_tie;;

let mg_g6_dict_yl_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("g6d_ld",`:((1->num)->D)#((1->num)->D)->bool`);;

(* ========================================================================= *)
(* Section 1. Bases at q.                                                    *)
(* ========================================================================= *)

let G6D_GAUSS_Q_BASE_FACTS = prove
 (`!(k:A ring) (w:A->bool) (kf:C ring) (pr:A->C) q.
        gauss_q_base q (k,w) (kf,pr)
        ==> field k /\ valuation_subring k w /\ w subring_of k /\
            valuation_residue_map (k,w) (kf,pr) /\ field kf /\
            ring_carrier (subring_generated k w) = w /\
            (!n. ring_of_num k n IN w) /\
            (!n. pr (ring_of_num k n) = ring_of_num kf n) /\
            ring_of_num k q IN valuation_nonunits k w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gauss_q_base; gauss_base] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) w) = w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) w`; `n:num`]
      RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_1 (k:A ring)` THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_OF_NUM]]);;

let G6D_PRIME_POWER_UNIT = prove
 (`!(k:A ring) (w:A->bool) (kf:C ring) (pr:A->C) p q e.
        gauss_q_base q (k,w) (kf,pr) /\ prime p /\ prime q /\ ~(p = q)
        ==> ring_unit (subring_generated k w)
                      (ring_of_num (subring_generated k w) (p EXP e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_GAUSS_Q_BASE_FACTS) THEN
  FIRST_ASSUM(LABEL_TAC "ker" o last o CONJUNCTS o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `ring_of_num (k:A ring) (p EXP e)`]
    RING_UNIT_SUBRING_OF_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num (k:A ring) (p EXP e) IN valuation_nonunits k w)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "ker" (MP_TAC o SPEC `ring_of_num (k:A ring) (p EXP e)`) THEN
    REMOVE_THEN "ker" (MP_TAC o SPEC `ring_of_num (k:A ring) q`) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_char (kf:C ring) = 1` MP_TAC THENL
     [MP_TAC(SPECL [`p:num`; `q:num`; `e:num`] COPRIME_LEXP) THEN
      ASM_SIMP_TAC[DISTINCT_PRIME_COPRIME] THEN REWRITE_TAC[coprime] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_CHAR_EQ_1] THEN
      ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `ring_of_num (k:A ring) (p EXP e)` o el 6 o
    CONJUNCTS o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Section 2. Units of a valuation ring.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element that is 1 modulo the nonunits is a unit.                       *)
(* ------------------------------------------------------------------------- *)

let VALUATION_UNIT_ONE_PLUS_NONUNIT = prove
 (`!(f:A ring) v x.
        valuation_subring f v /\ x IN ring_carrier f /\
        ring_sub f x (ring_1 f) IN valuation_nonunits f v
        ==> x IN v /\ ~(x = ring_0 f) /\ ring_inv f x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `ring_sub f (x:A) (ring_1 f) IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_nonunits (f:A ring) v SUBSET v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add f (ring_sub f (x:A) (ring_1 f)) (ring_1 f) IN v`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (r:A ring) (ring_sub r x (ring_1 r)) (ring_1 r) = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `v:A->bool`; `x:A`; `ring_1 (f:A ring)`;
    `ring_neg f (ring_1 f):A`; `ring_sub f (x:A) (ring_1 f)`]
    VALUATION_UNIT_MOD_NONUNIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (r:A ring) (ring_mul r x (ring_1 r))
        (ring_mul r (ring_sub r x (ring_1 r)) (ring_neg r (ring_1 r))) =
      ring_1 r`) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If u y and y are units of a valuation ring, so is u.                      *)
(* ------------------------------------------------------------------------- *)

let VALUATION_UNIT_FACTOR = prove
 (`!(f:A ring) v u y.
        valuation_subring f v /\ u IN ring_carrier f /\
        y IN v /\ ~(y = ring_0 f) /\ ring_inv f y IN v /\
        ring_mul f u y IN v /\ ~(ring_mul f u y = ring_0 f) /\
        ring_inv f (ring_mul f u y) IN v
        ==> ~(u = ring_0 f) /\ u IN v /\ ring_inv f u IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier f` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_mul f (ring_0 f) (y:A) = ring_0 f)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul f (ring_mul f (u:A) y) (ring_inv f y) IN v`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                 RING_MUL_RID];
    SUBGOAL_THEN
     `ring_mul f (ring_inv f (ring_mul f (u:A) y)) y IN v`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_INV_MUL; GSYM RING_MUL_ASSOC; RING_INV;
                 FIELD_MUL_LINV; RING_MUL_RID]]);;

(* ========================================================================= *)
(* Section 3. The Gauss ring of the function field of X_1(M).                *)
(* ========================================================================= *)

let G6D_X1_GAUSS_RESIDUE_FACTS = prove
 (`!(k:A ring) w (kf:C ring) pr (gq:real->A) M.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr)
        ==> ring_homomorphism
             (subring_generated (x1_function_field_bar k gq M)
               (laurent_gauss_ring (k,w) (x1_function_field_bar k gq M)),
              laurent_field kf)
             (laurent_gauss_residue (k,w) (kf,pr)) /\
            (!z. z IN laurent_gauss_ring (k,w) (x1_function_field_bar k gq M)
                 ==> (z IN valuation_nonunits (x1_function_field_bar k gq M)
                            (laurent_gauss_ring (k,w)
                              (x1_function_field_bar k gq M)) <=>
                      laurent_gauss_residue (k,w) (kf,pr) z =
                      ring_0(laurent_field kf)))`,
  REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
      LAURENT_GAUSS_RING_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* Section 4. The Kummer function at the vertical valuations.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On the two-chart model of X_1(M) over a base (k,w) at q: let u g1 be a    *)
(* unit of chart 1 modulo q that agrees modulo q on the overlap with a       *)
(* function of chart 2, g1 a unit of the Gauss ring W0 (its residue is       *)
(* invertible) and g1 = 1 modulo the nonunits of every other vertical        *)
(* valuation. Then u is a unit of every vertical valuation, and at those     *)
(* other than W0 it is ct = u g1 modulo the nonunits (ps = 1), ct a root     *)
(* modulo the nonunits of a polynomial over w with a unit coefficient.       *)
(* ------------------------------------------------------------------------- *)

let G6D_YL_VERTICAL = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M a12 n
    u g1 b c u' g2 z gb.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         let a1 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         and a2 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k)
                     {ring_inv fk jf})
         and w0 = laurent_gauss_ring (k,w) fk
         and pq = laurent_const k (ring_of_num k q) in
         lift_datum (rr,fk) (laurent_const k) (ring_of_num k q)
           (jf,ring_inv fk jf) (a1,a2,a12) /\
         u IN ring_carrier fk /\ g1 IN ring_carrier fk /\
         ring_mul fk u g1 IN a1 /\ b IN a1 /\ c IN a1 /\
         ring_add fk (ring_mul fk (ring_mul fk u g1) b) (ring_mul fk pq c) =
         ring_1 fk /\
         ring_mul fk u' g2 IN a2 /\ z IN a12 /\
         ring_sub fk (ring_mul fk u g1) (ring_mul fk u' g2) =
         ring_mul fk pq z /\
         g1 IN w0 /\ gb IN ring_carrier (laurent_field kf) /\
         ring_mul (laurent_field kf)
           (laurent_gauss_residue (k,w) (kf,pr) g1) gb =
         ring_1 (laurent_field kf) /\
         (!vw. vertical_valuation (k,w) fk jf vw /\ ~(vw = w0)
               ==> ring_sub fk g1 (ring_1 fk) IN valuation_nonunits fk vw)
         ==> ~(u = ring_0 fk) /\ u IN w0 /\ ring_inv fk u IN w0 /\
             vertical_kummer_trivial n (k,w) fk jf u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_GAUSS_Q_BASE_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `h:real->A`; `M:num`]
    G6D_X1_GAUSS_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `h:real->A`; `\x:A. x`; `M:num`]
    G6D_X1_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID];
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
      CONJUNCT1)] THEN
  ABBREV_TAC `fk = x1_function_field_bar (k:A ring) h M` THEN
  ABBREV_TAC
   `a1 = ring_carrier
          (two_chart_chart_alg (subring_generated (k:A ring) w,
                                fk:g6d_la ring)
            (laurent_const k) {modular_jq k})` THEN
  ABBREV_TAC
   `a2 = ring_carrier
          (two_chart_chart_alg (subring_generated (k:A ring) w,
                                fk:g6d_la ring)
            (laurent_const k) {ring_inv fk (modular_jq k)})` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) (fk:g6d_la ring)` THEN
  ABBREV_TAC `pq = laurent_const (k:A ring) (ring_of_num k q)` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rhom") (LABEL_TAC "rker")) THEN
  DISCH_THEN(LABEL_TAC "v0") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dat") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eq1") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eq2")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "eq3")
          (LABEL_TAC "oth")))))))))))))) THEN
  SUBGOAL_THEN
   `!vw. vertical_valuation (k:A ring,w) fk (modular_jq k) vw
         ==> valuation_subring fk vw /\
             (!x. x IN a1 ==> x IN vw) /\
             (pq:g6d_la) IN valuation_nonunits fk vw /\
             ~(u = ring_0 fk) /\ u IN vw /\ ring_inv fk u IN vw`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `vw:g6d_la->bool` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [vertical_valuation] th)) THEN
    MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
     [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `q:num`; `M:num`; `vw:g6d_la->bool`] S3B_VERT_CHARTS)) THEN
    ASM_REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(pq:g6d_la) IN valuation_nonunits fk vw` ASSUME_TAC THENL
     [EXPAND_TAC "pq" THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`fk:g6d_la ring`; `vw:g6d_la->bool`; `ring_mul fk (u:g6d_la) g1`;
      `b:g6d_la`; `c:g6d_la`; `pq:g6d_la`] VALUATION_UNIT_MOD_NONUNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(g1:g6d_la) IN vw /\ ~(g1 = ring_0 fk) /\ ring_inv fk g1 IN vw`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `vw:g6d_la->bool = w0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `~((g1:g6d_la) IN valuation_nonunits fk w0)`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[] THEN
          DISCH_THEN(fun th ->
            USE_THEN "eq3" (MP_TAC o REWRITE_RULE[th])) THEN
          ASM_SIMP_TAC[RING_MUL_LZERO] THEN
          MP_TAC(ISPEC `kf:C ring` LAURENT_FIELD) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o MATCH_MP FIELD_NONTRIVIAL o CONJUNCT1) THEN
          MESON_TAC[];
          ALL_TAC] THEN
        MP_TAC(SPEC `g1:g6d_la` (el 6 (CONJUNCTS(UNDISCH(ISPECL
         [`fk:g6d_la ring`; `w0:g6d_la->bool`]
          VALUATION_NONUNITS_CLAUSES))))) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MATCH_MP_TAC VALUATION_UNIT_ONE_PLUS_NONUNIT THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "oth" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VALUATION_UNIT_FACTOR THEN
    EXISTS_TAC `g1:g6d_la` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "v0" (fun th ->
    USE_THEN "unit" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
  ASM_REWRITE_TAC[vertical_kummer_trivial] THEN CONJ_TAC THENL
   [X_GEN_TAC `vw:g6d_la->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "unit" (MP_TAC o SPEC `vw:g6d_la->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `vw:g6d_la->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "unit" (MP_TAC o SPEC `vw:g6d_la->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `fk:g6d_la ring`; `vw:g6d_la->bool`;
    `laurent_const (k:A ring)`; `ring_of_num (k:A ring) q`;
    `modular_jq (k:A ring)`; `ring_inv (fk:g6d_la ring) (modular_jq k)`;
    `a1:g6d_la->bool`; `a2:g6d_la->bool`; `a12:g6d_la->bool`;
    `ring_mul fk (u:g6d_la) g1`; `ring_mul fk (u':g6d_la) g2`; `z:g6d_la`]
    VERTICAL_SPECIAL_SECTION_ALGEBRAIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `vertical_valuation (k:A ring,w) fk (modular_jq k) vw` THEN
    REWRITE_TAC[vertical_valuation] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_1 (fk:g6d_la ring)`; `ring_mul fk (u:g6d_la) g1`;
    `p:(1->num)->A`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th =
      `valuation_subring (fk:g6d_la ring) (vw:g6d_la->bool)`)) THEN
  ASM_SIMP_TAC[RING_INV_1; RING_POW_ONE; RING_MUL_RID; RING_MUL] THEN
  SUBGOAL_THEN
   `ring_sub fk (u:g6d_la) (ring_mul fk u g1) =
    ring_mul fk (ring_neg fk u) (ring_sub fk g1 (ring_1 fk))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:A ring) u (ring_mul r u x) =
      ring_mul r (ring_neg r u) (ring_sub r x (ring_1 r))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`ring_neg fk (u:g6d_la)`; `ring_sub fk (g1:g6d_la) (ring_1 fk)`]
   (el 5 (CONJUNCTS(UNDISCH(ISPECL [`fk:g6d_la ring`; `vw:g6d_la->bool`]
     VALUATION_NONUNITS_CLAUSES))))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      USE_THEN "oth" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* Section 5. The residue of the Kummer function.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On the two-chart model of X_1(M) over a base (k,w) at q, where the        *)
(* residues of the Gauss ring W0 lie in the field ig of q-expansions over    *)
(* the residue field: the residue of a function of the special fibre (x on   *)
(* chart 1 and x' on chart 2, equal modulo q on the overlap) is a constant.  *)
(* It is integral over the ring of w through the residue map                 *)
(* (LIFT_SPECIAL_SECTION_INTEGRAL), its monic relation is one over the       *)
(* residue field kf, and an element of ig that is algebraic over kf is a     *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let G6D_YL_RESIDUE_CONST = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M a12
    x x' y.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         let a1 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         and a2 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k)
                     {ring_inv fk jf})
         and w0 = laurent_gauss_ring (k,w) fk
         and res = laurent_gauss_residue (k,w) (kf,pr) in
         lift_datum (rr,fk) (laurent_const k) (ring_of_num k q)
           (jf,ring_inv fk jf) (a1,a2,a12) /\
         (!t. t IN w0 ==> res t IN ring_carrier (x1_function_field_c kf M)) /\
         x IN a1 /\ x' IN a2 /\ y IN a12 /\
         ring_sub fk x x' =
         ring_mul fk (laurent_const k (ring_of_num k q)) y
         ==> ?a0. a0 IN ring_carrier kf /\ res x = laurent_const kf a0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[x1_function_field_c] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_GAUSS_Q_BASE_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`;
    `laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M)`]
    S3B_VERT_CHARTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `h:real->A`; `M:num`]
    G6D_X1_GAUSS_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `fk = x1_function_field_bar (k:A ring) h M` THEN
  ABBREV_TAC
   `a1 = ring_carrier
          (two_chart_chart_alg (subring_generated (k:A ring) w,
                                fk:g6d_la ring)
            (laurent_const k) {modular_jq k})` THEN
  ABBREV_TAC
   `a2 = ring_carrier
          (two_chart_chart_alg (subring_generated (k:A ring) w,
                                fk:g6d_la ring)
            (laurent_const k) {ring_inv fk (modular_jq k)})` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) (fk:g6d_la ring)` THEN
  ABBREV_TAC `pq = laurent_const (k:A ring) (ring_of_num k q)` THEN
  ABBREV_TAC `ig =
      qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M)` THEN
  ABBREV_TAC `res = laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rhom") (LABEL_TAC "rker")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dat") (CONJUNCTS_THEN2
    (LABEL_TAC "ig") STRIP_ASSUME_TAC)) THEN
  USE_THEN "dat" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [lift_datum] th) in
    ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 5 ths) THEN
    ASSUME_TAC(el 8 ths)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_comb(concl th) && is_comb(rator(concl th)) &&
       is_const(rator(rator(rator(rator(concl th))))) &&
       fst(dest_const(rator(rator(rator(rator(concl th)))))) =
       "vertical_valuation"
    then LABEL_TAC "v0" th else failwith "v0") THEN
  USE_THEN "v0" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [vertical_valuation]) THEN
  SUBGOAL_THEN `(w0:g6d_la->bool) subring_of fk /\
                valuation_nonunits (fk:g6d_la ring) w0 SUBSET w0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let ths = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
      if type_of(rand(concl th)) = `:g6d_la->bool`
      then ACCEPT_TAC(CONJ (el 0 ths) (el 1 ths)) else failwith "w0");
    ALL_TAC] THEN
  SUBGOAL_THEN `(pq:g6d_la) IN valuation_nonunits fk w0` ASSUME_TAC THENL
   [EXPAND_TAC "pq" THEN
    USE_THEN "v0" (MATCH_MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [vertical_valuation]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pq:g6d_la) IN w0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_nonunits (fk:g6d_la ring) w0 SUBSET w0` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subring_generated fk (w0:g6d_la->bool)) = w0 /\
    ring_carrier (subring_generated fk (a1:g6d_la->bool)) = a1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated fk (a1:g6d_la->bool),
                       ig:g6d_lc ring) (res:g6d_la->g6d_lc)`
  (LABEL_TAC "rh1") THENL
   [EXPAND_TAC "ig" THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(res:g6d_la->g6d_lc) = res o (\x:g6d_la. x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated fk (w0:g6d_la->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
                      GSYM QEXP_FUNCTION_FIELD_C] THEN
      X_GEN_TAC `t:g6d_la` THEN DISCH_TAC THEN
      USE_THEN "ig" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(res:g6d_la->g6d_lc) pq = ring_0 ig` ASSUME_TAC THENL
   [EXPAND_TAC "ig" THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED] THEN
    REMOVE_THEN "rker" (MP_TAC o SPEC `pq:g6d_la`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) w`; `fk:g6d_la ring`;
    `laurent_const (k:A ring)`; `ring_of_num (k:A ring) q`;
    `modular_jq (k:A ring)`; `ring_inv (fk:g6d_la ring) (modular_jq k)`;
    `a1:g6d_la->bool`; `a2:g6d_la->bool`; `a12:g6d_la->bool`;
    `ig:g6d_lc ring`; `res:g6d_la->g6d_lc`; `x:g6d_la`; `x':g6d_la`;
    `y:g6d_la`] LIFT_SPECIAL_SECTION_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "int")] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) w`; `ig:g6d_lc ring`;
    `(res:g6d_la->g6d_lc) o laurent_const (k:A ring)`;
    `(res:g6d_la->g6d_lc) x`] INTEGRAL_ELEMENT_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated fk (a1:g6d_la->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `cf:num->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "rel")))) THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_ALGEBRAIC_CONST THEN
  EXISTS_TAC `congruence_subgroup_1 M` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `ig:g6d_lc ring`; `laurent_const (kf:C ring)`;
    `(res:g6d_la->g6d_lc) x`] INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "ig" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC FIELD_EXTENSION_LAURENT_CONST_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `(pr:A->C) o (cf:num->A)`] THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`kf:C ring`; `congruence_subgroup_1 M`]
      QEXP_FUNCTION_FIELD_C_CONST_HOM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    USE_THEN "ig" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS(UNDISCH_ALL(REWRITE_RULE[IMP_CONJ]
     (ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
       VALUATION_RESIDUE_MAP_CLAUSES))))) THEN
    REMOVE_THEN "cf" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
    USE_THEN "rel" (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    EXPAND_TAC "res" THEN MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_CONST THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "cf" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue of the Kummer function u: with u g1 a function of the         *)
(* special fibre, u and g1 units of the Gauss ring and res g1 * gb = 1, the  *)
(* residue of u is a nonzero constant times gb.                              *)
(* ------------------------------------------------------------------------- *)

let G6D_YL_RESIDUE = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M a12
    u g1 u' g2 z gb.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         let a1 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         and a2 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k)
                     {ring_inv fk jf})
         and w0 = laurent_gauss_ring (k,w) fk
         and res = laurent_gauss_residue (k,w) (kf,pr) in
         lift_datum (rr,fk) (laurent_const k) (ring_of_num k q)
           (jf,ring_inv fk jf) (a1,a2,a12) /\
         (!t. t IN w0 ==> res t IN ring_carrier (x1_function_field_c kf M)) /\
         ring_mul fk u g1 IN a1 /\ ring_mul fk u' g2 IN a2 /\ z IN a12 /\
         ring_sub fk (ring_mul fk u g1) (ring_mul fk u' g2) =
         ring_mul fk (laurent_const k (ring_of_num k q)) z /\
         u IN w0 /\ ~(u = ring_0 fk) /\ ring_inv fk u IN w0 /\ g1 IN w0 /\
         gb IN ring_carrier (laurent_field kf) /\
         ring_mul (laurent_field kf) (res g1) gb = ring_1 (laurent_field kf)
         ==> ?a0. a0 IN ring_carrier kf /\ ~(a0 = ring_0 kf) /\
                  res u =
                  ring_mul (laurent_field kf) (laurent_const kf a0) gb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`; `a12:g6d_la->bool`;
    `ring_mul (x1_function_field_bar (k:A ring) h M) u g1`;
    `ring_mul (x1_function_field_bar (k:A ring) h M) u' g2`; `z:g6d_la`]
    G6D_YL_RESIDUE_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP VALUATION_NONUNITS_CLAUSES o
    CONJUNCT1 o GEN_REWRITE_RULE I [vertical_valuation]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_GAUSS_Q_BASE_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `h:real->A`; `M:num`]
    G6D_X1_GAUSS_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `fk = x1_function_field_bar (k:A ring) h M` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) (fk:g6d_la ring)` THEN
  ABBREV_TAC `res = laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rhom") (LABEL_TAC "rker")) THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "cst") THEN STRIP_TAC THEN
  REMOVE_THEN "cst" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a0"))) THEN
  SUBGOAL_THEN `ring_carrier (subring_generated fk (w0:g6d_la->bool)) = w0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(res:g6d_la->g6d_lc) u IN ring_carrier (laurent_field kf) /\
    res g1 IN ring_carrier (laurent_field kf)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated fk (w0:g6d_la->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rhom" (MP_TAC o SPECL [`u:g6d_la`; `g1:g6d_la`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "prod") THEN
  EXISTS_TAC `a0:C` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ru") THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(res:g6d_la->g6d_lc) u = ring_0 (laurent_field kf)`
  ASSUME_TAC THENL
   [USE_THEN "ru" SUBST1_TAC THEN
    REMOVE_THEN "prod" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`kf:C ring`; `ring_0 (kf:C ring)`]
      LAURENT_CONST_EQ_0) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REMOVE_THEN "rker" (MP_TAC o SPEC `u:g6d_la`) THEN
  ASM_REWRITE_TAC[valuation_nonunits; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* A function u' of the field with u' g2 a unit of chart 2 modulo q is not   *)
(* zero (the chart lies in the Gauss ring, where q is a nonunit).            *)
(* ------------------------------------------------------------------------- *)

let G6D_YL_CHART2_NONZERO = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M
    u' g2 b' c'.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         let a2 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k)
                     {ring_inv fk jf}) in
         u' IN ring_carrier fk /\ g2 IN ring_carrier fk /\
         ring_mul fk u' g2 IN a2 /\ b' IN a2 /\ c' IN a2 /\
         ring_add fk (ring_mul fk (ring_mul fk u' g2) b')
           (ring_mul fk (laurent_const k (ring_of_num k q)) c') =
         ring_1 fk
         ==> ~(u' = ring_0 fk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_GAUSS_Q_BASE_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`;
    `laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M)`]
    S3B_VERT_CHARTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [vertical_valuation]) THEN
  ABBREV_TAC `fk = x1_function_field_bar (k:A ring) h M` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) (fk:g6d_la ring)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fk:g6d_la ring`; `w0:g6d_la->bool`; `ring_mul fk (u':g6d_la) g2`;
    `b':g6d_la`; `c':g6d_la`; `laurent_const (k:A ring) (ring_of_num k q)`]
    VALUATION_UNIT_MOD_NONUNIT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO]);;

(* ========================================================================= *)
(* Section 6. Kummer functions of a class.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A nonzero constant times a Kummer function of a class is a Kummer         *)
(* function of that class.                                                   *)
(* ------------------------------------------------------------------------- *)

let PIC0_KUMMER_REP_CONST_MUL = prove
 (`!n (k:A ring) (l:B ring) h x gk a.
        field_extension (k,l) h /\ pic0_kummer_rep n (k,l) h x gk /\
        a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> pic0_kummer_rep n (k,l) h x (ring_mul l (h a) gk)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pic0_kummer_rep] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `d:(B->bool)frag`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kum")))))
   STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ ~(h a = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `(h:A->B) a`; `gk:B`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `a:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ADD_LID] THEN
  REMOVE_THEN "kum" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 7. The statement (YL).                                            *)
(* ========================================================================= *)

let RING_SPAN_IN_CARRIER = prove
 (`!(h:A->B) k l s x. x IN ring_span (k,l) h s ==> x IN ring_carrier l`,
  MESON_TAC[RING_SPAN_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The bundle L0 of (S3) with its trivialized n-th power, n = p^e a unit of  *)
(* the ring of K_r, gives the function u with t1^n = s u (the unit of the    *)
(* special fibre is a = u g1). Its divisor is n d for a divisor d of degree  *)
(* 0 over K_r, d is the datum of a class y over k, u is good at the          *)
(* vertical valuations, and its residue is a constant times the Kummer       *)
(* function gb of the class x.                                               *)
(* ------------------------------------------------------------------------- *)

let G6_YL = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    p e x.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
     prime p /\ ~(p = q) /\
     x IN group_carrier
           (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf)) /\
     group_pow (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf))
               x (p EXP e) =
     group_id (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf))
     ==> ?y gr. g6_rho_good (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr /\
                pic0_kummer_rep (p EXP e) (kf,x1_function_field_c kf M)
                  (laurent_const kf) x gr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6_S3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `r:num` o
    MATCH_MP G6D_RHO_SETTING) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [g6_setting] th) in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0;2;3;4;5;6;7;8;12;13]) THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`; `pr:C->D`]
    G6_KR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`]
    G6D_UNRAMIFIED_ALGEBRAIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER ring_carrier kr` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`; `p:num`; `q:num`;
    `e:num`] G6D_PRIME_POWER_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `q:num`; `M:num`] LIFT_DATUM_X1_GAUSS_BASE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `M:num`; `q:num`] G6_IG)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  SUBGOAL_THEN `?i. p EXP e = SUC i`
   (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
   [MP_TAC(SPEC `p EXP e` num_CASES) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o h) M` THEN
  ABBREV_TAC
   `a1 = ring_carrier
          (two_chart_chart_alg (subring_generated (kr:C ring) wr,
                                fk:g6d_lc ring)
            (laurent_const kr) {modular_jq kr})` THEN
  ABBREV_TAC
   `a2 = ring_carrier
          (two_chart_chart_alg (subring_generated (kr:C ring) wr,
                                fk:g6d_lc ring)
            (laurent_const kr) {ring_inv fk (modular_jq kr)})` THEN
  ABBREV_TAC
   `a12 = ring_carrier
           (two_chart_chart_alg (subring_generated (kr:C ring) wr,
                                 fk:g6d_lc ring)
             (laurent_const kr)
             {modular_jq kr,ring_inv fk (modular_jq kr)})` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (kr:C ring,wr) (fk:g6d_lc ring)` THEN
  DISCH_THEN(LABEL_TAC "igeq") THEN DISCH_THEN(LABEL_TAC "dat") THEN
  DISCH_THEN(LABEL_TAC "un") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gbk") (CONJUNCTS_THEN2
   (LABEL_TAC "lb") (CONJUNCTS_THEN2 (LABEL_TAC "lt") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "eq3") (LABEL_TAC "oth"))))))) THEN
  MP_TAC(ISPECL
   [`subring_generated (kr:C ring) wr`; `fk:g6d_lc ring`;
    `laurent_const (kr:C ring)`; `ring_of_num (kr:C ring) q`;
    `modular_jq (kr:C ring)`; `ring_inv (fk:g6d_lc ring) (modular_jq kr)`;
    `a1:g6d_lc->bool`; `a2:g6d_lc->bool`; `a12:g6d_lc->bool`; `i:num`;
    `l1:g6d_lc->bool`; `l1':g6d_lc->bool`; `l2:g6d_lc->bool`;
    `l2':g6d_lc->bool`; `g1:g6d_lc`; `g1':g6d_lc`; `g2:g6d_lc`;
    `g2':g6d_lc`] LIFT_TORSION_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(EVERY_TCL (map X_CHOOSE_THEN
    [`q1:g6d_lc->bool`; `q1':g6d_lc->bool`; `q2:g6d_lc->bool`;
     `q2':g6d_lc->bool`; `t1:g6d_lc`; `t1':g6d_lc`; `t2:g6d_lc`;
     `t2':g6d_lc`; `s:g6d_lc`; `u:g6d_lc`; `u':g6d_lc`; `ub:g6d_lc`;
     `uc:g6d_lc`; `ub':g6d_lc`; `uc':g6d_lc`; `z:g6d_lc`])
    (fun th -> let ths = CONJUNCTS th in
       MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
        ["qb",0; "qt",1; "s1",2; "s0",3; "sp1",4; "sp2",5; "um",6;
         "t1p",7; "um'",8; "t2p",9; "a1m",10; "bm",11; "cm",12; "e1",13;
         "a2m",14; "bm'",15; "cm'",16; "e1'",17; "zm",18; "e2",19])) THEN
  SUBGOAL_THEN
   `(u:g6d_lc) IN ring_carrier fk /\ (g1:g6d_lc) IN ring_carrier fk /\
    (u':g6d_lc) IN ring_carrier fk /\ (g2:g6d_lc) IN ring_carrier fk /\
    (t1:g6d_lc) IN ring_carrier fk /\ (t2:g6d_lc) IN ring_carrier fk`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "lt" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_triv]) THEN
    USE_THEN "qt" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_triv]) THEN
    USE_THEN "qb" (STRIP_ASSUME_TAC o
      REWRITE_RULE[lift_bundle; chart_invertible; ring_submodule;
                   SUBSET]) THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_SPAN_IN_CARRIER) ORELSE
     FIRST_X_ASSUM(fun th ->
       MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN `(gb:g6d_ld) IN ring_carrier (laurent_field (kf:D ring))`
  ASSUME_TAC THENL
   [USE_THEN "gbk" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [pic0_kummer_rep]) THEN
    REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `q:num`; `M:num`; `a12:g6d_lc->bool`; `SUC i`;
    `u:g6d_lc`; `g1:g6d_lc`; `ub:g6d_lc`; `uc:g6d_lc`; `u':g6d_lc`;
    `g2:g6d_lc`; `z:g6d_lc`; `gb:g6d_ld`] G6D_YL_VERTICAL)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `q:num`; `M:num`; `u':g6d_lc`; `g2:g6d_lc`; `ub':g6d_lc`;
    `uc':g6d_lc`] G6D_YL_CHART2_NONZERO)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(t2:g6d_lc = ring_0 fk)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "dat" (ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [lift_datum]) THEN
    REMOVE_THEN "t2p" (MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; NOT_SUC; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `q:num`; `M:num`; `ring_of_num (kr:C ring) q`;
    `a12:g6d_lc->bool`; `q1:g6d_lc->bool`; `q1':g6d_lc->bool`;
    `q2:g6d_lc->bool`; `q2':g6d_lc->bool`; `l1:g6d_lc->bool`;
    `l1':g6d_lc->bool`; `l2:g6d_lc->bool`; `l2':g6d_lc->bool`;
    `s:g6d_lc`; `t1:g6d_lc`; `t2:g6d_lc`; `u:g6d_lc`; `u':g6d_lc`;
    `i:num`] G6D_X1_KUMMER_DIVISOR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(g6d_lc->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `SUC i`;
    `kr:C ring`; `d:(g6d_lc->bool)frag`; `u:g6d_lc`]
    G6D_X1_TORSION_CLASS) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(g6d_lb->bool)frag->bool` ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP VALUATION_NONUNITS_CLAUSES o CONJUNCT1 o
    GEN_REWRITE_RULE I [vertical_valuation]) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
    `(em:B->C) o (h:real->B)`; `M:num`] G6D_X1_GAUSS_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rhom" o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_carrier (subring_generated fk (w0:g6d_lc->bool)) = w0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN w0
        ==> laurent_gauss_residue (kr:C ring,wr) (kf:D ring,pr) t IN
            ring_carrier (x1_function_field_c kf M)`
  (LABEL_TAC "ig") THENL
   [X_GEN_TAC `t:g6d_lc` THEN DISCH_TAC THEN
    USE_THEN "igeq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated fk (w0:g6d_lc->bool)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `t:g6d_lc` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kf:D ring`;
    `pr:C->D`; `q:num`; `M:num`; `a12:g6d_lc->bool`; `u:g6d_lc`;
    `g1:g6d_lc`; `u':g6d_lc`; `g2:g6d_lc`; `z:g6d_lc`; `gb:g6d_ld`]
    G6D_YL_RESIDUE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:D` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`y:(g6d_lb->bool)frag->bool`;
    `laurent_gauss_residue (kr:C ring,wr) (kf:D ring,pr) (u:g6d_lc)`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[g6_rho_good] THEN
    MAP_EVERY EXISTS_TAC
     [`r:num`; `d:(g6d_lc->bool)frag`; `u:g6d_lc`] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (kf:D ring)) =
    ring_mul (x1_function_field_c kf M)`
  SUBST1_TAC THENL
   [REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC PIC0_KUMMER_REP_CONST_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC FIELD_EXTENSION_LAURENT_CONST_SUBFIELD_GENERATED THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_residue_map]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_yl_saved_interface;;
type_invention_error := mg_g6_dict_yl_saved_tie;;
