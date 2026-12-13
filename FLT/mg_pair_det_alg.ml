(* ========================================================================= *)
(* The determinant of a twisted similitude in two spanning vectors over a    *)
(* commutative algebra of operators.                                         *)
(*                                                                           *)
(* The abstract form (SELF_ADJOINT_ACTION_SIMILITUDE_DET): a ring rr acts on *)
(* a group gv (a module over rr by act), bf is a bilinear form on gv with    *)
(* values in a field r in which 1 + 1 is not 0, alternating and              *)
(* nondegenerate, for which every element of rr is self-adjoint; frob is a   *)
(* map of gv to itself that commutes with the action, dr and lqr are in rr   *)
(* with bf x (lqr y) = lq * bf x y and bf (dr (frob x)) (frob y) =           *)
(* lq * bf x y. If b0, b1 span gv over rr and frob b0 = a b0 + c b1,         *)
(* frob b1 = b b0 + d b1 with a, b, c, d in rr, then the element             *)
(* dr * (a * d - b * c) - lqr of rr acts as zero on gv. (Groups are written  *)
(* multiplicatively, as everywhere in the library.) The proof: the form      *)
(* t |-> bf b0 (t b1) on rr kills (dr * (a * d - b * c) - lqr) * s for every *)
(* s in rr, so by nondegeneracy that element kills b0 and b1, hence gv.      *)
(*                                                                           *)
(* The form for an algebra of operators                                      *)
(* (OPERATOR_SUBALGEBRA_SIMILITUDE_DET): rr the algebra generated over r by  *)
(* pairwise commuting endomorphisms op gn, gn in gens, of a module (gv,e)    *)
(* over r, with the hypotheses on the generators only; there                 *)
(* dr * (a * d - b * c) = lq in the algebra.                                 *)
(* ========================================================================= *)

needs "FLT/heckedata.ml";;

let mg_pair_det_alg_saved_tie = !type_invention_error;;
type_invention_error := true;;
let mg_pair_det_alg_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The algebra of operators: its elements are endomorphisms, its operations  *)
(* are pointwise, it holds the operators and the scalars, and gv is a   *)
(* module over it.                                                          *)
(* ------------------------------------------------------------------------- *)

let OPERATOR_SUBALGEBRA_FACTS = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B).
     module r (gv,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((gv,e),(gv,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier gv
               ==> op gn (op gn' x) = op gn' (op gn x))
     ==> (!t. t IN ring_carrier
                    (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
              ==> module_homomorphism r ((gv,e),(gv,e)) t /\
                  t IN EXTENSIONAL (group_carrier gv)) /\
         ring_0 (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) =
           RESTRICTION (group_carrier gv) (\x. group_id gv) /\
         ring_1 (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) =
           RESTRICTION (group_carrier gv) (\x. x) /\
         ring_neg (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) =
           (\f. RESTRICTION (group_carrier gv) (\x. group_inv gv (f x))) /\
         ring_add (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) =
           (\f gn. RESTRICTION (group_carrier gv)
                    (\x. group_mul gv (f x) (gn x))) /\
         ring_mul (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) =
           (\f gn. RESTRICTION (group_carrier gv) (\x. f (gn x))) /\
         (!gn. gn IN gens
              ==> RESTRICTION (group_carrier gv) (op gn) IN
                  ring_carrier
                   (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)) /\
         (!c. c IN ring_carrier r
              ==> RESTRICTION (group_carrier gv) (e c) IN
                  ring_carrier
                   (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)) /\
         (!n. ring_of_num
               (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) n =
              RESTRICTION (group_carrier gv) (e (ring_of_num r n))) /\
         module (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                (gv,(\t y. t y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car" o SYM) STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`]
    MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`]
    MODULE_BICOMMUTANT_FAMILY_MODULE) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(IMAGE (\gn. RESTRICTION (group_carrier gv) ((op:G->B->B) gn)) gens UNION
     IMAGE (\a. RESTRICTION (group_carrier gv) ((e:A->B->B) a))
           (ring_carrier r)) SUBSET
    ring_carrier (module_bicommutant_family r (gv,e) (IMAGE op gens))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; CONJUNCT2 SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:B->B` THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
    USE_THEN "car" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[IN];
    X_GEN_TAC `gn:G` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
    EXISTS_TAC `gn:G` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    MP_TAC(ISPECL
     [`subring_generated
        (module_bicommutant_family r (gv:B group,e:A->B->B)
           (IMAGE (op:G->B->B) gens))
        (IMAGE (\gn. RESTRICTION (group_carrier gv) (op gn)) gens UNION
         IMAGE (\a. RESTRICTION (group_carrier gv) (e a)) (ring_carrier r))`;
      `module_bicommutant_family r (gv:B group,e:A->B->B)
         (IMAGE (op:G->B->B) gens)`;
      `\x:B->B. x`; `gv:B group`; `I:(B->B)->B->B`]
     MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; I_THM; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of a bilinear form given by its two partial maps as           *)
(* homomorphisms into the ring as a module over itself.                      *)
(* ------------------------------------------------------------------------- *)

let BILINEAR_FORM_CLAUSES = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (bf:B->B->A).
     (!y. y IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (\x. bf x y)) /\
     (!x. x IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (bf x))
     ==> (!x y. x IN group_carrier gv /\ y IN group_carrier gv
                ==> bf x y IN ring_carrier r) /\
         (!x x' y. x IN group_carrier gv /\ x' IN group_carrier gv /\
                   y IN group_carrier gv
                   ==> bf (group_mul gv x x') y =
                       ring_add r (bf x y) (bf x' y)) /\
         (!x y y'. x IN group_carrier gv /\ y IN group_carrier gv /\
                   y' IN group_carrier gv
                   ==> bf x (group_mul gv y y') =
                       ring_add r (bf x y) (bf x y')) /\
         (!x y. x IN group_carrier gv /\ y IN group_carrier gv
                ==> bf x (group_inv gv y) = ring_neg r (bf x y)) /\
         (!c x y. c IN ring_carrier r /\ x IN group_carrier gv /\
                  y IN group_carrier gv
                  ==> bf x (e c y) = ring_mul r c (bf x y)) /\
         (!x. x IN group_carrier gv ==> bf x (group_id gv) = ring_0 r) /\
         (!x y. x IN group_carrier gv /\ y IN group_carrier gv
                ==> bf (group_inv gv x) y = ring_neg r (bf x y)) /\
         (!c x y. c IN ring_carrier r /\ x IN group_carrier gv /\
                  y IN group_carrier gv
                  ==> bf (e c x) y = ring_mul r c (bf x y)) /\
         (!y. y IN group_carrier gv ==> bf (group_id gv) y = ring_0 r)`,
  REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Three identities of rings and fields.                                     *)
(* ------------------------------------------------------------------------- *)

let FIELD_ADD_SELF_EQ_0 = prove
 (`!(r:A ring) x.
     field r /\ ~(ring_add r (ring_1 r) (ring_1 r) = ring_0 r) /\
     x IN ring_carrier r /\ ring_add r x x = ring_0 r
     ==> x = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_add r (ring_1 r) (ring_1 r):A`; `x:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_1; RING_MUL_LID]);;

let RING_SUB_SUB_MUL_EXPAND = prove
 (`!(r:A ring) p q s a b c d.
     p IN ring_carrier r /\ q IN ring_carrier r /\ s IN ring_carrier r /\
     a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
     d IN ring_carrier r
     ==> ring_mul r
          (ring_sub r
            (ring_mul r p (ring_sub r (ring_mul r a d) (ring_mul r b c))) q)
          s =
         ring_sub r
          (ring_sub r (ring_mul r (ring_mul r (ring_mul r p s) a) d)
                      (ring_mul r (ring_mul r (ring_mul r p s) c) b))
          (ring_mul r q s)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_SUB_SUB_EQ_0_LEMMA = prove
 (`!(r:A ring) x y z.
     x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
     ring_add r (ring_add r (ring_0 r) x)
                (ring_add r (ring_neg r y) (ring_0 r)) =
     z
     ==> ring_sub r (ring_sub r x y) z = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Induction over the algebra of operators.                                  *)
(* ------------------------------------------------------------------------- *)

let OPERATOR_SUBALGEBRA_INDUCT = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B) P.
     module r (gv,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((gv,e),(gv,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier gv
               ==> op gn (op gn' x) = op gn' (op gn x)) /\
     (!gn. gn IN gens ==> P (RESTRICTION (group_carrier gv) (op gn))) /\
     (!c. c IN ring_carrier r ==> P (RESTRICTION (group_carrier gv) (e c))) /\
     P (RESTRICTION (group_carrier gv) (\x. group_id gv)) /\
     P (RESTRICTION (group_carrier gv) (\x. x)) /\
     (!s. s IN ring_carrier
                (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
          P s
          ==> P (RESTRICTION (group_carrier gv) (\x. group_inv gv (s x)))) /\
     (!s t. s IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
            t IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
            P s /\ P t
            ==> P (RESTRICTION (group_carrier gv)
                     (\x. group_mul gv (s x) (t x)))) /\
     (!s t. s IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
            t IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
            P s /\ P t
            ==> P (RESTRICTION (group_carrier gv) (\x. s (t x))))
     ==> !t. t IN ring_carrier
                   (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
             ==> P t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] OPERATOR_SUBALGEBRA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let opsth = end_itlist CONJ [el 1 ths; el 2 ths; el 3 ths; el 4 ths;
                                 el 5 ths] in
    STRIP_ASSUME_TAC opsth THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[cohcarrier_heckedata_op_subalgebra;
                                  CONJUNCT2 SUBRING_GENERATED] opsth) THEN
    ASSUME_TAC(el 6 ths) THEN ASSUME_TAC(el 7 ths)) THEN
  MP_TAC(ISPEC `cohcarrier_heckedata_op_subalgebra (r:A ring)
                  (gv:B group,e:A->B->B) (gens:G->bool) (op:G->B->B)`
    RING_0) THEN
  MP_TAC(ISPEC `cohcarrier_heckedata_op_subalgebra (r:A ring)
                  (gv:B group,e:A->B->B) (gens:G->bool) (op:G->B->B)`
    RING_1) THEN
  MP_TAC(ISPEC `cohcarrier_heckedata_op_subalgebra (r:A ring)
                  (gv:B group,e:A->B->B) (gens:G->bool) (op:G->B->B)`
    RING_NEG) THEN
  MP_TAC(ISPEC `cohcarrier_heckedata_op_subalgebra (r:A ring)
                  (gv:B group,e:A->B->B) (gens:G->bool) (op:G->B->B)`
    RING_ADD) THEN
  MP_TAC(ISPEC `cohcarrier_heckedata_op_subalgebra (r:A ring)
                  (gv:B group,e:A->B->B) (gens:G->bool) (op:G->B->B)`
    RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier
              (cohcarrier_heckedata_op_subalgebra (r:A ring)
                 (gv:B group,e:A->B->B) (gens:G->bool) (op:G->B->B))
        ==> t IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
            (P:(B->B)->bool) t`
   (fun th -> MESON_TAC[th]) THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [cohcarrier_heckedata_op_subalgebra] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN REPEAT CONJ_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An alternating bilinear form is skew.                                     *)
(* ------------------------------------------------------------------------- *)

let BILINEAR_ALTERNATING_SKEW = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (bf:B->B->A).
     (!y. y IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (\x. bf x y)) /\
     (!x. x IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (bf x)) /\
     (!v. v IN group_carrier gv ==> bf v v = ring_0 r)
     ==> !x y. x IN group_carrier gv /\ y IN group_carrier gv
               ==> ring_add r (bf x y) (bf y x) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let altth = CONJUNCT2(CONJUNCT2 th) in
    MP_TAC(MATCH_MP BILINEAR_FORM_CLAUSES
            (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))) THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `group_mul gv (x:B) y` altth) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    ASM_SIMP_TAC[altth; RING_ADD_LZERO; RING_ADD_RZERO]));;

(* ------------------------------------------------------------------------- *)
(* A bilinear form on two products.                                          *)
(* ------------------------------------------------------------------------- *)

let BILINEAR_FORM_EXPAND_2X2 = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (bf:B->B->A) x0 x1 y0 y1.
     (!y. y IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (\x. bf x y)) /\
     (!x. x IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (bf x)) /\
     x0 IN group_carrier gv /\ x1 IN group_carrier gv /\
     y0 IN group_carrier gv /\ y1 IN group_carrier gv
     ==> bf (group_mul gv x0 x1) (group_mul gv y0 y1) =
         ring_add r (ring_add r (bf x0 y0) (bf x0 y1))
                    (ring_add r (bf x1 y0) (bf x1 y1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`; `bf:B->B->A`]
    BILINEAR_FORM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[el 1 (CONJUNCTS th); GROUP_MUL] THEN
    ASM_SIMP_TAC[el 2 (CONJUNCTS th)]));;

(* ------------------------------------------------------------------------- *)
(* A ring rr acting on gv by self-adjoint operators for an alternating       *)
(* bilinear form bf with values in a field in which 1 + 1 is not 0: the form *)
(* on (s x, t y) depends on s * t only, vanishes on (x, t x), changes sign   *)
(* when x and y are exchanged, and is additive in the operator.              *)
(* ------------------------------------------------------------------------- *)

let BILINEAR_SELF_ADJOINT_ACTION_CLAUSES = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (rr:C ring) (act:C->B->B)
    (bf:B->B->A).
     field r /\ ~(ring_add r (ring_1 r) (ring_1 r) = ring_0 r) /\
     module rr (gv,act) /\
     (!y. y IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (\x. bf x y)) /\
     (!x. x IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (bf x)) /\
     (!v. v IN group_carrier gv ==> bf v v = ring_0 r) /\
     (!t x y. t IN ring_carrier rr /\ x IN group_carrier gv /\
              y IN group_carrier gv
              ==> bf (act t x) y = bf x (act t y))
     ==> (!s t x y. s IN ring_carrier rr /\ t IN ring_carrier rr /\
                    x IN group_carrier gv /\ y IN group_carrier gv
                    ==> bf (act s x) (act t y) =
                        bf x (act (ring_mul rr s t) y)) /\
         (!t x. t IN ring_carrier rr /\ x IN group_carrier gv
                ==> bf x (act t x) = ring_0 r) /\
         (!t x y. t IN ring_carrier rr /\ x IN group_carrier gv /\
                  y IN group_carrier gv
                  ==> bf y (act t x) = ring_neg r (bf x (act t y))) /\
         (!s t x y. s IN ring_carrier rr /\ t IN ring_carrier rr /\
                    x IN group_carrier gv /\ y IN group_carrier gv
                    ==> bf x (act (ring_sub rr s t) y) =
                        ring_sub r (bf x (act s y)) (bf x (act t y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    let ths = CONJUNCTS hyp in
    let modth = el 2 ths and adj = el 6 ths in
    let smul = MATCH_MP MODULE_SMUL modth in
    let cls = CONJUNCTS(MATCH_MP BILINEAR_FORM_CLAUSES
               (CONJ (el 3 ths) (el 4 ths))) in
    let skew = MATCH_MP BILINEAR_ALTERNATING_SKEW
               (CONJ (el 3 ths) (CONJ (el 4 ths) (el 5 ths))) in
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[adj; smul; MATCH_MP MODULE_MUL_SMUL modth];
      MATCH_MP_TAC FIELD_ADD_SELF_EQ_0 THEN
      ASM_SIMP_TAC[el 0 ths; el 1 ths; el 0 cls; smul] THEN
      MP_TAC(SPECL [`x:B`; `(act:C->B->B) t x`] skew) THEN
      ASM_SIMP_TAC[smul; adj];
      MP_TAC(SPECL [`(act:C->B->B) t x`; `y:B`] skew) THEN
      ASM_SIMP_TAC[smul; adj; RING_ADD_EQ_0; el 0 cls] THEN MESON_TAC[];
      ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL modth] THEN
      REWRITE_TAC[group_div; ring_sub] THEN
      ASM_SIMP_TAC[el 2 cls; el 3 cls; smul; GROUP_INV]]));;

(* ------------------------------------------------------------------------- *)
(* The determinant of a twisted similitude: the abstract form.               *)
(* ------------------------------------------------------------------------- *)

let SELF_ADJOINT_ACTION_SIMILITUDE_DET = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (rr:C ring) (act:C->B->B)
    (bf:B->B->A) frob dr lq lqr b0 b1 a b c d.
     field r /\ ~(ring_add r (ring_1 r) (ring_1 r) = ring_0 r) /\
     module rr (gv,act) /\
     (!y. y IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (\x. bf x y)) /\
     (!x. x IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (bf x)) /\
     (!v. v IN group_carrier gv ==> bf v v = ring_0 r) /\
     (!x. x IN group_carrier gv /\
          (!y. y IN group_carrier gv ==> bf x y = ring_0 r)
          ==> x = group_id gv) /\
     (!t x y. t IN ring_carrier rr /\ x IN group_carrier gv /\
              y IN group_carrier gv
              ==> bf (act t x) y = bf x (act t y)) /\
     (!t x. t IN ring_carrier rr /\ x IN group_carrier gv
            ==> frob (act t x) = act t (frob x)) /\
     dr IN ring_carrier rr /\ lqr IN ring_carrier rr /\
     (!x y. x IN group_carrier gv /\ y IN group_carrier gv
            ==> bf x (act lqr y) = ring_mul r lq (bf x y)) /\
     (!x y. x IN group_carrier gv /\ y IN group_carrier gv
            ==> bf (act dr (frob x)) (frob y) = ring_mul r lq (bf x y)) /\
     b0 IN group_carrier gv /\ b1 IN group_carrier gv /\
     (!w. w IN group_carrier gv
          ==> ?s t. s IN ring_carrier rr /\ t IN ring_carrier rr /\
                    w = group_mul gv (act s b0) (act t b1)) /\
     a IN ring_carrier rr /\ b IN ring_carrier rr /\
     c IN ring_carrier rr /\ d IN ring_carrier rr /\
     frob b0 = group_mul gv (act a b0) (act c b1) /\
     frob b1 = group_mul gv (act b b0) (act d b1)
     ==> !w. w IN group_carrier gv
             ==> act (ring_sub rr
                       (ring_mul rr dr
                         (ring_sub rr (ring_mul rr a d) (ring_mul rr b c)))
                       lqr) w = group_id gv`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    let ths = CONJUNCTS hyp in
    let modth = el 2 ths in
    let smul = MATCH_MP MODULE_SMUL modth
    and smulmul = MATCH_MP MODULE_SMUL_MUL modth
    and mulsmul = MATCH_MP MODULE_MUL_SMUL modth
    and symth = MATCH_MP MODULE_SMUL_SMUL_SYM modth in
    let cls = CONJUNCTS(MATCH_MP BILINEAR_FORM_CLAUSES
               (CONJ (el 3 ths) (el 4 ths))) in
    let gcl = CONJUNCTS(MATCH_MP BILINEAR_SELF_ADJOINT_ACTION_CLAUSES
               (end_itlist CONJ
                 [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths;
                  el 5 ths; el 7 ths])) in
    let ga = el 0 gcl and gb = el 1 gcl and gc = el 2 gcl
    and gd = el 3 gcl in
    MAP_EVERY ASSUME_TAC
     [el 9 ths; el 10 ths; el 13 ths; el 14 ths; el 16 ths; el 17 ths;
      el 18 ths; el 19 ths] THEN
    SUBGOAL_THEN
     `!s. s IN ring_carrier rr
          ==> (bf:B->B->A) b0
               ((act:C->B->B)
                 (ring_mul rr
                   (ring_sub rr
                     (ring_mul rr dr
                       (ring_sub rr (ring_mul rr a d) (ring_mul rr b c)))
                     lqr) s) b1) = ring_0 r`
    (LABEL_TAC "kill") THENL
     [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul rr dr s IN ring_carrier rr /\
        ring_mul rr (ring_mul rr dr s) a IN ring_carrier rr /\
        ring_mul rr (ring_mul rr dr s) c IN ring_carrier rr /\
        ring_mul rr (ring_mul rr (ring_mul rr dr s) a) d IN
        ring_carrier rr /\
        ring_mul rr (ring_mul rr (ring_mul rr dr s) c) b IN
        ring_carrier rr /\
        ring_mul rr lqr (s:C) IN ring_carrier rr`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`rr:C ring`; `dr:C`; `lqr:C`; `s:C`; `a:C`; `b:C`; `c:C`; `d:C`]
       RING_SUB_SUB_MUL_EXPAND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[gd; RING_SUB] THEN
      MATCH_MP_TAC RING_SUB_SUB_EQ_0_LEMMA THEN
      ASM_SIMP_TAC[el 0 cls; smul] THEN
      SUBGOAL_THEN
       `(bf:B->B->A) b0 ((act:C->B->B) (ring_mul rr lqr s) b1) =
        ring_mul r lq (bf (act s b0) b1)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[mulsmul; el 11 ths; el 7 ths; smul]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `(bf:B->B->A) ((act:C->B->B) dr (frob (act s b0))) (frob b1)` THEN
      CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC(el 12 ths) THEN ASM_SIMP_TAC[smul]] THEN
      SUBGOAL_THEN
       `(act:C->B->B) dr (frob (act s (b0:B))) =
        group_mul gv
         (act (ring_mul rr (ring_mul rr dr s) a) b0)
         (act (ring_mul rr (ring_mul rr dr s) c) b1)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[el 8 ths; el 20 ths; mulsmul; smulmul; smul];
        ALL_TAC] THEN
      SUBST1_TAC(el 21 ths) THEN
      MP_TAC(ISPECL
       [`r:A ring`; `gv:B group`; `e:A->B->B`; `bf:B->B->A`;
        `(act:C->B->B) (ring_mul rr (ring_mul rr dr s) a) b0`;
        `(act:C->B->B) (ring_mul rr (ring_mul rr dr s) c) b1`;
        `(act:C->B->B) b b0`; `(act:C->B->B) d b1`]
       BILINEAR_FORM_EXPAND_2X2) THEN
      ASM_SIMP_TAC[el 3 ths; el 4 ths; smul] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[ga; gb; RING_MUL;
        SPECL [`ring_mul rr (ring_mul rr (ring_mul rr dr s) c) (b:C)`;
               `b0:B`; `b1:B`] gc];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub rr (ring_mul rr a d) (ring_mul rr b (c:C)) IN ring_carrier rr`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub rr
       (ring_mul rr dr (ring_sub rr (ring_mul rr a d) (ring_mul rr b c)))
       (lqr:C) IN ring_carrier rr`
    MP_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    REMOVE_THEN "kill" MP_TAC THEN
    SPEC_TAC
     (`ring_sub rr
        (ring_mul rr dr (ring_sub rr (ring_mul rr a d) (ring_mul rr b c)))
        (lqr:C)`,`u:C`) THEN
    X_GEN_TAC `u:C` THEN DISCH_THEN(LABEL_TAC "kill") THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!s. s IN ring_carrier rr
          ==> (bf:B->B->A) b1 ((act:C->B->B) (ring_mul rr u s) b0) =
              ring_0 r`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`ring_mul rr u (s:C)`; `b0:B`; `b1:B`] gc) THEN
      ASM_SIMP_TAC[RING_MUL; RING_NEG_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier gv
          ==> (bf:B->B->A) b0 ((act:C->B->B) u w) = ring_0 r /\
              bf b1 (act u w) = ring_0 r`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      MP_TAC(SPEC `w:B` (el 15 ths)) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:C` (X_CHOOSE_THEN `t:C`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
      SUBGOAL_THEN
       `ring_mul rr u s IN ring_carrier rr /\
        ring_mul rr u (t:C) IN ring_carrier rr`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[smulmul; smul; GSYM mulsmul; el 2 cls; gb;
                   RING_ADD_LZERO; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:C->B->B) u b0 = group_id gv /\ act u b1 = group_id gv`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(el 6 ths) THEN
      ASM_SIMP_TAC[smul; el 7 ths];
      ALL_TAC] THEN
    X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    MP_TAC(SPEC `w:B` (el 15 ths)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C` (X_CHOOSE_THEN `t:C`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    ASM_SIMP_TAC[smulmul; smul] THEN
    MP_TAC(SPECL [`u:C`; `s:C`; `b0:B`] symth) THEN
    MP_TAC(SPECL [`u:C`; `t:C`; `b1:B`] symth) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID modth; GROUP_MUL_LID; GROUP_ID]));;

(* ------------------------------------------------------------------------- *)
(* In a ring of maps that are all extensional on a set s, two elements are   *)
(* equal if their difference agrees with zero on s.                          *)
(* ------------------------------------------------------------------------- *)

let RING_OF_EXTENSIONAL_MAPS_EQ = prove
 (`!(rr:(A->B) ring) s x y.
     (!t. t IN ring_carrier rr ==> t IN EXTENSIONAL s) /\
     x IN ring_carrier rr /\ y IN ring_carrier rr /\
     (!w. w IN s ==> ring_sub rr x y w = ring_0 rr w)
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rr:(A->B) ring`; `x:A->B`; `y:A->B`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:A` THEN
  ASM_CASES_TAC `(w:A) IN s` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[IN_EXTENSIONAL]
   `!s (f1:A->B) f2 x.
      f1 IN EXTENSIONAL s /\ f2 IN EXTENSIONAL s /\ ~(x IN s)
      ==> f1 x = f2 x`) THEN
  EXISTS_TAC `s:A->bool` THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[RING_SUB; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of a twisted similitude over the algebra generated by     *)
(* commuting operators, with the hypotheses on the generators only.          *)
(* ------------------------------------------------------------------------- *)

let OPERATOR_SUBALGEBRA_SIMILITUDE_DET = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
    (bf:B->B->A) frob dr lq b0 b1 a b c d.
     field r /\ ~(ring_add r (ring_1 r) (ring_1 r) = ring_0 r) /\
     module r (gv,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((gv,e),(gv,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier gv
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     (!y. y IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (\x. bf x y)) /\
     (!x. x IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (bf x)) /\
     (!v. v IN group_carrier gv ==> bf v v = ring_0 r) /\
     (!x. x IN group_carrier gv /\
          (!y. y IN group_carrier gv ==> bf x y = ring_0 r)
          ==> x = group_id gv) /\
     (!gn x y. gn IN gens /\ x IN group_carrier gv /\ y IN group_carrier gv
               ==> bf (op gn x) y = bf x (op gn y)) /\
     module_homomorphism r ((gv,e),(gv,e)) frob /\
     (!gn x. gn IN gens /\ x IN group_carrier gv
             ==> frob (op gn x) = op gn (frob x)) /\
     dr IN ring_carrier
            (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     lq IN ring_carrier r /\
     (!x y. x IN group_carrier gv /\ y IN group_carrier gv
            ==> bf (dr (frob x)) (frob y) = ring_mul r lq (bf x y)) /\
     b0 IN group_carrier gv /\ b1 IN group_carrier gv /\
     module_span (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                 (gv,(\t y. t y)) {b0,b1} = group_carrier gv /\
     a IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     b IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     c IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     d IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     frob b0 = group_mul gv (a b0) (c b1) /\
     frob b1 = group_mul gv (b b0) (d b1)
     ==> ring_mul (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) dr
          (ring_sub (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
            (ring_mul (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                      a d)
            (ring_mul (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                      b c)) =
         RESTRICTION (group_carrier gv) (e lq)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    let ths = CONJUNCTS hyp in
    let fcl = CONJUNCTS(MATCH_MP OPERATOR_SUBALGEBRA_FACTS
               (end_itlist CONJ [el 2 ths; el 3 ths; el 4 ths])) in
    let cls = CONJUNCTS(MATCH_MP BILINEAR_FORM_CLAUSES
               (CONJ (el 5 ths) (el 6 ths))) in
    let clos = BETA_RULE(MATCH_MP MODULE_SMUL (el 9 fcl))
    and comm = BETA_RULE(MATCH_MP MODULE_SMUL_SMUL_SYM (el 9 fcl))
    and lqm = MATCH_MP (el 7 fcl) (el 13 ths) in
    let frs = CONJUNCTS(REWRITE_RULE
               [module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] (el 10 ths)) in
    SUBGOAL_THEN
     `!t x y. t IN ring_carrier
                    (cohcarrier_heckedata_op_subalgebra (r:A ring)
                       (gv:B group,e:A->B->B) (gens:G->bool)
                       (op:G->B->B)) /\
              x IN group_carrier gv /\ y IN group_carrier gv
              ==> (bf:B->B->A) (t x) y = bf x (t y)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      MATCH_MP_TAC OPERATOR_SUBALGEBRA_INDUCT THEN
      REWRITE_TAC[el 2 ths; el 3 ths; el 4 ths] THEN
      SIMP_TAC[RESTRICTION_DEFINED] THEN
      REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[el 9 ths; el 1 cls; el 2 cls; el 3 cls; el 4 cls;
                   el 5 cls; el 6 cls; el 7 cls; el 8 cls; clos] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC comm THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t x. t IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra (r:A ring)
                     (gv:B group,e:A->B->B) (gens:G->bool)
                     (op:G->B->B)) /\
            x IN group_carrier gv
            ==> (frob:B->B) (t x) = t (frob x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      MATCH_MP_TAC OPERATOR_SUBALGEBRA_INDUCT THEN
      REWRITE_TAC[el 2 ths; el 3 ths; el 4 ths] THEN
      SIMP_TAC[RESTRICTION_DEFINED; el 0 frs] THEN
      REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[el 11 ths; el 1 frs; el 2 frs; el 3 frs; el 4 frs;
                   clos];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier gv
          ==> ?s t. s IN ring_carrier
                          (cohcarrier_heckedata_op_subalgebra (r:A ring)
                             (gv:B group,e:A->B->B) (gens:G->bool)
                             (op:G->B->B)) /\
                    t IN ring_carrier
                          (cohcarrier_heckedata_op_subalgebra r (gv,e)
                             gens op) /\
                    w = group_mul gv (s b0) (t b1)`
    ASSUME_TAC THENL
     [MP_TAC(el 17 ths) THEN
      REWRITE_TAC
       [SPEC `{b1:B}` (MATCH_MP MODULE_SPAN_INSERT
          (CONJ (el 9 fcl) (el 15 ths)));
        MATCH_MP MODULE_SPAN_SING (CONJ (el 9 fcl) (el 16 ths))] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier gv /\ y IN group_carrier gv
            ==> (bf:B->B->A) x (RESTRICTION (group_carrier gv) (e lq) y) =
                ring_mul r lq (bf x y)`
    ASSUME_TAC THENL
     [SIMP_TAC[RESTRICTION_DEFINED; el 4 cls; el 13 ths]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `gv:B group`; `e:A->B->B`;
      `cohcarrier_heckedata_op_subalgebra (r:A ring) (gv:B group,e:A->B->B)
         (gens:G->bool) (op:G->B->B)`;
      `\(t:B->B) (y:B). t y`; `bf:B->B->A`; `frob:B->B`; `dr:B->B`; `lq:A`;
      `RESTRICTION (group_carrier (gv:B group)) ((e:A->B->B) lq)`;
      `b0:B`; `b1:B`; `a:B->B`; `b:B->B`; `c:B->B`; `d:B->B`]
     SELF_ADJOINT_ACTION_SIMILITUDE_DET)) THEN
    ASM_REWRITE_TAC[el 0 ths; el 1 ths; el 9 fcl; el 5 ths; el 6 ths;
                    el 7 ths; el 8 ths; el 12 ths; lqm; el 14 ths;
                    el 15 ths; el 16 ths; el 18 ths; el 19 ths; el 20 ths;
                    el 21 ths; el 22 ths; el 23 ths] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC RING_OF_EXTENSIONAL_MAPS_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`cohcarrier_heckedata_op_subalgebra (r:A ring) (gv:B group,e:A->B->B)
         (gens:G->bool) (op:G->B->B)`;
      `group_carrier (gv:B group)`] THEN
    ASM_SIMP_TAC[el 0 fcl; el 1 fcl; RESTRICTION_DEFINED; RING_MUL; RING_SUB;
                 lqm; el 12 ths; el 18 ths; el 19 ths; el 20 ths;
                 el 21 ths]));;

(* ------------------------------------------------------------------------- *)
(* The same for a basis b0, b1 over the algebra and a natural number l as    *)
(* the multiplier: dr * (a * d - b * c) = l in the algebra.                  *)
(* ------------------------------------------------------------------------- *)

let OPERATOR_SUBALGEBRA_SIMILITUDE_DET_BASIS = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
    (bf:B->B->A) frob dr l b0 b1 a b c d.
     field r /\ ~(ring_add r (ring_1 r) (ring_1 r) = ring_0 r) /\
     module r (gv,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((gv,e),(gv,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier gv
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     (!y. y IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (\x. bf x y)) /\
     (!x. x IN group_carrier gv
          ==> module_homomorphism r ((gv,e),ring_module r) (bf x)) /\
     (!v. v IN group_carrier gv ==> bf v v = ring_0 r) /\
     (!x. x IN group_carrier gv /\
          (!y. y IN group_carrier gv ==> bf x y = ring_0 r)
          ==> x = group_id gv) /\
     (!gn x y. gn IN gens /\ x IN group_carrier gv /\ y IN group_carrier gv
               ==> bf (op gn x) y = bf x (op gn y)) /\
     module_homomorphism r ((gv,e),(gv,e)) frob /\
     (!gn x. gn IN gens /\ x IN group_carrier gv
             ==> frob (op gn x) = op gn (frob x)) /\
     dr IN ring_carrier
            (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     (!x y. x IN group_carrier gv /\ y IN group_carrier gv
            ==> bf (dr (frob x)) (frob y) =
                ring_mul r (ring_of_num r l) (bf x y)) /\
     module_basis (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                  (gv,(\t y. t y)) {b0,b1} /\
     a IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     b IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     c IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     d IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) /\
     frob b0 = group_mul gv (a b0) (c b1) /\
     frob b1 = group_mul gv (b b0) (d b1)
     ==> ring_mul (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) dr
          (ring_sub (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
            (ring_mul (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                      a d)
            (ring_mul (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                      b c)) =
         ring_of_num (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op) l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    let ths = CONJUNCTS hyp in
    let fcl = CONJUNCTS(MATCH_MP OPERATOR_SUBALGEBRA_FACTS
               (end_itlist CONJ [el 2 ths; el 3 ths; el 4 ths])) in
    let mem = REWRITE_RULE[INSERT_SUBSET; EMPTY_SUBSET]
               (MATCH_MP MODULE_BASIS_SUBSET (el 14 ths))
    and spn = CONJUNCT2(REWRITE_RULE[module_basis] (el 14 ths)) in
    REWRITE_TAC[el 8 fcl] THEN
    MATCH_MP_TAC OPERATOR_SUBALGEBRA_SIMILITUDE_DET THEN
    MAP_EVERY EXISTS_TAC [`bf:B->B->A`; `frob:B->B`; `b0:B`; `b1:B`] THEN
    REWRITE_TAC[RING_OF_NUM; mem; spn] THEN
    REWRITE_TAC(map (fun i -> el i ths)
     [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 15; 16; 17; 18; 19;
      20])));;

the_interface := mg_pair_det_alg_saved_interface;;
type_invention_error := mg_pair_det_alg_saved_tie;;
