(* ========================================================================= *)
(* The Gauss prolongation of the q-expansion function field.                 *)
(*                                                                           *)
(* Let L be a field with a homomorphism from Q, v a valuation subring of L   *)
(* with maximal ideal m and residue field kk = v/m, G a subgroup of SL2(Z)   *)
(* containing T, and FF the q-expansion function field of G over L (the      *)
(* base change of the field over Q). The series of FF that are quotients     *)
(* x / y of series with coefficients in v, y with a coefficient outside m,   *)
(* form a valuation subring W of FF, and the reduction of coefficients       *)
(* x / y |-> (x mod m) / (y mod m) is a regular prolongation of v with       *)
(* residue field the q-expansion function field of G over kk                 *)
(* (EXISTS_REGULAR_PROLONGATION_LBC_QEXP_FIELD).                             *)
(*                                                                           *)
(* The ring W, its reduction as a homomorphism to kk((q)) with kernel the    *)
(* nonunits, and the surjectivity onto the field over kk are in              *)
(* FLT/qexpresfield_gauss.ml. What is proved here is that the reduction      *)
(* takes its values in the field over kk, and the assembly. Every element    *)
(* of FF is a quotient of two L-linear combinations of q-expansions of       *)
(* forms of one weight with integer coefficients (QEXP_FIELD_FRAC_FORM);     *)
(* the integer q-expansions of the forms of a weight are a saturated         *)
(* lattice (INT_QEXP_LATTICE_SUBGROUP, INT_QEXP_LATTICE_SATURATED), so by    *)
(* POWSER_EXISTS_EQ_C_MUL_MAP_OF_MEM_SPAN_OF_SATURATED each combination is a *)
(* constant times a series over v whose reduction is a nonzero               *)
(* kk-combination of the same q-expansions (QEXP_FIELD_PRIMITIVE_FRAC_FORM), *)
(* and a quotient of two such combinations lies in the field over kk         *)
(* (INT_QEXP_SPAN_DIV_IN_QEXP_FIELD).                                        *)
(* ========================================================================= *)

needs "FLT/mg_ffk_joins.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_basechangediv.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/powserspansat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_alg.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/integralfinite.ml";;
needs "FLT/curveintmodel.ml";;
needs "FLT/curveprolong.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/qexpresfield_int.ml";;
needs "FLT/modcurve_charpred.ml";;
needs "FLT/qexpresfield_gauss.ml";;

let mg_ffk_gaussrp_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The power series in one variable are all the functions with values in the *)
(* ring; the units of a subring of a field.                                  *)
(* ------------------------------------------------------------------------- *)

let POWSER_RING_1_IN_CARRIER = prove
 (`!(k:A ring) (f:(1->num)->A).
        f IN ring_carrier(powser_ring k (:1)) <=> !m. f m IN ring_carrier k`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; SUBSET_UNIV;
              INFINITE; FINITE_MONOMIAL_VARS_1]);;

let RING_UNIT_SUBRING_GENERATED_FIELD = prove
 (`!(k:A ring) b x.
        field k /\ b subring_of k /\ x IN b
        ==> (ring_unit (subring_generated k b) x <=>
             ~(x = ring_0 k) /\ ring_inv k x IN b)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_unit; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_mul k (ring_0 k) (y:A) = ring_1 k` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      SUBGOAL_THEN `ring_inv k (x:A) = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN EXISTS_TAC `ring_inv k (x:A)` THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice of the integer q-expansions of the forms of weight w for G:   *)
(* a subgroup of Z[[q]], saturated, with products in the sum of the weights. *)
(* ------------------------------------------------------------------------- *)

let INT_QEXP_LATTICE_SUBGROUP = prove
 (`!G w. ring_mat2 (&1) (&1) (&0) (&1) IN G
         ==> {p:(1->num)->int | ?gm. modular_form (w) G gm /\ is_integral_qexp
             gm p} subgroup_of ring_additive_group (powser_ring integer_ring
                 (:1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[POWSER_RING_1_IN_CARRIER; INTEGER_RING; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\z:complex. Cx(&0)` THEN
    REWRITE_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_0; POWSER_RING_CLAUSES;
                poly_0; INTEGER_RING] THEN
    MP_TAC(SPEC `&0:int` IS_INTEGRAL_QEXP_CONST) THEN
    REWRITE_TAC[int_of_num_th] THEN SIMP_TAC[];
    X_GEN_TAC `p:((1->num)->int)` THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\z:complex. --((gm:complex->complex) z)` THEN
    MP_TAC(ISPECL [`gm:complex->complex`; `gm:complex->complex`;
                   `p:((1->num)->int)`; `p:((1->num)->int)`]
                       IS_INTEGRAL_QEXP_ADD_NEG_QEXP1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW];
      SIMP_TAC[]] THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `(\z. --((gm:complex->complex) z)) = (\z. --Cx(&1) * gm z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC MODULAR_FORM_CMUL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:((1->num)->int)`; `q:((1->num)->int)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `gm:complex->complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\z:complex. (gm:complex->complex) z + g' z` THEN
    ASM_SIMP_TAC[MODULAR_FORM_ADD] THEN
    MP_TAC(ISPECL [`gm:complex->complex`; `g':complex->complex`;
                   `p:((1->num)->int)`; `q:((1->num)->int)`]
                       IS_INTEGRAL_QEXP_ADD_NEG_QEXP1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW];
      SIMP_TAC[]]]);;

let INT_QEXP_LATTICE_SATURATED = prove
 (`!G w (n:int) (p:((1->num)->int)).
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\ ~(n = &0) /\
            (\i. n * p i) IN {p:(1->num)->int |
            ?gm. modular_form (w) G gm /\ is_integral_qexp gm p}
        ==> p IN {p:(1->num)->int | ?gm. modular_form (w) G gm /\
            is_integral_qexp gm p}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `gm:complex->complex` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `\z:complex. inv(Cx(real_of_int n)) * (gm:complex->complex) z`
  THEN
  ASM_SIMP_TAC[MODULAR_FORM_CMUL] THEN
  MP_TAC(ISPECL [`inv(Cx(real_of_int n))`; `gm:complex->complex`]
    QEXP1_CMUL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[IS_INTEGRAL_QEXP; CONJUNCT2 th]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IS_INTEGRAL_QEXP]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `~(Cx(real_of_int n) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[int_mul_th; CX_MUL] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID]);;

let INT_QEXP_LATTICE_MUL = prove
 (`!G w w' (p:((1->num)->int)) (q:((1->num)->int)).
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\
            p IN {p:(1->num)->int | ?gm. modular_form (w) G
            gm /\ is_integral_qexp gm p} /\ q IN {p:(1->num)->int | ?gm.
                modular_form (w') G gm /\ is_integral_qexp gm p}
        ==> ring_mul (powser_ring integer_ring (:1)) p q IN {p:(1->num)->int |
            ?gm. modular_form (w + w') G gm /\ is_integral_qexp gm p}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `gm:complex->complex` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `\z:complex. (gm:complex->complex) z * g' z` THEN
  ASM_SIMP_TAC[MODULAR_FORM_PRODUCT] THEN
  MP_TAC(ISPECL [`gm:complex->complex`; `g':complex->complex`;
                 `p:((1->num)->int)`; `q:((1->num)->int)`]
                     IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW];
    SIMP_TAC[]]);;

let INT_QEXP_LATTICE_ONE = prove
 (`!G. ring_1 (powser_ring integer_ring (:1)) IN {p:(1->num)->int | ?gm.
     modular_form (0) G gm /\ is_integral_qexp gm p}`,
  GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `\z:complex. Cx(&1)` THEN
  REWRITE_TAC[MODULAR_FORM_CONST; POWSER_RING_CLAUSES; poly_1;
              INTEGER_RING] THEN
  MP_TAC(SPEC `&1:int` IS_INTEGRAL_QEXP_CONST) THEN
  REWRITE_TAC[int_of_num_th] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integer series in K[[q]] and in K((q)), and a cancellation in fields.     *)
(* ------------------------------------------------------------------------- *)

let INT_SERIES_POWSER_CLAUSES = prove
 (`!kf:A ring.
        (!q:((1->num)->int). ring_of_int (kf:A ring) o q IN
            ring_carrier(powser_ring (kf:A ring) (:1))) /\
        (!p q:((1->num)->int). ring_mul (powser_ring (kf:A ring) (:1))
            (ring_of_int (kf:A ring) o p) (ring_of_int (kf:A ring) o q) =
                    ring_of_int (kf:A ring) o ring_mul (powser_ring
                        integer_ring (:1)) p q) /\
        (!p:((1->num)->int). int_series_c (kf:A ring) p = laurent_embed (kf:A
            ring) (ring_of_int (kf:A ring) o p))`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[POWSER_RING_1_IN_CARRIER; o_THM; RING_OF_INT];
    MP_TAC(ISPECL [`integer_ring`; `kf:A ring`; `ring_of_int (kf:A ring)`;
        `(:1)`]
      RING_HOMOMORPHISM_POWSER_RINGS) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[POWSER_RING_1_IN_CARRIER; INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[INT_SERIES_C; o_DEF]]);;

let FIELD_DIV_RMUL_CANCEL = prove
 (`!r a b:A.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r)
        ==> ring_mul r (ring_div r a b) b = a`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
               RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The K-span in K[[q]] of the lattice of weight w, times an element of the  *)
(* lattice of weight w', lies in the span of weight w + w'.                  *)
(* ------------------------------------------------------------------------- *)

let INT_QEXP_SPAN_MUL_LATTICE = prove
 (`!(kf:A ring) G w w' (U:(1->num)->A) (n:((1->num)->int)).
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\
            U IN ring_span (kf:A ring,powser_ring (kf:A ring)
            (:1)) (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
                ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm.
                modular_form (w) G gm /\ is_integral_qexp gm p}) /\ n IN
                {p:(1->num)->int | ?gm. modular_form (w') G gm /\
                is_integral_qexp gm p}
        ==> ring_mul (powser_ring (kf:A ring) (:1)) U (ring_of_int (kf:A ring)
            o n) IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1))
                (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int. ring_of_int
                (kf:A ring) o p) {p:(1->num)->int | ?gm. modular_form (w + w')
                G gm /\ is_integral_qexp gm p})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))
  THEN
  STRIP_ASSUME_TAC(ISPEC `kf:A ring` INT_SERIES_POWSER_CLAUSES) THEN
  SUBGOAL_THEN
   `!U. U IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1)) (poly_const
       (kf:A ring)) (IMAGE (\p:(1->num)->int. ring_of_int (kf:A ring) o p)
           {p:(1->num)->int | ?gm. modular_form (w) G gm /\ is_integral_qexp gm
           p})
        ==> U IN ring_carrier(powser_ring (kf:A ring) (:1)) /\
            ring_mul (powser_ring (kf:A ring) (:1)) U (ring_of_int (kf:A ring)
                o (n:((1->num)->int))) IN ring_span (kf:A ring,powser_ring
                    (kf:A ring) (:1)) (poly_const (kf:A ring)) (IMAGE
                    (\p:(1->num)->int. ring_of_int (kf:A ring) o p)
                    {p:(1->num)->int | ?gm. modular_form (w + w') G gm /\
                    is_integral_qexp gm p})`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC ring_span_INDUCT THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_SPAN_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:((1->num)->int)` THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]
        THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mul (powser_ring integer_ring (:1)) (p:((1->num)->int)) n`
        THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_QEXP_LATTICE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_ADD_RDISTRIB; RING_SPAN_ADD];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC; RING_SPAN_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Every element x of the ring generated by the constants and the ratios of  *)
(* integral forms is a quotient U / n: x * n = U with U in the K-span of the *)
(* lattice of some weight w and n a nonzero element of that lattice.         *)
(* ------------------------------------------------------------------------- *)

let INT_FORM_RATIOS_SUBRING_FRAC_FORM =
  let id_add = RING_RULE
   `ring_mul (r:A ring) (ring_add r x y) (ring_mul r a b) =
    ring_add r (ring_mul r (ring_mul r x a) b)
               (ring_mul r (ring_mul r y b) a)`
  and id_scal = RING_RULE
   `ring_mul (r:A ring) (ring_mul r c x) a = ring_mul r c (ring_mul r x a)` in
  prove
 (`!(kf:A ring) G x.
        field kf /\ (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
        x IN ring_carrier
              (subring_generated (laurent_field kf)
                (IMAGE (laurent_const kf) (ring_carrier kf) UNION
                 int_form_ratios_c kf G))
        ==> ?w U (n:((1->num)->int)).
               U IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1))
                   (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
                       ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm.
                       modular_form (w) G gm /\ is_integral_qexp gm p}) /\ U IN
                       ring_carrier(powser_ring (kf:A ring) (:1)) /\
               n IN {p:(1->num)->int | ?gm. modular_form (w) G gm /\
                   is_integral_qexp gm p} /\
               ~(int_series_c (kf:A ring) n = ring_0(laurent_field (kf:A
                   ring))) /\
               ring_mul (laurent_field (kf:A ring)) x (int_series_c (kf:A ring)
                   n) = laurent_embed (kf:A ring) U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (kf:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `kf:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (kf:A ring)`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT2) THEN
  MP_TAC(ISPEC `kf:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                 POWSER_RING_1_IN_CARRIER; INTEGER_RING; IN_UNIV]) THEN
  MP_TAC(ISPEC `kf:A ring` INT_SERIES_POWSER_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `ring_1(laurent_field (kf:A ring)) IN int_form_ratios_c (kf:A
      ring) G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:A ring`; `G:mat2->bool`; `ring_1(powser_ring
       integer_ring (:1))`;
                   `ring_1(powser_ring integer_ring (:1))`]
                       INT_FORM_RATIOS_C_DIV) THEN
    ASM_SIMP_TAC[RING_DIV_1; RING_1; FIELD_NONTRIVIAL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC `G:mat2->bool` INT_QEXP_LATTICE_ONE) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:A ring`; `laurent_field (kf:A ring)`; `laurent_const (kf:A
      ring)`; `int_form_ratios_c (kf:A ring) G`]
    RING_SPAN_MUL_CLOSED_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_FORM_RATIOS_C_SUBSET_LAURENT_FIELD] THEN
    MAP_EVERY X_GEN_TAC [`y:(((1->num)->A)#((1->num)->A)->bool)`;
        `z:(((1->num)->A)#((1->num)->A)->bool)`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`kf:A ring`; `G:mat2->bool`;
        `y:(((1->num)->A)#((1->num)->A)->bool)`;
            `z:(((1->num)->A)#((1->num)->A)->bool)`]
      INT_FORM_RATIOS_C_CLOSED) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `!x. x IN ring_span (kf:A ring,laurent_field (kf:A ring)) (laurent_const
       (kf:A ring)) (int_form_ratios_c (kf:A ring) G)
        ==> x IN ring_carrier(laurent_field (kf:A ring)) /\
            ?w U (n:((1->num)->int)).
               U IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1))
                   (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
                       ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm.
                       modular_form (w) G gm /\ is_integral_qexp gm p}) /\ U IN
                       ring_carrier(powser_ring (kf:A ring) (:1)) /\
               n IN {p:(1->num)->int | ?gm. modular_form (w) G gm /\
                   is_integral_qexp gm p} /\
               ~(int_series_c (kf:A ring) n = ring_0(laurent_field (kf:A
                   ring))) /\
               ring_mul (laurent_field (kf:A ring)) x (int_series_c (kf:A ring)
                   n) = laurent_embed (kf:A ring) U`
  (fun th -> FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT2 o MATCH_MP th)) THEN
  MATCH_MP_TAC ring_span_INDUCT THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN
    MAP_EVERY EXISTS_TAC [`0`; `ring_0(powser_ring (kf:A ring) (:1))`;
        `ring_1(powser_ring integer_ring (:1))`] THEN
    ASM_SIMP_TAC[RING_SPAN_0; INT_QEXP_LATTICE_ONE; RING_MUL_LZERO; RING_0;
                 RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[INT_FORM_RATIOS_C; IN_ELIM_THM]) ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:num` (X_CHOOSE_THEN `f1:complex->complex`
     (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN `pf:((1->num)->int)`
       (X_CHOOSE_THEN `pg:((1->num)->int)` STRIP_ASSUME_TAC))))) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_of_int (kf:A ring) o (pf:((1->num)->int)) IN ring_span
        (kf:A ring,powser_ring (kf:A ring) (:1)) (poly_const (kf:A ring))
            (IMAGE (\p:(1->num)->int. ring_of_int (kf:A ring) o p)
            {p:(1->num)->int | ?gm. modular_form (w1) G gm /\ is_integral_qexp
            gm p})` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `pf:((1->num)->int)` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(pg:((1->num)->int)) IN {p:(1->num)->int | ?gm. modular_form
        (w1) G gm /\ is_integral_qexp gm p}` ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`w1:num`; `ring_of_int (kf:A ring) o
        (pf:((1->num)->int))`; `pg:((1->num)->int)`] THEN
    ASM_SIMP_TAC[FIELD_DIV_RMUL_CANCEL] THEN
    REWRITE_TAC[INT_SERIES_POWSER_CLAUSES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:(((1->num)->A)#((1->num)->A)->bool)`;
       `z:(((1->num)->A)#((1->num)->A)->bool)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `w1:num` (X_CHOOSE_THEN `U1:(1->num)->A`
         (X_CHOOSE_THEN `n1:((1->num)->int)` STRIP_ASSUME_TAC))))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `w2:num` (X_CHOOSE_THEN `U2:(1->num)->A`
         (X_CHOOSE_THEN `n2:((1->num)->int)` STRIP_ASSUME_TAC))))) THEN
    SUBGOAL_THEN
     `ring_mul (powser_ring (kf:A ring) (:1)) U1 (ring_of_int (kf:A ring) o
         (n2:((1->num)->int))) IN ring_span (kf:A ring,powser_ring (kf:A ring)
             (:1)) (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
             ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm. modular_form
             (w1 + w2) G gm /\ is_integral_qexp gm p}) /\
      ring_mul (powser_ring (kf:A ring) (:1)) U2 (ring_of_int (kf:A ring) o
          (n1:((1->num)->int))) IN ring_span (kf:A ring,powser_ring (kf:A ring)
              (:1)) (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
              ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm. modular_form
              (w1 + w2) G gm /\ is_integral_qexp gm p})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ONCE_REWRITE_TAC[ADD_SYM]] THEN
      MATCH_MP_TAC INT_QEXP_SPAN_MUL_LATTICE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (powser_ring integer_ring (:1)) (n1:((1->num)->int))
        n2 IN {p:(1->num)->int | ?gm. modular_form (w1 + w2) G gm /\
            is_integral_qexp gm p}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_QEXP_LATTICE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_mul (laurent_field (kf:A ring)) (int_series_c (kf:A ring)
         (n1:((1->num)->int))) (int_series_c (kf:A ring) (n2:((1->num)->int)))
             = ring_0(laurent_field (kf:A ring)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`w1 + w2:num`;
      `ring_add (powser_ring (kf:A ring) (:1)) (ring_mul (powser_ring (kf:A
          ring) (:1)) U1 (ring_of_int (kf:A ring) o (n2:((1->num)->int))))
                       (ring_mul (powser_ring (kf:A ring) (:1)) U2 (ring_of_int
                           (kf:A ring) o (n1:((1->num)->int))))`;
      `ring_mul (powser_ring integer_ring (:1)) (n1:((1->num)->int)) n2`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SPAN_ADD] THEN
    TRANS_TAC EQ_TRANS
     `ring_add (laurent_field (kf:A ring))
       (ring_mul (laurent_field (kf:A ring)) (ring_mul (laurent_field (kf:A
           ring)) y (int_series_c (kf:A ring) (n1:((1->num)->int))))
               (int_series_c (kf:A ring) n2))
       (ring_mul (laurent_field (kf:A ring)) (ring_mul (laurent_field (kf:A
           ring)) z (int_series_c (kf:A ring) (n2:((1->num)->int))))
               (int_series_c (kf:A ring) n1))`
    THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC id_add THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_SERIES_POWSER_CLAUSES] THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `y:(((1->num)->A)#((1->num)->A)->bool)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w1:num` (X_CHOOSE_THEN `U1:(1->num)->A`
       (X_CHOOSE_THEN `n1:((1->num)->int)` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `poly_const (kf:A ring) a IN ring_carrier(powser_ring (kf:A
      ring) (:1))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:A ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w1:num`; `ring_mul (powser_ring (kf:A ring) (:1)) (poly_const (kf:A ring)
       a) U1`; `n1:((1->num)->int)`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SPAN_MUL] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (laurent_field (kf:A ring)) (laurent_const (kf:A ring) a)
       (ring_mul (laurent_field (kf:A ring)) y (int_series_c (kf:A ring)
           (n1:((1->num)->int))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC id_scal THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[laurent_const]]);;

(* ------------------------------------------------------------------------- *)
(* Every nonzero element of the q-expansion function field is a quotient of  *)
(* two nonzero elements of the K-span of the lattice of one weight.          *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_FRAC_FORM =
  let id3 = RING_RULE
   `ring_mul (r:A ring) q (ring_mul r (ring_mul r b c) d) =
    ring_mul r (ring_mul r (ring_mul r q b) d) c` in
  prove
 (`!(kf:A ring) G f.
        field kf /\ (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
        f IN ring_carrier(qexp_function_field_c kf G) /\
        ~(f = ring_0(laurent_field kf))
        ==> ?w vs ws.
              vs IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1))
                  (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
                      ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm.
                      modular_form (w) G gm /\ is_integral_qexp gm p}) /\ ws IN
                      ring_span (kf:A ring,powser_ring (kf:A ring) (:1))
                      (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
                      ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm.
                      modular_form (w) G gm /\ is_integral_qexp gm p}) /\
              ~(vs = ring_0(powser_ring (kf:A ring) (:1))) /\ ~(ws =
                  ring_0(powser_ring (kf:A ring) (:1))) /\
              ring_mul (laurent_field (kf:A ring)) f (laurent_embed (kf:A ring)
                  ws) = laurent_embed (kf:A ring) vs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (kf:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (kf:A ring)`; `IMAGE (laurent_const (kf:A ring))
       (ring_carrier kf) UNION int_form_ratios_c (kf:A ring) G`;
           `f:(((1->num)->A)#((1->num)->A)->bool)`]
   SUBFIELD_GENERATED_QUOTIENTS) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(((1->num)->A)#((1->num)->A)->bool)`
      (X_CHOOSE_THEN `b:(((1->num)->A)#((1->num)->A)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))))) THEN
  SUBGOAL_THEN
   `(a:(((1->num)->A)#((1->num)->A)->bool)) IN ring_carrier(laurent_field (kf:A
       ring)) /\ (b:(((1->num)->A)#((1->num)->A)->bool)) IN
           ring_carrier(laurent_field (kf:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:(((1->num)->A)#((1->num)->A)->bool) = ring_0(laurent_field
      (kf:A ring)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (kf:A ring)`;
       `a:(((1->num)->A)#((1->num)->A)->bool)`;
           `b:(((1->num)->A)#((1->num)->A)->bool)`] FIELD_DIV_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:A ring`; `G:mat2->bool`;
      `a:(((1->num)->A)#((1->num)->A)->bool)`]
    INT_FORM_RATIOS_SUBRING_FRAC_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:num` (X_CHOOSE_THEN `U1:(1->num)->A`
   (X_CHOOSE_THEN `n1:((1->num)->int)` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`kf:A ring`; `G:mat2->bool`;
      `b:(((1->num)->A)#((1->num)->A)->bool)`]
    INT_FORM_RATIOS_SUBRING_FRAC_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:num` (X_CHOOSE_THEN `U2:(1->num)->A`
   (X_CHOOSE_THEN `n2:((1->num)->int)` STRIP_ASSUME_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_SERIES_POWSER_CLAUSES]) THEN
  UNDISCH_THEN `ring_mul (laurent_field (kf:A ring)) a (laurent_embed (kf:A
      ring) (ring_of_int (kf:A ring) o (n1:((1->num)->int)))) = laurent_embed
          (kf:A ring) U1`
   (ASSUME_TAC o SYM) THEN
  UNDISCH_THEN `ring_mul (laurent_field (kf:A ring)) b (laurent_embed (kf:A
      ring) (ring_of_int (kf:A ring) o (n2:((1->num)->int)))) = laurent_embed
          (kf:A ring) U2`
   (ASSUME_TAC o SYM) THEN
  MP_TAC(ISPEC `kf:A ring` INT_SERIES_POWSER_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (kf:A ring)`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT2) THEN
  SUBGOAL_THEN `!q:((1->num)->int). laurent_embed (kf:A ring) (ring_of_int
      (kf:A ring) o q) IN ring_carrier(laurent_field (kf:A ring))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring (kf:A ring) (:1)) U1 (ring_of_int (kf:A ring) o
       (n2:((1->num)->int))) IN ring_span (kf:A ring,powser_ring (kf:A ring)
           (:1)) (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int. ring_of_int
           (kf:A ring) o p) {p:(1->num)->int | ?gm. modular_form (w1 + w2) G gm
           /\ is_integral_qexp gm p}) /\
    ring_mul (powser_ring (kf:A ring) (:1)) U2 (ring_of_int (kf:A ring) o
        (n1:((1->num)->int))) IN ring_span (kf:A ring,powser_ring (kf:A ring)
            (:1)) (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int.
            ring_of_int (kf:A ring) o p) {p:(1->num)->int | ?gm. modular_form
            (w1 + w2) G gm /\ is_integral_qexp gm p})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ONCE_REWRITE_TAC[ADD_SYM]] THEN
    MATCH_MP_TAC INT_QEXP_SPAN_MUL_LATTICE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed (kf:A ring) (ring_mul (powser_ring (kf:A ring) (:1)) U1
       (ring_of_int (kf:A ring) o (n2:((1->num)->int)))) =
    ring_mul (laurent_field (kf:A ring)) (ring_mul (laurent_field (kf:A ring))
        a (laurent_embed (kf:A ring) (ring_of_int (kf:A ring) o
            (n1:((1->num)->int)))))
                    (laurent_embed (kf:A ring) (ring_of_int (kf:A ring) o n2))
                        /\
    laurent_embed (kf:A ring) (ring_mul (powser_ring (kf:A ring) (:1)) U2
        (ring_of_int (kf:A ring) o (n1:((1->num)->int)))) =
    ring_mul (laurent_field (kf:A ring)) (ring_mul (laurent_field (kf:A ring))
        b (laurent_embed (kf:A ring) (ring_of_int (kf:A ring) o
            (n2:((1->num)->int)))))
                    (laurent_embed (kf:A ring) (ring_of_int (kf:A ring) o n1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul (powser_ring (kf:A ring) (:1)) U1 (ring_of_int (kf:A ring) o
       (n2:((1->num)->int))) = ring_0(powser_ring (kf:A ring) (:1))) /\
    ~(ring_mul (powser_ring (kf:A ring) (:1)) U2 (ring_of_int (kf:A ring) o
        (n1:((1->num)->int))) = ring_0(powser_ring (kf:A ring) (:1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `laurent_embed (kf:A ring)`) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w1 + w2:num`; `ring_mul (powser_ring (kf:A ring) (:1)) U1 (ring_of_int
       (kf:A ring) o (n2:((1->num)->int)))`;
    `ring_mul (powser_ring (kf:A ring) (:1)) U2 (ring_of_int (kf:A ring) o
        (n1:((1->num)->int)))`] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (laurent_field (kf:A ring))
     (ring_mul (laurent_field (kf:A ring)) (ring_mul (laurent_field (kf:A
         ring)) (ring_div (laurent_field (kf:A ring)) a b) b)
                      (laurent_embed (kf:A ring) (ring_of_int (kf:A ring) o
                          (n1:((1->num)->int)))))
     (laurent_embed (kf:A ring) (ring_of_int (kf:A ring) o
         (n2:((1->num)->int))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC id3 THEN ASM_SIMP_TAC[RING_DIV];
    ASM_SIMP_TAC[FIELD_DIV_RMUL_CANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of a homomorphism on a power series with              *)
(* coefficients in a subring, and                                            *)
(* a cancellation of quotients.                                              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_INTEGRAL_EMBED = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) (u:(1->num)->B).
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        (!m. u m IN v)
        ==> laurent_embed l u IN laurent_integral_coeffs l v /\
            laurent_coeffmap (l,k) red (laurent_embed l u) =
            laurent_embed k (red o u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:(1->num)->B) IN ring_carrier(powser_ring l (:1)) /\
    (red:B->C) o u IN ring_carrier(powser_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING_1_IN_CARRIER; o_THM] THEN CONJ_TAC THEN
    GEN_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated (l:B ring) v` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LRF_EMBED) THEN
  MP_TAC(ISPEC `k:C ring` LRF_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_embed l (u:(1->num)->B) IN laurent_integral_coeffs l v`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COEFF] THEN ASM_MESON_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_TAC THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[COEFF; o_THM]);;

let FIELD_DIV_DIV_CANCEL =
  let id5 = RING_RULE
   `ring_mul (r:A ring) (ring_mul r x di) (ring_mul r y yi) =
    ring_mul r (ring_mul r y di) (ring_mul r x yi)` in
  prove
 (`!r x y d:A.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        d IN ring_carrier r /\ ~(y = ring_0 r) /\ ~(d = ring_0 r)
        ==> ring_div r (ring_div r x d) (ring_div r y d) = ring_div r x y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
  REWRITE_TAC[ring_div] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (ring_mul r x (ring_inv r d))
               (ring_mul r y (ring_inv r (y:A)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_RID; RING_MUL; RING_INV];
    MATCH_MP_TAC id5 THEN ASM_SIMP_TAC[RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* A quotient of two elements of the K-span of the lattice of one weight     *)
(* lies in the q-expansion function field over K: both are divided by one    *)
(* nonzero element of the lattice, and the quotients of the generators are   *)
(* ratios of integral forms.                                                 *)
(* ------------------------------------------------------------------------- *)

let INT_QEXP_SPAN_DIV_IN_QEXP_FIELD = prove
 (`!(kf:A ring) G w (xs:(1->num)->A) (ys:(1->num)->A).
        field kf /\ xs IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1))
            (poly_const (kf:A ring)) (IMAGE (\p:(1->num)->int. ring_of_int
                (kf:A ring) o p) {p:(1->num)->int | ?gm. modular_form (w) G gm
                /\ is_integral_qexp gm p}) /\ ys IN ring_span (kf:A
                ring,powser_ring (kf:A ring) (:1)) (poly_const (kf:A ring))
                (IMAGE (\p:(1->num)->int. ring_of_int (kf:A ring) o p)
                {p:(1->num)->int | ?gm. modular_form (w) G gm /\
                is_integral_qexp gm p}) /\
        ~(laurent_embed (kf:A ring) ys = ring_0(laurent_field (kf:A ring)))
        ==> ring_div (laurent_field (kf:A ring)) (laurent_embed (kf:A ring) xs)
            (laurent_embed (kf:A ring) ys) IN
                ring_carrier(qexp_function_field_c (kf:A ring) G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (kf:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `kf:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (kf:A ring)`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT2) THEN
  MP_TAC(ISPEC `kf:A ring` INT_SERIES_POWSER_CLAUSES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `!q:((1->num)->int). laurent_embed (kf:A ring) (ring_of_int
      (kf:A ring) o q) IN ring_carrier(laurent_field (kf:A ring))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?p0:((1->num)->int). p0 IN {p:(1->num)->int | ?gm. modular_form (w) G gm /\
       is_integral_qexp gm p} /\ ~(laurent_embed (kf:A ring) (ring_of_int (kf:A
           ring) o p0) = ring_0(laurent_field (kf:A ring)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`]) THEN
    UNDISCH_TAC `~(laurent_embed (kf:A ring) (ys:(1->num)->A) =
        ring_0(laurent_field (kf:A ring)))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!zs. zs IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1)) (poly_const
         (kf:A ring)) (IMAGE (\p:(1->num)->int. ring_of_int (kf:A ring) o p)
             {p:(1->num)->int | ?gm. modular_form (w) G gm /\ is_integral_qexp
             gm p})
          ==> zs IN ring_carrier(powser_ring (kf:A ring) (:1)) /\ laurent_embed
              (kf:A ring) zs = ring_0(laurent_field (kf:A ring))`
    (fun th -> MP_TAC(SPEC `ys:(1->num)->A` th) THEN ASM_REWRITE_TAC[] THEN
               SIMP_TAC[]) THEN
    MATCH_MP_TAC ring_span_INDUCT THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_ADD_LZERO; RING_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (laurent_field (kf:A ring)) (laurent_embed (kf:A ring)
      (ring_of_int (kf:A ring) o (p0:((1->num)->int)))) IN
          ring_carrier(laurent_field (kf:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `field(qexp_function_field_c (kf:A ring) G)` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> ASSUME_TAC(REWRITE_RULE[GSYM QEXP_FUNCTION_FIELD_C]
     (REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED]
       (ISPEC `subfield_generated (laurent_field (kf:A ring)) (IMAGE
           (laurent_const (kf:A ring)) (ring_carrier kf) UNION
               int_form_ratios_c (kf:A ring) G)` th))))
   [RING_0; RING_ADD; RING_MUL] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier kf ==> laurent_const (kf:A ring) a IN
      ring_carrier(qexp_function_field_c (kf:A ring) G)` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:((1->num)->int). p IN {p:(1->num)->int | ?gm. modular_form (w) G gm /\
       is_integral_qexp gm p}
             ==> ring_mul (laurent_field (kf:A ring)) (laurent_embed (kf:A
                 ring) (ring_of_int (kf:A ring) o p)) (ring_inv (laurent_field
                     (kf:A ring)) (laurent_embed (kf:A ring) (ring_of_int (kf:A
                     ring) o (p0:((1->num)->int)))))
                 IN ring_carrier(qexp_function_field_c (kf:A ring) G)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:((1->num)->int)` THEN DISCH_TAC THEN REWRITE_TAC[GSYM
       ring_div] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`kf:A ring`; `G:mat2->bool`; `p:((1->num)->int)`;
        `p0:((1->num)->int)`]
      INT_FORM_RATIOS_C_DIV) THEN
    REWRITE_TAC[INT_SERIES_POWSER_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(p:((1->num)->int)) IN {p:(1->num)->int | ?gm. modular_form
        (w) G gm /\ is_integral_qexp gm p}` THEN
    UNDISCH_TAC `(p0:((1->num)->int)) IN {p:(1->num)->int | ?gm. modular_form
        (w) G gm /\ is_integral_qexp gm p}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:complex->complex` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:complex->complex` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `gm:complex->complex`; `g0:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!zs. zs IN ring_span (kf:A ring,powser_ring (kf:A ring) (:1)) (poly_const
       (kf:A ring)) (IMAGE (\p:(1->num)->int. ring_of_int (kf:A ring) o p)
           {p:(1->num)->int | ?gm. modular_form (w) G gm /\ is_integral_qexp gm
           p})
        ==> zs IN ring_carrier(powser_ring (kf:A ring) (:1)) /\
            ring_mul (laurent_field (kf:A ring)) (laurent_embed (kf:A ring) zs)
                (ring_inv (laurent_field (kf:A ring)) (laurent_embed (kf:A
                    ring) (ring_of_int (kf:A ring) o (p0:((1->num)->int))))) IN
                    ring_carrier(qexp_function_field_c (kf:A ring) G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ring_span_INDUCT THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_0; RING_MUL_LZERO]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_ADD_RDISTRIB];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; GSYM laurent_const; GSYM RING_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xs:(1->num)->A) IN ring_carrier(powser_ring (kf:A ring) (:1)) /\
    (ys:(1->num)->A) IN ring_carrier(powser_ring (kf:A ring) (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (kf:A ring)) (laurent_embed (kf:A ring) xs)
       (laurent_embed (kf:A ring) ys) =
    ring_div (laurent_field (kf:A ring)) (ring_div (laurent_field (kf:A ring))
        (laurent_embed (kf:A ring) xs) (laurent_embed (kf:A ring) (ring_of_int
            (kf:A ring) o (p0:((1->num)->int)))))
                    (ring_div (laurent_field (kf:A ring)) (laurent_embed (kf:A
                        ring) ys) (laurent_embed (kf:A ring) (ring_of_int (kf:A
                            ring) o (p0:((1->num)->int)))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_DIV_CANCEL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (kf:A ring)`; `IMAGE (laurent_const (kf:A ring))
       (ring_carrier kf) UNION int_form_ratios_c (kf:A ring) G`; `ring_div
           (laurent_field (kf:A ring)) (laurent_embed (kf:A ring)
           (xs:(1->num)->A)) (laurent_embed (kf:A ring) (ring_of_int (kf:A
           ring) o (p0:((1->num)->int))))`;
    `ring_div (laurent_field (kf:A ring)) (laurent_embed (kf:A ring)
        (ys:(1->num)->A)) (laurent_embed (kf:A ring) (ring_of_int (kf:A ring) o
            (p0:((1->num)->int))))`]
   RING_DIV_IN_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ring_div]);;

(* ------------------------------------------------------------------------- *)
(* The primitive fraction form: a nonzero f of the q-expansion function      *)
(* field over L satisfies f * w0 = c * u0 with a nonzero constant c and      *)
(* series u0, w0 over v of nonzero reduction, and the quotient of the        *)
(* reductions lies in the q-expansion function field over the residue field. *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_PRIMITIVE_FRAC_FORM =
  let id7 = RING_RULE
   `ring_mul (r:A ring) i (ring_mul r f (ring_mul r d w)) =
    ring_mul r (ring_mul r i d) (ring_mul r f w)` in
  prove
 (`!(L:B ring) v m G f.
        field L /\ valuation_subring L v /\
        maximal_ideal (subring_generated L v) m /\
        (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
        f IN ring_carrier(qexp_function_field_c L G) /\
        ~(f = ring_0(laurent_field L))
        ==> ?c u0 w0.
              c IN ring_carrier L /\ ~(c = ring_0 L) /\
              u0 IN laurent_integral_coeffs (L:B ring) v /\ w0 IN
                  laurent_integral_coeffs (L:B ring) v /\
              ~(laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
                  v) m) (ring_coset (subring_generated L v) m) u0 =
                      ring_0(laurent_field (quotient_ring (subring_generated
                      (L:B ring) v) m))) /\
              ~(laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
                  v) m) (ring_coset (subring_generated L v) m) w0 =
                      ring_0(laurent_field (quotient_ring (subring_generated
                      (L:B ring) v) m))) /\
              ring_mul (laurent_field (L:B ring)) f w0 = ring_mul
                  (laurent_field (L:B ring)) (laurent_const (L:B ring) c) u0 /\
              ring_div (laurent_field (quotient_ring (subring_generated (L:B
                  ring) v) m)) (laurent_coeffmap (L:B ring,quotient_ring
                      (subring_generated L v) m) (ring_coset (subring_generated
                      L v) m) u0) (laurent_coeffmap (L:B ring,quotient_ring
                      (subring_generated L v) m) (ring_coset (subring_generated
                      L v) m) w0) IN ring_carrier(qexp_function_field_c
                      (quotient_ring (subring_generated (L:B ring) v) m) G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of L` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier L` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (L:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (L:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (L:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (L:B ring) v,quotient_ring
      (subring_generated (L:B ring) v) m) (ring_coset (subring_generated (L:B
          ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN v ==> (ring_coset (subring_generated (L:B ring) v) m a
      = ring_0(quotient_ring (subring_generated (L:B ring) v) m) <=> a IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(((1->num)->B)#((1->num)->B)->bool)) IN
      ring_carrier(laurent_field (L:B ring))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:(((1->num)->B)#((1->num)->B)->bool)) IN
         ring_carrier(qexp_function_field_c (L:B ring) G)` THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `G:mat2->bool`;
      `f:(((1->num)->B)#((1->num)->B)->bool)`] QEXP_FIELD_FRAC_FORM)
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `V0:(1->num)->B`
   (X_CHOOSE_THEN `W0:(1->num)->B` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `m:B->bool`; `{p:(1->num)->int | ?gm. modular_form
       (w) G gm /\ is_integral_qexp gm p}`; `V0:(1->num)->B`]
   POWSER_EXISTS_EQ_C_MUL_MAP_OF_MEM_SPAN_OF_SATURATED) THEN
  ASM_SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE; RING_HOMOMORPHISM_POWSER_CONST;
               INT_QEXP_LATTICE_SUBGROUP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_QEXP_LATTICE_SATURATED THEN
    EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cV:B` (X_CHOOSE_THEN `uV:(1->num)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_TAC `iV:1->num`) ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `m:B->bool`; `{p:(1->num)->int | ?gm. modular_form
       (w) G gm /\ is_integral_qexp gm p}`; `W0:(1->num)->B`]
   POWSER_EXISTS_EQ_C_MUL_MAP_OF_MEM_SPAN_OF_SATURATED) THEN
  ASM_SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE; RING_HOMOMORPHISM_POWSER_CONST;
               INT_QEXP_LATTICE_SUBGROUP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_QEXP_LATTICE_SATURATED THEN
    EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cW:B` (X_CHOOSE_THEN `uW:(1->num)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_TAC `iW:1->num`) ASSUME_TAC))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_1_IN_CARRIER;
    MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
     (ASSUME `(v:B->bool) subring_of L`)]) THEN
  SUBGOAL_THEN `field(laurent_field (L:B ring)) /\ field(laurent_field
      (quotient_ring (subring_generated (L:B ring) v) m))` STRIP_ASSUME_TAC
          THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `cW:B`] FIELD_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (L:B ring)`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT2) THEN
  MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `poly_const (L:B ring) cV IN ring_carrier(powser_ring (L:B ring) (:1)) /\
    poly_const (L:B ring) cW IN ring_carrier(powser_ring (L:B ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `L:B ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(uV:(1->num)->B) IN ring_carrier(powser_ring (L:B ring) (:1)) /\
    (uW:(1->num)->B) IN ring_carrier(powser_ring (L:B ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_RING_1_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`;
          `uV:(1->num)->B`]
    LAURENT_COEFFMAP_INTEGRAL_EMBED) THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`;
          `uW:(1->num)->B`]
    LAURENT_COEFFMAP_INTEGRAL_EMBED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_coset (subring_generated (L:B ring) v) m o (uV:(1->num)->B)) IN
       ring_carrier(powser_ring (quotient_ring (subring_generated (L:B ring) v)
           m) (:1)) /\
    (ring_coset (subring_generated (L:B ring) v) m o (uW:(1->num)->B)) IN
        ring_carrier(powser_ring (quotient_ring (subring_generated (L:B ring)
            v) m) (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING_1_IN_CARRIER; o_THM] THEN CONJ_TAC THEN
    GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated (L:B ring) v` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (quotient_ring
      (subring_generated (L:B ring) v) m)`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `~(laurent_embed (quotient_ring (subring_generated (L:B ring) v) m)
       (ring_coset (subring_generated (L:B ring) v) m o (uV:(1->num)->B)) =
           ring_0(laurent_field (quotient_ring (subring_generated (L:B ring) v)
           m))) /\
    ~(laurent_embed (quotient_ring (subring_generated (L:B ring) v) m)
        (ring_coset (subring_generated (L:B ring) v) m o (uW:(1->num)->B)) =
            ring_0(laurent_field (quotient_ring (subring_generated (L:B ring)
            v) m)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (quotient_ring (subring_generated (L:B ring) v)
       m) (:1)`; `laurent_field (quotient_ring (subring_generated (L:B ring) v)
           m)`; `laurent_embed (quotient_ring (subring_generated (L:B ring) v)
           m)`; `ring_coset (subring_generated (L:B ring) v) m o
           (uV:(1->num)->B)`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`powser_ring (quotient_ring (subring_generated (L:B ring) v)
        m) (:1)`; `laurent_field (quotient_ring (subring_generated (L:B ring)
            v) m)`; `laurent_embed (quotient_ring (subring_generated (L:B ring)
            v) m)`; `ring_coset (subring_generated (L:B ring) v) m o
            (uW:(1->num)->B)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o C AP_THM `iV:1->num`);
      DISCH_THEN(MP_TAC o C AP_THM `iW:1->num`)] THEN
    REWRITE_TAC[o_THM; POWSER_RING_CLAUSES; poly_0; poly_const; COND_ID] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (L:B ring)) f (ring_mul (laurent_field (L:B ring))
       (laurent_const (L:B ring) cW) (laurent_embed (L:B ring) uW)) =
    ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) cV)
        (laurent_embed (L:B ring) (uV:(1->num)->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul (laurent_field (L:B ring)) f (laurent_embed (L:B
       ring) (W0:(1->num)->B)) = laurent_embed (L:B ring) V0` THEN
    ASM_SIMP_TAC[GSYM laurent_const];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv L
       cW)) (laurent_const (L:B ring) (cW:B)) = ring_1(laurent_field (L:B
           ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul L (ring_inv L cW) (cW:B) = ring_1 L` THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_const (L:B ring)`) THEN
        ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul L (ring_inv L cW) (cV:B)`; `laurent_embed (L:B ring)
       (uV:(1->num)->B)`;
    `laurent_embed (L:B ring) (uW:(1->num)->B)`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv L
         cW))
       (ring_mul (laurent_field (L:B ring)) f
         (ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (cW:B))
             (laurent_embed (L:B ring) (uW:(1->num)->B))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_mul (laurent_field (L:B ring))
         (ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring)
             (ring_inv L cW)) (laurent_const (L:B ring) (cW:B)))
         (ring_mul (laurent_field (L:B ring)) f (laurent_embed (L:B ring)
             (uW:(1->num)->B)))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LID; RING_MUL];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC id7 THEN
        ASM_SIMP_TAC[RING_INV]];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_INV]];
    MATCH_MP_TAC INT_QEXP_SPAN_DIV_IN_QEXP_FIELD THEN
    EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss lemma for a relation r * w0 = s * (c * u0) of series over v     *)
(* with s and u0 of nonzero reduction: the constant c lies in v, and the     *)
(* relation reduces.                                                         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_INTEGRAL_PRIMITIVE_RELATION =
  let id9 = RING_RULE
   `ring_mul (r:A ring) i (ring_mul r s (ring_mul r d u)) =
    ring_mul r (ring_mul r i d) (ring_mul r s u)` in
  prove
 (`!(L:B ring) v m c r s u0 w0.
        field L /\ valuation_subring L v /\
        maximal_ideal (subring_generated L v) m /\
        c IN ring_carrier L /\ ~(c = ring_0 L) /\
        r IN laurent_integral_coeffs (L:B ring) v /\ s IN
            laurent_integral_coeffs (L:B ring) v /\ u0 IN
                laurent_integral_coeffs (L:B ring) v /\ w0 IN
                laurent_integral_coeffs (L:B ring) v /\
        ~(laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
            (ring_coset (subring_generated L v) m) s = ring_0(laurent_field
                (quotient_ring (subring_generated (L:B ring) v) m))) /\
                ~(laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
                v) m) (ring_coset (subring_generated L v) m) u0 =
                ring_0(laurent_field (quotient_ring (subring_generated (L:B
                ring) v) m))) /\
        ring_mul (laurent_field (L:B ring)) r w0 = ring_mul (laurent_field (L:B
            ring)) s (ring_mul (laurent_field (L:B ring)) (laurent_const (L:B
                ring) c) u0)
        ==> c IN v /\
            ring_mul (laurent_field (quotient_ring (subring_generated (L:B
                ring) v) m)) (laurent_coeffmap (L:B ring,quotient_ring
                    (subring_generated L v) m) (ring_coset (subring_generated L
                    v) m) r) (laurent_coeffmap (L:B ring,quotient_ring
                    (subring_generated L v) m) (ring_coset (subring_generated L
                    v) m) w0) =
            ring_mul (laurent_field (quotient_ring (subring_generated (L:B
                ring) v) m)) (laurent_coeffmap (L:B ring,quotient_ring
                    (subring_generated L v) m) (ring_coset (subring_generated L
                    v) m) s)
              (ring_mul (laurent_field (quotient_ring (subring_generated (L:B
                  ring) v) m)) (laurent_const (quotient_ring (subring_generated
                      (L:B ring) v) m) (ring_coset (subring_generated (L:B
                      ring) v) m c)) (laurent_coeffmap (L:B ring,quotient_ring
                      (subring_generated L v) m) (ring_coset (subring_generated
                      L v) m) u0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of L` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier L` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (L:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (L:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (L:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (L:B ring) v,quotient_ring
      (subring_generated (L:B ring) v) m) (ring_coset (subring_generated (L:B
          ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN v ==> (ring_coset (subring_generated (L:B ring) v) m a
      = ring_0(quotient_ring (subring_generated (L:B ring) v) m) <=> a IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (L:B ring)) /\ field(laurent_field
      (quotient_ring (subring_generated (L:B ring) v) m))` STRIP_ASSUME_TAC
          THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING)
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[subring_of; SUBSET]) THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`]
    LAURENT_COEFFMAP_INTEGRAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`]
    LAURENT_COEFFMAP_INTEGRAL_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a:B. a IN v ==> laurent_const (L:B ring) a IN
      laurent_integral_coeffs (L:B ring) v` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r IN ring_carrier(laurent_field (L:B ring)) /\ s IN
       ring_carrier(laurent_field (L:B ring)) /\
    u0 IN ring_carrier(laurent_field (L:B ring)) /\ w0 IN
        ring_carrier(laurent_field (L:B ring)) /\
    laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
        (ring_coset (subring_generated L v) m) r IN ring_carrier(laurent_field
            (quotient_ring (subring_generated (L:B ring) v) m)) /\
            laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
            (ring_coset (subring_generated L v) m) s IN
            ring_carrier(laurent_field (quotient_ring (subring_generated (L:B
            ring) v) m)) /\
    laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
        (ring_coset (subring_generated L v) m) u0 IN ring_carrier(laurent_field
            (quotient_ring (subring_generated (L:B ring) v) m)) /\
            laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
            (ring_coset (subring_generated L v) m) w0 IN
            ring_carrier(laurent_field (quotient_ring (subring_generated (L:B
            ring) v) m))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(c:B) IN v` THENL
   [SUBGOAL_THEN `laurent_const (L:B ring) (c:B) IN laurent_integral_coeffs
       (L:B ring) v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_mul (laurent_field (L:B ring)) r w0 =
      ring_mul (laurent_field (L:B ring)) s (ring_mul (laurent_field (L:B
          ring)) (laurent_const (L:B ring) (c:B)) u0)` THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeffmap (L:B ring,quotient_ring
        (subring_generated L v) m) (ring_coset (subring_generated L v) m)`)
            THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(TAUT `F ==> p`)] THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:B` o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv L (c:B) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (L:B ring) v`; `m:B->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_UNIT_SUBRING_GENERATED_FIELD; RING_INV_INV;
                 FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset (subring_generated (L:B ring) v) m (ring_inv L
      (c:B)) = ring_0(quotient_ring (subring_generated (L:B ring) v) m)`
          ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1) THEN
  MP_TAC(ISPEC `quotient_ring (subring_generated (L:B ring) v) m`
      LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv L
       (c:B))) (laurent_const (L:B ring) c) = ring_1(laurent_field (L:B ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:B ring`; `c:B`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `laurent_const (L:B
        ring)`) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (L:B ring)) s u0 =
    ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv L
        (c:B))) (ring_mul (laurent_field (L:B ring)) r w0)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (laurent_field (L:B ring))
       (ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv
           L (c:B))) (laurent_const (L:B ring) c))
       (ring_mul (laurent_field (L:B ring)) s u0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC id9 THEN ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL]];
    UNDISCH_THEN
     `ring_mul (laurent_field (L:B ring)) r w0 =
      ring_mul (laurent_field (L:B ring)) s (ring_mul (laurent_field (L:B
          ring)) (laurent_const (L:B ring) (c:B)) u0)` (K ALL_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeffmap (L:B ring,quotient_ring
        (subring_generated L v) m) (ring_coset (subring_generated L v) m)`)
            THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of an element of the Gauss ring lies in the q-expansion     *)
(* function field over the residue field: with f * w0 = c * u0 primitive, c  *)
(* lies in v and the reduction of f is red(c) * (red u0 / red w0).           *)
(* ------------------------------------------------------------------------- *)

let GAUSS_QEXP_FIELD_RED_LOC_IN_QEXP_FIELD =
  let id8 = RING_RULE
   `ring_mul (r:A ring) (ring_mul r f s) w = ring_mul r s (ring_mul r f w)`
  and id11 = RING_RULE
   `ring_mul (r:A ring) (ring_mul r (ring_mul r k q) s) w =
    ring_mul r s (ring_mul r k (ring_mul r q w))` in
  prove
 (`!(L:B ring) v m G f.
        field L /\ valuation_subring L v /\
        maximal_ideal (subring_generated L v) m /\
        (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
        f IN ring_carrier(qexp_function_field_c L G) /\
        f IN laurent_localized_at_ker (L:B ring,quotient_ring
            (subring_generated L v) m) (ring_coset (subring_generated L v) m)
                (laurent_integral_coeffs L v)
        ==> laurent_red_loc (L:B ring,quotient_ring (subring_generated L v) m)
            (ring_coset (subring_generated L v) m) (laurent_integral_coeffs L
                v) f IN ring_carrier(qexp_function_field_c (quotient_ring
                (subring_generated (L:B ring) v) m) G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of L` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (L:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (L:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (L:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (L:B ring) v,quotient_ring
      (subring_generated (L:B ring) v) m) (ring_coset (subring_generated (L:B
          ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN v ==> ring_coset (subring_generated (L:B ring) v) m
      a IN ring_carrier(quotient_ring (subring_generated (L:B ring) v) m)`
          ASSUME_TAC
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated (L:B ring) v` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (L:B ring)) /\ field(laurent_field
      (quotient_ring (subring_generated (L:B ring) v) m))` STRIP_ASSUME_TAC
          THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING)
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[subring_of; SUBSET] th)) THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `quotient_ring (subring_generated (L:B ring) v) m`
      LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MAP_EVERY (fun th -> ASSUME_TAC(REWRITE_RULE[GSYM QEXP_FUNCTION_FIELD_C]
     (REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED]
       (ISPEC `subfield_generated (laurent_field (quotient_ring
           (subring_generated (L:B ring) v) m)) (IMAGE (laurent_const
               (quotient_ring (subring_generated (L:B ring) v) m))
               (ring_carrier (quotient_ring (subring_generated L v) m)) UNION
               int_form_ratios_c (quotient_ring (subring_generated L v) m) G)`
               th))))
   [RING_0; RING_MUL] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier(quotient_ring (subring_generated (L:B
      ring) v) m) ==> laurent_const (quotient_ring (subring_generated (L:B
          ring) v) m) a IN ring_carrier(qexp_function_field_c (quotient_ring
          (subring_generated (L:B ring) v) m) G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  ASM_CASES_TAC `f:(((1->num)->B)#((1->num)->B)->bool) = ring_0(laurent_field
      (L:B ring))` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
        m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`;
            `laurent_integral_coeffs (L:B ring) v`]
      LAURENT_RED_LOC_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`;
          `laurent_integral_coeffs (L:B ring) v`;
          `f:(((1->num)->B)#((1->num)->B)->bool)`]
    LAURENT_RED_LOC_UNIQUE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uniq")) THEN
  UNDISCH_TAC `(f:(((1->num)->B)#((1->num)->B)->bool)) IN
      laurent_localized_at_ker (L:B ring,quotient_ring (subring_generated L v)
          m) (ring_coset (subring_generated L v) m) (laurent_integral_coeffs L
          v)` THEN
  REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r:(((1->num)->B)#((1->num)->B)->bool)` (X_CHOOSE_THEN
       `s:(((1->num)->B)#((1->num)->B)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))))))) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`;
       `f:(((1->num)->B)#((1->num)->B)->bool)`]
   QEXP_FIELD_PRIMITIVE_FRAC_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN
      `u0:(((1->num)->B)#((1->num)->B)->bool)`
   (X_CHOOSE_THEN `w0:(((1->num)->B)#((1->num)->B)->bool)` STRIP_ASSUME_TAC)))
       THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (L:B ring)) (ring_mul (laurent_field (L:B ring)) f
       s) w0 =
    ring_mul (laurent_field (L:B ring)) s (ring_mul (laurent_field (L:B ring))
        (laurent_const (L:B ring) (c:B)) u0)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul (laurent_field (L:B ring)) s (ring_mul
       (laurent_field (L:B ring)) f w0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC id8 THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `m:B->bool`; `c:B`; `ring_mul (laurent_field (L:B
       ring)) f s`;
    `s:(((1->num)->B)#((1->num)->B)->bool)`;
        `u0:(((1->num)->B)#((1->num)->B)->bool)`;
            `w0:(((1->num)->B)#((1->num)->B)->bool)`]
   LAURENT_INTEGRAL_PRIMITIVE_RELATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
       (ring_coset (subring_generated L v) m) s IN ring_carrier(laurent_field
           (quotient_ring (subring_generated (L:B ring) v) m)) /\
           laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
           (ring_coset (subring_generated L v) m) u0 IN
           ring_carrier(laurent_field (quotient_ring (subring_generated (L:B
           ring) v) m)) /\
    laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
        (ring_coset (subring_generated L v) m) w0 IN ring_carrier(laurent_field
            (quotient_ring (subring_generated (L:B ring) v) m)) /\
    laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
        (ring_coset (subring_generated L v) m) (ring_mul (laurent_field (L:B
            ring)) f s) IN ring_carrier(laurent_field (quotient_ring
            (subring_generated (L:B ring) v) m)) /\
    laurent_const (quotient_ring (subring_generated (L:B ring) v) m)
        (ring_coset (subring_generated (L:B ring) v) m (c:B)) IN
            ring_carrier(laurent_field (quotient_ring (subring_generated (L:B
            ring) v) m)) /\
    laurent_const (quotient_ring (subring_generated (L:B ring) v) m)
        (ring_coset (subring_generated (L:B ring) v) m (c:B)) IN
            ring_carrier(qexp_function_field_c (quotient_ring
            (subring_generated (L:B ring) v) m) G)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (quotient_ring (subring_generated (L:B ring) v) m))
       (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
           (ring_coset (subring_generated L v) m) u0) (laurent_coeffmap (L:B
           ring,quotient_ring (subring_generated L v) m) (ring_coset
           (subring_generated L v) m) w0) IN ring_carrier(laurent_field
           (quotient_ring (subring_generated (L:B ring) v) m))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring) v) m))
     (ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring) v)
         m)) (laurent_const (quotient_ring (subring_generated (L:B ring) v) m)
             (ring_coset (subring_generated (L:B ring) v) m (c:B)))
                       (ring_div (laurent_field (quotient_ring
                           (subring_generated (L:B ring) v) m))
                               (laurent_coeffmap (L:B ring,quotient_ring
                               (subring_generated L v) m) (ring_coset
                               (subring_generated L v) m) u0) (laurent_coeffmap
                               (L:B ring,quotient_ring (subring_generated L v)
                               m) (ring_coset (subring_generated L v) m) w0)))
     (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
         (ring_coset (subring_generated L v) m) s) =
    laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
        (ring_coset (subring_generated L v) m) (ring_mul (laurent_field (L:B
            ring)) f s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `laurent_field (quotient_ring (subring_generated (L:B
       ring) v) m)` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
    EXISTS_TAC `laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
        v) m) (ring_coset (subring_generated L v) m)
            (w0:(((1->num)->B)#((1->num)->B)->bool))` THEN
            REWRITE_TAC[CONJ_ASSOC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring) v)
         m)) (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v)
             m) (ring_coset (subring_generated L v) m) s)
       (ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring) v)
           m)) (laurent_const (quotient_ring (subring_generated (L:B ring) v)
               m) (ring_coset (subring_generated (L:B ring) v) m (c:B)))
               (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
               v) m) (ring_coset (subring_generated L v) m) u0))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring) v)
         m)) (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v)
             m) (ring_coset (subring_generated L v) m) s)
       (ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring) v)
           m)) (laurent_const (quotient_ring (subring_generated (L:B ring) v)
               m) (ring_coset (subring_generated (L:B ring) v) m (c:B)))
         (ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring)
             v) m)) (ring_div (laurent_field (quotient_ring (subring_generated
                 (L:B ring) v) m)) (laurent_coeffmap (L:B ring,quotient_ring
                 (subring_generated L v) m) (ring_coset (subring_generated L v)
                 m) u0) (laurent_coeffmap (L:B ring,quotient_ring
                 (subring_generated L v) m) (ring_coset (subring_generated L v)
                 m) w0))
                           (laurent_coeffmap (L:B ring,quotient_ring
                               (subring_generated L v) m) (ring_coset
                                   (subring_generated L v) m) w0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC id11 THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_DIV_RMUL_CANCEL]];
    ALL_TAC] THEN
  USE_THEN "uniq" (MP_TAC o SPECL
   [`ring_mul (laurent_field (L:B ring)) f
       (s:(((1->num)->B)#((1->num)->B)->bool))`;
           `s:(((1->num)->B)#((1->num)->B)->bool)`;
    `ring_mul (laurent_field (quotient_ring (subring_generated (L:B ring) v)
        m)) (laurent_const (quotient_ring (subring_generated (L:B ring) v) m)
            (ring_coset (subring_generated (L:B ring) v) m (c:B)))
       (ring_div (laurent_field (quotient_ring (subring_generated (L:B ring) v)
           m)) (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
               v) m) (ring_coset (subring_generated L v) m) u0)
               (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
               v) m) (ring_coset (subring_generated L v) m) w0))`]) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operations of the q-expansion function field are those of the Laurent *)
(* series.                                                                   *)
(* ------------------------------------------------------------------------- *)

let QEXP_FUNCTION_FIELD_C_RING_OPS = prove
 (`!(k:A ring) G.
        ring_0 (qexp_function_field_c k G) = ring_0 (laurent_field k) /\
        ring_1 (qexp_function_field_c k G) = ring_1 (laurent_field k) /\
        ring_neg (qexp_function_field_c k G) = ring_neg (laurent_field k) /\
        ring_add (qexp_function_field_c k G) = ring_add (laurent_field k) /\
        ring_mul (qexp_function_field_c k G) = ring_mul (laurent_field k)`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss prolongation: the ring of the quotients x / y of series over v  *)
(* with y of nonzero reduction, with the reduction of coefficients, is a     *)
(* regular prolongation of v with residue field the q-expansion function     *)
(* field over the residue field of v.                                        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_REGULAR_PROLONGATION_LBC_QEXP_FIELD =
  let id8 = RING_RULE
   `ring_mul (r:A ring) (ring_mul r f s) w = ring_mul r s (ring_mul r f w)` in
  prove
 (`!(L:B ring) (h:real->B) v m G.
     field L /\ ring_homomorphism (rational_field,L) h /\
     valuation_subring L v /\ maximal_ideal (subring_generated L v) m /\
     G subgroup_of modular_group /\ sl2_t IN G
     ==> ?w r.
           regular_prolongation
            (L,laurent_base_change (rational_field,L) h
                 (qexp_function_field_c rational_field G))
            (laurent_const L) v
            (qexp_function_field_c
               (quotient_ring (subring_generated L v) m) G,
             laurent_const (quotient_ring (subring_generated L v) m) o
             ring_coset (subring_generated L v) m)
            (w,r) /\
           (!f. f IN ring_carrier
                      (laurent_base_change (rational_field,L) h
                         (qexp_function_field_c rational_field G))
                ==> (f IN w <=>
                     ?x y. x IN ring_carrier(laurent_field L) /\
                           y IN ring_carrier(laurent_field L) /\
                           (!i. laurent_coeff L i x IN v) /\
                           (!i. laurent_coeff L i y IN v) /\
                           (?i. ~(laurent_coeff L i y IN m)) /\
                           ring_mul (laurent_field L) f y = x)) /\
           (!y. y IN ring_carrier
                      (laurent_base_change (rational_field,L) h
                         (qexp_function_field_c rational_field G)) /\
                (!i. laurent_coeff L i y IN v)
                ==> y IN w /\
                    r y = laurent_coeffmap
                           (L,quotient_ring (subring_generated L v) m)
                           (ring_coset (subring_generated L v) m) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
      G SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MAT2_TPOW_1] THEN
    UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of L` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier L` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (L:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (L:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (L:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (L:B ring) v,quotient_ring
      (subring_generated (L:B ring) v) m) (ring_coset (subring_generated (L:B
          ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN v ==> (ring_coset (subring_generated (L:B ring) v) m a
      = ring_0(quotient_ring (subring_generated (L:B ring) v) m) <=> a IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> (ring_coset (subring_generated (L:B ring) v) m a =
            ring_0(quotient_ring (subring_generated (L:B ring) v) m) <=>
                ~ring_unit (subring_generated (L:B ring) v) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MP_TAC(ISPECL [`subring_generated (L:B ring) v`; `m:B->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier(quotient_ring (subring_generated (L:B ring) v) m) ==>
       ?a. a IN v /\ ring_coset (subring_generated (L:B ring) v) m a = c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; CARRIER_SUBRING_GENERATED_SUBRING]
    THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (L:B ring)) /\ field(laurent_field
      (quotient_ring (subring_generated (L:B ring) v) m))` STRIP_ASSUME_TAC
          THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `G:mat2->bool`]
    LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING)
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[subring_of; SUBSET] th)) THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lci") THEN
  MP_TAC(ISPECL
   [`L:B ring`; `h:real->B`; `v:B->bool`; `quotient_ring (subring_generated
       (L:B ring) v) m`; `ring_coset (subring_generated (L:B ring) v) m`;
           `G:mat2->bool`]
   VALUATION_SUBRING_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [valuation_subring] th)) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `h:real->B`; `v:B->bool`; `quotient_ring (subring_generated
       (L:B ring) v) m`; `ring_coset (subring_generated (L:B ring) v) m`;
           `G:mat2->bool`]
   RING_HOMOMORPHISM_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `h:real->B`; `v:B->bool`; `quotient_ring (subring_generated
       (L:B ring) v) m`; `ring_coset (subring_generated (L:B ring) v) m`;
           `G:mat2->bool`]
   GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `h:real->B`; `v:B->bool`; `quotient_ring (subring_generated
       (L:B ring) v) m`; `ring_coset (subring_generated (L:B ring) v) m`;
           `G:mat2->bool`]
   GAUSS_QEXP_FUNCTION_FIELD_C_CONST_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `h:real->B`; `v:B->bool`; `quotient_ring (subring_generated
       (L:B ring) v) m`; `ring_coset (subring_generated (L:B ring) v) m`;
           `G:mat2->bool`]
   EXISTS_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m5") THEN
  UNDISCH_THEN
   `!a. a IN v
        ==> (ring_coset (subring_generated (L:B ring) v) m a =
            ring_0(quotient_ring (subring_generated (L:B ring) v) m) <=>
                ~ring_unit (subring_generated (L:B ring) v) a)`
   (K ALL_TAC) THEN
  MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`;
          `laurent_integral_coeffs (L:B ring) v`]
    LAURENT_RED_LOC_EQ_COEFFMAP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!f:(((1->num)->B)#((1->num)->B)->bool). f IN
      ring_carrier(qexp_function_field_c (L:B ring) G) INTER
          laurent_localized_at_ker (L:B ring,quotient_ring (subring_generated L
          v) m) (ring_coset (subring_generated L v) m) (laurent_integral_coeffs
          L v) ==> laurent_red_loc (L:B ring,quotient_ring (subring_generated L
          v) m) (ring_coset (subring_generated L v) m) (laurent_integral_coeffs
          L v) f IN ring_carrier(qexp_function_field_c (quotient_ring
          (subring_generated (L:B ring) v) m) G)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:(((1->num)->B)#((1->num)->B)->bool)` THEN
       REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    MATCH_MP_TAC GAUSS_QEXP_FIELD_RED_LOC_IN_QEXP_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(((1->num)->B)#((1->num)->B)->bool). x IN
       ring_carrier(qexp_function_field_c (L:B ring) G) ==> x IN
           ring_carrier(laurent_field (L:B ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[QEXP_FUNCTION_FIELD_C_RING_OPS]
    (ISPEC `qexp_function_field_c (L:B ring) G` RING_MUL)) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier L ==> laurent_const (L:B ring) a IN
      ring_carrier(qexp_function_field_c (L:B ring) G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE; LAURENT_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:(((1->num)->B)#((1->num)->B)->bool). s IN laurent_integral_coeffs (L:B
       ring) v
             ==> (laurent_coeffmap (L:B ring,quotient_ring (subring_generated L
                 v) m) (ring_coset (subring_generated L v) m) s =
                     ring_0(laurent_field (quotient_ring (subring_generated
                     (L:B ring) v) m)) <=>
                  !i. laurent_coeff L i s IN m)`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `s:(((1->num)->B)#((1->num)->B)->bool)` THEN DISCH_TAC THEN
    USE_THEN "lci" (MP_TAC o SPEC `s:(((1->num)->B)#((1->num)->B)->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `!i. laurent_coeff (L:B ring) i s IN v` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:(((1->num)->B)#((1->num)->B)->bool)) IN
         laurent_integral_coeffs (L:B ring) v` THEN
      SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(fun th -> X_GEN_TAC `i:int` THEN
        MP_TAC(AP_TERM `laurent_coeff (quotient_ring (subring_generated (L:B
            ring) v) m) i` th)) THEN
      ASM_SIMP_TAC[LRF_COEFF_0];
      DISCH_TAC THEN MATCH_MP_TAC(ISPEC `quotient_ring (subring_generated (L:B
          ring) v) m` LAURENT_COEFF_EQ) THEN
      ASM_SIMP_TAC[RING_0; LRF_COEFF_0]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_carrier(qexp_function_field_c (L:B ring) G) INTER
      laurent_localized_at_ker (L:B ring,quotient_ring (subring_generated L v)
          m) (ring_coset (subring_generated L v) m) (laurent_integral_coeffs L
          v)`; `laurent_red_loc (L:B ring,quotient_ring (subring_generated L v)
          m) (ring_coset (subring_generated L v) m) (laurent_integral_coeffs L
          v)`] THEN
  REWRITE_TAC[regular_prolongation] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN EQ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[]] THEN
    REWRITE_TAC[IN_INTER; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:(((1->num)->B)#((1->num)->B)->bool)`
        (X_CHOOSE_THEN `s:(((1->num)->B)#((1->num)->B)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))))) THEN
    ASM_CASES_TAC `x:B = ring_0 L` THENL
     [ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:B ring`; `v:B->bool`; `m:B->bool`; `x:B`;
      `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (x:B)) s`;
          `s:(((1->num)->B)#((1->num)->B)->bool)`; `ring_1(laurent_field (L:B
              ring))`;
      `ring_1(laurent_field (L:B ring))`]
     LAURENT_INTEGRAL_PRIMITIVE_RELATION) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `quotient_ring (subring_generated (L:B ring)
         v) m`; `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`]
        LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      MATCH_MP_TAC id8 THEN ASM_SIMP_TAC[RING_1; LAURENT_CONST]];
    UNDISCH_TAC
     `ring_homomorphism(subring_generated (qexp_function_field_c (L:B ring) G)
         (ring_carrier(qexp_function_field_c (L:B ring) G) INTER
             laurent_localized_at_ker (L:B ring,quotient_ring
             (subring_generated L v) m) (ring_coset (subring_generated L v) m)
             (laurent_integral_coeffs L v)),laurent_field (quotient_ring
             (subring_generated (L:B ring) v) m)) (laurent_red_loc (L:B
             ring,quotient_ring (subring_generated L v) m) (ring_coset
             (subring_generated L v) m) (laurent_integral_coeffs L v))` THEN
    REWRITE_TAC[ring_homomorphism; QEXP_FUNCTION_FIELD_C_RING_OPS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 FORALL_IN_IMAGE];
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE;
                IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC
        `z:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)` THEN DISCH_TAC
            THEN
    USE_THEN "m5" (MP_TAC o SPEC
        `z:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:(((1->num)->B)#((1->num)->B)->bool)`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `gm:(((1->num)->B)#((1->num)->B)->bool)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(((1->num)->B)#((1->num)->B)->bool)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_RING_OPS;
                 RING_UNIT_SUBRING_GENERATED_FIELD] THEN
    CONV_TAC TAUT;
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `f:(((1->num)->B)#((1->num)->B)->bool)` THEN
        REWRITE_TAC[QEXP_FUNCTION_FIELD_C_RING_OPS] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:B ring`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`;
         `f:(((1->num)->B)#((1->num)->B)->bool)`]
     QEXP_FIELD_PRIMITIVE_FRAC_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN
        `u0:(((1->num)->B)#((1->num)->B)->bool)`
     (X_CHOOSE_THEN `w0:(((1->num)->B)#((1->num)->B)->bool)`
         STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `ring_inv L (c:B)` THEN
    MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1) THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv L
         (c:B))) (laurent_const (L:B ring) c) = ring_1(laurent_field (L:B
             ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `c:B`] FIELD_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `laurent_const (L:B
          ring)`) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv L (c:B) IN ring_carrier L /\ f IN ring_carrier(laurent_field
         (L:B ring)) /\
      u0 IN ring_carrier(laurent_field (L:B ring)) /\ w0 IN
          ring_carrier(laurent_field (L:B ring)) /\
      laurent_coeffmap (L:B ring,quotient_ring (subring_generated L v) m)
          (ring_coset (subring_generated L v) m)
              (w0:(((1->num)->B)#((1->num)->B)->bool)) IN
              ring_carrier(laurent_field (quotient_ring (subring_generated (L:B
              ring) v) m))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field (L:B ring)) (ring_mul (laurent_field (L:B ring))
         (laurent_const (L:B ring) (ring_inv L (c:B))) f) w0 = u0`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv
           L (c:B))) (ring_mul (laurent_field (L:B ring)) f w0)`
      THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS
         `ring_mul (laurent_field (L:B ring))
           (ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring)
               (ring_inv L (c:B))) (laurent_const (L:B ring) c)) u0` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[RING_MUL_LID]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring)
        (ring_inv L (c:B))) f IN laurent_localized_at_ker (L:B
            ring,quotient_ring (subring_generated L v) m) (ring_coset
            (subring_generated L v) m) (laurent_integral_coeffs L v)`
    ASSUME_TAC THENL
     [REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`u0:(((1->num)->B)#((1->num)->B)->bool)`;
          `w0:(((1->num)->B)#((1->num)->B)->bool)`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring)
        (ring_inv L (c:B))) f IN
                  ring_carrier(qexp_function_field_c (L:B ring) G)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_INTER] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:B ring`; `quotient_ring (subring_generated (L:B ring) v) m`;
         `v:B->bool`; `ring_coset (subring_generated (L:B ring) v) m`;
             `laurent_integral_coeffs (L:B ring) v`;
      `ring_mul (laurent_field (L:B ring)) (laurent_const (L:B ring) (ring_inv
          L (c:B))) f`; `u0:(((1->num)->B)#((1->num)->B)->bool)`;
              `w0:(((1->num)->B)#((1->num)->B)->bool)`]
     LAURENT_RED_LOC_SPEC) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:(((1->num)->B)#((1->num)->B)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:(((1->num)->B)#((1->num)->B)->bool)) IN
        ring_carrier(laurent_field (L:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_INTER; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `r:(((1->num)->B)#((1->num)->B)->bool)`
         (X_CHOOSE_THEN `s:(((1->num)->B)#((1->num)->B)->bool)`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`r:(((1->num)->B)#((1->num)->B)->bool)`;
          `s:(((1->num)->B)#((1->num)->B)->bool)`] THEN
      USE_THEN "nz" (MP_TAC o SPEC `s:(((1->num)->B)#((1->num)->B)->bool)`)
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[NOT_FORALL_THM] THEN DISCH_TAC THEN
      MAP_EVERY (fun t -> MP_TAC(REWRITE_RULE
         [LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] (ASSUME t)))
       [`(r:(((1->num)->B)#((1->num)->B)->bool)) IN laurent_integral_coeffs
           (L:B ring) v`; `(s:(((1->num)->B)#((1->num)->B)->bool)) IN
               laurent_integral_coeffs (L:B ring) v`] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:(((1->num)->B)#((1->num)->B)->bool)`
          (X_CHOOSE_THEN `y:(((1->num)->B)#((1->num)->B)->bool)`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (X_CHOOSE_TAC `i0:int`) ASSUME_TAC))))))) THEN
      MAP_EVERY EXISTS_TAC [`x:(((1->num)->B)#((1->num)->B)->bool)`;
          `y:(((1->num)->B)#((1->num)->B)->bool)`] THEN
      SUBGOAL_THEN `(x:(((1->num)->B)#((1->num)->B)->bool)) IN
          laurent_integral_coeffs (L:B ring) v /\
              (y:(((1->num)->B)#((1->num)->B)->bool)) IN
              laurent_integral_coeffs (L:B ring) v` STRIP_ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "nz" (MP_TAC o SPEC `y:(((1->num)->B)#((1->num)->B)->bool)`)
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_FORALL_THM] THEN
      EXISTS_TAC `i0:int` THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:(((1->num)->B)#((1->num)->B)->bool)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:(((1->num)->B)#((1->num)->B)->bool)) IN
        laurent_integral_coeffs (L:B ring) v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_INTER]]);;

the_interface := mg_ffk_gaussrp_saved_interface;;
