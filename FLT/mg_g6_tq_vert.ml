(* ========================================================================= *)
(* The other valuations of the field of the Hecke correspondence at q over   *)
(* the Gauss valuation of X_1(M), q exactly once in M (the statement         *)
(* G6_T_L2 of the interface of ML_G6).                                       *)
(*                                                                           *)
(* F is the field of X_1(M) over a base (k,w) at q, F' the field of the      *)
(* group Gamma_1(M) INTER Gamma_0(M q), w0 and wa their Gauss rings. Let vw  *)
(* be a valuation ring of F' with vw INTER F = w0 and vw <> wa. Its          *)
(* preimage v2 under the stretch z(t) -> z(t^q) is a valuation ring of F     *)
(* over w, it is vertical (every polynomial in j over w with a unit          *)
(* coefficient is a unit of v2), and it is not w0.                           *)
(*                                                                           *)
(* The point: for q | M the function j(t^q) lies in F itself (it has level   *)
(* q). So for a polynomial p over w with a unit coefficient, p(j)(t^q) =     *)
(* p(j(t^q)) lies in F; p(j) is a unit of w0, so p(j)(t^q) is a unit of wa   *)
(* (FLT/mg_g6_tq_gauss.ml), hence of wa INTER F = w0 = vw INTER F. The       *)
(* modular equation is not used. That v2 is not w0 is the uniqueness of the  *)
(* Gauss ring along the stretch (G6T_GAUSS_UNIQUE).                          *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

let mg_g6_tq_vert_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_tq_gauss.ml";;
type_invention_error := mg_g6_tq_vert_saved_tie;;

let mg_g6_tq_vert_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inverse in a field of q-expansions is the inverse of k((t)).          *)
(* ------------------------------------------------------------------------- *)

let G6T_FIELD_INV_EQ = prove
 (`!(k:A ring) G z.
        field k /\ z IN ring_carrier (qexp_function_field_c k G) /\
        ~(z = ring_0 (laurent_field k))
        ==> ring_inv (qexp_function_field_c k G) z =
            ring_inv (laurent_field k) z`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial in j with constant coefficients lies in F, and so does its   *)
(* stretch: the elements z of F with z(t^q) in F form a subring that holds   *)
(* the constants and j.                                                      *)
(* ------------------------------------------------------------------------- *)

let G6T_POLY_STRETCH_IN_FIELD = prove
 (`!(k:A ring) M q (p:(1->num)->A).
        field k /\ ~(q = 0) /\ q divides M /\
        (!m. p m IN ring_carrier k)
        ==> poly_extend (k,laurent_field k) (laurent_const k)
              (\i:1. modular_jq k) p IN
            ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M)) /\
            laurent_qexpand k q
              (poly_extend (k,laurent_field k) (laurent_const k)
                 (\i:1. modular_jq k) p) IN
            ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`] G6T_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!z. z IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
        ==> z IN ring_carrier (laurent_field k)`
  (LABEL_TAC "sub") THENL [MESON_TAC[G6T_FIELD_OPS; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN
     ring_carrier (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
         /\
         laurent_qexpand k q z IN
         ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))}
    subring_of laurent_field k`
  ASSUME_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    MP_TAC(ISPEC `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
           RING_0) THEN
    MP_TAC(ISPEC `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
           RING_1) THEN
    MP_TAC(ISPEC `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
           RING_NEG) THEN
    MP_TAC(ISPEC `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
           RING_ADD) THEN
    MP_TAC(ISPEC `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
           RING_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[ring_homomorphism; G6T_FIELD_OPS] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `laurent_field (k:A ring)`; `laurent_const (k:A ring)`;
    `\i:1. modular_jq (k:A ring)`; `p:(1->num)->A`;
    `{z | z IN
      ring_carrier (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
          /\
          laurent_qexpand k q z IN
          ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))}`]
    POLY_EXTEND_IN_SUBRING) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `m:1->num` THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* A unit u of the Gauss ring w0 of F whose stretch lies in F: the stretches *)
(* of u and of 1/u lie in w0 (they lie in the Gauss ring of F' and in F).    *)
(* ------------------------------------------------------------------------- *)

let G6T_STRETCH_UNIT_IN_FIELD = prove
 (`!(k:A ring) w (kf:C ring) pr M q u.
        gauss_q_base q (k,w) (kf,pr) /\ prime q /\
        u IN
            laurent_gauss_ring (k,w)
                (qexp_function_field_c k (congruence_subgroup_1 M)) /\
        ring_inv (qexp_function_field_c k (congruence_subgroup_1 M)) u IN
        laurent_gauss_ring (k,w)
            (qexp_function_field_c k (congruence_subgroup_1 M)) /\
        laurent_qexpand k q u IN
        ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
        ==> laurent_qexpand k q u IN
            laurent_gauss_ring (k,w)
                (qexp_function_field_c k (congruence_subgroup_1 M)) /\
            laurent_qexpand k q
              (ring_inv (qexp_function_field_c k (congruence_subgroup_1 M)) u)
                  IN
            ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M)) /\
            laurent_qexpand k q
              (ring_inv (qexp_function_field_c k (congruence_subgroup_1 M)) u)
                  IN
            laurent_gauss_ring (k,w)
                (qexp_function_field_c k (congruence_subgroup_1 M))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pq uw iw uf" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
  DISCH_THEN(LABEL_TAC "v0" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hom") THEN
  ASM_CASES_TAC
   `u:((1->num)->A)#((1->num)->A)->bool = ring_0 (laurent_field k)`
  THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "hom" (ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPEC `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`
      RING_INV_0) THEN
    REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `v = ring_inv (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
          (u:((1->num)->A)#((1->num)->A)->bool)` THEN
  SUBGOAL_THEN
   `u IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)) /\
    v IN
        ring_carrier
            (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)) /\
    u IN ring_carrier (laurent_field k) /\
    v IN ring_carrier (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_GAUSS_RING_IN_CARRIER; G6T_FIELD_OPS; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (u:((1->num)->A)#((1->num)->A)->bool) IN
    laurent_gauss_ring (k,w)
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) /\
    laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool) IN
    laurent_gauss_ring (k,w)
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC G6T_GAUSS_BETA_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_qexpand k q u)
      (laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool)) =
    ring_1 (laurent_field k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
      `u:((1->num)->A)#((1->num)->A)->bool`] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN ASM_SMT_TAC[valuation_subring];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_qexpand (k:A ring) q`) THEN
    USE_THEN "hom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool) =
      ring_inv (laurent_field k) (laurent_qexpand k q u)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND];
      MATCH_MP_TAC G6T_FIELD_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[G6T_GAUSS_ALPHA]);;

(* ------------------------------------------------------------------------- *)
(* The preimage under the stretch of a valuation ring vw of F' that meets F  *)
(* in the Gauss ring w0 is a vertical valuation of F.                        *)
(* ------------------------------------------------------------------------- *)

let G6T_VERTICAL_ALONG_BETA = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q vw.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\
        valuation_subring
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw /\
        (!z. z IN
         ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
             ==> (z IN vw <=>
                  z IN laurent_gauss_ring (k,w)
                         (qexp_function_field_c k (congruence_subgroup_1 M))))
        ==> vertical_valuation (k,w)
            (qexp_function_field_c k (congruence_subgroup_1 M))
              (modular_jq k)
              {z | z IN
               ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
                   /\
                   laurent_qexpand k q z IN vw}`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm vv av" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  REWRITE_TAC[vertical_valuation] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_qexpand (k:A ring) q`;
      `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
      `qexp_function_field_c (k:A ring)
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
      `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `valuation_nonunits
         (qexp_function_field_c (k:A ring)
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
         vw`] VALUATION_SUBRING_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`]
          G6T_BETA_EXTENSION) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[finite_extension];
        MATCH_MP_TAC VALUATION_NONUNITS_MAXIMAL_IDEAL THEN
        ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
      `congruence_subgroup_1 M`; `a:A`] G6T_CONST_GAUSS) THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `laurent_const k (a:A) IN
      ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_GAUSS_RING_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC;
    ALL_TAC] THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN w /\ a IN ring_carrier k` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] VALUATION_NONUNITS_CLAUSES) THEN
      ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
      `congruence_subgroup_1 M`; `a:A`] G6T_CONST_GAUSS) THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cz" o CONJUNCT2 o
      REWRITE_RULE[valuation_nonunits; IN_ELIM_THM])) THEN
    SUBGOAL_THEN
     `laurent_const k (a:A) IN
      ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LAURENT_GAUSS_RING_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
    ASM_CASES_TAC
     `laurent_const k (a:A) =
      ring_0 (qexp_function_field_c k (congruence_subgroup_1 M))` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "cz" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand k q
        (ring_inv (qexp_function_field_c k (congruence_subgroup_1 M))
                  (laurent_const k (a:A))) =
      ring_inv (qexp_function_field_c k (congruence_subgroup_1 M))
          (laurent_const k a)`
     (fun th -> ASM_SMT_TAC[th]) THEN
    SUBGOAL_THEN
     `ring_inv (qexp_function_field_c k (congruence_subgroup_1 M))
         (laurent_const k (a:A)) =
      laurent_const k (ring_inv k a)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
             [`k:A ring`; `congruence_subgroup_1 M`; `laurent_const k (a:A)`]
        G6T_FIELD_INV_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `~(laurent_const k (a:A) =
            ring_0 (qexp_function_field_c k (congruence_subgroup_1 M)))` THEN
        REWRITE_TAC[G6T_FIELD_OPS];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                     `laurent_const (k:A ring)`] FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
  ABBREV_TAC
   `pj = poly_extend (k:A ring,laurent_field k) (laurent_const k)
           (\i:1. modular_jq k) p` THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `M:num`]
    VERTICAL_VALUATION_GAUSS_RING) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[G6T_FIELD_EQ] THEN
  REWRITE_TAC[vertical_valuation] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(1->num)->A` o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`; `p:(1->num)->A`]
    G6T_POLY_STRETCH_IN_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[POWSER_COEFF_IN_ALL]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `M:num`; `q:num`;
    `pj:((1->num)->A)#((1->num)->A)->bool`] G6T_STRETCH_UNIT_IN_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* The statement G6_T_L2 of the interface: the valuation rings of the field  *)
(* of the correspondence over the Gauss ring of F, other than its own Gauss  *)
(* ring, are vertical along the stretch and not the Gauss ring of F.         *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_tq_vert_saved_interface;;
type_invention_error := mg_g6_tq_vert_saved_tie;;
