(* ========================================================================= *)
(* The reduction of q-expansions is the map of degree-zero classes of a      *)
(* constant reduction.                                                       *)
(*                                                                           *)
(* For an algebraic closure k of the rationals, a valuation ring v of k      *)
(* with maximal ideal m and G of finite index in SL2(Z) with the             *)
(* translation, the q-expansion field of G over k has the Gauss valuation    *)
(* ring w of v with its residue map r onto the q-expansion field over the    *)
(* residue field (a regular prolongation of v). Under the reduction inputs   *)
(* the chosen place reduction pushes the divisor of EVERY f in w with r f    *)
(* nonzero forward to the divisor of r f, not only that of the integral      *)
(* series: w and r with this map of places are a constant reduction, its map *)
(* of degree-zero classes is reduction_qexp_mod_l, and r reduces the         *)
(* coefficients of the integral series.                                      *)
(*                                                                           *)
(* The proof: a principal divisor is, by the inputs, in the group generated  *)
(* by the divisors of integral series, so it is the divisor of a unit u of   *)
(* w for which the law holds (REGULAR_PROLONGATION_UNIT_DIVISORS: such       *)
(* divisors form a group); f / u has no zeros and no poles, so it is a       *)
(* constant, a unit of v, and r f is r u times a nonzero constant.           *)
(* ========================================================================= *)

let mg_red_const_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_base.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/qexpresfield_int.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/qexpresfield_gauss.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_gaussrp.ml";;
type_invention_error := true;;

let mg_red_const_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* For a regular prolongation (w,r) and a map rr of places, the divisors     *)
(* d that are the divisor of some u in w with r u nonzero whose image        *)
(* under rr is the divisor of r u form a subgroup: if every divisor of a     *)
(* set has such a u, so has every divisor of the group that the set          *)
(* generates.                                                                *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_UNIT_DIVISORS = prove
 (`!k l (h:A->B) v (fb:D ring) (s:A->D) w r (kb:C ring) (hb:C->D)
    (rr:(B->bool)->(D->bool)) gens.
        field_extension (k,l) h /\ field_extension (kb,fb) hb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        (!d. d IN group_carrier
                   (free_abelian_group {p | curve_place (k,l) h p}) /\
             d IN gens
             ==> ?u. u IN w /\ ~(r u = ring_0 fb) /\
                     (!p. curve_place (k,l) h p
                          ==> dest_frag d p = curve_ord l p u) /\
                     (!q. curve_place (kb,fb) hb q
                          ==> dest_frag (frag_extend (frag_of o rr) d) q =
                              curve_ord fb q (r u)))
        ==> !d. d IN group_carrier
                      (subgroup_generated
                        (free_abelian_group {p | curve_place (k,l) h p})
                        gens)
                ==> ?u. u IN w /\ ~(r u = ring_0 fb) /\
                        (!p. curve_place (k,l) h p
                             ==> dest_frag d p = curve_ord l p u) /\
                        (!q. curve_place (kb,fb) hb q
                             ==> dest_frag (frag_extend (frag_of o rr) d) q =
                                 curve_ord fb q (r u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `valuation_subring l w /\
    ring_homomorphism (subring_generated l w,fb) (r:B->D) /\
    (!x. x IN w /\ ~(r x = ring_0 fb)
         ==> ~(x = ring_0 l) /\ ring_inv l x IN w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `regular_prolongation (k,l) (h:A->B) v (fb:D ring,s) (w,r)` THEN
    REWRITE_TAC[regular_prolongation] THEN SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `field (fb:D ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:B->D) (ring_1 l) = ring_1 fb /\
    (!x y. x IN w /\ y IN w
           ==> r (ring_mul l x y) = ring_mul fb (r x) (r y)) /\
    (!x. x IN w ==> r x IN ring_carrier fb)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (subring_generated l w,fb) (r:B->D)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN
  REWRITE_TAC[CONJUNCT2 FREE_ABELIAN_GROUP] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_1 l:B` THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_0; DEST_FRAG_0] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_NONTRIVIAL];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(ISPECL [`kb:C ring`; `fb:D ring`; `hb:C->D`]
        CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `d:(B->bool)frag` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `~(u:B = ring_0 l) /\ ring_inv l u IN w`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier l /\ ring_inv l u IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul fb ((r:B->D) u) (r (ring_inv l u)) = ring_1 fb`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul fb ((r:B->D) u) (r (ring_inv l u)) =
        r (ring_mul l u (ring_inv l u))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`l:B ring`; `u:B`] FIELD_MUL_RINV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((r:B->D) (ring_inv l u) = ring_0 fb)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul fb ((r:B->D) u) (r (ring_inv l u)) = ring_1 fb` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      UNDISCH_TAC `field (fb:D ring)` THEN MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    EXISTS_TAC `ring_inv l u:B` THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_NEG; DEST_FRAG_NEG] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `u:B`]
        CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `q:D->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`kb:C ring`; `fb:D ring`; `hb:C->D`; `q:D->bool`;
        `(r:B->D) u`; `(r:B->D) (ring_inv l u)`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`kb:C ring`; `fb:D ring`; `hb:C->D`; `q:D->bool`]
        CURVE_ORD_1) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `e:(B->bool)frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `u':B` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `~(u:B = ring_0 l) /\ ~(u':B = ring_0 l) /\
      u IN ring_carrier l /\ u' IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~((r:B->D) (ring_mul l u u') = ring_0 fb)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul l u u':B` THEN
    ASM_SIMP_TAC[FRAG_EXTEND_ADD; DEST_FRAG_ADD] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                     `u:B`; `u':B`] CURVE_ORD_MUL) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `q:D->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`kb:C ring`; `fb:D ring`; `hb:C->D`; `q:D->bool`;
        `(r:B->D) u`; `(r:B->D) u'`] CURVE_ORD_MUL) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The clauses: (w,r) is a regular prolongation of v; the chosen place       *)
(* reduction keeps places and degrees; the divisor law for every f in w with *)
(* r f nonzero; the map of degree-zero classes that this map of places       *)
(* induces is reduction_qexp_mod_l; an integral series is in w and r reduces *)
(* its coefficients.                                                         *)
(* ------------------------------------------------------------------------- *)

let EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L = prove
 (`!(k:B ring) (h:real->B) v m G.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        reduction_inputs_qexp_mod_l k h (v,m) G
        ==> ?w r.
              regular_prolongation (k,laurent_base_change (rational_field,k) h
                  (qexp_function_field_c rational_field G)) (laurent_const k) v
                  (qexp_function_field_c (quotient_ring (subring_generated k v)
                  m) G,laurent_const (quotient_ring (subring_generated k v) m)
                  o ring_coset (subring_generated k v) m) (w,r) /\
              (!p. curve_place (k,laurent_base_change (rational_field,k) h
                  (qexp_function_field_c rational_field G)) (laurent_const k) p
                   ==> curve_place (quotient_ring (subring_generated k v)
                       m,qexp_function_field_c (quotient_ring
                       (subring_generated k v) m) G) (laurent_const
                       (quotient_ring (subring_generated k v) m))
                       (place_reduction_qexp_mod_l k h (v,m) G p) /\
                       curve_place_degree (quotient_ring (subring_generated k
                           v) m,qexp_function_field_c (quotient_ring
                           (subring_generated k v) m) G) (laurent_const
                           (quotient_ring (subring_generated k v) m))
                           (place_reduction_qexp_mod_l k h (v,m) G p) =
                       curve_place_degree (k,laurent_base_change
                           (rational_field,k) h (qexp_function_field_c
                           rational_field G)) (laurent_const k) p) /\
              (!f d. f IN w /\ ~(r f = ring_0 (qexp_function_field_c
                  (quotient_ring (subring_generated k v) m) G)) /\
                     d IN group_carrier (free_abelian_group {p | curve_place
                         (k,laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G))
                         (laurent_const k) p}) /\
                     (!p. curve_place (k,laurent_base_change (rational_field,k)
                         h (qexp_function_field_c rational_field G))
                         (laurent_const k) p
                          ==> dest_frag d p = curve_ord (laurent_base_change
                              (rational_field,k) h (qexp_function_field_c
                              rational_field G)) p f)
                     ==> !q. curve_place (quotient_ring (subring_generated k v)
                         m,qexp_function_field_c (quotient_ring
                         (subring_generated k v) m) G) (laurent_const
                         (quotient_ring (subring_generated k v) m)) q
                             ==> dest_frag (frag_extend (frag_of o
                                 place_reduction_qexp_mod_l k h (v,m) G) d) q =
                                 curve_ord (qexp_function_field_c
                                     (quotient_ring (subring_generated k v) m)
                                     G) q (r f)) /\
              (!d. d IN group_carrier (free_abelian_group {p | curve_place
                  (k,laurent_base_change (rational_field,k) h
                  (qexp_function_field_c rational_field G)) (laurent_const k)
                  p}) /\
                   curve_divisor_degree (k,laurent_base_change
                       (rational_field,k) h (qexp_function_field_c
                       rational_field G)) (laurent_const k) d = &0
                   ==> reduction_qexp_mod_l k h (v,m) G
                        (right_coset
                          (free_abelian_group {p | curve_place
                              (k,laurent_base_change (rational_field,k) h
                              (qexp_function_field_c rational_field G))
                              (laurent_const k) p})
                          (curve_principal_divisors (k,laurent_base_change
                              (rational_field,k) h (qexp_function_field_c
                              rational_field G)) (laurent_const k) INTER
                           {e | curve_divisor_degree (k,laurent_base_change
                               (rational_field,k) h (qexp_function_field_c
                               rational_field G)) (laurent_const k) e = &0}) d)
                               =
                       right_coset
                        (free_abelian_group {q | curve_place (quotient_ring
                            (subring_generated k v) m,qexp_function_field_c
                            (quotient_ring (subring_generated k v) m) G)
                            (laurent_const (quotient_ring (subring_generated k
                            v) m)) q})
                        (curve_principal_divisors (quotient_ring
                            (subring_generated k v) m,qexp_function_field_c
                            (quotient_ring (subring_generated k v) m) G)
                            (laurent_const (quotient_ring (subring_generated k
                            v) m)) INTER
                         {e | curve_divisor_degree (quotient_ring
                             (subring_generated k v) m,qexp_function_field_c
                             (quotient_ring (subring_generated k v) m) G)
                             (laurent_const (quotient_ring (subring_generated k
                             v) m)) e = &0})
                        (frag_extend (frag_of o place_reduction_qexp_mod_l k h
                            (v,m) G) d)) /\
              (!y. y IN ring_carrier (laurent_base_change (rational_field,k) h
                  (qexp_function_field_c rational_field G)) /\ (!i.
                  laurent_coeff k i y IN v)
                   ==> y IN w /\ r y = laurent_coeffmap (k,quotient_ring
                       (subring_generated k v) m) (ring_coset
                       (subring_generated k v) m) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; DISCH_TAC] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated (k:B ring) v) m` THEN
  ABBREV_TAC `pr = ring_coset (subring_generated (k:B ring) v) m` THEN
  ABBREV_TAC `rr = place_reduction_qexp_mod_l (k:B ring) h (v,m) G` THEN
  SUBGOAL_THEN `field (kb:(B->bool)ring)` ASSUME_TAC THENL
   [EXPAND_TAC "kb" THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (kb,qexp_function_field_c (kb:(B->bool)ring) G)
      (laurent_const (kb:(B->bool)ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`] REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "plr")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cls"))) THEN
  USE_THEN "plr" (MP_TAC o
    GEN_REWRITE_RULE I [is_laurent_place_reduction]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "ord")) THEN
  UNDISCH_TAC `reduction_inputs_qexp_mod_l (k:B ring) h (v,m) G` THEN
  REWRITE_TAC[reduction_inputs_qexp_mod_l; laurent_reduction_inputs;
              laurent_principal_generated_by_integral] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "gen" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`] EXISTS_REGULAR_PROLONGATION_LBC_QEXP_FIELD)
                     THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
      `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
      num)->(B->bool))->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rp")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "int"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
      `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `valuation_subring (qexp_function_field_c (k:B ring) G) w /\
    ring_homomorphism (subring_generated (qexp_function_field_c (k:B ring) G)
        w,qexp_function_field_c (kb:(B->bool)ring) G)
      (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
          num)->(B->bool))->bool)) /\
    (!x. x IN ring_carrier k /\ laurent_const k x IN w ==> x IN v) /\
    (!a. a IN v
         ==> (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#
             ((1->num)->(B->bool))->bool)) (laurent_const k a) =
             (laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)) a) /\
    (!x. x IN w /\
        ~((r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
        num)->(B->bool))->bool)) x = ring_0 (qexp_function_field_c
        (kb:(B->bool)ring) G))
         ==> ~(x = ring_0 (qexp_function_field_c (k:B ring) G)) /\ ring_inv
             (qexp_function_field_c (k:B ring) G) x IN w)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "rp" MP_TAC THEN REWRITE_TAC[regular_prolongation] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (qexp_function_field_c (k:B ring) G) /\ w SUBSET ring_carrier
       (qexp_function_field_c (k:B ring) G) /\
    (!x y. x IN w /\ y IN w ==> ring_mul (qexp_function_field_c (k:B ring) G) x
        y IN w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (qexp_function_field_c (k:B ring) G) w` THEN
    REWRITE_TAC[valuation_subring; subring_of] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN w /\ y IN w
           ==> (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#
               ((1->num)->(B->bool))->bool)) (ring_mul (qexp_function_field_c
               (k:B ring) G) x y) =
               ring_mul (qexp_function_field_c (kb:(B->bool)ring) G) (r x) (r
                   y)) /\
    (!x. x IN w ==>
        (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
        num)->(B->bool))->bool)) x IN ring_carrier (qexp_function_field_c
        (kb:(B->bool)ring) G))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (subring_generated (qexp_function_field_c (k:B ring) G)
         w,qexp_function_field_c (kb:(B->bool)ring) G)
        (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#
            ((1->num)->(B->bool))->bool))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN `w subring_of (qexp_function_field_c (k:B ring) G)` ASSUME_TAC
        THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(f = ring_0 (qexp_function_field_c (k:B ring) G)) /\ ring_inv
       (qexp_function_field_c (k:B ring) G) f IN w /\
    f IN ring_carrier (qexp_function_field_c (k:B ring) G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
       ring)`; `v:B->bool`;
    `qexp_function_field_c (kb:(B->bool)ring) G`; `laurent_const
        (kb:(B->bool)ring) o (pr:B->B->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
        num)->(B->bool))->bool)`; `kb:(B->bool)ring`; `laurent_const
        (kb:(B->bool)ring)`;
    `rr:((((1->num)->B)#((1->num)->B)->bool)->bool)->((((1->num)->(B->
        bool))#((1->num)->(B->bool))->bool)->bool)`;
    `laurent_integral_principal_divisors (k:B ring) h v (kb:(B->bool)ring) pr
        (qexp_function_field_c rational_field G) (qexp_function_field_c
        (kb:(B->bool)ring) G)`]
   REGULAR_PROLONGATION_UNIT_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
    REWRITE_TAC[laurent_integral_principal_divisors; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC)))
           THEN
    EXISTS_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN
    USE_THEN "int" (MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED];
      USE_THEN "ord" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`)
      THEN
  ANTS_TAC THENL
   [USE_THEN "gen" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(u = ring_0 (qexp_function_field_c (k:B ring) G)) /\ ring_inv
       (qexp_function_field_c (k:B ring) G) u IN w /\
    u IN ring_carrier (qexp_function_field_c (k:B ring) G) /\
    ring_inv (qexp_function_field_c (k:B ring) G) u IN ring_carrier
        (qexp_function_field_c (k:B ring) G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul (qexp_function_field_c (k:B ring) G) f (ring_inv
      (qexp_function_field_c (k:B ring) G) u)` THEN
  SUBGOAL_THEN `(z:((1->num)->B)#((1->num)->B)->bool) IN w /\ z IN ring_carrier
      (qexp_function_field_c (k:B ring) G)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. curve_place (k,qexp_function_field_c (k:B ring) G) (laurent_const k) p
        ==> curve_ord (qexp_function_field_c (k:B ring) G) p z = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
       EXPAND_TAC "z" THEN
    SUBGOAL_THEN `curve_ord (qexp_function_field_c (k:B ring) G) p f =
        curve_ord (qexp_function_field_c (k:B ring) G) p u` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
         ring)`; `p:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `f:((1->num)->B)#((1->num)->B)->bool`; `ring_inv (qexp_function_field_c
          (k:B ring) G) u`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
         ring)`; `p:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `u:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
       ring)`; `modular_jq (k:B ring)`;
    `z:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_ZERO_CONSTANT_ALGCLOSED)
        THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(c:B) IN v` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(pr:B->B->bool) c IN ring_carrier kb` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated (k:B ring) v` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. curve_place (kb,qexp_function_field_c (kb:(B->bool)ring) G)
       (laurent_const (kb:(B->bool)ring)) q
        ==> curve_ord (qexp_function_field_c (kb:(B->bool)ring) G) q
            ((r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#
            ((1->num)->(B->bool))->bool)) z) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->bool`
       THEN DISCH_TAC THEN
    SUBGOAL_THEN
        `(r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
        num)->(B->bool))->bool)) z = laurent_const (kb:(B->bool)ring)
        ((pr:B->B->bool) c)`
    SUBST1_TAC THENL [ASM_SMT_TAC[o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kb:(B->bool)ring`; `qexp_function_field_c (kb:(B->bool)ring) G`;
         `laurent_const (kb:(B->bool)ring)`;
         `q:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->bool`;
      `(pr:B->B->bool) c`] CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (qexp_function_field_c (kb:(B->bool)ring) G)
       ((r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)) z) (r u) = r f`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `f = ring_mul (qexp_function_field_c (k:B ring) G) z
       (u:((1->num)->B)#((1->num)->B)->bool)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [MP_TAC(ISPECL [`qexp_function_field_c (k:B ring) G`;
         `f:((1->num)->B)#((1->num)->B)->bool`; `ring_inv
         (qexp_function_field_c (k:B ring) G) u`;
         `u:((1->num)->B)#((1->num)->B)->bool`]
        RING_MUL_ASSOC) THEN
      MP_TAC(ISPECL [`qexp_function_field_c (k:B ring) G`;
          `u:((1->num)->B)#((1->num)->B)->bool`] FIELD_MUL_LINV) THEN
      MP_TAC(ISPECL [`qexp_function_field_c (k:B ring) G`;
          `f:((1->num)->B)#((1->num)->B)->bool`] RING_MUL_RID) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)) z IN ring_carrier (qexp_function_field_c
       (kb:(B->bool)ring) G) /\
    r u IN ring_carrier (qexp_function_field_c (kb:(B->bool)ring) G)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
      `~((r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
      num)->(B->bool))->bool)) z = ring_0 (qexp_function_field_c
      (kb:(B->bool)ring) G))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  X_GEN_TAC `q:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->bool` THEN
      DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kb:(B->bool)ring`; `qexp_function_field_c (kb:(B->bool)ring) G`;
       `laurent_const (kb:(B->bool)ring)`;
       `q:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->bool`;
    `(r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
        num)->(B->bool))->bool)) z`;
        `(r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
        num)->(B->bool))->bool)) u`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

the_interface := mg_red_const_saved_interface;;
type_invention_error := mg_red_const_saved_tie;;
