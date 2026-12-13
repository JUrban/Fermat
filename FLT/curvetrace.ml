(* ========================================================================= *)
(* Theorems along finite separable maps (no new constant): the integral      *)
(* closure of a place, traces and norms at a fibre, and bounds for the order *)
(* of a trace.                                                               *)
(*                                                                           *)
(* For l -> l' finite separable and a place v of l, the integral closure     *)
(* S of the valuation ring of v in l' is a Dedekind domain whose maximal     *)
(* ideals are the centres of the places w over v; ord_w is the exponent      *)
(* of the centre (CURVE_ORD_CENTRE_POW, CURVE_CENTRE_VALUATION), S is the    *)
(* set of elements of nonnegative order at every w over v                    *)
(* (CURVE_INTEGRAL_CLOSURE_OF_ORD), and in a function field the integral     *)
(* closure of any k-subring is the intersection of the places containing     *)
(* it (CURVE_INTEGRAL_CLOSURE_PLACES, from Chevalley's extension theorem     *)
(* in ANT/valuation_ring.ml). Traces of elements integral over v lie in v    *)
(* (CURVE_TRACE_INTEGRAL). At a rational place v with rational places        *)
(* over it, the value of the trace (norm) of a unit at the fibre is the      *)
(* sum (product) over the fibre of e_w f(w) (f(w)^e_w), through the          *)
(* Chinese remainder theorem for S/m_v S and nilpotent parts of trace        *)
(* and determinant (CURVE_EVAL_TRACE_FIBRE, CURVE_EVAL_NORM_FIBRE,           *)
(* CURVE_EVAL_TRACE_ALONG over an algebraically closed k); the order of      *)
(* N(x - b) is that of the minimal polynomial at b                           *)
(* (CURVE_ORD_NORM_SUB_EVAL). Lower bounds for the order of a trace          *)
(* (CURVE_TRACE_ORD_LOWER, the strict form CURVE_TRACE_ORD_STRICT and the    *)
(* tame different bound CURVE_TRACE_ORD_LOWER_DIFFERENT) follow by           *)
(* scaling with a uniformizer.                                               *)
(*                                                                           *)
(* The map is j : l -> l' with finite_ and separable_extension (l,l') j, the *)
(* places of l' over k via j o h; w over v is !z. z IN ring_carrier l ==> (j *)
(* z IN w <=> z IN v), and the fibre is the set of such w; e is ANT's        *)
(* ramification_index at the maximal ideal of w.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 32 theorems of this file are kept.  *)

needs "FLT/curvegenus.ml";;

(* ------------------------------------------------------------------------- *)
(* The order at a place over v as an exponent of its centre                  *)
(* ------------------------------------------------------------------------- *)

(* The centre Q of w in S, and ord_w c as the exponent of Q in c S           *)
let CURVE_ORD_CENTRE_IDEAL_VALUATION = prove
 (`!k l l' (h:A->B) (j:B->C) v w c.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        c IN {x | integral_element (subring_generated l v,l') j x} /\
        ~(c = ring_0 l')
        ==> dedekind_domain
             (subring_generated l'
               {x | integral_element (subring_generated l v,l') j x}) /\
            prime_ideal
             (subring_generated l'
               {x | integral_element (subring_generated l v,l') j x})
             ({x | integral_element (subring_generated l v,l') j x} INTER
               {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}) /\
            ~({x | integral_element (subring_generated l v,l') j x} INTER
               {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} =
              {ring_0 l'}) /\
            c IN ring_carrier
                  (subring_generated l'
                    {x | integral_element (subring_generated l v,l') j x}) /\
            ring_0 (subring_generated l'
                     {x | integral_element (subring_generated l v,l') j x}) =
            ring_0 l' /\
            curve_ord l' w c =
            &(ideal_valuation
               (subring_generated l'
                 {x | integral_element (subring_generated l v,l') j x})
               ({x | integral_element (subring_generated l v,l') j x} INTER
                 {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})
               (ideal_generated
                 (subring_generated l'
                   {x | integral_element (subring_generated l v,l') j x})
                 {c}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:C) IN ring_carrier l'` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:C) IN {x | integral_element (subring_generated l v,l') (j:B->C) x}`
    THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `c:C`] CURVE_ORD_CENTRE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE_LOCAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ic = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  ABBREV_TAC
   `Q = (ic:C->bool) INTER
        {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT1(CONJUNCT2 SUBRING_GENERATED)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 SUBRING_GENERATED)]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated l' (ic:C->bool)`; `l':C ring`; `I:C->C`;
                 `Q:C->bool`; `c:C`] DEDEKIND_VALUATION_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT1(CONJUNCT2 SUBRING_GENERATED); I_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[field_of_fractions]);;

let CURVE_ORD_CENTRE_POW = prove
 (`!k l l' (h:A->B) (j:B->C) v w c n.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        c IN {x | integral_element (subring_generated l v,l') j x} /\
        ~(c = ring_0 l')
        ==> (&n <= curve_ord l' w c <=>
             c IN ideal_pow
                  (subring_generated l'
                    {x | integral_element (subring_generated l v,l') j x})
                  ({x | integral_element (subring_generated l v,l') j x} INTER
                    {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})
                  n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_ORD_CENTRE_IDEAL_VALUATION th)) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DEDEKIND_IN_IDEAL_POW_VALUATION THEN ASM_REWRITE_TAC[]);;

let CURVE_CENTRE_VALUATION = prove
 (`!k l l' (h:A->B) (j:B->C) v w c.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        c IN {x | integral_element (subring_generated l v,l') j x} /\
        ~(c = ring_0 l')
        ==> ideal_valuation
             (subring_generated l'
               {x | integral_element (subring_generated l v,l') j x})
             ({x | integral_element (subring_generated l v,l') j x} INTER
               {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})
             (ideal_generated
               (subring_generated l'
                 {x | integral_element (subring_generated l v,l') j x}) {c}) =
            num_of_int(curve_ord l' w c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CURVE_ORD_CENTRE_IDEAL_VALUATION) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Elements of nonnegative order over v are integral                         *)
(* ------------------------------------------------------------------------- *)

(* The general form of CURVE_INTEGRAL_CLOSURE_OF_ORD (no principal divisors) *)
let CURVE_INTEGRAL_CLOSURE_OF_ORD_GEN = prove
 (`!k l l' (h:A->B) (j:B->C) v f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        f IN ring_carrier l' /\ ~(f = ring_0 l') /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> &0 <= curve_ord l' w f)
        ==> f IN {x | integral_element (subring_generated l v,l') j x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`subring_generated l'
      {x | integral_element (subring_generated l v,l') (j:B->C) x}`;
    `l':C ring`; `I:C->C`; `f:C`] DEDEKIND_VALUATION_INTEGRAL) THEN
  ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `P:C->bool`] CURVE_PLACE_CENTRE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `w:C->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `f:C`] CURVE_ORD_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Traces of integral elements                                               *)
(* ------------------------------------------------------------------------- *)

(* ALGEBRA_TRACE_INTEGRAL for any field of fractions l of r                  *)
let ALGEBRA_TRACE_INTEGRAL_FIELD_OF_FRACTIONS = prove
 (`!r l l' (i:A->B) (j:B->C) x.
        integrally_closed r /\ field_of_fractions (r,l) i /\
        finite_extension (l,l') j /\ integral_element (r,l') (j o i) x
        ==> algebra_trace (l,l') j x IN IMAGE i (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  ABBREV_TAC
   `fm = fraction_field_map (r,fraction_ring r)
          (ring_fractionate r {a:A | ring_regular r a})
          (l:B ring) (i:A->B)` THEN
  SUBGOAL_THEN
   `ring_isomorphism(fraction_ring r,l) (fm:(A#A->bool)->B) /\
    !a. a IN ring_carrier r
        ==> fm(ring_fractionate r {a:A | ring_regular r a} a) = i a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fm" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING];
      MP_TAC(ISPECL
       [`r:A ring`; `fraction_ring(r:A ring)`;
        `ring_fractionate (r:A ring) {a | ring_regular r a}`;
        `l:B ring`; `i:A->B`] FRACTION_FIELD_MAP) THEN
      ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (fraction_ring r,l')
      ((j:B->C) o (fm:(A#A->bool)->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((j:B->C) o (fm:(A#A->bool)->B)) (ring_carrier(fraction_ring r)) =
    IMAGE j (ring_carrier l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->C` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  ABBREV_TAC `n = extension_degree (l,l') (j:B->C)` THEN
  SUBGOAL_THEN
   `free_basis (fraction_ring r,l') ((j:B->C) o (fm:(A#A->bool)->B)) n g`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(j:B->C) o (fm:(A#A->bool)->B)`; `j:B->C`;
                   `fraction_ring(r:A ring)`; `l:B ring`; `l':C ring`;
                   `n:num`; `g:num->C`] FREE_BASIS_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element (r,l')
     (((j:B->C) o (fm:(A#A->bool)->B)) o
      ring_fractionate r {a:A | ring_regular r a}) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `l':C ring`; `r:A ring`; `l':C ring`;
      `(j:B->C) o (i:A->B)`;
      `((j:B->C) o (fm:(A#A->bool)->B)) o
       ring_fractionate r {a:A | ring_regular r a}`;
      `I:A->A`; `I:C->C`; `x:C`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring(r:A ring)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_FRACTIONATE];
      ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l':C ring`;
                 `(j:B->C) o (fm:(A#A->bool)->B)`; `n:num`; `g:num->C`;
                 `x:C`] ALGEBRA_TRACE_INTEGRAL) THEN
  ASM_REWRITE_TAC[field_extension; FRACTION_FIELD] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(j:B->C) o (fm:(A#A->bool)->B)`; `j:B->C`;
                 `fraction_ring(r:A ring)`; `l:B ring`; `l':C ring`; `x:C`]
    ALGEBRA_TRACE_NORM_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[o_THM] THEN DISCH_TAC THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`;
                 `algebra_trace (l,l') (j:B->C) x`; `(i:A->B) a`]
    RING_MONOMORPHISM_INJECTIVE_EQ) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let CURVE_TRACE_INTEGRAL = prove
 (`!k l l' (h:A->B) (j:B->C) v f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ f IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> f IN w)
        ==> algebra_trace (l,l') j f IN v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN
   `(f:C) IN {x | integral_element (subring_generated l v,l') (j:B->C) x}`
  MP_TAC THENL
   [ASM_CASES_TAC `f:C = ring_0 l'` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC IN_SUBRING_0 THEN
      MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
        CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`]
        CURVE_INTEGRAL_CLOSURE_OF_ORD_GEN) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `f:C`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `l:B ring`; `l':C ring`;
                 `I:B->B`; `j:B->C`; `f:C`]
    ALGEBRA_TRACE_INTEGRAL_FIELD_OF_FRACTIONS) THEN
  ASM_SIMP_TAC[I_O_ID; IMAGE_I; CARRIER_SUBRING_GENERATED_SUBRING;
               VALUATION_SUBRING_FIELD_OF_FRACTIONS;
               VALUATION_RING_IMP_INTEGRALLY_CLOSED;
               VALUATION_SUBRING_IMP_VALUATION_RING]);;

(* ------------------------------------------------------------------------- *)
(* Traces and norms on quotients: the Chinese remainder theorem              *)
(* ------------------------------------------------------------------------- *)

(* A free basis depends only on the structure map on the base ring.          *)
let FREE_BASIS_STRUCTURE_MAP_CONG = prove
 (`!(k:A ring) (l:B ring) h h' n g.
        free_basis (k,l) h n g /\ (!a. a IN ring_carrier k ==> h' a = h a)
        ==> free_basis (k,l) h' n g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[free_basis] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> (c:num->A) i IN ring_carrier k)
        ==> ring_sum l {i | i < n} (\i. ring_mul l (h'(c i)) ((g:num->B) i)) =
            ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) (g i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (is_forall o concl)) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[]]);;

(* The operations of a subring_generated ring, from its abbreviation.        *)
let SUBRING_GENERATED_OPERATIONS = prove
 (`!(r:A ring) s t.
        subring_generated r s = t
        ==> ring_0 t = ring_0 r /\ ring_1 t = ring_1 r /\
            ring_add t = ring_add r /\ ring_mul t = ring_mul r /\
            ring_neg t = ring_neg r /\ ring_sub t = ring_sub r /\
            ring_pow t = ring_pow r`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  REWRITE_TAC[FUN_EQ_THM; ring_sub; CONJUNCT2 SUBRING_GENERATED]);;

(* Chinese remainder for traces and norms: for comaximal ideals j1, j2       *)
(* of s with s/j1 and s/j2 free over k (any ring), s/(j1 INTER j2) is        *)
(* free and its trace and norm are the sum and product.                      *)
let ALGEBRA_TRACE_NORM_QUOTIENT_INTER = prove
 (`!(k:A ring) (s:B ring) (h:A->B) j1 j2 n1 g1 n2 g2 z.
        ring_homomorphism(k,s) h /\ ring_ideal s j1 /\ ring_ideal s j2 /\
        ring_setadd s j1 j2 = ring_carrier s /\
        free_basis (k,quotient_ring s j1) (ring_coset s j1 o h) n1 g1 /\
        free_basis (k,quotient_ring s j2) (ring_coset s j2 o h) n2 g2 /\
        z IN ring_carrier s
        ==> (?g. free_basis (k,quotient_ring s (j1 INTER j2))
                   (ring_coset s (j1 INTER j2) o h) (n1 + n2) g) /\
            algebra_trace (k,quotient_ring s (j1 INTER j2))
              (ring_coset s (j1 INTER j2) o h)
              (ring_coset s (j1 INTER j2) z) =
            ring_add k
             (algebra_trace (k,quotient_ring s j1) (ring_coset s j1 o h)
               (ring_coset s j1 z))
             (algebra_trace (k,quotient_ring s j2) (ring_coset s j2 o h)
               (ring_coset s j2 z)) /\
            algebra_norm (k,quotient_ring s (j1 INTER j2))
              (ring_coset s (j1 INTER j2) o h)
              (ring_coset s (j1 INTER j2) z) =
            ring_mul k
             (algebra_norm (k,quotient_ring s j1) (ring_coset s j1 o h)
               (ring_coset s j1 z))
             (algebra_norm (k,quotient_ring s j2) (ring_coset s j2 o h)
               (ring_coset s j2 z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `j1:B->bool`; `j2:B->bool`]
    RING_ISOMORPHISM_QUOTIENT_RING_INTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:(B->bool)->(B->bool)#(B->bool)`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "G"))) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `G':(B->bool)#(B->bool)->(B->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_ideal s ((j1:B->bool) INTER j2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:B->bool. ring_ideal s j
                ==> ring_homomorphism(k,quotient_ring s j)
                      (ring_coset s j o (h:A->B))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `quotient_ring s (j1:B->bool)`;
                 `quotient_ring s (j2:B->bool)`;
                 `ring_coset s j1 o (h:A->B)`; `ring_coset s j2 o (h:A->B)`;
                 `n1:num`; `n2:num`;
                 `g1:num->B->bool`; `g2:num->B->bool`]
    FREE_BASIS_PROD_RING) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `gp = \i. if i < n1
                       then (g1:num->B->bool) i,ring_0 (quotient_ring s j2)
                       else ring_0 (quotient_ring s j1),g2 (i - n1)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> ring_coset s ((j1:B->bool) INTER j2) x IN
            ring_carrier (quotient_ring s (j1 INTER j2))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> (G':(B->bool)#(B->bool)->(B->bool))
              (ring_coset s j1 x,ring_coset s j2 x) =
            ring_coset s ((j1:B->bool) INTER j2) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "G" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(x:B) IN ring_carrier s`))]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (prod_ring (quotient_ring s j1) (quotient_ring s j2),
      quotient_ring s ((j1:B->bool) INTER j2)) G'`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC `G:(B->bool)->(B->bool)#(B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (k,quotient_ring s ((j1:B->bool) INTER j2))
      (ring_coset s (j1 INTER j2) o (h:A->B)) (n1 + n2)
      ((G':(B->bool)#(B->bool)->(B->bool)) o gp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_STRUCTURE_MAP_CONG THEN
    EXISTS_TAC
     `(G':(B->bool)#(B->bool)->(B->bool)) o
      (\a. (ring_coset s j1 o (h:A->B)) a,(ring_coset s j2 o h) a)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `prod_ring (quotient_ring s (j1:B->bool))
                   (quotient_ring s (j2:B->bool))`;
        `quotient_ring s ((j1:B->bool) INTER j2)`;
        `\a. (ring_coset s j1 o (h:A->B)) a,(ring_coset s j2 o h) a`;
        `G':(B->bool)#(B->bool)->(B->bool)`; `n1 + n2:num`;
        `gp:num->(B->bool)#(B->bool)`] FREE_BASIS_ISOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PAIRED; ETA_AX];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(G':(B->bool)#(B->bool)->(B->bool)) o
                (gp:num->(B->bool)#(B->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\a. (ring_coset s j1 o (h:A->B)) a,(ring_coset s j2 o h) a`;
    `ring_coset s ((j1:B->bool) INTER j2) o (h:A->B)`; `I:A->A`;
    `G':(B->bool)#(B->bool)->(B->bool)`; `k:A ring`;
    `prod_ring (quotient_ring s (j1:B->bool)) (quotient_ring s (j2:B->bool))`;
    `k:A ring`; `quotient_ring s ((j1:B->bool) INTER j2)`; `n1 + n2:num`;
    `gp:num->(B->bool)#(B->bool)`;
    `(ring_coset s j1 (z:B),ring_coset s j2 z)`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[I_THM; RING_HOMOMORPHISM_I; RING_HOMOMORPHISM_PAIRED;
               ETA_AX] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REWRITE_TAC[PROD_RING; IN_CROSS] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  MATCH_MP_TAC ALGEBRA_TRACE_NORM_PROD_RING THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
    ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* The same for finitely many pairwise comaximal ideals J i, i IN t,         *)
(* with the intersection written as in IDEAL_PRODUCT_COMAXIMAL.              *)
let ALGEBRA_TRACE_NORM_QUOTIENT_INTERS = prove
 (`!(k:A ring) (s:B ring) (h:A->B) (J:K->B->bool) t z.
        ring_homomorphism(k,s) h /\ FINITE t /\
        (!i. i IN t ==> ring_ideal s (J i)) /\
        pairwise (\i i'. ring_setadd s (J i) (J i') = ring_carrier s) t /\
        (!i. i IN t
             ==> ?n g. free_basis (k,quotient_ring s (J i))
                         (ring_coset s (J i) o h) n g) /\
        z IN ring_carrier s
        ==> (?n g. free_basis
                    (k,quotient_ring s
                        (ring_carrier s INTER INTERS {J i | i IN t}))
                    (ring_coset s
                      (ring_carrier s INTER INTERS {J i | i IN t}) o h)
                    n g) /\
            algebra_trace
             (k,quotient_ring s (ring_carrier s INTER INTERS {J i | i IN t}))
             (ring_coset s (ring_carrier s INTER INTERS {J i | i IN t}) o h)
             (ring_coset s (ring_carrier s INTER INTERS {J i | i IN t}) z) =
            ring_sum k t
             (\i. algebra_trace (k,quotient_ring s (J i))
                    (ring_coset s (J i) o h) (ring_coset s (J i) z)) /\
            algebra_norm
             (k,quotient_ring s (ring_carrier s INTER INTERS {J i | i IN t}))
             (ring_coset s (ring_carrier s INTER INTERS {J i | i IN t}) o h)
             (ring_coset s (ring_carrier s INTER INTERS {J i | i IN t}) z) =
            ring_product k t
             (\i. algebra_norm (k,quotient_ring s (J i))
                    (ring_coset s (J i) o h) (ring_coset s (J i) z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ f ==> b ==> c /\ d /\ e ==> g`] THEN
  STRIP_TAC THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES;
                SET_RULE `{(J:K->B->bool) i | i IN {}} = {}`; INTERS_0;
                INTER_UNIV; PAIRWISE_EMPTY] THEN
    SUBGOAL_THEN
     `free_basis (k,quotient_ring s (ring_carrier s))
        (ring_coset s (ring_carrier s) o (h:A->B)) 0 (\i. ring_carrier s)`
    ASSUME_TAC THENL
     [REWRITE_TAC[free_basis; CONJUNCT1 LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0; RING_IDEAL_CARRIER;
               FORALL_IN_GSPEC] THEN
      SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_CARRIER];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (k,quotient_ring s (ring_carrier s))
        (ring_coset s (ring_carrier s) o (h:A->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset s (ring_carrier s) (z:B) IN
      ring_carrier (quotient_ring s (ring_carrier s))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_CARRIER; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_coset s (ring_carrier s) o (h:A->B)`; `k:A ring`;
                   `quotient_ring s (ring_carrier s:B->bool)`; `0`;
                   `\i:num. ring_carrier (s:B ring)`;
                   `ring_coset s (ring_carrier s) (z:B)`]
      ALGEBRA_TRACE_FREE_BASIS) THEN
    MP_TAC(ISPECL [`ring_coset s (ring_carrier s) o (h:A->B)`; `k:A ring`;
                   `quotient_ring s (ring_carrier s:B->bool)`; `0`;
                   `\i:num. ring_carrier (s:B ring)`;
                   `ring_coset s (ring_carrier s) (z:B)`]
      ALGEBRA_NORM_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_DET_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT; PAIRWISE_INSERT] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `n2:num` (X_CHOOSE_TAC `g2:num->B->bool`))
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_ideal s (ring_carrier s INTER INTERS {(J:K->B->bool) i | i IN t}) /\
    ring_setadd s (J a) (ring_carrier s INTER INTERS {J i | i IN t}) =
    ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `t:K->bool`; `J:K->B->bool`]
      IDEAL_PRODUCT_COMAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_PRODUCT THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier s INTER INTERS {(J:K->B->bool) i | i IN a INSERT t} =
    J a INTER (ring_carrier s INTER INTERS {J i | i IN t})`
  SUBST1_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; INTERS_INSERT] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `(J:K->B->bool) a`;
                 `ring_carrier s INTER INTERS {(J:K->B->bool) i | i IN t}`;
                 `n:num`; `g:num->B->bool`; `n2:num`; `g2:num->B->bool`;
                 `z:B`] ALGEBRA_TRACE_NORM_QUOTIENT_INTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES;
               ALGEBRA_TRACE_NORM_IN_CARRIER]);;

(* The same with the intersection given by its elements (any JJ).            *)
let ALGEBRA_TRACE_NORM_QUOTIENT_INTERS_EQ = prove
 (`!(k:A ring) (s:B ring) (h:A->B) (J:K->B->bool) t JJ z.
        ring_homomorphism(k,s) h /\ FINITE t /\
        (!i. i IN t ==> ring_ideal s (J i)) /\
        pairwise (\i i'. ring_setadd s (J i) (J i') = ring_carrier s) t /\
        (!i. i IN t
             ==> ?n g. free_basis (k,quotient_ring s (J i))
                         (ring_coset s (J i) o h) n g) /\
        (!x. x IN JJ <=> x IN ring_carrier s /\ !i. i IN t ==> x IN J i) /\
        z IN ring_carrier s
        ==> (?n g. free_basis (k,quotient_ring s JJ) (ring_coset s JJ o h)
                     n g) /\
            algebra_trace (k,quotient_ring s JJ) (ring_coset s JJ o h)
              (ring_coset s JJ z) =
            ring_sum k t
             (\i. algebra_trace (k,quotient_ring s (J i))
                    (ring_coset s (J i) o h) (ring_coset s (J i) z)) /\
            algebra_norm (k,quotient_ring s JJ) (ring_coset s JJ o h)
              (ring_coset s JJ z) =
            ring_product k t
             (\i. algebra_norm (k,quotient_ring s (J i))
                    (ring_coset s (J i) o h) (ring_coset s (J i) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `JJ = ring_carrier s INTER INTERS {(J:K->B->bool) i | i IN t}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_GSPEC];
    MATCH_MP_TAC ALGEBRA_TRACE_NORM_QUOTIENT_INTERS THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Traces and norms on s/Q^m from digit expansions                           *)
(* ------------------------------------------------------------------------- *)

(* Trace and norm on s/Q^m over k (any ring) from digit expansions: if       *)
(* the sums of H0(c i) t^i (i < m) represent s modulo Q^m and only the       *)
(* zero digits give elements of Q^d below level d, and f is congruent        *)
(* to H0(a) modulo Q, then the t^i are a free basis, the matrix of f         *)
(* is lower triangular with diagonal a, the trace is m a and the norm        *)
(* is a^m.                                                                   *)
let ALGEBRA_TRACE_NORM_QUOTIENT_POW_DIGITS = prove
 (`!(k:A ring) (S:C ring) (H0:A->C) Q t m f a.
        ring_homomorphism(k,S) H0 /\ ring_ideal S Q /\ t IN Q /\
        (!c d. (!i. i < m ==> c i IN ring_carrier k) /\
               ring_sum S {i | i < m}
                 (\i. ring_mul S (H0 (c i)) (ring_pow S t i)) IN
               ideal_pow S Q d
               ==> !i. i < m /\ i < d ==> c i = ring_0 k) /\
        (!y. y IN ring_carrier S
             ==> ?c. (!i. c i IN ring_carrier k) /\
                     ring_sub S y
                      (ring_sum S {i | i < m}
                        (\i. ring_mul S (H0 (c i)) (ring_pow S t i))) IN
                     ideal_pow S Q m) /\
        f IN ring_carrier S /\ a IN ring_carrier k /\
        ring_sub S (H0 a) f IN Q
        ==> free_basis (k,quotient_ring S (ideal_pow S Q m))
              (ring_coset S (ideal_pow S Q m) o H0) m
              (\i. ring_coset S (ideal_pow S Q m) (ring_pow S t i)) /\
            algebra_trace (k,quotient_ring S (ideal_pow S Q m))
              (ring_coset S (ideal_pow S Q m) o H0)
              (ring_coset S (ideal_pow S Q m) f) =
            ring_mul k (ring_of_num k m) a /\
            algebra_norm (k,quotient_ring S (ideal_pow S Q m))
              (ring_coset S (ideal_pow S Q m) o H0)
              (ring_coset S (ideal_pow S Q m) f) =
            ring_pow k a m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (fun th -> LABEL_TAC "uniq" (EQ_MP (SYM(ISPEC (concl th) I_THM)) th))
   (CONJUNCTS_THEN2 (LABEL_TAC "span") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(t:C) IN ring_carrier S` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal S (ideal_pow S (Q:C->bool) m)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ring_pow S (t:C) i IN ring_carrier S` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (H0:A->C) c IN ring_carrier S`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(H0:A->C) (ring_0 k) = ring_0 S` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,quotient_ring S (ideal_pow S Q m))
      (ring_coset S (ideal_pow S Q m) o (H0:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `S:C ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!i. i < m ==> (c:num->A) i IN ring_carrier k)
        ==> ring_sum (quotient_ring S (ideal_pow S Q m)) {i | i < m}
              (\i. ring_mul (quotient_ring S (ideal_pow S Q m))
                    ((ring_coset S (ideal_pow S Q m) o (H0:A->C)) (c i))
                    (ring_coset S (ideal_pow S Q m) (ring_pow S t i))) =
            ring_coset S (ideal_pow S Q m)
              (ring_sum S {i | i < m}
                (\i. ring_mul S (H0 (c i)) (ring_pow S t i)))`
  (LABEL_TAC "cs") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL
     [`S:C ring`; `quotient_ring S (ideal_pow S (Q:C->bool) m)`;
      `ring_coset S (ideal_pow S (Q:C->bool) m)`; `{i:num | i < m}`;
      `\i. (H0:A->C) ((c:num->A) i)`;
      `\i. ring_pow S (t:C) i`] RING_HOMOMORPHISM_SUM_MUL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (k,quotient_ring S (ideal_pow S Q m))
      (ring_coset S (ideal_pow S Q m) o (H0:A->C)) m
      (\i. ring_coset S (ideal_pow S Q m) (ring_pow S t i))`
  (LABEL_TAC "fb") THENL
   [REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "span" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(y:C) IN ring_carrier S`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:num->A` THEN ASM_SIMP_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o snd) THEN
      ASM_SIMP_TAC[RING_SUM];
      X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
      USE_THEN "uniq" (MP_TAC o SPECL [`c:num->A`; `m:num`] o
        REWRITE_RULE[I_THM]) THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        rand(concl th) =
        `ring_0 (quotient_ring S (ideal_pow S (Q:C->bool) m))`)) THEN
      USE_THEN "cs" (fun th -> SIMP_TAC[th;
        ASSUME `!i. i < m ==> (c:num->A) i IN ring_carrier k`]) THEN
      SIMP_TAC[QUOTIENT_RING_0;
               ASSUME `ring_ideal S (ideal_pow S (Q:C->bool) m)`] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ_IDEAL o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c c'. (!i. (c:num->A) i IN ring_carrier k) /\
           (!i. (c':num->A) i IN ring_carrier k)
           ==> ring_sum S {i | i < m}
                (\i. ring_mul S ((H0:A->C) (ring_sub k (c i) (c' i)))
                                (ring_pow S t i)) =
               ring_sub S
                (ring_sum S {i | i < m}
                  (\i. ring_mul S (H0 (c i)) (ring_pow S t i)))
                (ring_sum S {i | i < m}
                  (\i. ring_mul S (H0 (c' i)) (ring_pow S t i)))`
  (LABEL_TAC "lin") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`S:C ring`;
      `\i. ring_mul S ((H0:A->C) ((c:num->A) i)) (ring_pow S t i)`;
      `\i. ring_mul S ((H0:A->C) ((c':num->A) i)) (ring_pow S t i)`;
      `{i:num | i < m}`] RING_SUM_SUB)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM RING_SUB_RDISTRIB] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:C ring`; `H0:A->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b jj. b IN ring_carrier k /\ jj < m
           ==> ring_sum S {i | i < m}
                (\i. ring_mul S ((H0:A->C) (if i = jj then b else ring_0 k))
                                (ring_pow S t i)) =
               ring_mul S (H0 b) (ring_pow S t jj)`
  (LABEL_TAC "delta") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum S {i | i < m}
       (\i. if i = jj then ring_mul S ((H0:A->C) b) (ring_pow S t jj)
            else ring_0 S)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!jj. jj < m
         ==> (!i. i < jj
                  ==> mul_matrix (k,quotient_ring S (ideal_pow S Q m))
                        (ring_coset S (ideal_pow S Q m) o (H0:A->C)) m
                        (\i. ring_coset S (ideal_pow S Q m) (ring_pow S t i))
                        (ring_coset S (ideal_pow S Q m) f) i jj = ring_0 k) /\
             mul_matrix (k,quotient_ring S (ideal_pow S Q m))
               (ring_coset S (ideal_pow S Q m) o H0) m
               (\i. ring_coset S (ideal_pow S Q m) (ring_pow S t i))
               (ring_coset S (ideal_pow S Q m) f) jj jj = a`
  (LABEL_TAC "coord") THENL
   [X_GEN_TAC `jj:num` THEN DISCH_TAC THEN REWRITE_TAC[mul_matrix] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_MUL] THEN
    ABBREV_TAC
     `cc = basis_coordinates (k,quotient_ring S (ideal_pow S Q m))
             (ring_coset S (ideal_pow S Q m) o (H0:A->C)) m
             (\i. ring_coset S (ideal_pow S Q m) (ring_pow S t i))
             (ring_coset S (ideal_pow S Q m) (ring_mul S f (ring_pow S t jj)))`
    THEN
    SUBGOAL_THEN
     `ring_coset S (ideal_pow S Q m) (ring_mul S f (ring_pow S t jj)) IN
      ring_carrier (quotient_ring S (ideal_pow S (Q:C->bool) m))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_mul S f (ring_pow S (t:C) jj)` THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. (cc:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "cc" THEN GEN_TAC THEN
      MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub S
        (ring_sum S {i | i < m}
          (\i. ring_mul S ((H0:A->C) ((cc:num->A) i)) (ring_pow S t i)))
        (ring_mul S f (ring_pow S t jj)) IN
      ideal_pow S Q m`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`ring_coset S (ideal_pow S Q m) o (H0:A->C)`; `k:A ring`;
        `quotient_ring S (ideal_pow S (Q:C->bool) m)`; `m:num`;
        `\i. ring_coset S (ideal_pow S Q m) (ring_pow S (t:C) i)`;
        `ring_coset S (ideal_pow S Q m) (ring_mul S f (ring_pow S (t:C) jj))`]
       BASIS_COORDINATES_EXPAND) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "cs" (fun th -> SIMP_TAC[th;
        ASSUME `!i. (cc:num->A) i IN ring_carrier k`]) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_SUM; RING_MUL];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "uniq" (MP_TAC o SPECL
     [`\i. ring_sub k ((cc:num->A) i) (if i = jj then a else ring_0 k)`;
      `jj + 1`] o REWRITE_RULE[I_THM]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
        ALL_TAC] THEN
      USE_THEN "lin" (fun th -> W(fun (_,w) ->
        MP_TAC(PART_MATCH (lhand o rand) th (lhand w)))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "delta" (fun th -> MP_TAC(MATCH_MP (SPECL [`a:A`; `jj:num`] th)
        (CONJ (ASSUME `(a:A) IN ring_carrier k`) (ASSUME `jj:num < m`)))) THEN
      DISCH_THEN SUBST1_TAC THEN
      ABBREV_TAC
       `ec = ring_sum S {i | i < m}
              (\i. ring_mul S ((H0:A->C) ((cc:num->A) i))
                              (ring_pow S t i))` THEN
      SUBGOAL_THEN `(ec:C) IN ring_carrier S` ASSUME_TAC THENL
       [EXPAND_TAC "ec" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub S ec (ring_mul S ((H0:A->C) a) (ring_pow S t jj)) =
        ring_sub S (ring_sub S ec (ring_mul S f (ring_pow S t jj)))
          (ring_mul S (ring_sub S (H0 a) f) (ring_pow S t jj))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r e (ring_mul r b x) =
          ring_sub r (ring_sub r e (ring_mul r f x))
                     (ring_mul r (ring_sub r b f) (x:C))`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE `!s t x:C. x IN s /\ s SUBSET t ==> x IN t`) THEN
        EXISTS_TAC `ideal_pow (S:C ring) Q m` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM_ARITH_TAC;
        ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1;
                     RING_POW_IN_IDEAL_POW]];
      ALL_TAC] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(i:num = jj)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_RZERO];
      FIRST_X_ASSUM(MP_TAC o SPEC `jj:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset S (ideal_pow S Q m) (f:C) IN
    ring_carrier (quotient_ring S (ideal_pow S (Q:C->bool) m))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_coset S (ideal_pow S Q m) o (H0:A->C)`; `k:A ring`;
                 `quotient_ring S (ideal_pow S (Q:C->bool) m)`; `m:num`;
                 `\i. ring_coset S (ideal_pow S Q m) (ring_pow S (t:C) i)`;
                 `ring_coset S (ideal_pow S Q m) (f:C)`]
    ALGEBRA_TRACE_FREE_BASIS) THEN
  MP_TAC(ISPECL [`ring_coset S (ideal_pow S Q m) o (H0:A->C)`; `k:A ring`;
                 `quotient_ring S (ideal_pow S (Q:C->bool) m)`; `m:num`;
                 `\i. ring_coset S (ideal_pow S Q m) (ring_pow S (t:C) i)`;
                 `ring_coset S (ideal_pow S Q m) (f:C)`]
    ALGEBRA_NORM_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_sum k {i | i < m} (\i:num. a:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "coord" (fun th -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th
        (ASSUME `i:num < m`))));
      ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_LOWERTRIANGULAR o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `jj:num`] THEN STRIP_TAC THEN
      USE_THEN "coord" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th
        (ASSUME `jj:num < m`)))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_product k {i | i < m} (\i:num. a:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "coord" (fun th -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th
        (ASSUME `i:num < m`))));
      ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]]]);;

(* ------------------------------------------------------------------------- *)
(* The local factors at a fibre of rational places                           *)
(* ------------------------------------------------------------------------- *)

(* At a degree-1 place v, evaluation is a ring homomorphism on the           *)
(* valuation ring.                                                           *)
let CURVE_EVAL_RING_HOMOMORPHISM = prove
 (`!k l (h:A->B) v.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1
        ==> ring_homomorphism (subring_generated l v,k)
              (curve_eval (k,l) h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               SUBSET; FORALL_IN_IMAGE; CURVE_EVAL_IN_CARRIER] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==> curve_eval (k,l) (h:A->B) v (h c) = c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    ASM_SIMP_TAC[RING_0];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    ASM_SIMP_TAC[RING_1];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_neg l (x:B) = ring_mul l ((h:A->B)(ring_neg k (ring_1 k))) x`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                                         RING_1]) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_neg r x = ring_mul r (ring_neg r (ring_1 r)) (x:B)`) THEN
      ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `(h:A->B)(ring_neg k (ring_1 k))`; `x:B`]
      CURVE_EVAL_MUL) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_neg r (ring_1 r)) x = ring_neg r (x:A)`) THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_EVAL_ADD THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_EVAL_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* Digits at the centre Q of a degree-1 place w over v in the integral       *)
(* closure S: some t in Q has ord_w t = 1, the digit sums of t^i with        *)
(* constant coefficients represent S modulo every Q^m, and their             *)
(* orders force the vanishing of the low digits.                             *)
let CURVE_CENTRE_DIGITS = prove
 (`!k l l' (h:A->B) (j:B->C) v w S Q.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        curve_place_degree (k,l') (j o h) w = 1 /\
        S = subring_generated l'
             {x | integral_element (subring_generated l v,l') j x} /\
        Q = {x | integral_element (subring_generated l v,l') j x} INTER
            {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}
        ==> ?t. t IN Q /\
                (!m c d. (!i. i < m ==> c i IN ring_carrier k) /\
                         ring_sum S {i | i < m}
                          (\i. ring_mul S ((j o h) (c i)) (ring_pow S t i)) IN
                         ideal_pow S Q d
                         ==> !i. i < m /\ i < d ==> c i = ring_0 k) /\
                (!m y. y IN ring_carrier S
                       ==> ?c. (!i. c i IN ring_carrier k) /\
                               ring_sub S y
                                (ring_sum S {i | i < m}
                                  (\i. ring_mul S ((j o h) (c i))
                                                  (ring_pow S t i))) IN
                               ideal_pow S Q m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Q:C->bool`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `S:C ring`)) THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier S = (Sc:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `ring_ideal S (Q:C->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z d. z IN Sc
          ==> (z IN ideal_pow S Q d <=>
               z = ring_0 l' \/ &d <= curve_ord l' w (z:C))`
  (LABEL_TAC "mem") THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `z = ring_0 (l':C ring)` THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
        SUBRING_GENERATED_OPERATIONS th)]) THEN
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `w:C->bool`; `z:C`; `d:num`]
        CURVE_ORD_CENTRE_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Sc ==> x IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(Q:C->bool) SUBSET Sc` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> (j:B->C) ((h:A->B) c) IN Sc /\
            (~(c = ring_0 k) ==> ~(j (h c) = ring_0 l') /\
                                curve_ord l' w (j (h c)) = &0)`
  (LABEL_TAC "const") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `c:A`] CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `c:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:C ring`; `Q:C->bool`]
    DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `t IN Sc /\ t IN ring_carrier l' /\ ~(t = ring_0 l') /\
    curve_ord l' w (t:C) = &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(t:C) IN Sc` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(t:C) IN ideal_pow S Q 1` MP_TAC THENL
     [SIMP_TAC[IDEAL_POW_1; ASSUME `ring_ideal S (Q:C->bool)`;
               ASSUME `(t:C) IN Q`];
      ALL_TAC] THEN
    UNDISCH_TAC `~((t:C) IN ideal_pow S Q 2)` THEN
    USE_THEN "mem" (fun th -> SIMP_TAC[th; ASSUME `(t:C) IN Sc`]) THEN
    ASM_CASES_TAC `t = ring_0 (l':C ring)` THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,S) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) ((h:A->B) (ring_0 k)) = ring_0 S` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
      concl th = `ring_homomorphism (k,S) ((j:B->C) o (h:A->B))`)) THEN
    REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z d. z IN Sc /\ (z = ring_0 l' \/ &d <= curve_ord l' w (z:C))
          ==> z IN ideal_pow S Q d`
  (LABEL_TAC "memI") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP (SPECL [`z:C`; `d:num`] th)
      (ASSUME `(z:C) IN Sc`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r d. r IN ideal_pow S Q d
          ==> ?c0. c0 IN ring_carrier k /\
                   ring_sub S r (ring_mul S ((j:B->C) ((h:A->B) c0))
                                            (ring_pow S t d)) IN
                   ideal_pow S Q (SUC d)`
  (LABEL_TAC "step") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(r:C) IN Sc` ASSUME_TAC THENL
     [UNDISCH_TAC `(r:C) IN ideal_pow S Q d` THEN
      MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x IN s ==> (x:C) IN t`) THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP (SPECL [`r:C`; `d:num`] th)
      (ASSUME `(r:C) IN Sc`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow l' (t:C) d IN ring_carrier l' /\
      ~(ring_pow l' t d = ring_0 l') /\
      curve_ord l' w (ring_pow l' t d) = &d`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `t:C`; `d:num`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[INT_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:C) IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?u:C. u IN ring_carrier l' /\ u IN w /\
            ring_mul l' u (ring_pow l' t d) = r`
    (X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_mul l' r (ring_inv l' (ring_pow l' (t:C) d))` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_INV];
        ALL_TAC;
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                     RING_MUL_RID]] THEN
      ASM_CASES_TAC `r = ring_0 (l':C ring)` THENL
       [ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV] THEN
        ASM_SMT_TAC[CURVE_PLACE_IMP];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`;
                     `ring_mul l' r (ring_inv l' (ring_pow l' (t:C) d))`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `r:C`;
                     `ring_inv l' (ring_pow l' (t:C) d)`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `ring_pow l' (t:C) d`] CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
      DISCH_THEN(K ALL_TAC) THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `r = ring_0 (l':C ring) \/ &d <= curve_ord l' w r` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `maximal_ideal (subring_generated l' w)
       {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`;
                     `{y:C | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
        CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `{y:C | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
                   `u:C`] CURVE_EVAL_IN_IDEAL) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
    EXISTS_TAC `curve_eval (k,l') ((j:B->C) o (h:A->B)) w u` THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    SUBGOAL_THEN
     `curve_eval (k,l') ((j:B->C) o (h:A->B)) w u IN ring_carrier k`
    MP_TAC THENL [REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    ABBREV_TAC `c0 = curve_eval (k,l') ((j:B->C) o (h:A->B)) w u` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(j:B->C) ((h:A->B) c0) IN Sc` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?dl:C. dl IN ring_carrier l' /\
             ring_sub l' ((j:B->C) ((h:A->B) c0)) u = dl /\
             (dl = ring_0 l' \/ &0 < curve_ord l' w dl)`
    (X_CHOOSE_THEN `dl:C` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THENL
     [EXISTS_TAC `ring_sub l' ((j:B->C) ((h:A->B) c0)) u` THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      SUBGOAL_THEN `ring_sub l' ((j:B->C) ((h:A->B) c0)) u IN w`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_sub l' ((j:B->C) ((h:A->B) c0)) u IN
          {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`;
                     `{y:C | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
                     `ring_sub l' ((j:B->C) ((h:A->B) c0)) u`]
        CURVE_PLACE_IDEAL_ORD) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "memI" MATCH_MP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `!x:C. x IN ring_carrier S ==> x IN Sc` MATCH_MP_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      SUBRING_GENERATED_OPERATIONS th]) THEN
    SUBGOAL_THEN
     `ring_sub l' r (ring_mul l' ((j:B->C) ((h:A->B) c0)) (ring_pow l' t d)) =
      ring_mul l' (ring_neg l' dl) (ring_pow l' t d)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul l' (u:C) (ring_pow l' t d) = r`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_sub l' ((j:B->C) ((h:A->B) c0)) u = dl`)) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r u x) (ring_mul r c x) =
        ring_mul r (ring_neg r (ring_sub r c u)) (x:C)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `dl = ring_0 (l':C ring)` THENL
     [ASM_SIMP_TAC[RING_NEG_0; RING_MUL_LZERO]; ALL_TAC] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `ring_neg l' (dl:C)`;
                   `ring_pow l' (t:C) d`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `dl:C`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    UNDISCH_TAC `dl = ring_0 (l':C ring) \/ &0 < curve_ord l' w dl` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d y. y IN Sc
          ==> ?c. (!i. (c:num->A) i IN ring_carrier k) /\
                  ring_sub S y
                   (ring_sum S {i | i < d}
                     (\i. ring_mul S ((j:B->C) ((h:A->B) (c i)))
                                     (ring_pow S t i))) IN
                  ideal_pow S Q d`
  (LABEL_TAC "span") THENL
   [INDUCT_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    EXISTS_TAC `\i:num. ring_0 (k:A ring)` THEN
    REWRITE_TAC[RING_0; NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; IDEAL_POW_0] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    FIRST_X_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    USE_THEN "step" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. if i = d then c0 else (c:num->A) i` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c1. c1 IN ring_carrier k
           ==> ring_mul S ((j:B->C) ((h:A->B) c1)) (ring_pow S t d) IN
               ring_carrier S`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT2 RING_SUM_CLAUSES) o
      rand o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sum S {i | i < d}
       (\i. ring_mul S
             ((j:B->C) ((h:A->B) (if i = d then c0 else (c:num->A) i)))
             (ring_pow S t i)) =
      ring_sum S {i | i < d}
       (\i. ring_mul S (j (h (c i))) (ring_pow S t i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[LT_REFL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `ring_sub S (ring_sub S y (e:C)) (a:C) IN
                          ideal_pow S Q (SUC d)`) (concl th))) THEN
    MATCH_MP_TAC(MESON[] `(a:C) = b ==> a IN s ==> b IN s`) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_sub r y e) (a:C) = ring_sub r y (ring_add r a e)`) THEN
    ASM_SIMP_TAC[RING_SUM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m c d. (!i. i < m ==> (c:num->A) i IN ring_carrier k) /\
          ring_sum S {i | i < m}
            (\i. ring_mul S ((j:B->C) ((h:A->B) (c i))) (ring_pow S t i)) IN
          ideal_pow S Q d
          ==> !i. i < m /\ i < d ==> c i = ring_0 k`
  (LABEL_TAC "uniq") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
    PURE_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    GEN_REWRITE_TAC RAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:num`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
    ABBREV_TAC
     `u = \i. ring_mul S ((j:B->C) ((h:A->B) ((c:num->A) i)))
                         (ring_pow S t i)` THEN
    SUBGOAL_THEN `!i. i < m ==> (u:num->C) i IN ring_carrier S`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum S ({i | i < m} DELETE i0) (u:num->C) IN
      ideal_pow S Q (i0 + 1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW; IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `i:num < i0 \/ i0 + 1 <= i` (DISJ_CASES_THEN ASSUME_TAC)
      THENL
       [ASM_ARITH_TAC;
        SUBGOAL_THEN `(c:num->A) i = ring_0 k` ASSUME_TAC THENL
         [REMOVE_THEN "min" (MP_TAC o SPEC `i:num`) THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `i:num < d` (fun th -> REWRITE_TAC[th]) THEN
          ASM_ARITH_TAC;
          ALL_TAC] THEN
        EXPAND_TAC "u" THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW] THEN
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW];
        EXPAND_TAC "u" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC(SET_RULE `!s t x:C. x IN s /\ s SUBSET t ==> x IN t`) THEN
        EXISTS_TAC `ideal_pow (S:C ring) Q i` THEN
        ASM_SIMP_TAC[RING_POW_IN_IDEAL_POW] THEN
        MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:num->C) i0 IN ideal_pow S Q (i0 + 1)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`S:C ring`; `u:num->C`; `{i:num | i < m}`; `i0:num`]
        RING_SUM_DELETE) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(u:num->C) i0 =
        ring_sub S (ring_sum S {i | i < m} u)
                   (ring_sum S ({i | i < m} DELETE i0) u)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(RING_RULE
         `ring_sub r a (ring_sub r a b) = (b:C)`) THEN
        ASM_SIMP_TAC[RING_SUM];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      MATCH_MP_TAC(SET_RULE `!s t x:C. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `ideal_pow (S:C ring) Q d` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "mem" (MP_TAC o SPECL [`(u:num->C) i0`; `i0 + 1`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      SUBRING_GENERATED_OPERATIONS th]) THEN
    SUBGOAL_THEN
     `(j:B->C) ((h:A->B) ((c:num->A) i0)) IN Sc /\
      ~(j (h (c i0)) = ring_0 l') /\ curve_ord l' w (j (h (c i0))) = &0`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "const" (MP_TAC o SPEC `(c:num->A) i0`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   FIELD_POW_EQ_0; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(j:B->C) ((h:A->B) ((c:num->A) i0))`;
                   `ring_pow l' (t:C) i0`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `t:C`; `i0:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `t:C` THEN ASM_REWRITE_TAC[o_THM]);;

(* Trace and norm of f in S on S/Q^m over k at a degree-1 place w over       *)
(* v: m f(w) and f(w)^m (the local factor O_w/m_w^m, any m).                 *)
let CURVE_CENTRE_QUOTIENT_POW_TRACE_NORM = prove
 (`!k l l' (h:A->B) (j:B->C) v w S Q f m.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        curve_place_degree (k,l') (j o h) w = 1 /\
        S = subring_generated l'
             {x | integral_element (subring_generated l v,l') j x} /\
        Q = {x | integral_element (subring_generated l v,l') j x} INTER
            {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} /\
        f IN ring_carrier S
        ==> (?g. free_basis (k,quotient_ring S (ideal_pow S Q m))
                   (ring_coset S (ideal_pow S Q m) o j o h) m g) /\
            algebra_trace (k,quotient_ring S (ideal_pow S Q m))
              (ring_coset S (ideal_pow S Q m) o j o h)
              (ring_coset S (ideal_pow S Q m) f) =
            ring_mul k (ring_of_num k m) (curve_eval (k,l') (j o h) w f) /\
            algebra_norm (k,quotient_ring S (ideal_pow S Q m))
              (ring_coset S (ideal_pow S Q m) o j o h)
              (ring_coset S (ideal_pow S Q m) f) =
            ring_pow k (curve_eval (k,l') (j o h) w f) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Q:C->bool`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `S:C ring`)) THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS; FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP; FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier S = (Sc:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE) THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l' w)
     {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `{y:C | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,S) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      ASM_SMT_TAC[CURVE_PLACE_IMP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal S (Q:C->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub S (((j:B->C) o (h:A->B)) (curve_eval (k,l') (j o h) w f)) f IN Q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `{y:C | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
                   `f:C`] CURVE_EVAL_IN_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:C) IN w` (fun th -> REWRITE_TAC[th]) THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN EXPAND_TAC "Q" THEN REWRITE_TAC[IN_INTER] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      SUBRING_GENERATED_OPERATIONS th]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[o_THM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP; CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `S:C ring`; `Q:C->bool`]
    CURVE_CENTRE_DIGITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C` (fun th ->
    MP_TAC(ISPECL [`k:A ring`; `S:C ring`; `(j:B->C) o (h:A->B)`;
                   `Q:C->bool`; `t:C`; `m:num`; `f:C`;
                   `curve_eval (k,l') ((j:B->C) o (h:A->B)) w f`]
      ALGEBRA_TRACE_NORM_QUOTIENT_POW_DIGITS) THEN
    ASM_REWRITE_TAC[th; CURVE_EVAL_IN_CARRIER])) THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fibre ideal, and reduction modulo m_v                                 *)
(* ------------------------------------------------------------------------- *)

(* For p in v with ord_v p = N > 0, an element of S lies in (j p)S iff       *)
(* it lies in Q_w^(e_w N) for every place w over v (the factorization        *)
(* of (j p)S; with N = 1 the ideal m_v S).                                   *)
let CURVE_FIBRE_IDEAL = prove
 (`!k l l' (h:A->B) (j:B->C) v S p N z.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        S = subring_generated l'
             {x | integral_element (subring_generated l v,l') j x} /\
        p IN v /\ curve_ord l v p = &N /\ ~(N = 0)
        ==> (z IN ideal_generated S {j p} <=>
             z IN ring_carrier S /\
             !w. curve_place (k,l') (j o h) w /\
                 (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
                 ==> z IN ideal_pow S
                       ({x | integral_element (subring_generated l v,l') j x}
                        INTER
                        {u | u IN w /\
                             (u = ring_0 l' \/ ~(ring_inv l' u IN w))})
                       (ramification_index
                         (subring_generated l v,subring_generated l' w) j
                         {u | u IN w /\
                              (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                        N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `S:C ring`)) THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier S = (Sc:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier l /\ ~(p = ring_0 l)` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (p:B) = &N` THEN
    ASM_REWRITE_TAC[curve_ord; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) p IN Sc /\ ~(j p = ring_0 l')` STRIP_ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `p:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:B) IN {u | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`;
                   `p:B`] CURVE_PLACE_IDEAL_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated S {(j:B->C) p}` THEN
  SUBGOAL_THEN
   `ring_ideal S (J:C->bool) /\ (j:B->C) p IN J /\ ~(J = {ring_0 S})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(j:B->C) p IN ideal_generated S {j p}` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      SUBRING_GENERATED_OPERATIONS th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> prime_ideal S
              (Sc INTER {u | u IN w /\
                             (u = ring_0 l' \/ ~(ring_inv l' u IN w))}) /\
            ~(Sc INTER {u | u IN w /\
                            (u = ring_0 l' \/ ~(ring_inv l' u IN w))} =
              {ring_0 S}) /\
            J SUBSET
            Sc INTER {u | u IN w /\
                          (u = ring_0 l' \/ ~(ring_inv l' u IN w))} /\
            ideal_valuation S
              (Sc INTER {u | u IN w /\
                             (u = ring_0 l' \/ ~(ring_inv l' u IN w))}) J =
            ramification_index (subring_generated l v,subring_generated l' w) j
              {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} * N`
  (LABEL_TAC "cen") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_ideal S
         (Sc INTER {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})`
      ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
      EXPAND_TAC "J" THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP IDEAL_GENERATED_MINIMAL_EQ th])
      THEN REWRITE_TAC[SUBSET; IN_INTER; IN_SING] THEN
      X_GEN_TAC `y:C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `v:B->bool`;
                     `w:C->bool`; `p:B`] CURVE_PLACE_LIES_OVER_IDEAL) THEN
      UNDISCH_TAC
       `(p:B) IN {u | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `w:C->bool`; `(j:B->C) p`]
        CURVE_CENTRE_VALUATION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `w:C->bool`; `p:B`] CURVE_ORD_RESTRICT) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal S P /\ ~(P = {ring_0 S}) /\ (J:C->bool) SUBSET P
        ==> ?w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
                Sc INTER {u | u IN w /\
                              (u = ring_0 l' \/ ~(ring_inv l' u IN w))} = P`
  (LABEL_TAC "onto") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `P:C->bool`] CURVE_PLACE_CENTRE_EXISTS) THEN
    ASM_SIMP_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:C ring`; `J:C->bool`] DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Ps = {P | prime_ideal S P /\ ~(P = {ring_0 S}) /\ (J:C->bool) SUBSET P}`
  THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:C ring`; `Ps:(C->bool)->bool`;
                 `\P:C->bool. ideal_pow S P (ideal_valuation S P J)`]
    IDEAL_PRODUCT_COMAXIMAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[pairwise] THEN EXPAND_TAC "Ps" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`P:C->bool`; `P':C->bool`] THEN STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_carrier S = (Sc:C->bool)`)) THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_POW THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; MAXIMAL_IDEAL_COMAXIMAL;
                 DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL] THEN
    ASM_SMT_TAC[DEDEKIND_KRULL_DIMENSION_ONE];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_GSPEC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "cen" (MP_TAC o SPEC `w:C->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `Sc INTER {u:C | u IN w /\
                (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`) THEN
    EXPAND_TAC "Ps" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_TAC THEN X_GEN_TAC `P:C->bool` THEN EXPAND_TAC "Ps" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REMOVE_THEN "onto" (MP_TAC o SPEC `P:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:C->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "cen" (MP_TAC o SPEC `w:C->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:C->bool`)) THEN
    ASM_REWRITE_TAC[]]);;

(* Reduction modulo m_v: for a uniformizer p of the degree-1 place v         *)
(* and f in S, the trace and norm of f over l lie in v and their             *)
(* values at v are the trace and norm of f in S/(j p)S over k.               *)
let CURVE_TRACE_NORM_REDUCTION = prove
 (`!k l l' (h:A->B) (j:B->C) v S p f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1 /\
        S = subring_generated l'
             {x | integral_element (subring_generated l v,l') j x} /\
        p IN v /\ curve_ord l v p = &1 /\ f IN ring_carrier S
        ==> algebra_trace (l,l') j f IN v /\ algebra_norm (l,l') j f IN v /\
            algebra_trace (k,quotient_ring S (ideal_generated S {j p}))
              (ring_coset S (ideal_generated S {j p}) o j o h)
              (ring_coset S (ideal_generated S {j p}) f) =
            curve_eval (k,l) h v (algebra_trace (l,l') j f) /\
            algebra_norm (k,quotient_ring S (ideal_generated S {j p}))
              (ring_coset S (ideal_generated S {j p}) o j o h)
              (ring_coset S (ideal_generated S {j p}) f) =
            curve_eval (k,l) h v (algebra_norm (l,l') j f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `S:C ring`)) THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier S = (Sc:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated l v) = (v:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
      VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = extension_degree (l,l') (j:B->C)` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism (subring_generated l v,S) (j:B->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `j:B->C`; `I:B->B`; `I:C->C`;
                 `subring_generated l (v:B->bool)`; `S:C ring`;
                 `l:B ring`; `l':C ring`; `n:num`; `b:num->C`; `f:C`]
    ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM; I_O_ID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "S"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_trace (l,l') (j:B->C) f IN v /\ algebra_norm (l,l') j f IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV) [SYM th])
      o check (fun th -> concl th = `ring_carrier (subring_generated l v) =
                                     (v:B->bool)`)) THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `S:C ring`; `j:B->C`;
                 `n:num`; `b:num->C`; `p:B`]
    FREE_BASIS_QUOTIENT_RING_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:(B->bool)->(C->bool)` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `J = ideal_generated S {(j:B->C) p}` THEN
  ABBREV_TAC `P0 = ideal_generated (subring_generated l v) {p:B}` THEN
  SUBGOAL_THEN `ring_ideal S (J:C->bool) /\ (j:B->C) p IN J` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,S) ((j:B->C) o (h:A->B))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l (v:B->bool)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,quotient_ring S J)
      (ring_coset S J o (j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `S:C ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_EVAL_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l v)
     {u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> ring_coset S J ((j:B->C) a) =
            (ring_coset S J o j o (h:A->B)) (curve_eval (k,l) h v a)`
  (LABEL_TAC "compat") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`;
                   `a:B`] CURVE_EVAL_IN_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_eval (k,l) (h:A->B) v a IN ring_carrier k` MP_TAC
    THENL [REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    SPEC_TAC(`curve_eval (k,l) (h:A->B) v a`,`c:A`) THEN
    X_GEN_TAC `c:A` THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN v /\ (h c) IN ring_carrier l /\
                  (a:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `dl = ring_sub l ((h:A->B) c) a` THEN
    SUBGOAL_THEN `(dl:B) IN v /\ (dl = ring_0 l \/ &0 < curve_ord l v dl)`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                     `{u:B | u IN v /\
                             (u = ring_0 l \/ ~(ring_inv l u IN v))}`;
                     `dl:B`] CURVE_PLACE_IDEAL_ORD) THEN
      UNDISCH_TAC
       `(dl:B) IN {u | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}` THEN
      SIMP_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(dl:B) IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(v:B->bool) SUBSET ring_carrier l`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:B) IN ring_carrier l /\ ~(p = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (p:B) = &1` THEN
      ASM_REWRITE_TAC[curve_ord] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?r:B. r IN v /\ ring_sub l a ((h:A->B) c) = ring_mul l p r`
    (X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_mul l (ring_neg l dl) (ring_inv l (p:B))` THEN
      CONJ_TAC THENL
       [ASM_CASES_TAC `dl = ring_0 (l:B ring)` THENL
         [ASM_SIMP_TAC[RING_NEG_0; RING_MUL_LZERO; RING_INV]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                       `ring_mul l (ring_neg l dl) (ring_inv l (p:B))`]
          CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_INV] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                       `ring_neg l (dl:B)`; `ring_inv l (p:B)`]
          CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `dl:B`]
          CURVE_ORD_NEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `p:B`]
          CURVE_ORD_INV) THEN
        ASM_SIMP_TAC[RING_NEG; RING_INV; RING_NEG_EQ_0; FIELD_INV_EQ_0] THEN
        REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `dl = ring_0 (l:B ring) \/ &0 < curve_ord l v dl` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        EXPAND_TAC "dl" THEN
        SUBGOAL_THEN `ring_mul l (p:B) (ring_inv l p) = ring_1 l` MP_TAC THENL
         [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
        MATCH_MP_TAC(RING_RULE
         `ring_mul r p q = ring_1 r
          ==> ring_sub r a b =
              ring_mul r p
               (ring_mul r (ring_neg r (ring_sub r b a)) (q:B))`) THEN
        ASM_SIMP_TAC[RING_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B) IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(v:B->bool) SUBSET ring_carrier l`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      SUBRING_GENERATED_OPERATIONS th]) THEN
    FIRST_ASSUM((fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)])
      o check (fun th -> concl th = `ring_homomorphism (l,l') (j:B->C)`)) THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])
      o check (fun th -> concl th = `ring_homomorphism (l,l') (j:B->C)`)) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      SUBRING_GENERATED_OPERATIONS th)]) THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k /\ (h:A->B) c IN P0 ==> c = ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`;
                   `c:A`] CURVE_PLACE_IDEAL_CONST) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(h:A->B) c IN P0` THEN EXPAND_TAC "P0" THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x IN s ==> (x:B) IN t`) THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                   `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`;
                   `{p:B}`] IDEAL_GENERATED_MINIMAL_EQ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_SING] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`;
                   `p:B`] CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l v) (P0:B->bool)` ASSUME_TAC
  THENL [EXPAND_TAC "P0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
         ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (k,quotient_ring S J) (ring_coset S J o (j:B->C) o (h:A->B))
      n (ring_coset S J o b)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `free_basis (quotient_ring (subring_generated l v) P0,quotient_ring S J)
        (G:(B->bool)->(C->bool)) n (ring_coset S J o b)` THEN
    REWRITE_TAC[free_basis] THEN
    MATCH_MP_TAC(TAUT
     `(b ==> b') /\ (c ==> c') ==> a /\ b /\ c ==> a /\ b' /\ c'`) THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:C->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `cc:num->B->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `?a. !i. i < n
                ==> (a:num->B) i IN v /\
                    cc i = ring_coset (subring_generated l v) P0 (a i)`
      (X_CHOOSE_TAC `a:num->B`) THENL
       [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
        ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `!i. i < n
              ==> (cc:num->B->bool) i IN
                  ring_carrier (quotient_ring (subring_generated l v) P0)` THEN
        DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `\i. curve_eval (k,l) (h:A->B) v ((a:num->B) i)` THEN
      ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC
       `!i. i < n
            ==> (a:num->B) i IN v /\
                cc i = ring_coset (subring_generated l v) P0 (a i)` THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\i. ring_coset (subring_generated l v) P0 ((h:A->B) ((c:num->A) i))`)
      THEN REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
          EXISTS_TAC `(h:A->B) ((c:num->A) i)` THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
          check (fun th -> is_eq(concl th) &&
                           rand(concl th) =
                           `ring_0 (quotient_ring S (J:C->bool))`)) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `ring_coset S J o (j:B->C) o (h:A->B)`;
                 `curve_eval (k,l) (h:A->B) v`; `ring_coset S (J:C->bool)`;
                 `subring_generated l (v:B->bool)`; `S:C ring`; `k:A ring`;
                 `quotient_ring S (J:C->bool)`; `n:num`; `b:num->C`; `f:C`]
    ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]);;

(* ------------------------------------------------------------------------- *)
(* Traces and norms at a fibre                                               *)
(* ------------------------------------------------------------------------- *)

(* The general form behind the fibre theorems: for v and every place over    *)
(* v of degree 1 and f in every place over v, the trace and norm lie in v    *)
(* and their values at v are the sum of e_w f(w) and the product of          *)
(* f(w)^(e_w) over the places w over v.                                      *)
let CURVE_EVAL_TRACE_NORM_FIBRE_GEN = prove
 (`!k l l' (h:A->B) (j:B->C) v f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1 /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> curve_place_degree (k,l') (j o h) w = 1) /\
        f IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> f IN w)
        ==> algebra_trace (l,l') j f IN v /\ algebra_norm (l,l') j f IN v /\
            curve_eval (k,l) h v (algebra_trace (l,l') j f) =
            ring_sum k
             {w | curve_place (k,l') (j o h) w /\
                  !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
             (\w. ring_mul k
                   (ring_of_num k
                     (ramification_index
                       (subring_generated l v,subring_generated l' w) j
                       {u | u IN w /\
                            (u = ring_0 l' \/ ~(ring_inv l' u IN w))}))
                   (curve_eval (k,l') (j o h) w f)) /\
            curve_eval (k,l) h v (algebra_norm (l,l') j f) =
            ring_product k
             {w | curve_place (k,l') (j o h) w /\
                  !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
             (\w. ring_pow k (curve_eval (k,l') (j o h) w f)
                   (ramification_index
                     (subring_generated l v,subring_generated l' w) j
                     {u | u IN w /\
                          (u = ring_0 l' \/ ~(ring_inv l' u IN w))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "fw" o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `f:C`)) (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "dw" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "curve_place_degree"
                             with Failure _ -> false)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:C) IN {x | integral_element (subring_generated l v,l') (j:B->C) x}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`; `f:C`]
      VALUATION_SUBRING_INTEGRAL_EXTENSIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    USE_THEN "fw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_OF_LIES_OVER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  ABBREV_TAC `S = subring_generated l' (Sc:C->bool)` THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier S = (Sc:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `&1:int`]
    CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:B) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `p:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `S:C ring`; `p:B`; `f:C`]
    CURVE_TRACE_NORM_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) =
    `curve_eval (k,l) (h:A->B) v (algebra_trace (l,l') (j:B->C) f)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) =
    `curve_eval (k,l) (h:A->B) v (algebra_norm (l,l') (j:B->C) f)`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `S:C ring`; `(j:B->C) o (h:A->B)`;
    `\w:C->bool.
       ideal_pow S
        (Sc INTER {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})
        (ramification_index (subring_generated l v,subring_generated l' w)
          (j:B->C)
          {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})`;
    `{w:C->bool | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                  !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}`;
    `ideal_generated S {(j:B->C) p}`; `f:C`]
   ALGEBRA_TRACE_NORM_QUOTIENT_INTERS_EQ) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "S" THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_TRANS; FIELD_EXTENSION_IMP_MONOMORPHISM;
                      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN ASM_SIMP_TAC[]];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      REWRITE_TAC[pairwise; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`w:C->bool`; `w':C->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `w':C->bool`] CURVE_PLACE_CENTRE_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `~(Sc INTER {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} =
          Sc INTER {u | u IN w' /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w'))})`
      ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(w:C->bool = w')` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                       `j:B->C`; `v:B->bool`; `w:C->bool`; `w':C->bool`]
          CURVE_PLACE_CENTRE_INJ) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> concl th = `ring_carrier S = (Sc:C->bool)`)) THEN
      MATCH_MP_TAC COMAXIMAL_IDEAL_POW THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; MAXIMAL_IDEAL_COMAXIMAL] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`S:C ring`;
        `Sc INTER {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`;
        `Sc INTER {u:C | u IN w' /\
                   (u = ring_0 l' \/ ~(ring_inv l' u IN w'))}`]
        DEDEKIND_KRULL_DIMENSION_ONE) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `curve_place_degree (k,l') ((j:B->C) o (h:A->B)) w = 1`
      ASSUME_TAC THENL
       [USE_THEN "dw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`; `v:B->bool`;
        `w:C->bool`; `S:C ring`;
        `Sc INTER {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`;
        `f:C`;
        `ramification_index (subring_generated l v,subring_generated l' w)
          (j:B->C)
          {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`]
       CURVE_CENTRE_QUOTIENT_POW_TRACE_NORM) THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[];
      X_GEN_TAC `x:C` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `S:C ring`; `p:B`; `1`; `x:C`]
        CURVE_FIBRE_IDEAL) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ; MATCH_MP_TAC RING_PRODUCT_EQ] THEN
  (REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
   REWRITE_TAC[] THEN
   SUBGOAL_THEN `curve_place_degree (k,l') ((j:B->C) o (h:A->B)) w = 1`
   ASSUME_TAC THENL
    [USE_THEN "dw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL
    [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`; `v:B->bool`;
     `w:C->bool`; `S:C ring`;
     `Sc INTER {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`;
     `f:C`;
     `ramification_index (subring_generated l v,subring_generated l' w)
       (j:B->C) {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`]
    CURVE_CENTRE_QUOTIENT_POW_TRACE_NORM) THEN
   ASM_REWRITE_TAC[] THEN SIMP_TAC[]));;

let CURVE_EVAL_TRACE_FIBRE = prove
 (`!k l l' (h:A->B) (j:B->C) v f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_has_principal_divisors (k,l') (j o h) /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1 /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> curve_place_degree (k,l') (j o h) w = 1) /\
        f IN ring_carrier l' /\ ~(f = ring_0 l') /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> curve_ord l' w f = &0)
        ==> curve_eval (k,l) h v (algebra_trace (l,l') j f) =
            ring_sum k
             {w | curve_place (k,l') (j o h) w /\
                  !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
             (\w. ring_mul k
                   (ring_of_num k
                     (ramification_index
                       (subring_generated l v,subring_generated l' w) j
                       {u | u IN w /\
                            (u = ring_0 l' \/ ~(ring_inv l' u IN w))}))
                   (curve_eval (k,l') (j o h) w f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `f:C`] CURVE_EVAL_TRACE_NORM_FIBRE_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `f:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[INT_LE_REFL];
    SIMP_TAC[]]);;

let CURVE_EVAL_NORM_FIBRE = prove
 (`!k l l' (h:A->B) (j:B->C) v f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_has_principal_divisors (k,l') (j o h) /\
        curve_place (k,l) h v /\
        f IN ring_carrier l' /\ ~(f = ring_0 l') /\
        curve_place_degree (k,l) h v = 1 /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> curve_place_degree (k,l') (j o h) w = 1) /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> curve_ord l' w f = &0)
        ==> curve_eval (k,l) h v (algebra_norm (l,l') j f) =
            ring_product k
             {w | curve_place (k,l') (j o h) w /\
                  !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
             (\w. ring_pow k (curve_eval (k,l') (j o h) w f)
                   (ramification_index
                     (subring_generated l v,subring_generated l' w) j
                     {u | u IN w /\
                          (u = ring_0 l' \/ ~(ring_inv l' u IN w))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `f:C`] CURVE_EVAL_TRACE_NORM_FIBRE_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `f:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[INT_LE_REFL];
    SIMP_TAC[]]);;

let CURVE_ORD_NORM_SUB_EVAL = prove
 (`!k l l' (h:A->B) (j:B->C) v x b.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ x IN ring_carrier l' /\
        (!n. coeff n (minimal_polynomial (l,l') j x) IN v) /\
        poly_deg l (minimal_polynomial (l,l') j x) =
        extension_degree (l,l') j /\
        b IN v
        ==> curve_ord l v (algebra_norm (l,l') j (ring_sub l' x (j b))) =
            curve_ord l v (poly_eval l (minimal_polynomial (l,l') j x) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->C` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  ABBREV_TAC `n = extension_degree (l,l') (j:B->C)` THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated l' (x INSERT IMAGE (j:B->C) (ring_carrier l)),l') I =
    1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `x:C`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`j:B->C`; `I:C->C`; `l:B ring`;
      `subfield_generated l' (x INSERT IMAGE (j:B->C) (ring_carrier l))`;
      `l':C ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION;
                 FIELD_EXTENSION_SUBFIELD_GENERATED;
                 I_O_ID] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ARITH_RULE `(n:num) = n * 1`] THEN
    REWRITE_TAC[EQ_MULT_LCANCEL] THEN
    ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (l,l') (j:B->C) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial l (minimal_polynomial (l,l') (j:B->C) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_POLYNOMIAL] THEN
    MATCH_MP_TAC MINIMAL_POLYNOMIAL_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (l,l') j (ring_sub l' ((j:B->C) b) x) =
    poly_eval l (minimal_polynomial (l,l') j x) b`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `n:num`; `g:num->C`;
                   `b:B`; `x:C`] ALGEBRA_NORM_SUB_CHARPOLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `n:num`; `g:num->C`;
                   `x:C`] FIELD_CHARPOLY_MINIMAL_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_POW; RING_POW_1; POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' x ((j:B->C) b) =
    ring_mul l' (j (ring_neg l (ring_1 l))) (ring_sub l' (j b) x)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                                       RING_1]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r x y =
      ring_mul r (ring_neg r (ring_1 r)) (ring_sub r y (x:C))`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) b IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`;
                 `(j:B->C) (ring_neg l (ring_1 l))`;
                 `ring_sub l' ((j:B->C) b) x`] ALGEBRA_NORM_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                                              RING_NEG; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `n:num`; `g:num->C`;
                 `ring_neg (l:B ring) (ring_1 l)`]
    ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
  ASM_SIMP_TAC[RING_NEG; RING_1] THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `y = poly_eval l (minimal_polynomial (l,l') (j:B->C) x) b` THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[POLY_EVAL]; ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0 (l:B ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_NEG; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (ring_neg l (ring_1 l)) n IN ring_carrier l /\
    ~(ring_pow l (ring_neg l (ring_1 l)) n = ring_0 (l:B ring)) /\
    curve_ord l v (ring_pow l (ring_neg l (ring_1 l)) n) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; FIELD_POW_EQ_0; RING_NEG_EQ_0;
                 FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_neg l (ring_1 l):B`; `n:num`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_1 l:B`] CURVE_ORD_NEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_ORD_1) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `ring_pow l (ring_neg l (ring_1 l)) n:B`; `y:B`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[INT_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the order of a trace                                           *)
(* ------------------------------------------------------------------------- *)

(* The order of j c g at a place y over x                                    *)
let CURVE_ORD_RESTRICT_MUL = prove
 (`!k l l' (h:A->B) (j:B->C) x y c g.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h x /\ curve_place (k,l') (j o h) y /\
        (!z. z IN ring_carrier l ==> (j z IN y <=> z IN x)) /\
        c IN ring_carrier l /\ ~(c = ring_0 l) /\
        g IN ring_carrier l' /\ ~(g = ring_0 l')
        ==> curve_ord l' y (ring_mul l' (j c) g) =
            &(ramification_index
               (subring_generated l x,subring_generated l' y) j
               {u | u IN y /\ (u = ring_0 l' \/ ~(ring_inv l' u IN y))}) *
            curve_ord l x c + curve_ord l' y g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:B->C) c IN ring_carrier l' /\ ~(j c = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER; RING_MONOMORPHISM_EQ_0;
                  field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `y:C->bool`; `(j:B->C) c`; `g:C`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `x:B->bool`; `y:C->bool`; `c:B`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;
