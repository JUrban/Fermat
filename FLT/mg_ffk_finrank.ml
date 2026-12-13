(* ========================================================================= *)
(* Finiteness and degree bounds for the q-expansion function field by        *)
(* transfer of relations: under a coefficient map and under a homomorphism   *)
(* from a valuation subring.                                                 *)
(*                                                                           *)
(*   QEXP_FIELD_OPS, QEXP_FIELD_CARRIER_SUBSET, QEXP_FIELD_RING_SUM   the    *)
(*       operations of the q-expansion function field are those of the       *)
(*       field of Laurent series.                                            *)
(*   FINITE_DIMENSIONAL_AND_FINRANK_ADJOIN_LE_OF_EQ_COEFFMAP   finite over   *)
(*       k(coefficient image of x0) gives finite over k0(x0), of no larger   *)
(*       degree.                                                             *)
(* ========================================================================= *)

needs "FLT/mg_ffk_red.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_laurentfamily.ml";;

let mg_ffk_finrank_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* The field of rational numbers has characteristic zero.                    *)

let FFK_RING_CHAR_RATIONAL_FIELD = prove
 (`ring_char rational_field = 0`,
  REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
              REAL_OF_NUM_EQ]);;

(* The operations of the q-expansion function field.                         *)

let QEXP_FIELD_OPS = prove
 (`!(k:A ring) G.
        ring_0 (qexp_function_field_c k G) = ring_0 (laurent_field k) /\
        ring_1 (qexp_function_field_c k G) = ring_1 (laurent_field k) /\
        ring_neg (qexp_function_field_c k G) = ring_neg (laurent_field k) /\
        ring_add (qexp_function_field_c k G) = ring_add (laurent_field k) /\
        ring_mul (qexp_function_field_c k G) = ring_mul (laurent_field k) /\
        ring_pow (qexp_function_field_c k G) = ring_pow (laurent_field k)`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED;
              RING_POW_SUBFIELD_GENERATED]);;

let QEXP_FIELD_CARRIER_SUBSET = prove
 (`!(k:A ring) G x.
        x IN ring_carrier (qexp_function_field_c k G)
        ==> x IN ring_carrier (laurent_field k)`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

let QEXP_FIELD_RING_SUM = prove
 (`!(k:A ring) G (t:X->bool) g.
        FINITE t /\
        (!i. i IN t ==> g i IN ring_carrier (qexp_function_field_c k G))
        ==> ring_sum (qexp_function_field_c k G) t g =
            ring_sum (laurent_field k) t g`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_SUM_SUBFIELD_GENERATED]);;

(* The finiteness over k0(x0) from the finiteness over k(image of x0): the   *)
(* relations over k among coefficient images come down to k0.               *)

let FINITE_DIMENSIONAL_AND_FINRANK_ADJOIN_LE_OF_EQ_COEFFMAP = prove
 (`!(k0:A ring) (k:B ring) (f:A->B) G x0.
      field k0 /\ field k /\ ring_homomorphism (k0,k) f /\
      G subgroup_of modular_group /\
      transcendental_over (k0,qexp_function_field_c k0 G)
        (laurent_const k0) x0 /\
      laurent_coeffmap (k0,k) f x0 IN
      ring_carrier(qexp_function_field_c k G) /\
      finite_extension
       (subfield_generated (qexp_function_field_c k G)
          (laurent_coeffmap (k0,k) f x0 INSERT
           IMAGE (laurent_const k) (ring_carrier k)),
        qexp_function_field_c k G) I
      ==> finite_extension
           (subfield_generated (qexp_function_field_c k0 G)
              (x0 INSERT IMAGE (laurent_const k0) (ring_carrier k0)),
            qexp_function_field_c k0 G) I /\
          extension_degree
           (subfield_generated (qexp_function_field_c k0 G)
              (x0 INSERT IMAGE (laurent_const k0) (ring_carrier k0)),
            qexp_function_field_c k0 G) I <=
          extension_degree
           (subfield_generated (qexp_function_field_c k G)
              (laurent_coeffmap (k0,k) f x0 INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `f:A->B`; `G:mat2->bool`]
    QEXP_FIELD_COEFFMAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmhom") (LABEL_TAC "cmin")) THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `f:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cml") THEN
  SUBGOAL_THEN
   `field_extension (k0,qexp_function_field_c k0 G)
      (laurent_const (k0:A ring)) /\
    field_extension (k,qexp_function_field_c k G)
      (laurent_const (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FIELD_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k0,qexp_function_field_c k0 G)
      (laurent_const (k0:A ring)) /\
    ring_homomorphism (k,qexp_function_field_c k G)
      (laurent_const (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x0 IN ring_carrier (qexp_function_field_c (k0:A ring) G) /\
    x0 IN ring_carrier (laurent_field k0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    REWRITE_TAC[QEXP_FIELD_CARRIER_SUBSET] THEN
    UNDISCH_TAC
     `transcendental_over (k0,qexp_function_field_c k0 G)
        (laurent_const (k0:A ring)) x0` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `qexp_function_field_c (k0:A ring) G`;
    `laurent_const (k0:A ring)`;
    `x0:((1->num)->A)#((1->num)->A)->bool`;
    `k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`;
    `laurent_coeffmap (k0:A ring,k:B ring) f x0`;
    `ring_carrier (qexp_function_field_c (k0:A ring) G)`;
    `laurent_coeffmap (k0:A ring,k:B ring) f`]
   FINITE_EXTENSION_OF_RELATION_TRANSFER) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET_REFL];
    REWRITE_TAC[RING_1];
    SIMP_TAC[RING_MUL];
    MATCH_MP_TAC(SET_RULE
     `!u. c INTER (u UNION c) SUBSET t ==> c SUBSET (t:Z->bool)`) THEN
    EXISTS_TAC `IMAGE (laurent_const (k0:A ring)) (ring_carrier k0)` THEN
    REWRITE_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER];
    USE_THEN "cmin" ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `f:A->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[QEXP_FIELD_CARRIER_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(((1->num)->A)#((1->num)->A)->bool)->bool`; `N:num`;
    `c:(((1->num)->A)#((1->num)->A)->bool)->num->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "cin") (CONJUNCTS_THEN2 (LABEL_TAC "cnz")
     (LABEL_TAC "rel"))))) THEN
  SUBGOAL_THEN
   `!y. y IN s
        ==> y IN ring_carrier (qexp_function_field_c (k0:A ring) G) /\
            y IN ring_carrier (laurent_field k0)`
  (LABEL_TAC "sin") THENL
   [X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    REWRITE_TAC[QEXP_FIELD_CARRIER_SUBSET] THEN
    USE_THEN "sub" (MP_TAC o REWRITE_RULE[SUBSET]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier k0
         ==> laurent_const (k0:A ring) a IN
             ring_carrier (qexp_function_field_c k0 G)) /\
    (!a. a IN ring_carrier k
         ==> laurent_const (k:B ring) a IN
             ring_carrier (qexp_function_field_c k G))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k0,qexp_function_field_c k0 G)
        (laurent_const (k0:A ring))` THEN
    UNDISCH_TAC
     `ring_homomorphism (k,qexp_function_field_c k G)
        (laurent_const (k:B ring))` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`;
    `laurent_coeffmap (k0:A ring,k:B ring) f x0`;
    `s:(((1->num)->A)#((1->num)->A)->bool)->bool`; `N:num`;
    `c:(((1->num)->A)#((1->num)->A)->bool)->num->B`;
    `laurent_coeffmap (k0:A ring,k:B ring) f`] POLY_RELATION_SUM_PAIRS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "cmin" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REMOVE_THEN "rel" (fun rel ->
      LABEL_TAC "rel" (TRANS (SYM th) rel)))] THEN
  USE_THEN "rel" (fun th -> MP_TAC(ISPECL
   [`k:B ring`; `G:mat2->bool`;
    `(s:(((1->num)->A)#((1->num)->A)->bool)->bool) CROSS (0..N)`;
    rand(lhand(concl th))] QEXP_FIELD_RING_SUM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `!a. a IN ring_carrier k
            ==> laurent_const (k:B ring) a IN
                ring_carrier (qexp_function_field_c k G)` THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "cin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
      USE_THEN "cmin" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(fun th -> REMOVE_THEN "rel" (fun rel ->
      LABEL_TAC "rel1"
       (REWRITE_RULE[QEXP_FIELD_OPS] (TRANS (SYM th) rel))))] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `k:B ring`; `f:A->B`;
    `(s:(((1->num)->A)#((1->num)->A)->bool)->bool) CROSS (0..N)`;
    `\p:(((1->num)->A)#((1->num)->A)->bool)#num.
        ring_mul (laurent_field (k0:A ring))
                 (ring_pow (laurent_field k0) x0 (SND p)) (FST p)`;
    `\p:(((1->num)->A)#((1->num)->A)->bool)#num.
     (c:(((1->num)->A)#((1->num)->A)->bool)->num->B) (FST p)
      (SND p)`] LCLF_REL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW];
      REPEAT STRIP_TAC THEN USE_THEN "cin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cnz" MP_TAC THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
      MESON_TAC[];
      USE_THEN "rel1" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`y:((1->num)->A)#((1->num)->A)->bool`;
       `m:num`] THEN STRIP_TAC THEN
      AP_TERM_TAC THEN
      USE_THEN "cml" (fun th -> ASM_SIMP_TAC
       [MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW])];
    REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(((1->num)->A)#((1->num)->A)->bool)#num->A`
   (CONJUNCTS_THEN2
   (LABEL_TAC "din") (CONJUNCTS_THEN2 (LABEL_TAC "dnz")
     (LABEL_TAC "drel")))) THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `qexp_function_field_c (k0:A ring) G`;
    `laurent_const (k0:A ring)`; `x0:((1->num)->A)#((1->num)->A)->bool`;
     `s:(((1->num)->A)#((1->num)->A)->bool)->bool`; `N:num`;
    `d:(((1->num)->A)#((1->num)->A)->bool)#num->A`;
     `\y:((1->num)->A)#((1->num)->A)->bool. y`] POLY_RELATION_OF_PAIRS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  W(fun (_,w) -> MP_TAC(ISPECL
   [`k0:A ring`; `G:mat2->bool`;
    `(s:(((1->num)->A)#((1->num)->A)->bool)->bool) CROSS (0..N)`;
    rand(lhand w)] QEXP_FIELD_RING_SUM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `!a. a IN ring_carrier k0
            ==> laurent_const (k0:A ring) a IN
                ring_carrier (qexp_function_field_c k0 G)` THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "din" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_CROSS];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[QEXP_FIELD_OPS] THEN USE_THEN "drel" ACCEPT_TAC);;


(* Ratios of integer series over two fields: equality over a field of        *)
(* characteristic zero gives equality over every field; powers and        *)
(* products of ratios are ratios.                                           *)

let INT_SERIES_C_ZERO_OF_CHAR_0 = prove
 (`!(L:B ring) (k:C ring) (p:(1->num)->int).
        field L /\ ring_char L = 0 /\ field k /\
        int_series_c L p = ring_0 (laurent_field L)
        ==> int_series_c k p = ring_0 (laurent_field k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[INT_SERIES_C_EQ_ZERO_COEFF; RING_OF_INT_EQ_0;
               INT_DIVIDES_ZERO] THEN
  SIMP_TAC[INT_DIVIDES_0]);;

let INT_RATIO_EQ_IFF = prove
 (`!(K:A ring) (c:(1->num)->int) e c' e'.
        field K /\
        ~(int_series_c K e = ring_0 (laurent_field K)) /\
        ~(int_series_c K e' = ring_0 (laurent_field K))
        ==> (ring_div (laurent_field K) (int_series_c K c)
                                        (int_series_c K e) =
             ring_div (laurent_field K) (int_series_c K c')
                                        (int_series_c K e') <=>
             int_series_c K
              (ring_sub (powser_ring integer_ring (:1))
                (ring_mul (powser_ring integer_ring (:1)) c e')
                (ring_mul (powser_ring integer_ring (:1)) c' e)) =
             ring_0 (laurent_field K))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `K:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL th;
    FFK_INT_POWSER_CARRIER]) THEN
  MATCH_MP_TAC(prove
   (`!f (a:Z) b c d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f)
        ==> (ring_div f a b = ring_div f c d <=>
             ring_sub f (ring_mul f a d) (ring_mul f c b) = ring_0 f)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN FIELD_TAC)) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; INT_SERIES_C_IN_LAURENT_FIELD]);;

let INT_RATIO_EQ_REDUCE = prove
 (`!(L:B ring) (k:C ring) (c:(1->num)->int) e c' e'.
        field L /\ ring_char L = 0 /\ field k /\
        ~(int_series_c k e = ring_0 (laurent_field k)) /\
        ~(int_series_c k e' = ring_0 (laurent_field k)) /\
        ring_div (laurent_field L) (int_series_c L c) (int_series_c L e) =
        ring_div (laurent_field L) (int_series_c L c') (int_series_c L e')
        ==> ring_div (laurent_field k) (int_series_c k c)
                                       (int_series_c k e) =
            ring_div (laurent_field k) (int_series_c k c')
                                       (int_series_c k e')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  SUBGOAL_THEN
   `~(int_series_c (L:B ring) e = ring_0 (laurent_field L)) /\
    ~(int_series_c (L:B ring) e' = ring_0 (laurent_field L))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_SERIES_C_ZERO_OF_CHAR_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_RATIO_EQ_IFF] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_SERIES_C_ZERO_OF_CHAR_0 THEN
  EXISTS_TAC `L:B ring` THEN ASM_REWRITE_TAC[]);;

let INT_RATIO_POW_MUL = prove
 (`!(K:A ring) (a:(1->num)->int) b c e m.
        field K
        ==> ring_mul (laurent_field K)
             (ring_pow (laurent_field K)
               (ring_div (laurent_field K) (int_series_c K a)
                                           (int_series_c K b)) m)
             (ring_div (laurent_field K) (int_series_c K c)
                                         (int_series_c K e)) =
            ring_div (laurent_field K)
             (int_series_c K
               (ring_mul (powser_ring integer_ring (:1))
                 (ring_pow (powser_ring integer_ring (:1)) a m) c))
             (int_series_c K
               (ring_mul (powser_ring integer_ring (:1))
                 (ring_pow (powser_ring integer_ring (:1)) b m) e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `K:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
    FFK_INT_POWSER_CARRIER]) THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_INV_POW; RING_MUL_POW; RING_POW;
               INT_SERIES_C_IN_LAURENT_FIELD; RING_INV] THEN
  MATCH_MP_TAC(prove
   (`!r (p:Z) q s t.
        p IN ring_carrier r /\ q IN ring_carrier r /\ s IN ring_carrier r /\
        t IN ring_carrier r
        ==> ring_mul r (ring_mul r p q) (ring_mul r s t) =
            ring_mul r (ring_mul r p s) (ring_mul r q t)`,
    REPEAT STRIP_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[])) THEN
  ASM_SIMP_TAC[RING_POW; INT_SERIES_C_IN_LAURENT_FIELD; RING_INV]);;

(* A ratio of integer series that is transcendental over k is transcendental *)
(* over a field of characteristic zero with a valuation subring that maps   *)
(* to k.                                                                    *)

let INT_RATIO_POW = prove
 (`!(K:A ring) (a:(1->num)->int) b m.
        field K
        ==> ring_pow (laurent_field K)
              (ring_div (laurent_field K) (int_series_c K a)
                                          (int_series_c K b)) m =
            ring_div (laurent_field K)
             (int_series_c K (ring_pow (powser_ring integer_ring (:1)) a m))
             (int_series_c K (ring_pow (powser_ring integer_ring (:1)) b m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `K:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_POW th; FFK_INT_POWSER_CARRIER]) THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_MUL_POW; INT_SERIES_C_IN_LAURENT_FIELD;
               RING_INV]);;

let INT_RATIO_DENOM_NONZERO = prove
 (`!(k:A ring) G (a:(1->num)->int) b.
        field k /\
        transcendental_over (k,qexp_function_field_c k G) (laurent_const k)
          (ring_div (laurent_field k) (int_series_c k a) (int_series_c k b))
        ==> ~(int_series_c k b = ring_0 (laurent_field k))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `transcendental_over (k,qexp_function_field_c k G)
      (laurent_const (k:A ring))
      (ring_div (laurent_field k) (int_series_c k a) (int_series_c k b))` THEN
  ASM_SIMP_TAC[ring_div; RING_INV_0; RING_MUL_RZERO;
               INT_SERIES_C_IN_LAURENT_FIELD; transcendental_over] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`laurent_const (k:A ring)`; `k:A ring`;
                 `qexp_function_field_c (k:A ring) G`] ALGEBRAIC_OVER_0) THEN
  ASM_SIMP_TAC[QEXP_FIELD_FIELD_EXTENSION; QEXP_FIELD_OPS]);;

let INT_RATIO_TRANSCENDENTAL_LIFT = prove
 (`!(L:B ring) v (k:C ring) (pr:B->C) G (a:(1->num)->int) b.
        field L /\ ring_char L = 0 /\ valuation_subring L v /\ field k /\
        ring_homomorphism (subring_generated L v,k) pr /\
        ring_div (laurent_field L) (int_series_c L a) (int_series_c L b) IN
        ring_carrier (qexp_function_field_c L G) /\
        transcendental_over (k,qexp_function_field_c k G) (laurent_const k)
          (ring_div (laurent_field k) (int_series_c k a) (int_series_c k b))
        ==> transcendental_over (L,qexp_function_field_c L G)
              (laurent_const L)
              (ring_div (laurent_field L) (int_series_c L a)
                                          (int_series_c L b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "tr"))))))) THEN
  SUBGOAL_THEN `~(int_series_c (k:C ring) b = ring_0 (laurent_field k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_RATIO_DENOM_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `a:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (L,qexp_function_field_c L G)
      (laurent_const (L:B ring)) /\
    ring_homomorphism (k,qexp_function_field_c k G)
      (laurent_const (k:C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[QEXP_FIELD_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[transcendental_over; algebraic_over] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ABBREV_TAC `N = poly_deg (L:B ring) (p:(1->num)->B)` THEN
  SUBGOAL_THEN
   `ring_polynomial (L:B ring) (p:(1->num)->B) /\
    !i. coeff i p IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `p IN ring_carrier (poly_ring (L:B ring) (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      REWRITE_TAC[ring_polynomial] THEN STRIP_TAC THEN GEN_TAC THEN
      MATCH_MP_TAC COEFF_IN_CARRIER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qexp_function_field_c (L:B ring) G`;
    `laurent_const (L:B ring)`;
    `\v:1. ring_div (laurent_field (L:B ring)) (int_series_c L a)
                                              (int_series_c L b)`;
    `p:(1->num)->B`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL
   [`L:B ring`; `G:mat2->bool`; `0..N`; rand(lhand(rand w))]
   QEXP_FIELD_RING_SUM)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
    UNDISCH_TAC
     `ring_homomorphism (L,qexp_function_field_c L G)
        (laurent_const (L:B ring))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[QEXP_FIELD_OPS] THEN ASM_SIMP_TAC[INT_RATIO_POW] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `k:C ring`; `pr:B->C`; `0..N`;
    `\i:num. coeff i (p:(1->num)->B)`;
    `\i:num. ring_pow (powser_ring integer_ring (:1))
                      (a:(1->num)->int) i`;
    `\i:num. ring_pow (powser_ring integer_ring (:1))
                      (b:(1->num)->int) i`]
   INT_SERIES_C_RELATION_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
     [UNDISCH_TAC `~(p = ring_0 (poly_ring (L:B ring) (:1)))` THEN
      REWRITE_TAC[POLY_RING; GSYM FUN_EQ_COEFF; COEFF_POLY_0;
                  NOT_FORALL_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN EXPAND_TAC "N" THEN
      MATCH_MP_TAC COEFF_NONZERO_LE_DEG THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `k:C ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> SIMP_TAC
       [MATCH_MP RING_HOMOMORPHISM_POW th; FFK_INT_POWSER_CARRIER]) THEN
      ASM_SIMP_TAC[FIELD_POW_EQ_0; LAURENT_FIELD;
                   INT_SERIES_C_IN_LAURENT_FIELD]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':num->C` (CONJUNCTS_THEN2
   (LABEL_TAC "lin" o REWRITE_RULE[IN_NUMSEG; LE_0]) (CONJUNCTS_THEN2
   (LABEL_TAC "lnz" o REWRITE_RULE[IN_NUMSEG; LE_0]) MP_TAC))) THEN
  ASM_SIMP_TAC[GSYM INT_RATIO_POW] THEN DISCH_TAC THEN
  USE_THEN "tr" MP_TAC THEN
  REWRITE_TAC[transcendental_over; algebraic_over] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`laurent_const (k:C ring)`; `k:C ring`;
    `qexp_function_field_c (k:C ring) G`; `l':num->C`; `N:num`;
    `ring_div (laurent_field (k:C ring)) (int_series_c k a)
                                         (int_series_c k b)`]
   FFK_POLY_RELATION) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> MP_TAC(ISPECL
   [`k:C ring`; `G:mat2->bool`; `0..N`; rand(lhand w)]
   QEXP_FIELD_RING_SUM)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
    UNDISCH_TAC
     `ring_homomorphism (k,qexp_function_field_c k G)
        (laurent_const (k:C ring))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[QEXP_FIELD_OPS] THEN
    ASM_REWRITE_TAC[]]);;

(* The transfer of polynomial relations for a finite set of ratios of        *)
(* integer series that lie in the function fields over both L and k.        *)

let INT_RATIO_RELATION_TRANSFER = prove
 (`!(L:B ring) v (k:C ring) (pr:B->C) G (a:(1->num)->int) b
    (s:(((1->num)->C)#((1->num)->C)->bool)->bool) N
     (c:(((1->num)->C)#((1->num)->C)->bool)->num->B)
    (cn:(((1->num)->C)#((1->num)->C)->bool)->(1->num)->int) ce.
        field L /\ ring_char L = 0 /\ valuation_subring L v /\ field k /\
        ring_homomorphism (subring_generated L v,k) pr /\
        ~(int_series_c k b = ring_0 (laurent_field k)) /\
        ring_div (laurent_field L) (int_series_c L a) (int_series_c L b) IN
        ring_carrier (qexp_function_field_c L G) /\
        ring_div (laurent_field k) (int_series_c k a) (int_series_c k b) IN
        ring_carrier (qexp_function_field_c k G) /\
        FINITE s /\
        (!y. y IN s ==> y IN ring_carrier (qexp_function_field_c k G)) /\
        (!y. y IN s
             ==> ~(int_series_c k (ce y) = ring_0 (laurent_field k))) /\
        (!y. y IN s
             ==> ring_div (laurent_field k) (int_series_c k (cn y))
                                            (int_series_c k (ce y)) = y) /\
        (!y. y IN s
             ==> ring_div (laurent_field L) (int_series_c L (cn y))
                                            (int_series_c L (ce y)) IN
                 ring_carrier (qexp_function_field_c L G)) /\
        (!y m. y IN s ==> c y m IN ring_carrier L) /\
        (?y m. y IN s /\ m <= N /\ ~(c y m = ring_0 L)) /\
        ring_sum (qexp_function_field_c L G) s
         (\y. ring_mul (qexp_function_field_c L G)
               (ring_sum (qexp_function_field_c L G) (0..N)
                 (\m. ring_mul (qexp_function_field_c L G)
                        (laurent_const L (c y m))
                        (ring_pow (qexp_function_field_c L G)
                          (ring_div (laurent_field L) (int_series_c L a)
                                                      (int_series_c L b))
                          m)))
               (ring_div (laurent_field L) (int_series_c L (cn y))
                                           (int_series_c L (ce y)))) =
        ring_0 (qexp_function_field_c L G)
        ==> ?c'. (!y m. y IN s ==> c' y m IN ring_carrier k) /\
                 (?y m. y IN s /\ m <= N /\ ~(c' y m = ring_0 k)) /\
                 ring_sum (qexp_function_field_c k G) s
                  (\y. ring_mul (qexp_function_field_c k G)
                        (ring_sum (qexp_function_field_c k G) (0..N)
                          (\m. ring_mul (qexp_function_field_c k G)
                                 (laurent_const k (c' y m))
                                 (ring_pow (qexp_function_field_c k G)
                                   (ring_div (laurent_field k)
                                     (int_series_c k a) (int_series_c k b))
                                   m)))
                        y) =
                 ring_0 (qexp_function_field_c k G)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "skF")
   (CONJUNCTS_THEN2 (LABEL_TAC "ske") (CONJUNCTS_THEN2 (LABEL_TAC "sky")
   (CONJUNCTS_THEN2 (LABEL_TAC "skL") (CONJUNCTS_THEN2 (LABEL_TAC "cin")
   (CONJUNCTS_THEN2 (LABEL_TAC "cnz") (LABEL_TAC "rel")))))))))))))))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (L,qexp_function_field_c L G)
      (laurent_const (L:B ring)) /\
    ring_homomorphism (k,qexp_function_field_c k G)
      (laurent_const (k:C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[QEXP_FIELD_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier L
         ==> laurent_const (L:B ring) a IN
             ring_carrier (qexp_function_field_c L G)) /\
    (!a. a IN ring_carrier k
         ==> laurent_const (k:C ring) a IN
             ring_carrier (qexp_function_field_c k G))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (L,qexp_function_field_c L G)
        (laurent_const (L:B ring))` THEN
    UNDISCH_TAC
     `ring_homomorphism (k,qexp_function_field_c k G)
        (laurent_const (k:C ring))` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qexp_function_field_c (L:B ring) G`;
    `laurent_const (L:B ring)`;
    `ring_div (laurent_field (L:B ring)) (int_series_c L a)
                                         (int_series_c L b)`;
    `s:(((1->num)->C)#((1->num)->C)->bool)->bool`; `N:num`;
     `c:(((1->num)->C)#((1->num)->C)->bool)->num->B`;
    `\y:((1->num)->C)#((1->num)->C)->bool. ring_div (laurent_field (L:B ring))
               (int_series_c L (cn y)) (int_series_c L (ce y))`]
   POLY_RELATION_SUM_PAIRS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REMOVE_THEN "rel" (fun rel ->
      LABEL_TAC "rel" (TRANS (SYM th) rel)))] THEN
  USE_THEN "rel" (fun th -> MP_TAC(ISPECL
   [`L:B ring`; `G:mat2->bool`;
    `(s:(((1->num)->C)#((1->num)->C)->bool)->bool) CROSS (0..N)`;
    rand(lhand(concl th))] QEXP_FIELD_RING_SUM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `!a. a IN ring_carrier L
            ==> laurent_const (L:B ring) a IN
                ring_carrier (qexp_function_field_c L G)` THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "cin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW]];
    DISCH_THEN(fun th -> REMOVE_THEN "rel" (fun rel ->
      LABEL_TAC "rel1"
       (REWRITE_RULE[QEXP_FIELD_OPS;
                     MATCH_MP INT_RATIO_POW_MUL (ASSUME `field (L:B ring)`)]
         (TRANS (SYM th) rel))))] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `k:C ring`; `pr:B->C`;
    `(s:(((1->num)->C)#((1->num)->C)->bool)->bool) CROSS (0..N)`;
    `\p:(((1->num)->C)#((1->num)->C)->bool)#num.
     (c:(((1->num)->C)#((1->num)->C)->bool)->num->B) (FST p) (SND p)`;
    `\p:(((1->num)->C)#((1->num)->C)->bool)#num.
        ring_mul (powser_ring integer_ring (:1))
         (ring_pow (powser_ring integer_ring (:1))
                   (a:(1->num)->int) (SND p))
         (cn (FST p))`;
    `\p:(((1->num)->C)#((1->num)->C)->bool)#num.
        ring_mul (powser_ring integer_ring (:1))
         (ring_pow (powser_ring integer_ring (:1))
                   (b:(1->num)->int) (SND p))
         (ce (FST p))`]
   INT_SERIES_C_RELATION_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "cin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cnz" MP_TAC THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
      MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`y:((1->num)->C)#((1->num)->C)->bool`;
       `m:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPEC `k:C ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> SIMP_TAC
       [MATCH_MP RING_HOMOMORPHISM_POW th;
        MATCH_MP RING_HOMOMORPHISM_MUL th; FFK_INT_POWSER_CARRIER]) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   LAURENT_FIELD; RING_POW; INT_SERIES_C_IN_LAURENT_FIELD;
                   FIELD_POW_EQ_0]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(((1->num)->C)#((1->num)->C)->bool)#num->C`
   (CONJUNCTS_THEN2
   (LABEL_TAC "din") (CONJUNCTS_THEN2 (LABEL_TAC "dnz") MP_TAC))) THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM INT_RATIO_POW_MUL] THEN
  DISCH_THEN(LABEL_TAC "drel") THEN
  MP_TAC(ISPECL
   [`k:C ring`; `qexp_function_field_c (k:C ring) G`;
    `laurent_const (k:C ring)`;
    `ring_div (laurent_field (k:C ring)) (int_series_c k a)
                                         (int_series_c k b)`;
    `s:(((1->num)->C)#((1->num)->C)->bool)->bool`; `N:num`;
     `d:(((1->num)->C)#((1->num)->C)->bool)#num->C`;
      `\y:((1->num)->C)#((1->num)->C)->bool. y`]
   POLY_RELATION_OF_PAIRS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> MP_TAC(ISPECL
   [`k:C ring`; `G:mat2->bool`;
    `(s:(((1->num)->C)#((1->num)->C)->bool)->bool) CROSS (0..N)`;
    rand(lhand w)] QEXP_FIELD_RING_SUM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `!a. a IN ring_carrier k
            ==> laurent_const (k:C ring) a IN
                ring_carrier (qexp_function_field_c k G)` THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "din" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_CROSS];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[QEXP_FIELD_OPS] THEN
  USE_THEN "drel" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`y:((1->num)->C)#((1->num)->C)->bool`;
   `m:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let INT_RATIO_MUL = prove
 (`!(K:A ring) (a:(1->num)->int) b c e.
        field K
        ==> ring_mul (laurent_field K)
             (ring_div (laurent_field K) (int_series_c K a)
                                         (int_series_c K b))
             (ring_div (laurent_field K) (int_series_c K c)
                                         (int_series_c K e)) =
            ring_div (laurent_field K)
             (int_series_c K (ring_mul (powser_ring integer_ring (:1)) a c))
             (int_series_c K (ring_mul (powser_ring integer_ring (:1)) b e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `K:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_MUL th; FFK_INT_POWSER_CARRIER]) THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_MUL; INT_SERIES_C_IN_LAURENT_FIELD] THEN
  MATCH_MP_TAC(prove
   (`!r (p:Z) q s t.
        p IN ring_carrier r /\ q IN ring_carrier r /\ s IN ring_carrier r /\
        t IN ring_carrier r
        ==> ring_mul r (ring_mul r p q) (ring_mul r s t) =
            ring_mul r (ring_mul r p s) (ring_mul r q t)`,
    REPEAT STRIP_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[])) THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; RING_INV]);;

let INT_FORM_RATIOS_C_SUBSET_QEXP_FIELD = prove
 (`!(k:A ring) G x.
        field k /\ x IN int_form_ratios_c k G
        ==> x IN ring_carrier (qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_UNION] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    INT_FORM_RATIOS_C_SUBSET_LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The degree over k(x) is at most the degree over L(X), for a ratio x of    *)
(* integer series transcendental over k and a homomorphism to k from a      *)
(* valuation subring of L: the ratios that lie in both function fields      *)
(* generate, and their relations come down.                                 *)

let FINRANK_ADJOIN_QEXP_FIELD_LE_OF_VALUATION_SUBRING = prove
 (`!(L:B ring) (h:real->B) v (k:C ring) (pr:B->C) G
   (a:(1->num)->int) (b:(1->num)->int).
      field L /\ ring_homomorphism (rational_field,L) h /\
      valuation_subring L v /\ field k /\
      ring_homomorphism (subring_generated L v,k) pr /\
      G subgroup_of modular_group /\
      (?t. transcendental_over
             (L,laurent_base_change (rational_field,L) h
                  (qexp_function_field_c rational_field G))
             (laurent_const L) t /\
           finite_extension
            (subfield_generated
               (laurent_base_change (rational_field,L) h
                  (qexp_function_field_c rational_field G))
               (t INSERT IMAGE (laurent_const L) (ring_carrier L)),
             laurent_base_change (rational_field,L) h
               (qexp_function_field_c rational_field G)) I) /\
      ring_div (laurent_field L) (int_series_c L a) (int_series_c L b) IN
      ring_carrier(laurent_base_change (rational_field,L) h
                     (qexp_function_field_c rational_field G)) /\
      transcendental_over (k,qexp_function_field_c k G) (laurent_const k)
        (ring_div (laurent_field k) (int_series_c k a) (int_series_c k b))
      ==> finite_extension
           (subfield_generated (qexp_function_field_c k G)
              (ring_div (laurent_field k) (int_series_c k a)
                        (int_series_c k b) INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I /\
          extension_degree
           (subfield_generated (qexp_function_field_c k G)
              (ring_div (laurent_field k) (int_series_c k a)
                        (int_series_c k b) INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I <=
          extension_degree
           (subfield_generated
              (laurent_base_change (rational_field,L) h
                 (qexp_function_field_c rational_field G))
              (ring_div (laurent_field L) (int_series_c L a)
                        (int_series_c L b) INSERT
               IMAGE (laurent_const L) (ring_carrier L)),
            laurent_base_change (rational_field,L) h
              (qexp_function_field_c rational_field G)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `L:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `ring_char (L:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `L:B ring`; `h:real->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[FFK_RING_CHAR_RATIONAL_FIELD] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; TRIVIAL_RING_10] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(int_series_c (k:C ring) b = ring_0 (laurent_field k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:C ring`; `G:mat2->bool`; `a:(1->num)->int`;
                   `b:(1->num)->int`] INT_RATIO_DENOM_NONZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (L,qexp_function_field_c L G)
      (laurent_const (L:B ring))
      (ring_div (laurent_field L) (int_series_c L a) (int_series_c L b))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:B ring`; `v:B->bool`; `k:C ring`; `pr:B->C`; `G:mat2->bool`;
      `a:(1->num)->int`; `b:(1->num)->int`]
     INT_RATIO_TRANSCENDENTAL_LIFT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (L,qexp_function_field_c L G)
      (laurent_const (L:B ring)) /\
    field_extension (k,qexp_function_field_c k G)
      (laurent_const (k:C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FIELD_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (qexp_function_field_c L G)
       (ring_div (laurent_field L) (int_series_c L a) (int_series_c L b)
        INSERT IMAGE (laurent_const (L:B ring)) (ring_carrier L)),
      qexp_function_field_c L G) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[]
     THEN
    UNDISCH_TAC
     `transcendental_over (L,qexp_function_field_c L G)
        (laurent_const (L:B ring)) t` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field k) (int_series_c k a) (int_series_c k b) IN
    ring_carrier (qexp_function_field_c (k:C ring) G)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `transcendental_over (k,qexp_function_field_c k G)
        (laurent_const (k:C ring))
        (ring_div (laurent_field k) (int_series_c k a)
                                    (int_series_c k b))` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\y. y IN ring_carrier (qexp_function_field_c (k:C ring) G) /\
        ?(c:(1->num)->int) e.
           ~(int_series_c k e = ring_0 (laurent_field k)) /\
           y = ring_div (laurent_field k) (int_series_c k c)
                                          (int_series_c k e) /\
           ring_div (laurent_field (L:B ring)) (int_series_c L c)
                                               (int_series_c L e) IN
           ring_carrier (qexp_function_field_c L G)`
   (prove(`!P:Z->bool. ?gs. !y. y IN gs <=> P y`,
          GEN_TAC THEN EXISTS_TAC `{y:Z | P y}` THEN
          REWRITE_TAC[IN_ELIM_THM]))) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:(((1->num)->C)#((1->num)->C)->bool)->bool`
   (LABEL_TAC "gs")) THEN
  SUBGOAL_THEN
   `!y. y IN gs ==> y IN ring_carrier (qexp_function_field_c (k:C ring) G)`
  (LABEL_TAC "gsF") THENL
   [USE_THEN "gs" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `?(cn:(((1->num)->C)#((1->num)->C)->bool)->(1->num)->int) ce.
        !y. y IN gs
            ==> ~(int_series_c (k:C ring) (ce y) =
                  ring_0 (laurent_field k)) /\
                ring_div (laurent_field k) (int_series_c k (cn y))
                                           (int_series_c k (ce y)) = y /\
                ring_div (laurent_field (L:B ring)) (int_series_c L (cn y))
                                                    (int_series_c L (ce y)) IN
                ring_carrier (qexp_function_field_c L G)`
  (X_CHOOSE_THEN `cn:(((1->num)->C)#((1->num)->C)->bool)->(1->num)->int`
    (X_CHOOSE_THEN `ce:(((1->num)->C)#((1->num)->C)->bool)->(1->num)->int`
     (LABEL_TAC "sk"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM]
    THEN X_GEN_TAC `y:((1->num)->C)#((1->num)->C)->bool` THEN
    ASM_CASES_TAC `(y:((1->num)->C)#((1->num)->C)->bool) IN gs`
     THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gs" (fun th -> FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [th])) THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:(1->num)->int` (X_CHOOSE_THEN
      `e0:(1->num)->int` STRIP_ASSUME_TAC) o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`c0:(1->num)->int`; `e0:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN gs
         ==> ~(int_series_c (k:C ring) (ce y) = ring_0 (laurent_field k))) /\
    (!y. y IN gs
         ==> ring_div (laurent_field k) (int_series_c k (cn y))
                                        (int_series_c k (ce y)) = y) /\
    (!y. y IN gs
         ==> ring_div (laurent_field (L:B ring)) (int_series_c L (cn y))
                                                 (int_series_c L (ce y)) IN
             ring_carrier (qexp_function_field_c L G))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ske") (CONJUNCTS_THEN2 (LABEL_TAC "sky")
    (LABEL_TAC "skL"))) THENL
   [USE_THEN "sk" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:C ring`; `qexp_function_field_c (k:C ring) G`;
    `laurent_const (k:C ring)`;
    `ring_div (laurent_field (k:C ring)) (int_series_c k a)
                                         (int_series_c k b)`;
    `L:B ring`; `qexp_function_field_c (L:B ring) G`;
    `laurent_const (L:B ring)`;
    `ring_div (laurent_field (L:B ring)) (int_series_c L a)
                                         (int_series_c L b)`;
    `gs:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `\y:((1->num)->C)#((1->num)->C)->bool. ring_div (laurent_field (L:B ring))
               (int_series_c L (cn y)) (int_series_c L (ce y))`]
   FINITE_EXTENSION_OF_RELATION_TRANSFER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET] THEN USE_THEN "gsF" ACCEPT_TAC;
    USE_THEN "gs" (fun th -> REWRITE_TAC[th; RING_1]) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 (powser_ring integer_ring (:1)):(1->num)->int`;
      `ring_1 (powser_ring integer_ring (:1)):(1->num)->int`] THEN
    MP_TAC(ISPEC `k:C ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
    MP_TAC(ISPEC `L:B ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_DIV_1; RING_1; FIELD_NONTRIVIAL; LAURENT_FIELD;
                 QEXP_FIELD_OPS] THEN
    MP_TAC(ISPEC `qexp_function_field_c (L:B ring) G` RING_1) THEN
    REWRITE_TAC[QEXP_FIELD_OPS];
    MAP_EVERY X_GEN_TAC [`y1:((1->num)->C)#((1->num)->C)->bool`;
     `y2:((1->num)->C)#((1->num)->C)->bool`] THEN
    USE_THEN "gs" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c1:(1->num)->int`
       (X_CHOOSE_THEN `e1:(1->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c2:(1->num)->int`
       (X_CHOOSE_THEN `e2:(1->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (powser_ring integer_ring (:1)) (c1:(1->num)->int) c2`;
      `ring_mul (powser_ring integer_ring (:1)) (e1:(1->num)->int) e2`] THEN
    REWRITE_TAC[QEXP_FIELD_OPS] THEN ASM_SIMP_TAC[GSYM INT_RATIO_MUL] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `k:C ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> SIMP_TAC
       [MATCH_MP RING_HOMOMORPHISM_MUL th; FFK_INT_POWSER_CARRIER]) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   LAURENT_FIELD; INT_SERIES_C_IN_LAURENT_FIELD];
      MP_TAC(ISPECL
       [`qexp_function_field_c (L:B ring) G`;
        `ring_div (laurent_field (L:B ring)) (int_series_c L c1)
                                             (int_series_c L e1)`;
        `ring_div (laurent_field (L:B ring)) (int_series_c L c2)
                                             (int_series_c L e2)`]
       RING_MUL) THEN
      ASM_REWRITE_TAC[QEXP_FIELD_OPS]];
    MP_TAC(ISPECL
     [`laurent_field (k:C ring)`;
      `IMAGE (laurent_const (k:C ring)) (ring_carrier k) UNION gs`;
      `IMAGE (laurent_const (k:C ring)) (ring_carrier k) UNION
       int_form_ratios_c k G`]
     SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN ANTS_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `field_extension (k,qexp_function_field_c k G)
            (laurent_const (k:C ring))` THEN
        REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FORALL_IN_IMAGE] THEN
        SIMP_TAC[];
        USE_THEN "gsF" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `t SUBSET u ==> s UNION t SUBSET s UNION (u:Z->bool)`) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:((1->num)->C)#((1->num)->C)->bool`
     THEN DISCH_TAC THEN
    USE_THEN "gs" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[INT_FORM_RATIOS_C_SUBSET_QEXP_FIELD] THEN
    UNDISCH_TAC `y IN int_form_ratios_c (k:C ring) G` THEN
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_SUBSET_QEXP_FIELD THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `f:complex->complex`; `g:complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(int_series_c (k:C ring) pg = ring_0 (laurent_field k))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC INT_SERIES_C_ZERO_OF_CHAR_0 THEN
    EXISTS_TAC `L:B ring` THEN ASM_REWRITE_TAC[];
    USE_THEN "skL" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`y1:((1->num)->C)#((1->num)->C)->bool`;
     `y2:((1->num)->C)#((1->num)->C)->bool`] THEN STRIP_TAC THEN
    USE_THEN "sky" (fun th ->
      SUBST1_TAC(SYM(MATCH_MP th
       (ASSUME `(y1:((1->num)->C)#((1->num)->C)->bool) IN gs`))) THEN
      SUBST1_TAC(SYM(MATCH_MP th
       (ASSUME `(y2:((1->num)->C)#((1->num)->C)->bool) IN gs`)))) THEN
    MATCH_MP_TAC INT_RATIO_EQ_REDUCE THEN EXISTS_TAC `L:B ring` THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`s:(((1->num)->C)#((1->num)->C)->bool)->bool`; `N:num`;
      `c:(((1->num)->C)#((1->num)->C)->bool)->num->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "sub") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    SUBGOAL_THEN `!y. y IN s ==> (y:((1->num)->C)#((1->num)->C)->bool) IN gs`
     (LABEL_TAC "sgs") THENL
     [USE_THEN "sub" MP_TAC THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:B ring`; `v:B->bool`; `k:C ring`; `pr:B->C`; `G:mat2->bool`;
      `a:(1->num)->int`; `b:(1->num)->int`;
       `s:(((1->num)->C)#((1->num)->C)->bool)->bool`; `N:num`;
      `c:(((1->num)->C)#((1->num)->C)->bool)->num->B`;
       `cn:(((1->num)->C)#((1->num)->C)->bool)->(1->num)->int`;
      `ce:(((1->num)->C)#((1->num)->C)->bool)->(1->num)->int`]
     INT_RATIO_RELATION_TRANSFER) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `y:((1->num)->C)#((1->num)->C)->bool`
     THEN DISCH_TAC THENL
     [USE_THEN "gsF" MATCH_MP_TAC; USE_THEN "ske" MATCH_MP_TAC;
      USE_THEN "sky" MATCH_MP_TAC; USE_THEN "skL" MATCH_MP_TAC] THEN
    USE_THEN "sgs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;


the_interface := mg_ffk_finrank_saved_interface;;
