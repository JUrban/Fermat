(* ========================================================================= *)
(* Constant field levels of the function fields of q-expansions over the     *)
(* algebraic closure of a finite field, and general lemmas on places for     *)
(* the descent of a torsion class to a finite level (the statement (FIN) of  *)
(* the theorem ML_G6 and its normalized form).                               *)
(*                                                                           *)
(* Section 1: the subfields finite_subfield kf q r of a field kf in which    *)
(* every element is fixed by a power of the q-th power map: fields, with     *)
(* inclusions along divisibility of the levels.                              *)
(* Section 2: the field of q-expansions over kf is the union of the images   *)
(* of the fields over the finite subfields under the coefficient maps        *)
(* (QEXP_FIELD_FINITE_LEVEL), which grow along divisibility                  *)
(* (QEXP_FIELD_LEVEL_UP).                                                    *)
(* Section 3: the field of the q-expansions for Gamma_1(M) over a field of   *)
(* characteristic q is a function field in one variable                      *)
(* (X1_FIELD_C_FUNCTION_FIELD_CHAR): finite over kf(j) from the residue      *)
(* field of the rationals at q (G6S3_X1_FIELD_C_FINITE_OVER_JQ) and the      *)
(* ascent along the field of constants (QEXP_FIELD_FINITE_OVER_JQ_ASCENT).   *)
(* Section 4: places along an embedding j of function fields: the trace of   *)
(* a place that has a uniformizer in the image is a place with the same      *)
(* order function (CURVE_PLACE_TRACE_UNIFORMIZER); every place is the trace  *)
(* of a place of the larger field when the larger constants are roots of     *)
(* unity or zero (CURVE_PLACE_TRACE_EXISTS); a divisor d with n d = div(j    *)
(* g0) is the lift of a divisor d0 with n d0 = div g0                        *)
(* (CURVE_DIVISOR_DESCENT).                                                  *)
(* Section 5: over an algebraically closed field of characteristic q and     *)
(* for n prime to q, a function whose orders at finitely many places are     *)
(* multiples of n becomes congruent to 1 to any given order at these places  *)
(* after multiplication by an n-th power (CURVE_KUMMER_NORMALIZE): the       *)
(* value at a place has an n-th root, and for a 1-unit u and q^m = 1 + n e   *)
(* one has u (u^e)^n = u^(q^m) = 1 + (u - 1)^(q^m).                          *)
(* ========================================================================= *)

let mg_g6_fin_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_resfin.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_curve.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_bc.ml";;
type_invention_error := false;;
needs "FLT/curveplacevalues.ml";;
type_invention_error := false;;
needs "FLT/curvecurve.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;

let mg_g6_fin_base_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Section 1. The finite subfields.                                          *)
(* ------------------------------------------------------------------------- *)

let EXP_GT_SELF = prove
 (`!q e. 1 < q ==> e < q EXP e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP e` THEN REWRITE_TAC[LT_POW2_REFL] THEN
  MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC);;

let FINITE_SUBFIELD_FIELD = prove
 (`!(kf:C ring) q r.
        field kf /\ 1 < q /\
        (!a. a IN ring_carrier kf
             ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a)
        ==> field (finite_subfield kf q r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[field] THEN
  REWRITE_TAC[finite_subfield; CONJUNCT2 SUBRING_GENERATED] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[field]; ALL_TAC] THEN
  X_GEN_TAC `a:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:C) IN ring_carrier kf` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`q:num`; `e:num`] EXP_GT_SELF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  EXISTS_TAC `ring_pow kf (a:C) (q EXP e - 2)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated kf
        {a:C | a IN ring_carrier kf /\ ring_pow kf a (q EXP r) = a}`;
      `a:C`; `q EXP e - 2`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`kf:C ring`; `a:C`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_POW; RING_1;
               RING_MUL_RID] THEN
  ASM_SIMP_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
  SUBGOAL_THEN `SUC(SUC(q EXP e - 2)) = q EXP e` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let FINITE_SUBFIELD_INTO = prove
 (`!(kf:C ring) q r. ring_homomorphism (finite_subfield kf q r,kf) I`,
  REWRITE_TAC[finite_subfield; I_DEF; RING_HOMOMORPHISM_INCLUSION]);;

let FINITE_SUBFIELD_LEVEL_UP = prove
 (`!(kf:C ring) q r0 r.
        r0 divides r
        ==> ring_homomorphism
             (finite_subfield kf q r0,finite_subfield kf q r) I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[finite_subfield; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
  REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION; IMAGE_ID] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:C` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[MULT_CLAUSES; EXP; RING_POW_1]; ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES; EXP_ADD] THEN ASM_SIMP_TAC[RING_POW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The fields of q-expansions over the finite levels.             *)
(* ------------------------------------------------------------------------- *)

(* The composition of two coefficient maps along inclusions (the case of the *)
(* identity maps of LAURENT_COEFFMAP_COMPOSE of FLT/mf_ssdiamond.ml,         *)
(* with its proof; that file is not needed here).                            *)
let LAURENT_COEFFMAP_I_COMPOSE = prove
 (`!(k:A ring) (k':A ring) (k'':A ring) z.
        field k /\ field k' /\ field k'' /\
        ring_homomorphism(k,k') I /\ ring_homomorphism(k',k'') I /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k',k'') I (laurent_coeffmap (k,k') I z) =
            laurent_coeffmap (k,k'') I z`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[laurent_coeffmap] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':A ring`; `I:A->A`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[laurent_coeffmap; I_THM] THEN SIMP_TAC[]);;

let QEXP_FIELD_LEVEL_UP = prove
 (`!(kf:C ring) q G r1 r.
        field kf /\ 1 < q /\
        (!a. a IN ring_carrier kf
             ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a) /\
        r1 divides r
        ==> IMAGE (laurent_coeffmap (finite_subfield kf q r1,kf) I)
                  (ring_carrier
                    (qexp_function_field_c (finite_subfield kf q r1) G))
            SUBSET
            IMAGE (laurent_coeffmap (finite_subfield kf q r,kf) I)
                  (ring_carrier
                    (qexp_function_field_c (finite_subfield kf q r) G))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:((1->num)->C)#((1->num)->C)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `laurent_coeffmap (finite_subfield (kf:C ring) q r1,finite_subfield kf q r)
                     I y` THEN
  SUBGOAL_THEN
   `field (finite_subfield (kf:C ring) q r1) /\
    field (finite_subfield (kf:C ring) q r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBFIELD_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `r1:num`; `r:num`]
    FINITE_SUBFIELD_LEVEL_UP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`finite_subfield (kf:C ring) q r1`; `finite_subfield (kf:C ring) q r`;
      `kf:C ring`;
      `y:((1->num)->C)#((1->num)->C)->bool`] LAURENT_COEFFMAP_I_COMPOSE) THEN
    ASM_REWRITE_TAC[FINITE_SUBFIELD_INTO] THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[QEXP_FUNCTION_FIELD_C; SUBSET;
                    RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      SIMP_TAC[]];
    MP_TAC(ISPECL
     [`finite_subfield (kf:C ring) q r1`; `finite_subfield (kf:C ring) q r`;
      `I:C->C`; `G:mat2->bool`] QEXP_FIELD_COEFFMAP_HOM) THEN
    ASM_SIMP_TAC[]]);;

let QEXP_FIELD_COEFFMAP_IMAGE_RULES = prove
 (`!(k:A ring) (k':B ring) (f:A->B) G u.
        field k /\ field k' /\ ring_homomorphism (k,k') f /\
        u = IMAGE (laurent_coeffmap (k,k') f)
                  (ring_carrier (qexp_function_field_c k G))
        ==> ring_0 (laurent_field k') IN u /\
            ring_1 (laurent_field k') IN u /\
            (!x. x IN u ==> ring_neg (laurent_field k') x IN u) /\
            (!x. x IN u ==> ring_inv (laurent_field k') x IN u) /\
            (!x y. x IN u /\ y IN u
                   ==> ring_add (laurent_field k') x y IN u) /\
            (!x y. x IN u /\ y IN u
                   ==> ring_mul (laurent_field k') x y IN u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (qexp_function_field_c k G,laurent_field k')
                      (laurent_coeffmap (k:A ring,k':B ring) f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (qexp_function_field_c (k:A ring) G)` ASSUME_TAC THENL
   [ASM_SMT_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_0 (qexp_function_field_c (k:A ring) G)` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
    EXISTS_TAC `ring_1 (qexp_function_field_c (k:A ring) G)` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1];
    X_GEN_TAC `a:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_neg (qexp_function_field_c (k:A ring) G) a` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_NEG];
    X_GEN_TAC `a:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_inv (qexp_function_field_c (k:A ring) G) a` THEN
    ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV; RING_INV];
    X_GEN_TAC `a:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `b:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_add (qexp_function_field_c (k:A ring) G) a b` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_ADD];
    X_GEN_TAC `a:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `b:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_mul (qexp_function_field_c (k:A ring) G) a b` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL]]);;

let QEXP_FIELD_FINITE_LEVEL = prove
 (`!(kf:C ring) q G r0 z.
        field kf /\ 1 < q /\
        (!a. a IN ring_carrier kf
             ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a) /\
        0 < r0 /\ z IN ring_carrier (qexp_function_field_c kf G)
        ==> ?r. 0 < r /\ r0 divides r /\
                z IN IMAGE (laurent_coeffmap (finite_subfield kf q r,kf) I)
                           (ring_carrier
                             (qexp_function_field_c
                               (finite_subfield kf q r) G))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `?u. !r. IMAGE (laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I)
                  (ring_carrier
                    (qexp_function_field_c (finite_subfield kf q r) G)) =
            u r`
   (X_CHOOSE_THEN
     `u:num->(((1->num)->C)#((1->num)->C)->bool)->bool` (LABEL_TAC "udef"))
  THENL
   [EXISTS_TAC
     `\r. IMAGE (laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I)
                (ring_carrier
                  (qexp_function_field_c (finite_subfield kf q r) G))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. field (finite_subfield (kf:C ring) q r)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBFIELD_FIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r1 r. r1 divides r
           ==> (u:num->(((1->num)->C)#((1->num)->C)->bool)->bool) r1 SUBSET
               u r`
   (LABEL_TAC "up") THENL
   [USE_THEN "udef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP_FIELD_LEVEL_UP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. ring_0 (laurent_field (kf:C ring)) IN
        (u:num->(((1->num)->C)#((1->num)->C)->bool)->bool) r /\
        ring_1 (laurent_field kf) IN u r /\
        (!x. x IN u r ==> ring_neg (laurent_field kf) x IN u r) /\
        (!x. x IN u r ==> ring_inv (laurent_field kf) x IN u r) /\
        (!x y. x IN u r /\ y IN u r
               ==> ring_add (laurent_field kf) x y IN u r) /\
        (!x y. x IN u r /\ y IN u r
               ==> ring_mul (laurent_field kf) x y IN u r)`
   (LABEL_TAC "rules") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`finite_subfield (kf:C ring) q r`; `kf:C ring`; `I:C->C`;
      `G:mat2->bool`;
      `(u:num->(((1->num)->C)#((1->num)->C)->bool)->bool) r`]
     QEXP_FIELD_COEFFMAP_IMAGE_RULES) THEN
    ASM_REWRITE_TAC[FINITE_SUBFIELD_INTO];
    ALL_TAC] THEN
  USE_THEN "udef" (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC
   `(z:((1->num)->C)#((1->num)->C)->bool) IN
    ring_carrier (qexp_function_field_c kf G)` THEN
  SPEC_TAC(`z:((1->num)->C)#((1->num)->C)->bool`,
           `z:((1->num)->C)#((1->num)->C)->bool`) THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION; field_extension];
    X_GEN_TAC `x:((1->num)->C)#((1->num)->C)->bool` THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:C`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      UNDISCH_TAC
       `!a:C. a IN ring_carrier kf
              ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a` THEN
      DISCH_THEN(MP_TAC o SPEC `a:C`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `r0 * e` THEN ASM_REWRITE_TAC[LT_MULT] THEN
      CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      SUBGOAL_THEN
       `(a:C) IN ring_carrier (finite_subfield kf q (r0 * e))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`kf:C ring`; `q:num`; `e:num`; `r0 * e`]
          FINITE_SUBFIELD_LEVEL_UP) THEN
        ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `a:C` o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
        REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[finite_subfield] THEN
        MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      USE_THEN "udef" (fun th -> REWRITE_TAC[GSYM th; IN_IMAGE]) THEN
      EXISTS_TAC `laurent_const (finite_subfield (kf:C ring) q (r0 * e)) a`
      THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`finite_subfield (kf:C ring) q (r0 * e)`; `kf:C ring`; `I:C->C`;
          `a:C`] LAURENT_COEFFMAP_CONST) THEN
        ASM_REWRITE_TAC[FINITE_SUBFIELD_INTO; I_THM] THEN SIMP_TAC[];
        MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
        EXISTS_TAC `finite_subfield (kf:C ring) q (r0 * e)` THEN
        ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]];
      DISCH_TAC THEN EXISTS_TAC `r0:num` THEN
      ASM_REWRITE_TAC[DIVIDES_REFL] THEN
      MP_TAC(ISPECL
       [`finite_subfield (kf:C ring) q r0`; `kf:C ring`; `I:C->C`;
        `G:mat2->bool`] LAURENT_COEFFMAP_INT_FORM_RATIOS_C) THEN
      ASM_REWRITE_TAC[FINITE_SUBFIELD_INTO] THEN
      DISCH_THEN(fun th ->
        UNDISCH_TAC
         `(x:((1->num)->C)#((1->num)->C)->bool) IN
          int_form_ratios_c kf G` THEN
        REWRITE_TAC[GSYM th]) THEN
      USE_THEN "udef" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC(SET_RULE
       `s SUBSET t ==> x IN IMAGE (f:A->B) s ==> x IN IMAGE f t`) THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBSET] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_UNION] THEN
      ASM_MESON_TAC[INT_FORM_RATIOS_C_SUBSET_LAURENT_FIELD; SUBSET]];
    EXISTS_TAC `r0:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL];
    EXISTS_TAC `r0:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL];
    X_GEN_TAC `x:((1->num)->C)#((1->num)->C)->bool` THEN STRIP_TAC THEN
    EXISTS_TAC `r:num` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:((1->num)->C)#((1->num)->C)->bool` THEN STRIP_TAC THEN
    EXISTS_TAC `r:num` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->C)#((1->num)->C)->bool`;
      `y:((1->num)->C)#((1->num)->C)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `r1:num` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `r2:num` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `r1 * r2` THEN ASM_SIMP_TAC[LT_MULT; DIVIDES_RMUL] THEN
    SUBGOAL_THEN
     `(x:((1->num)->C)#((1->num)->C)->bool) IN u (r1 * r2) /\
      y IN u (r1 * r2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "up" (MP_TAC o SPECL [`r1:num`; `r1 * r2`]);
        USE_THEN "up" (MP_TAC o SPECL [`r2:num`; `r1 * r2`])] THEN
      (ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ASM SET_TAC[]]);
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->C)#((1->num)->C)->bool`;
      `y:((1->num)->C)#((1->num)->C)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `r1:num` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `r2:num` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `r1 * r2` THEN ASM_SIMP_TAC[LT_MULT; DIVIDES_RMUL] THEN
    SUBGOAL_THEN
     `(x:((1->num)->C)#((1->num)->C)->bool) IN u (r1 * r2) /\
      y IN u (r1 * r2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "up" (MP_TAC o SPECL [`r1:num`; `r1 * r2`]);
        USE_THEN "up" (MP_TAC o SPECL [`r2:num`; `r1 * r2`])] THEN
      (ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ASM SET_TAC[]]);
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. The function field of X_1(M) over a field of characteristic q. *)
(* The two lemmas on the rationals that are integral at p are the local      *)
(* lemmas ZM_PINT_VAL and ZM_RED_HOM of FLT/modcurve_gaussresiduezmod        *)
(* .ml (proofs unchanged).                                                   *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;
prioritize_real();;

let RAT_PINT_VALUATION_SUBRING = prove
 (`!p. prime p ==> valuation_subring rational_field {x:real | rat_pint p x}`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 1) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1; PRIME_0]; ALL_TAC] THEN
  REWRITE_TAC[valuation_subring; FIELD_RATIONAL_FIELD; subring_of;
              RATIONAL_FIELD_CLAUSES; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; RAT_PINT_ADD; RAT_PINT_MUL] THEN
  CONJ_TAC THENL [MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv rational_field x = inv x` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_MUL_RINV];
    ALL_TAC] THEN
  ASM_CASES_TAC `rat_pint p x` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `inv x = (inv x / &p) * &p` SUBST1_TAC THENL
   [UNDISCH_TAC `~(p = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC RAT_PINT_MUL THEN ASM_SIMP_TAC[RAT_PINT_NUM]]);;

let RAT_REDUCE_RESIDUE_HOMOMORPHISM = prove
 (`!p. prime p
       ==> ring_homomorphism(subring_generated rational_field
                               {x:real | rat_pint p x},integer_mod_ring p)
                            (rat_reduce p) /\
           (!a. a IN {x:real | rat_pint p x}
                ==> (rat_reduce p a = ring_0 (integer_mod_ring p) <=>
                     ~ring_unit (subring_generated rational_field
                                   {x:real | rat_pint p x}) a))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 1) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1; PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` RAT_PINT_VALUATION_SUBRING) THEN
  ASM_REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ring_homomorphism; ring_unit;
      CARRIER_SUBRING_GENERATED_SUBRING]
    THEN
  REWRITE_TAC[SUBRING_GENERATED; RATIONAL_FIELD_CLAUSES] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE;
    IN_ELIM_THM; RAT_REDUCE_IN_CARRIER; RAT_REDUCE_0; RAT_REDUCE_NEG;
    RAT_REDUCE_ADD; RAT_REDUCE_MUL] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RAT_REDUCE_NUM; RING_OF_NUM_1; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[RAT_REDUCE_EQ_0] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `rat_reduce p a = &0` ASSUME_TAC THENL
     [ASM_MESON_TAC[RAT_REDUCE_EQ_0]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`] RAT_REDUCE_MUL) THEN
    ASM_SIMP_TAC[RAT_REDUCE_NUM; RING_OF_NUM_1; INTEGER_MOD_RING_CLAUSES;
                 INT_MUL_LZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides; DIVIDES_ONE] THEN
    ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN MP_TAC(SPECL [`p:num`; `a:real`] RAT_REDUCE_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `inv a:real` THEN
    ASM_SIMP_TAC[REAL_MUL_RINV]]);;

prioritize_num();;

let RAT_REDUCE_RESIDUE_MAP = prove
 (`!q. prime q
       ==> valuation_residue_map (rational_field,{x:real | rat_pint q x})
                                 (integer_mod_ring q,rat_reduce q) /\
           IMAGE (rat_reduce q) {x:real | rat_pint q x} =
           ring_carrier (integer_mod_ring q)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RAT_PINT_VALUATION_SUBRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_REDUCE_RESIDUE_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[valuation_residue_map; FIELD_INTEGER_MOD_RING;
               G6S3_VALUATION_NONUNITS_NOT_UNIT] THEN
  SUBGOAL_THEN `0 < q /\ ~(q = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1; LT_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `x:real`] RAT_REDUCE_IN_CARRIER) THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN
    EXISTS_TAC `real_of_int m` THEN
    ASM_SIMP_TAC[RAT_PINT_INT; RAT_REDUCE_INT] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[]]);;

let X1_FIELD_C_FUNCTION_FIELD_CHAR = prove
 (`!(kf:C ring) q M.
        field kf /\ prime q /\ ring_char kf = q /\ ~(M = 0)
        ==> field_extension (kf,x1_function_field_c kf M)
                            (laurent_const kf) /\
            modular_jq kf IN ring_carrier (x1_function_field_c kf M) /\
            transcendental_over (kf,x1_function_field_c kf M)
                                (laurent_const kf) (modular_jq kf) /\
            finite_extension
             (subfield_generated (x1_function_field_c kf M)
               (modular_jq kf INSERT
                IMAGE (laurent_const kf) (ring_carrier kf)),
              x1_function_field_c kf M) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[x1_function_field_c] THEN
  ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION;
               FFK_JQ_IN_QEXP_FUNCTION_FIELD_C; GAMMA1_SUBSET_SL2Z;
               QEXP_FUNCTION_FIELD_C_MODULAR_JQ_TRANSCENDENTAL] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `kf:C ring`; `ring_of_int (kf:C ring)`;
    `congruence_subgroup_1 M`] QEXP_FIELD_FINITE_OVER_JQ_ASCENT) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; GAMMA1_SUBSET_SL2Z; DIVIDES_REFL;
                  RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`rational_field`; `I:real->real`; `{x:real | rat_pint q x}`;
    `integer_mod_ring q`; `rat_reduce q`; `M:num`]
   G6S3_X1_FIELD_C_FINITE_OVER_JQ) THEN
  ASM_SIMP_TAC[RAT_PINT_VALUATION_SUBRING; RAT_REDUCE_RESIDUE_MAP; I_DEF;
               RING_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[x1_function_field_c] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. Places along an embedding of function fields.                  *)
(* ------------------------------------------------------------------------- *)

(* The trace on l of a place w' of l' that has a uniformizer in the image of *)
(* l is a place of l, and its order function is that of w'.                  *)
let CURVE_PLACE_TRACE_UNIFORMIZER = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) h h' (j:B->D) w' t.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k',l') h' w' /\
        (!c. c IN ring_carrier k ==> j (h c) IN w') /\
        t IN ring_carrier l /\ curve_ord l' w' (j t) = &1
        ==> curve_place (k,l) h {y | y IN ring_carrier l /\ j y IN w'} /\
            !y. y IN ring_carrier l
                ==> curve_ord l {y | y IN ring_carrier l /\ j y IN w'} y =
                    curve_ord l' w' (j y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (l,l') (j:B->D) /\
    (!c. c IN ring_carrier k ==> h c IN ring_carrier l) /\
    (!c. c IN ring_carrier k ==> (h c = ring_0 l <=> c = ring_0 k)) /\
    (!y. y IN ring_carrier l ==> j y IN ring_carrier l') /\
    (!y. y IN ring_carrier l ==> (j y = ring_0 l' <=> y = ring_0 l)) /\
    j (ring_0 l) = ring_0 l'`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[field_extension; ring_monomorphism]) THEN
    REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `curve_ord l' w' ((j:B->D) (ring_0 l)) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `\y:B. curve_ord (l':D ring) w' ((j:B->D) y)`]
   CURVE_PLACE_ORDER_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`;
        `(j:B->D) x`; `(j:B->D) y`] CURVE_ORD_MUL) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
        RING_HOMOMORPHISM_ADD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL
         [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`;
          `(j:B->D) x`; `(j:B->D) y`] CURVE_ORD_ADD) THEN
        REWRITE_TAC[SYM th]) THEN
      ASM_SIMP_TAC[RING_ADD];
      X_GEN_TAC `c:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_inv l' ((j:B->D) ((h:A->B) c)) IN w'`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_inv l' ((j:B->D) ((h:A->B) c)) = j (h (ring_inv k c))`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV; RING_INV];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`;
        `(j:B->D) ((h:A->B) c)`] CURVE_PLACE_MEM_ORD) THEN
      MP_TAC(ISPECL
       [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`;
        `ring_inv l' ((j:B->D) ((h:A->B) c))`] CURVE_PLACE_MEM_ORD) THEN
      MP_TAC(ISPECL
       [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`;
        `(j:B->D) ((h:A->B) c)`] CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN INT_ARITH_TAC;
      EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool`
   (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `e = 1` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[INT_MUL_EQ_1; INT_OF_NUM_EQ] THEN
    MP_TAC(SPEC `e:num` INT_POS) THEN
    ASM_CASES_TAC `e = 1` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{y | y IN ring_carrier l /\ (j:B->D) y IN w'} = w`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `y:B = ring_0 l` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`; `(j:B->D) y`]
     CURVE_PLACE_MEM_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_MUL_LID]);;

(* Every place of l is the trace of a place of l', when l' is a function     *)
(* field in one variable over k' and the nonzero elements of k' are roots of *)
(* unity (so that k' lies in every valuation ring of l').                    *)
let CURVE_PLACE_TRACE_EXISTS = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) h h' (j:B->D) x w.
        field_extension (k',l') h' /\ field_extension (l,l') j /\
        x IN ring_carrier l' /\
        finite_extension
         (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
         I /\
        (!c. c IN ring_carrier k'
             ==> c = ring_0 k' \/
                 ?e. ~(e = 0) /\ ring_pow k' c e = ring_1 k') /\
        curve_place (k,l) h w
        ==> ?w'. curve_place (k',l') h' w' /\
                 {y | y IN ring_carrier l /\ j y IN w'} = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o MATCH_MP
    CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`; `w:B->bool`;
                 `m:B->bool`] VALUATION_SUBRING_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':D->bool`
   (X_CHOOSE_THEN `n:D->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `w':D->bool` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET]] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`; `x:D`]
    CURVE_PLACE_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `field (l':D ring) /\ ring_homomorphism (k',l') (h':C->D) /\
    (!y. y IN ring_carrier l ==> (j:B->D) y IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[field_extension; ring_monomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:C` o check (fun th ->
      free_in `ring_pow (k':C ring)` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; IN_SUBRING_0; valuation_subring];
      MATCH_MP_TAC VALUATION_SUBRING_ROOT_OF_UNITY THEN
      MAP_EVERY EXISTS_TAC [`l':D ring`; `e:num`] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_1;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    DISCH_TAC THEN
    UNDISCH_TAC `~(w:B->bool = ring_carrier l)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET]]);;

let FIELD_EXTENSION_RULES = prove
 (`!(l:B ring) (l':D ring) (j:B->D).
        field_extension (l,l') j
        ==> field l /\ field l' /\ ring_homomorphism (l,l') j /\
            (!y. y IN ring_carrier l ==> j y IN ring_carrier l') /\
            (!y. y IN ring_carrier l ==> (j y = ring_0 l' <=> y = ring_0 l)) /\
            j (ring_0 l) = ring_0 l' /\ j (ring_1 l) = ring_1 l' /\
            (!y. y IN ring_carrier l
                 ==> j (ring_inv l y) = ring_inv l' (j y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension; ring_monomorphism] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_0;
                RING_HOMOMORPHISM_IN_CARRIER; FIELD_HOMOMORPHISM_INV]);;

(* A function that is a unit of a place and of its trace has order 0 at      *)
(* both.                                                                     *)
let CURVE_PLACE_TRACE_ORD_ZERO = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) h h' (j:B->D) w' g.
        field_extension (l,l') j /\ curve_place (k',l') h' w' /\
        curve_place (k,l) h {y | y IN ring_carrier l /\ j y IN w'} /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        curve_ord l' w' (j g) = &0
        ==> curve_ord l {y | y IN ring_carrier l /\ j y IN w'} g = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_EXTENSION_RULES) THEN
  MP_TAC(ISPECL
   [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`; `(j:B->D) g`]
   CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL
   [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`;
    `ring_inv l' ((j:B->D) g)`] CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL
   [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`; `(j:B->D) g`]
   CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_NEG_0; INT_LE_REFL] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `{y | y IN ring_carrier l /\ (j:B->D) y IN w'}`; `g:B`]
   CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `{y | y IN ring_carrier l /\ (j:B->D) y IN w'}`; `ring_inv l (g:B)`]
   CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `{y | y IN ring_carrier l /\ (j:B->D) y IN w'}`; `g:B`]
   CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; IN_ELIM_THM] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SPEC_TAC(`curve_ord l {y | y IN ring_carrier l /\ (j:B->D) y IN w'} g`,
           `oo:int`) THEN
  INT_ARITH_TAC);;

(* The descent of a divisor: if n d is the divisor of j g0 on l', the places *)
(* of l' in the support have uniformizers in the image of l, and every place *)
(* of l is a trace, then d is the lift of a divisor d0 of l with n d0 the    *)
(* divisor of g0.                                                            *)
let CURVE_DIVISOR_DESCENT = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) h h' (j:B->D) n g0 d.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        (!c w. c IN ring_carrier k /\ curve_place (k',l') h' w
               ==> j (h c) IN w) /\
        ~(n = 0) /\ g0 IN ring_carrier l /\ ~(g0 = ring_0 l) /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k',l') h' w}) /\
        (!w. curve_place (k',l') h' w
             ==> &n * dest_frag d w = curve_ord l' w (j g0)) /\
        (!w. curve_place (k',l') h' w /\ ~(curve_ord l' w (j g0) = &0)
             ==> ?t. t IN ring_carrier l /\ curve_ord l' w (j t) = &1) /\
        (!w. curve_place (k,l) h w
             ==> ?w'. curve_place (k',l') h' w' /\
                      {y | y IN ring_carrier l /\ j y IN w'} = w)
        ==> ?d0. d0 IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                 (!w. curve_place (k,l) h w
                      ==> &n * dest_frag d0 w = curve_ord l w g0) /\
                 curve_divisor_lifts (k',l') h' (l,j) d0 d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "tr" o check (fun th ->
    is_forall (concl th) &&
    free_in `curve_place (k:A ring,l:B ring) h` (concl th))) THEN
  ABBREV_TAC
   `sp = {p | curve_place (k':C ring,l':D ring) h' p /\
              ~(curve_ord l' p ((j:B->D) g0) = &0)}` THEN
  SUBGOAL_THEN `FINITE (sp:(D->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (d:(D->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN EXPAND_TAC "sp" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `p:D->bool` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(curve_ord l' p ((j:B->D) g0) = &0)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:D->bool` o check (fun th ->
      free_in `dest_frag (d:(D->bool)frag)` (concl th))) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN sp
        ==> curve_place (k:A ring,l:B ring) h
              {y | y IN ring_carrier l /\ (j:B->D) y IN p} /\
            curve_ord l {y | y IN ring_carrier l /\ j y IN p} g0 =
            curve_ord (l':D ring) p (j g0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:D->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:D->bool` o check (fun th ->
      free_in `&1:int` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `j:B->D`; `p:D->bool`; `t:B`]
     CURVE_PLACE_TRACE_UNIFORMIZER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. curve_place (k':C ring,l':D ring) h' p /\
        curve_place (k:A ring,l:B ring) h
          {y | y IN ring_carrier l /\ (j:B->D) y IN p}
        ==> curve_ord l {y | y IN ring_carrier l /\ j y IN p} g0 =
            curve_ord l' p (j g0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:D->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:D->bool) IN sp` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~((p:D->bool) IN sp)` THEN EXPAND_TAC "sp" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_TRACE_ORD_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = {{y | y IN ring_carrier l /\ (j:B->D) y IN p} | p IN sp}` THEN
  SUBGOAL_THEN `FINITE (ts:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ts" THEN ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ts <=>
        ?p. p IN sp /\ w = {y | y IN ring_carrier l /\ (j:B->D) y IN p}`
   (LABEL_TAC "ts") THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ts ==> curve_place (k:A ring,l:B ring) h w`
  ASSUME_TAC THENL
   [USE_THEN "ts" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN sp ==> {y | y IN ring_carrier l /\ (j:B->D) y IN p} IN ts`
  ASSUME_TAC THENL
   [USE_THEN "ts" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `p:D->bool` THEN DISCH_TAC THEN EXISTS_TAC `p:D->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ts" (K ALL_TAC) THEN
  SUBGOAL_THEN `~(&n:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. curve_place (k':C ring,l':D ring) h' p
        ==> (if {y | y IN ring_carrier l /\ (j:B->D) y IN p} IN ts
             then curve_ord l {y | y IN ring_carrier l /\ j y IN p} g0 div &n
             else &0) =
            dest_frag (d:(D->bool)frag) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:D->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:D->bool` o check (fun th ->
      free_in `dest_frag (d:(D->bool)frag)` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `curve_place (k:A ring,l:B ring) h
          {y | y IN ring_carrier l /\ (j:B->D) y IN p}`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[INT_DIV_MUL];
      SUBGOAL_THEN `curve_ord l' p ((j:B->D) g0) = &0` MP_TAC THENL
       [UNDISCH_TAC
         `~({y | y IN ring_carrier l /\ (j:B->D) y IN p} IN
            (ts:(B->bool)->bool))` THEN
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "sp" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[INT_ENTIRE] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC
   `mk_frag (\w. if w IN ts then curve_ord (l:B ring) w g0 div &n
                 else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\w. if w IN ts then curve_ord (l:B ring) w g0 div &n
                            else &0)) =
    (\w. if w IN ts then curve_ord l w g0 div &n else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ts:(B->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_divisor_lifts; FREE_ABELIAN_GROUP; IN_ELIM_THM;
                  frag_support; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:D->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:D->bool` o check (fun th ->
      free_in `dest_frag (d:(D->bool)frag)` (concl th) &&
      free_in `&n:int` (concl th) && not (free_in `ts:(B->bool)->bool`
        (concl th)))) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `p:D->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 5. The normalization of a Kummer function at finitely many        *)
(* places. "x is 0 modulo the b-th power of the maximal ideal" is written    *)
(* x = ring_0 l \/ b <= curve_ord l w x, as in CURVE_PLACES_APPROX.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_LOWER_ADD = prove
 (`!k l (h:A->B) w x y (b:int).
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ b <= curve_ord l w x) /\
        (y = ring_0 l \/ b <= curve_ord l w y)
        ==> ring_add l x y = ring_0 l \/
            b <= curve_ord l w (ring_add l x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_MESON_TAC[RING_ADD_LZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [ASM_SMT_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_add l (x:B) y = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                 `y:B`] CURVE_ORD_ADD) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_disj o concl))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let CURVE_ORD_LOWER_MUL = prove
 (`!k l (h:A->B) w x y (b:int).
        curve_place (k,l) h w /\ x IN w /\ y IN ring_carrier l /\
        (y = ring_0 l \/ b <= curve_ord l w y)
        ==> ring_mul l x y = ring_0 l \/
            b <= curve_ord l w (ring_mul l x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_MESON_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [ASM_MESON_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
  DISJ2_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                 `y:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_disj o concl))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let CURVE_ORD_LOWER_POW_SUB = prove
 (`!k l (h:A->B) w a c (b:int).
        curve_place (k,l) h w /\ a IN w /\ c IN w /\
        (ring_sub l a c = ring_0 l \/ b <= curve_ord l w (ring_sub l a c))
        ==> !n. ring_sub l (ring_pow l a n) (ring_pow l c n) = ring_0 l \/
                b <= curve_ord l w
                      (ring_sub l (ring_pow l a n) (ring_pow l c n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l /\ (c:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l a (ring_pow l a n))
               (ring_mul l c (ring_pow l c n)):B =
    ring_add l (ring_mul l a (ring_sub l (ring_pow l a n) (ring_pow l c n)))
               (ring_mul l (ring_pow l c n) (ring_sub l a c))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_RULE
     `ring_sub r (ring_mul r a p) (ring_mul r c q):A =
      ring_add r (ring_mul r a (ring_sub r p q))
                 (ring_mul r q (ring_sub r a c))`];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_LOWER_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW] THEN CONJ_TAC THEN
  MATCH_MP_TAC CURVE_ORD_LOWER_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; IN_SUBRING_POW]);;

let RING_KUMMER_POWER = prove
 (`!(l:B ring) u a b v e n.
        u IN ring_carrier l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
        v IN ring_carrier l /\ ring_pow l b n = a /\ ring_mul l u a = v
        ==> ring_mul l u (ring_pow l (ring_mul l b (ring_pow l v e)) n) =
            ring_pow l v (1 + e * n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW; GSYM RING_POW_MUL; RING_POW_ADD;
               RING_POW_1; RING_MUL_ASSOC; RING_MUL]);;

let RING_FROBENIUS_SUB_1 = prove
 (`!(l:B ring) q m v.
        prime q /\ ring_of_num l q = ring_0 l /\ v IN ring_carrier l
        ==> ring_sub l (ring_pow l v (q EXP m)) (ring_1 l) =
            ring_pow l (ring_sub l v (ring_1 l)) (q EXP m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `q:num`; `m:num`; `ring_sub l (v:B) (ring_1 l)`;
    `ring_1 l:B`] RING_FRESHMAN_PRIME_POW) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW_ONE; RING_RULE
   `ring_add r (ring_sub r v (ring_1 r)) (ring_1 r) = v:A`] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW; RING_RULE
   `ring_sub r (ring_add r a (ring_1 r)) (ring_1 r) = a:A`]);;

let COPRIME_POWER_CONG_1 = prove
 (`!q n N. 1 < q /\ ~(n = 0) /\ coprime(n,q)
           ==> ?m e. N <= q EXP m /\ q EXP m = 1 + e * n`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `phi n * (N + 1)` THEN
  MP_TAC(SPECL [`q:num`; `n:num`] FERMAT_LITTLE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `N + 1` o MATCH_MP CONG_EXP_1) THEN
  REWRITE_TAC[EXP_EXP; CONG_TO_1] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[EXP_EQ_0] THEN
    ASM_MESON_TAC[ARITH_RULE `~(1 < 0)`];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC `phi n` num_CASES) THEN ASM_REWRITE_TAC[PHI_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` SUBST1_TAC) THEN
  MP_TAC(SPECL [`q:num`; `SUC p * (N + 1)`] EXP_GT_SELF) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC);;

(* The algebra of the local step: v = u a is a 1-unit, hb^n = a, and         *)
(* q^m = 1 + e n: then u (hb v^e)^n = v^(q^m) = 1 + (v - 1)^(q^m).           *)
let CURVE_KUMMER_LOCAL_CORE = prove
 (`!(k:A ring) (l:B ring) h w u n N a hb y q m e.
        curve_place (k,l) h w /\ prime q /\ ring_of_num l q = ring_0 l /\
        u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l w u = &0 /\
        a IN ring_carrier l /\ ~(a = ring_0 l) /\ curve_ord l w a = &0 /\
        hb IN ring_carrier l /\ ~(hb = ring_0 l) /\ curve_ord l w hb = &0 /\
        ring_pow l hb n = a /\ y IN ring_carrier l /\
        (y = ring_0 l \/ &0 < curve_ord l w y) /\
        ring_sub l (ring_mul l u a) (ring_1 l) = ring_mul l y a /\
        N <= q EXP m /\ q EXP m = 1 + e * n
        ==> ?rho. rho IN ring_carrier l /\ ~(rho = ring_0 l) /\
                  curve_ord l w rho = &0 /\
                  (ring_sub l (ring_mul l u (ring_pow l rho n)) (ring_1 l) =
                   ring_0 l \/
                   &N <= curve_ord l w
                          (ring_sub l (ring_mul l u (ring_pow l rho n))
                                      (ring_1 l)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `ring_mul l (u:B) a IN ring_carrier l /\
    ~(ring_mul l u a = ring_0 l) /\
    curve_ord l w (ring_mul l u a) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                   `a:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; INT_ADD_LID];
    ALL_TAC] THEN
  ABBREV_TAC `v = ring_mul l (u:B) a` THEN
  SUBGOAL_THEN
   `ring_sub l v (ring_1 l) = ring_0 l \/
    &1 <= curve_ord l w (ring_sub l (v:B) (ring_1 l))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THENL
     [ASM_SMT_TAC[CURVE_ORD_0; INT_LT_REFL]; ALL_TAC] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                   `a:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_disj o concl)) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq (concl th) && rand (concl th) = `ring_mul l (y:B) a`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `hb:B`;
                 `v:B`; `e:num`] CURVE_ORD_MUL_POW) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_mul l hb (ring_pow l (v:B) e)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `u:B`; `a:B`; `hb:B`; `v:B`; `e:num`; `n:num`]
    RING_KUMMER_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq (concl th) && rand (concl th) = `1 + e * n`)) THEN
  ASM_SIMP_TAC[RING_FROBENIUS_SUB_1] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[RING_POW_ZERO; EXP_EQ_0];
    DISJ2_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `ring_sub l (v:B) (ring_1 l)`; `q EXP m`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&(q EXP m) * &1:int` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LE];
      MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_POS]]]);;

(* The local step: a unit u of the place w times an n-th power is 1 modulo   *)
(* the N-th power of the maximal ideal.                                      *)
let CURVE_KUMMER_LOCAL = prove
 (`!(k:A ring) (l:B ring) h x q n w u N.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        prime q /\ ring_char k = q /\ ~(n = 0) /\ coprime(n,q) /\
        curve_place (k,l) h w /\
        u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l w u = &0
        ==> ?rho. rho IN ring_carrier l /\ ~(rho = ring_0 l) /\
                  curve_ord l w rho = &0 /\
                  (ring_sub l (ring_mul l u (ring_pow l rho n)) (ring_1 l) =
                   ring_0 l \/
                   &N <= curve_ord l w
                          (ring_sub l (ring_mul l u (ring_pow l rho n))
                                      (ring_1 l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_EXTENSION_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `1 < q` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= q ==> 1 < q`]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num l q:B = ring_0 l` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_NUM_CHAR) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
    CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`]
      CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`; `u:B`]
   CURVE_EVAL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
     CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_sub l ((h:A->B) c) u`] CURVE_PLACE_NONUNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_sub l ((h:A->B) c) u`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB; RING_NEG_EQ_0; RING_SUB_EQ_0; RING_RULE
   `ring_neg r (ring_sub r a u) = ring_sub r u a:A`] THEN
  ABBREV_TAC `y = ring_sub l u ((h:A->B) c)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq (concl th) && rand (concl th) = `y:B`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub r u (ring_0 r) = u:A`] THEN
    ASM_MESON_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k (c:A)`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_SIMP_TAC[RING_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(b:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k) n = ring_inv k (c:A)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_INV_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `n:num`; `N:num`] COPRIME_POWER_CONG_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_inv l ((h:A->B) c) IN ring_carrier l /\
    ~(ring_inv l (h c) = ring_0 l) /\
    curve_ord l w (ring_inv l (h c)) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(h:A->B) c`] CURVE_ORD_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) b IN ring_carrier l /\ ~(h b = ring_0 l) /\
    curve_ord l w (h b) = &0 /\
    ring_pow l (h b) n = ring_inv l (h c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`b:A`; `n:num`]) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `y:B = ring_0 l \/ &0 < curve_ord l w y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l u (ring_inv l ((h:A->B) c))) (ring_1 l) =
    ring_mul l y (ring_inv l (h c))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB_RDISTRIB; FIELD_MUL_RINV];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_KUMMER_LOCAL_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `ring_inv l ((h:A->B) c)`; `(h:A->B) b`; `y:B`;
    `q:num`; `m:num`; `e:num`] THEN
  ASM_REWRITE_TAC[]);;

(* A function that is a unit at the places of a finite set s is, times an    *)
(* n-th power, congruent to 1 modulo the N-th powers of the maximal ideals.  *)
let CURVE_KUMMER_UNIT_NORMALIZE = prove
 (`!(k:A ring) (l:B ring) h x q n s g N.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        prime q /\ ring_char k = q /\ ~(n = 0) /\ coprime(n,q) /\
        FINITE s /\ (!w. w IN s ==> curve_place (k,l) h w) /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        (!w. w IN s ==> curve_ord l w g = &0) /\ ~(N = 0)
        ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                !w. w IN s
                    ==> ring_sub l (ring_mul l g (ring_pow l f n)) (ring_1 l) =
                        ring_0 l \/
                        &N <= curve_ord l w
                               (ring_sub l (ring_mul l g (ring_pow l f n))
                                           (ring_1 l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:(B->bool)->bool = {}` THENL
   [EXISTS_TAC `ring_1 l:B` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; RING_1] THEN
    ASM_SMT_TAC[field_extension; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> ?rho:B.
              rho IN ring_carrier l /\ ~(rho = ring_0 l) /\
              curve_ord l w rho = &0 /\
              (ring_sub l (ring_mul l g (ring_pow l rho n)) (ring_1 l) =
               ring_0 l \/
               &N <= curve_ord l w
                      (ring_sub l (ring_mul l g (ring_pow l rho n))
                                  (ring_1 l)))`
  MP_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_KUMMER_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `x:B`; `q:num`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(B->bool)->B` (LABEL_TAC "rr")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `s:(B->bool)->bool`;
    `rr:(B->bool)->B`; `\w:B->bool. --(&N):int`] CURVE_PLACES_APPROX) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_NEG_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ap"))) THEN
  EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> curve_place (k:A ring,l:B ring) h w /\
            (rr:(B->bool)->B) w IN w /\ f IN w /\ g IN w /\
            rr w IN ring_carrier l`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k:A ring,l:B ring) h w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    USE_THEN "rr" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN s`) o
                   SPEC `w:B->bool`) THEN
    USE_THEN "ap" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN s`) o
                   SPEC `w:B->bool`) THEN
    DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o CONJUNCT1))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(rr:(B->bool)->B) w IN w /\ g IN w` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `(rr:(B->bool)->B) w`] CURVE_PLACE_MEM_ORD);
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `g:B`] CURVE_PLACE_MEM_ORD)] THEN
      ASM_SIMP_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub l f ((rr:(B->bool)->B) w) IN w` ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_sub l f ((rr:(B->bool)->B) w)`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_CASES_TAC `ring_sub l f ((rr:(B->bool)->B) w) = ring_0 l` THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPEC `N:num` INT_POS) THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `f = ring_add l (ring_sub l f ((rr:(B->bool)->B) w)) (rr w)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `ring_add r (ring_sub r f a) a = f:A`];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `w0:B->bool`) THEN DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "ap" (MP_TAC o C MATCH_MP (ASSUME `(w0:B->bool) IN s`) o
                   SPEC `w0:B->bool`) THEN
    REMOVE_THEN "rr" (MP_TAC o C MATCH_MP (ASSUME `(w0:B->bool) IN s`) o
                   SPEC `w0:B->bool`) THEN
    REMOVE_THEN "mem" (MP_TAC o C MATCH_MP (ASSUME `(w0:B->bool) IN s`) o
                    SPEC `w0:B->bool`) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o CONJUNCT1))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`;
                   `(rr:(B->bool)->B) w0`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_RULE
     `ring_sub r (ring_0 r) a = ring_neg r a:A`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "ap" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN s`) o
                 SPEC `w:B->bool`) THEN
  REMOVE_THEN "rr" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN s`) o
                 SPEC `w:B->bool`) THEN
  REMOVE_THEN "mem" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN s`) o
                  SPEC `w:B->bool`) THEN
  STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  DISCH_TAC THEN ABBREV_TAC `rho = (rr:(B->bool)->B) w` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `rho:B`; `&N:int`] CURVE_ORD_LOWER_POW_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l g (ring_pow l f n)) (ring_1 l):B =
    ring_add l
     (ring_mul l g (ring_sub l (ring_pow l f n) (ring_pow l rho n)))
     (ring_sub l (ring_mul l g (ring_pow l rho n)) (ring_1 l))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `g IN ring_carrier r /\ p IN ring_carrier r /\ q IN ring_carrier r
      ==> ring_sub r (ring_mul r g p) (ring_1 r):A =
          ring_add r (ring_mul r g (ring_sub r p q))
                     (ring_sub r (ring_mul r g q) (ring_1 r))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_LOWER_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_1] THEN
  MATCH_MP_TAC CURVE_ORD_LOWER_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW]);;

(* The normalization: if the orders of g at the places of a finite set s are *)
(* multiples of n, then g times an n-th power is congruent to 1 modulo the   *)
(* N-th powers of the maximal ideals of these places.                        *)
let CURVE_KUMMER_NORMALIZE = prove
 (`!(k:A ring) (l:B ring) h x q n s g N.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        prime q /\ ring_char k = q /\ ~(n = 0) /\ coprime(n,q) /\
        FINITE s /\ (!w. w IN s ==> curve_place (k,l) h w) /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        (!w. w IN s ==> ?m. curve_ord l w g = &n * m)
        ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                !w. w IN s
                    ==> ring_sub l (ring_mul l g (ring_pow l f n)) (ring_1 l) =
                        ring_0 l \/
                        &N <= curve_ord l w
                               (ring_sub l (ring_mul l g (ring_pow l f n))
                                           (ring_1 l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_EXTENSION_RULES) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `s:(B->bool)->bool`;
    `\w:B->bool. --(curve_ord (l:B ring) w g div &n)`]
   CURVE_PLACES_APPROX_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `q:num`; `n:num`;
    `s:(B->bool)->bool`; `ring_mul l g (ring_pow l (h0:B) n)`; `SUC N`]
   CURVE_KUMMER_UNIT_NORMALIZE) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                   `h0:B`; `n:num`] CURVE_ORD_MUL_POW) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall (concl th) &&
      is_exists (rand (snd (dest_forall (concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST1_TAC) THEN
    SUBGOAL_THEN `~(&n:int = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_DIV_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul l h0 (f1:B)` THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul l g (ring_pow l (ring_mul l h0 f1) n):B =
    ring_mul l (ring_mul l g (ring_pow l h0 n)) (ring_pow l f1 n)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
    free_in `f1:B` (concl th) && is_forall (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

the_interface := mg_g6_fin_base_saved_interface;;
type_invention_error := mg_g6_fin_base_saved_tie;;
