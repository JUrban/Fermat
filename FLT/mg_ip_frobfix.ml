(* ========================================================================= *)
(* THE FROBENIUS OF X_0(N) IN CHARACTERISTIC q ON DIVISORS AND ON CLASSES:   *)
(* THE CLASSES OF DEGREE 0 FIXED BY ITS SQUARE ARE FINITE IN NUMBER.         *)
(*                                                                           *)
(* k is an algebraically closed field of prime characteristic q. The         *)
(* substitution f(T) |-> f(T^q) (laurent_qexpand k q) is an endomorphism of  *)
(* the function field x0_function_field k N of X_0(N) that fixes the         *)
(* constants; the map of the places w |-> {x | x(T^q) IN w}                  *)
(* (frob_on_places_geom_level k q N) is the restriction of a place along it. *)
(*                                                                           *)
(*  X0_FUNCTION_FIELD_FROBENIUS_MODEL  the curve comes from the curve        *)
(*     x0_function_field (integer_mod_ring q) N over the prime field by the  *)
(*     coefficient map, and the substitution is its relative Frobenius       *)
(*     (the q-th power on the functions with coefficients in the prime       *)
(*     field): every antecedent of the theorems on a relative Frobenius      *)
(*     (FLT/mg_pic0_count.ml, FLT/curvecharpoly.ml) that does not            *)
(*     speak of the classes;                                                 *)
(*  X0_FUNCTION_FIELD_QEXPAND_PUSHFORWARD  on divisors the push forward      *)
(*     along the substitution is the extension of the map of the places      *)
(*     (every place has degree 1), it keeps divisors and their degree;       *)
(*  X0_PIC0_FROBENIUS_ITERATE_FIXED_FINITE  if every element of k is fixed   *)
(*     by a positive power of the q-th power map (k is algebraic over its    *)
(*     prime field), the endomorphism te of Pic0 induced by the push         *)
(*     forward has finitely many fixed classes under each positive iterate;  *)
(*  X0_PIC0_FROBENIUS_SQUARE_FIXED_FINITE  the classes y with                *)
(*     Frob (Frob y) = y, Frob the image of a class under the map of the     *)
(*     divisors, are finite in number;                                       *)
(*  MG_IP_RESIDUE_FIELD, MG_IP_P6_FIX  the residue field of a place over p   *)
(*     of an algebraically closed field that is algebraic over the rational  *)
(*     field is such a field k, and the statement for it.                    *)
(*                                                                           *)
(* How the proofs go. The model over the prime field: the coefficient map    *)
(* is a field extension of the function fields whose image generates the     *)
(* upper one with the constants (X0_FUNCTION_FIELD_COEFFMAP_EXTENSION), the  *)
(* lower one is a finitely generated curve over the perfect field            *)
(* integer_mod_ring q whose constants are the base, and a series with        *)
(* coefficients in the prime field has f(T^q) = f(T)^q. The count of the     *)
(* fixed classes is CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS. A class that the   *)
(* square of the map on sets of divisors fixes is fixed by the square of te  *)
(* (CURVE_PIC0_IMAGE_TWICE_FIXED_SUBSET, for any curve: the image of a       *)
(* representative lies in the class).                                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

let mg_ip_frobfix_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pic0_count.ml";;
(* the four files that the next line still reads are read with num on    *)
(* top, then complex, real, int, as most files that need them read them  *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
needs "FLT/heckefibregeompic0.ml";;
(* the five files that the next line still reads are read with num on    *)
(* top, then real, int, complex                                          *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationtr28.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
type_invention_error := true;;

let mg_ip_frobfix_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. X_0(N) OVER AN ALGEBRAICALLY CLOSED FIELD OF CHARACTERISTIC q.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The function field of X_0(n) is finitely generated over any field.        *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_FINITELY_GENERATED = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0)
        ==> finitely_generated_extension (k,x0_function_field k n)
                                         (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
  EXISTS_TAC `modular_jq (k:A ring)` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION; MODULAR_JQ_IN_X0_FUNCTION_FIELD;
               X0_FUNCTION_FIELD_FINITE_OVER_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The model over the prime field and its relative Frobenius.                *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_FROBENIUS_MODEL = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> field_extension
             (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
             (laurent_const (integer_mod_ring q)) /\
            field_extension (k,x0_function_field k N) (laurent_const k) /\
            field_extension
             (x0_function_field (integer_mod_ring q) N,x0_function_field k N)
             (laurent_coeffmap (integer_mod_ring q,k) (ring_of_int k)) /\
            FINITE (ring_carrier (integer_mod_ring q)) /\
            CARD (ring_carrier (integer_mod_ring q)) = q /\
            curve_over
             (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
             (laurent_const (integer_mod_ring q)) /\
            curve_over (k,x0_function_field k N) (laurent_const k) /\
            finitely_generated_extension
             (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
             (laurent_const (integer_mod_ring q)) /\
            curve_lspace
             (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
             (laurent_const (integer_mod_ring q)) frag_0 =
            IMAGE (laurent_const (integer_mod_ring q))
                  (ring_carrier (integer_mod_ring q)) /\
            subfield_generated (x0_function_field k N)
             (IMAGE (laurent_const k) (ring_carrier k) UNION
              IMAGE (laurent_coeffmap (integer_mod_ring q,k) (ring_of_int k))
                    (ring_carrier
                      (x0_function_field (integer_mod_ring q) N))) =
            x0_function_field k N /\
            ring_homomorphism (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q) /\
            (!c. c IN ring_carrier k
                 ==> laurent_qexpand k q (laurent_const k c) =
                     laurent_const k c) /\
            (!x. x IN ring_carrier (x0_function_field (integer_mod_ring q) N)
                 ==> laurent_qexpand k q
                      (laurent_coeffmap (integer_mod_ring q,k)
                        (ring_of_int k) x) =
                     laurent_coeffmap (integer_mod_ring q,k) (ring_of_int k)
                      (ring_pow (x0_function_field (integer_mod_ring q) N)
                                x q)) /\
            algebraic_extension (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q) /\
            integral_extension (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field (integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier (integer_mod_ring q)) /\
    CARD (ring_carrier (integer_mod_ring q)) = q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring q,k) (ring_of_int (k:A ring)) /\
    field_extension (integer_mod_ring q,k) (ring_of_int (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `k:A ring`; `ring_of_int (k:A ring)`;
                 `N:num`] X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_EXTENSION_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field k N,x0_function_field (k:A ring) N)
                      (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
     (laurent_const (integer_mod_ring q)) /\
    curve_over
     (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
     (laurent_const (integer_mod_ring q)) /\
    finitely_generated_extension
     (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
     (laurent_const (integer_mod_ring q)) /\
    curve_lspace
     (integer_mod_ring q,x0_function_field (integer_mod_ring q) N)
     (laurent_const (integer_mod_ring q)) frag_0 =
    IMAGE (laurent_const (integer_mod_ring q))
          (ring_carrier (integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
                 X0_FUNCTION_FIELD_FINITELY_GENERATED;
                 X0_FUNCTION_FIELD_CURVE_OVER_PERFECT;
                 X0_FUNCTION_FIELD_CONSTANTS_ARE_BASE_PERFECT;
                 FINITE_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field (k:A ring) N) (laurent_const k) /\
    curve_over (k,x0_function_field (k:A ring) N) (laurent_const k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
                 X0_FUNCTION_FIELD_CURVE_OVER_PERFECT;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (x0_function_field (integer_mod_ring q) N)
        ==> laurent_qexpand k q
             (laurent_coeffmap (integer_mod_ring q,k)
               (ring_of_int (k:A ring)) x) =
            laurent_coeffmap (integer_mod_ring q,k) (ring_of_int k)
             (ring_pow (x0_function_field (integer_mod_ring q) N) x q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->int)#((1->num)->int)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN ring_carrier (laurent_field (integer_mod_ring q))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `x IN ring_carrier (x0_function_field (integer_mod_ring q) N)` THEN
      REWRITE_TAC[x0_function_field] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `q:num`;
                   `x:((1->num)->int)#((1->num)->int)->bool`]
      LAURENT_POW_CHAR_QEXPAND_FIXED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN X_GEN_TAC `i:int` THEN
      MP_TAC(ISPECL [`integer_mod_ring q`; `integer_mod_ring q`;
                     `I:int->int`; `1:num`] RING_ENDOMORPHISM_POW_CARD) THEN
      ASM_REWRITE_TAC[EXP_1; I_THM; RING_HOMOMORPHISM_I] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `x0_function_field (integer_mod_ring q) N`;
    `k:A ring`; `x0_function_field (k:A ring) N`;
    `laurent_const (integer_mod_ring q)`; `laurent_const (k:A ring)`;
    `laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))`;
    `laurent_qexpand (k:A ring) q`] CURVE_RELATIVE_FROBENIUS_ALGEBRAIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The push forward of divisors along the substitution is the extension of   *)
(* the Frobenius map of the places; it keeps divisors and their degree.      *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_QEXPAND_PUSHFORWARD = prove
 (`!(k:A ring) q N d.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place (k,x0_function_field k N)
                                 (laurent_const k) w})
        ==> curve_divisor_pushforward
             (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q) d =
            frag_extend (frag_of o frob_on_places_geom_level k q N) d /\
            curve_divisor_pushforward
             (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q) d IN
            group_carrier
             (free_abelian_group
               {w | curve_place (k,x0_function_field k N)
                                (laurent_const k) w}) /\
            curve_divisor_degree (k,x0_function_field k N) (laurent_const k)
             (curve_divisor_pushforward
               (x0_function_field k N,x0_function_field k N)
               (laurent_qexpand k q) d) =
            curve_divisor_degree (k,x0_function_field k N) (laurent_const k)
             d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_FROBENIUS_MODEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_qexpand (k:A ring) q o laurent_const k`;
                 `laurent_const (k:A ring)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cp") (CONJUNCTS_THEN2
   (LABEL_TAC "cd") (CONJUNCTS_THEN2 (LABEL_TAC "cg") (K ALL_TAC)))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[curve_divisor_pushforward] THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ THEN
    X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,x0_function_field (k:A ring) N) (laurent_const k) w`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `d IN group_carrier
              (free_abelian_group
                {w | curve_place (k,x0_function_field (k:A ring) N)
                                 (laurent_const k) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
      `laurent_qexpand (k:A ring) q`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     CURVE_DIVISOR_PUSHFORWARD_RATIONAL) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_OF; o_THM;
                frob_on_places_geom_level];
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
      `laurent_qexpand (k:A ring) q`;
      `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
      `laurent_qexpand (k:A ring) q`;
      `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism of Pic0 induced by the push forward, and the count of    *)
(* its fixed classes: k algebraic over its prime field.                      *)
(* ------------------------------------------------------------------------- *)

let X0_PIC0_FROBENIUS_ITERATE_FIXED_FINITE = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        (!a. a IN ring_carrier k ==> ?m. 0 < m /\ ring_pow k a (q EXP m) = a)
        ==> ?te. group_homomorphism
                  (curve_pic0 (k,x0_function_field k N) (laurent_const k),
                   curve_pic0 (k,x0_function_field k N) (laurent_const k))
                  te /\
                 (!d. d IN group_carrier
                            (free_abelian_group
                              {w | curve_place (k,x0_function_field k N)
                                               (laurent_const k) w}) /\
                      curve_divisor_degree (k,x0_function_field k N)
                                           (laurent_const k) d = &0
                      ==> te (right_coset
                               (free_abelian_group
                                 {w | curve_place (k,x0_function_field k N)
                                                  (laurent_const k) w})
                               (curve_principal_divisors
                                 (k,x0_function_field k N) (laurent_const k)
                                INTER
                                {e | curve_divisor_degree
                                      (k,x0_function_field k N)
                                      (laurent_const k) e = &0})
                               d) =
                          right_coset
                           (free_abelian_group
                             {w | curve_place (k,x0_function_field k N)
                                              (laurent_const k) w})
                           (curve_principal_divisors
                             (k,x0_function_field k N) (laurent_const k)
                            INTER
                            {e | curve_divisor_degree
                                  (k,x0_function_field k N)
                                  (laurent_const k) e = &0})
                           (curve_divisor_pushforward
                             (x0_function_field k N,x0_function_field k N)
                             (laurent_qexpand k q) d)) /\
                 (!n. 0 < n
                      ==> FINITE
                           {c | c IN group_carrier
                                      (curve_pic0 (k,x0_function_field k N)
                                                  (laurent_const k)) /\
                                ITER n te c = c})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_FROBENIUS_MODEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `x0_function_field (integer_mod_ring q) N`;
    `k:A ring`; `x0_function_field (k:A ring) N`;
    `laurent_const (integer_mod_ring q)`; `laurent_const (k:A ring)`;
    `laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))`;
    `laurent_qexpand (k:A ring) q`] CURVE_RELATIVE_FROBENIUS_PIC0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let tev = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN tev STRIP_ASSUME_TAC th THEN
    EXISTS_TAC tev THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`integer_mod_ring q`; `x0_function_field (integer_mod_ring q) N`;
      `k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (integer_mod_ring q)`; `laurent_const (k:A ring)`;
      `laurent_coeffmap (integer_mod_ring q,k) (ring_of_int (k:A ring))`;
      `laurent_qexpand (k:A ring) q`; tev]
     CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN MP_TAC(SPEC `n:num` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* ========================================================================= *)
(* 2. THE RESIDUE FIELD OF A PLACE OVER p.                                   *)
(* ========================================================================= *)

let MG_IP_RESIDUE_FIELD = prove
 (`!(k:A ring) (h:real->A) p v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ prime p /\
        valuation_lies_over k (v,m) p
        ==> algebraically_closed_field
             (quotient_ring (subring_generated k v) m) /\
            ring_char (quotient_ring (subring_generated k v) m) = p /\
            (!a. a IN ring_carrier (quotient_ring (subring_generated k v) m)
                 ==> ?r. 0 < r /\
                         ring_pow (quotient_ring (subring_generated k v) m)
                                  a (p EXP r) = a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_RESIDUE_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:A->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC VALUATION_LIES_OVER_RESIDUE_FROBENIUS_FIXED THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classes of degree 0 of the residue curve that the square of           *)
(* Frobenius fixes are finitely many: the text IP_P6_FIX of the interface    *)
(* of the area.                                                              *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_frobfix_saved_interface;;
type_invention_error := mg_ip_frobfix_saved_tie;;
